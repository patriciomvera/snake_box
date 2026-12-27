import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s34467 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490121) (lf 127556503011396) (lf 155653)) (node (lf 1035927981061849222) (lf 8855256894083166552088) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893181639) (lf 7600977402648716738632) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 6789140486433576091660) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261243017) (lf 3506553) (lf 110512261243017) (lf 110512261243017)) (node (lf 11142328850567594852366) (lf 7379535385880762466334) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062963875027648652) (lf 1004407180038225934) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175177957) (lf 107761669537806) (lf 16175177957) (lf 16175177957))) (node (node (lf 1243039678052057092) (lf 112163272884270) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524279136297) (lf 7822338313941447966760) (lf 66524279136297) (lf 66524279136297)) (node (lf 1098997070630109380) (lf 127558315540584) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007269) (lf 1071971071261786192) (lf 2007269) (lf 2007269))) (node (node (lf 10671579275) (lf 1008916274136809507) (lf 10671579275) (lf 10671579275)) (node (lf 4228341815) (lf 8265042165009354391606) (lf 4228341815) (lf 4228341815)) (node (lf 1728715) (lf 738678308946083848) (lf 1728715) (lf 1728715)) (node (lf 3457297) (lf 107763548586026) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716705222823) (lf 9150449835259330035736) (lf 101716705222823) (lf 101716705222823)) (node (lf 114912455614661) (lf 8265069198701746569292) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642341) (lf 936845488912203788) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476787339) (lf 107212584632344) (lf 11476787339) (lf 11476787339)) (node (lf 16308986035) (lf 8265042151815214858270) (lf 16308986035) (lf 16308986035)) (node (lf 8781650092016033906830) (lf 14966587452) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192058063) (lf 114359142055956) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1677910035) (lf 927841584031383587) (lf 1677910035) (lf 1677910035)) (node (lf 136901614297257) (lf 900822184887795758) (lf 136901614297257) (lf 136901614297257)) (node (lf 1777863) (lf 14966784056) (lf 1777863) (lf 1777863)) (node (lf 66528440295481) (lf 936845490522816548) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1288063580369010702) (lf 1117005970372755534) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 105565935550622) (lf 7379562422871689527354) (lf 105565935550622) (lf 105565935550622)) (node (lf 193520556802136) (lf 6789167505832317108232) (lf 193520556802136) (lf 193520556802136)) (node (lf 3490079) (lf 114361021104188) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221601413) (lf 3309923) (lf 13221601413) (lf 13221601413)) (node (lf 8560081976655523119240) (lf 8855392002071987912728) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663051) (lf 9150593983432754987092) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 129751768203276) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5301985295) (lf 1080971123154092056) (lf 5301985295) (lf 5301985295)) (node (lf 134152365310100) (lf 9150666011339979096094) (lf 134152365310100) (lf 134152365310100)) (node (lf 62128917192777) (lf 1004417077119418404) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 96768433061930) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1253401) (lf 900827140340645946) (lf 1253401) (lf 1253401)) (node (lf 34638576115755) (lf 1008916274136809518) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901717) (lf 1062972120357503038) (lf 8120901717) (lf 8120901717)) (node (lf 1007731) (lf 828759099599945766) (lf 1007731) (lf 1007731))) (node (node (lf 123708011454623) (lf 7600770210677578252312) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115624206496) (lf 8855355991966666555450) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925351) (lf 936823494652952584) (lf 1925351) (lf 1925351)) (node (lf 3195187) (lf 11945869362) (lf 3195187) (lf 3195187)))) (node (node (node (lf 7305658333200028598407) (lf 3408241) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315365931) (lf 864777994169073694) (lf 7315365931) (lf 7315365931)) (node (lf 100344827939109294114947140) (lf 122607358803980) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960491) (lf 792727002435371022) (lf 7449960491) (lf 7449960491))) (node (node (lf 1225023080049508360) (lf 1116999920575774750) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 105015642841255) (lf 7084387486198430908456) (lf 105015642841255) (lf 105015642841255)) (node (lf 1080987069898670284) (lf 1062965521945559082) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16443662515) (lf 1062947379332612146) (lf 16443662515) (lf 16443662515))) (node (node (lf 119309428007049) (lf 918841539252813888) (lf 119309428007049) (lf 119309428007049)) (node (lf 9224227823600260169882) (lf 7379535399074901999670) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564270233) (lf 16376291444) (lf 14564270233) (lf 14564270233)) (node (lf 210014909087806) (lf 1062946280492073002) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 11342749829) (lf 837753097467314200) (lf 11342749829) (lf 11342749829)) (node (lf 97926681115941660810297348) (lf 9150485886046581620800) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 129751499767816) (lf 7852564549) (lf 7852564549)) (node (lf 3440961) (lf 15570108476) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 130855843250256) (lf 1138821)) (node (lf 57727112241189) (lf 7527109335172172431384) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165191) (lf 9150503904843137646664) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 90169349013516) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379454317793297612932) (lf 3416479) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16107577512) (lf 8264979101420431556638) (lf 16107577512) (lf 16107577512)) (node (lf 12322785372643846045710) (lf 14966439950) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1080994218402152652) (lf 765699907515662356) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1220755) (lf 123158389325870) (lf 1220755) (lf 1220755)) (node (lf 66524816023577) (lf 8265096200508301541416) (lf 66524816023577) (lf 66524816023577)) (node (lf 729171) (lf 134154580000884) (lf 729171) (lf 729171)) (node (lf 991351) (lf 15839002732) (lf 991351) (lf 991351))) (node (node (lf 10805797013) (lf 1080973874818842696) (lf 10805797013) (lf 10805797013)) (node (lf 34638307647519) (lf 8265060179407863906358) (lf 34638307647519) (lf 34638307647519)) (node (lf 1663131) (lf 936836692550746120) (lf 1663131) (lf 1663131)) (node (lf 3195157) (lf 8707908131370195288106) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 101716705222821) (lf 8265042148516679974936) (lf 101716705222821) (lf 101716705222821)) (node (lf 114912455598217) (lf 8855392030659290234956) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 97865930522636) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1155085) (lf 878304192119652376) (lf 1155085) (lf 1155085)) (node (lf 12416606357) (lf 7822338308443889827870) (lf 12416606357) (lf 12416606357)) (node (lf 62127843434573) (lf 130856850292846) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957436268750) (lf 765702107344224292) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 2080563219) (lf 954870335600754742) (lf 2080563219) (lf 2080563219)) (node (lf 16711688377) (lf 1008908577555300398) (lf 16711688377) (lf 16711688377)) (node (lf 2023635) (lf 116012436029500) (lf 2023635) (lf 2023635)) (node (lf 13872496543863466033208) (lf 828752495416639524) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 105014032031887) (lf 1117009268907638868) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441187619047702584) (lf 8265006138411358617658) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709958062288) (lf 7674611221371986198536) (lf 123709958062288) (lf 123709958062288)) (node (lf 3260709) (lf 134152230699068) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3228009) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 9150666008041444212760) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 1004380791356112904) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803273) (lf 96767761825806) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113810124955783) (lf 819744752982736926) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339772796967) (lf 927833887449923624) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912858317001) (lf 1071979317867429924) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192074417) (lf 882798996190953514) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10330573011789929414664) (lf 927848738104918074) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 94905178124558541550600218) (lf 1008918473160097838) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288921) (lf 1062965523690389572) (lf 6510288921) (lf 6510288921)) (node (lf 2056427) (lf 104464745218086) (lf 2056427) (lf 2056427))) (node (node (lf 123708011454617) (lf 756688303369289752) (lf 123708011454617) (lf 123708011454617)) (node (lf 581699) (lf 8855364999165921312826) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 7231979435594699227144) (lf 1925315) (lf 1925315)) (node (lf 3506487) (lf 104465953177656) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4899020805) (lf 3506545) (lf 4899020805) (lf 4899020805)) (node (lf 7315169293) (lf 1008893184392413214) (lf 7315169293) (lf 7315169293)) (node (lf 100344827939109294114897932) (lf 950373879980359692) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 828759097989333006) (lf 15906726059) (lf 15906726059))) (node (node (lf 149538950184968) (lf 878304193193394216) (lf 149538950184968) (lf 149538950184968)) (node (lf 105015642742935) (lf 7822257249148155150376) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745107) (lf 14966669354) (lf 1745107) (lf 1745107)) (node (lf 66528306159701) (lf 12349341752) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7969822186296669536392) (lf 1008911880586788928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356244535) (lf 8264979114614571089974) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007709) (lf 6567671468958578475016) (lf 1007709) (lf 1007709)) (node (lf 3195139) (lf 7010564482205951082538) (lf 3195139) (lf 3195139))) (node (node (lf 30239724216359) (lf 927825091356901400) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377215173) (lf 8855355995265201438784) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 78074720927756) (lf 16443580645) (lf 16443580645)) (node (lf 3178821) (lf 7674728344649111994430) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 134155988795496) (lf 1138823)) (node (lf 31338833158153) (lf 8855274908481676066840) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 9150512912042392404040) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 765688906493804556) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 7527136360068471586846) (lf 1466419) (lf 1466419)) (node (lf 114912858300559) (lf 1062965520469164052) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 792727002838024212) (lf 7584211023) (lf 7584211023))) (node (node (lf 14295441557) (lf 837769597188259894) (lf 14295441557) (lf 14295441557)) (node (lf 12953526455) (lf 900819985864507438) (lf 12953526455) (lf 12953526455)) (node (lf 680007) (lf 1062965522482430002) (lf 680007) (lf 680007)) (node (lf 16712130803) (lf 792727003911766052) (lf 16712130803) (lf 16712130803))) (node (node (lf 87971266199692) (lf 954875282128011340) (lf 87971266199692) (lf 87971266199692)) (node (lf 106115691405495) (lf 8855364996966898057270) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321741) (lf 6272631650169745866760) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 134151828045866) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160357) (lf 7822338305145354944536) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035209) (lf 9150666036628746534988) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751456828358694338600) (lf 1062926485121630220) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13758472331) (lf 900809545872900120) (lf 13758472331) (lf 13758472331)) (node (lf 16443138197) (lf 7822347315643144585246) (lf 16443138197) (lf 16443138197)) (node (lf 5436465225) (lf 1004396186398179364) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946281) (lf 1044925284241702948) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671562903) (lf 1080963973643788342) (lf 10671562903) (lf 10671562903)) (node (lf 106115288604825) (lf 927847081589604398) (lf 106115288604825) (lf 106115288604825)) (node (lf 1826967) (lf 129756532932668) (lf 1826967) (lf 1826967)) (node (lf 136904835801273) (lf 11006345252) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8191210140627843104910) (lf 1117024662070427760) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 175926223011896) (lf 7600959380553625829434) (lf 175926223011896) (lf 175926223011896)) (node (lf 1013431976446263456) (lf 93467615510536) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211559) (lf 1062953977476120638) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3195245) (lf 2617368583) (lf 2617368583)) (node (lf 128655344099490) (lf 7084306415907579953182) (lf 128655344099490) (lf 128655344099490)) (node (lf 8634004080183119200394) (lf 1004403881100640264) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063176) (lf 1071944681774759950) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113260302033034) (lf 900809546275553310) (lf 113260302033034) (lf 113260302033034)) (node (lf 93696104730989123407855638) (lf 7084369471799921393704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178595529) (lf 116009617293350) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057660081) (lf 1071950180540858410) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330573028832560971784) (lf 1008913531397734458) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015911211163) (lf 1117005965339246638) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 14161674320) (lf 15101272277) (lf 15101272277)) (node (lf 16846332141) (lf 129753513033766) (lf 16846332141) (lf 16846332141))) (node (node (lf 352291) (lf 7379454317788934766616) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 9150539925943575281722) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 8560172030501967134728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 134152767569976) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40134926082057) (lf 3277173) (lf 40134926082057) (lf 40134926082057)) (node (lf 25841409253391) (lf 7084369466302363254814) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323589) (lf 14161117196) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846250155) (lf 8781451897892126474254) (lf 16846250155) (lf 16846250155))) (node (node (lf 10134659219) (lf 1008913530189774888) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 8265006128515753967656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 14161412156) (lf 1744981) (lf 1744981)) (node (lf 1675405039932047444) (lf 1310780) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 2080595987) (lf 1080969471201927232) (lf 2080595987) (lf 2080595987)) (node (lf 35738356211759) (lf 7600923349557583544374) (lf 35738356211759) (lf 35738356211759)) (node (lf 679963) (lf 76974940848136) (lf 679963) (lf 679963)) (node (lf 3350935) (lf 8707691958588081111082) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120682653817520134) (lf 1116976278525034520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172896167502018) (lf 8855365002464456196160) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 765699906978791436) (lf 15906676933) (lf 15906676933)) (node (lf 3342661) (lf 9002947961154144174142) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 1204363) (lf 1204363)) (node (lf 97318121824421) (lf 7600923333064909127704) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877828) (lf 8855446071655795523656) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 93467883945996) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403029131) (lf 13086605347) (lf 10403029131) (lf 10403029131)) (node (lf 12550856883) (lf 8855301933377975222302) (lf 12550856883) (lf 12550856883)) (node (lf 8781650092566125297862) (lf 14161412256) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927759) (lf 101165002326036) (lf 7449927759) (lf 7449927759))) (node (node (lf 14295408773) (lf 900827140072210486) (lf 14295408773) (lf 14295408773)) (node (lf 106115288719529) (lf 1008906378532012078) (lf 106115288719529) (lf 106115288719529)) (node (lf 974871) (lf 950363987328352312) (lf 974871) (lf 974871)) (node (lf 16577781943) (lf 8707628904894762926116) (lf 16577781943) (lf 16577781943))) (node (node (lf 10738630796) (lf 1117004870861127756) (lf 10738630796) (lf 10738630796)) (node (lf 864796144299327646) (lf 9150539923744552026166) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1826975) (lf 90169080578056) (lf 1826975) (lf 1826975)) (node (lf 3359007) (lf 1071957878195994680) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 128104984289417) (lf 7822347312344609701912) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560226109437932765320) (lf 8855446074954330406990) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404841) (lf 8707800028486463782924) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2080497675) (lf 954870333587488792) (lf 2080497675) (lf 2080497675)) (node (lf 16443023509) (lf 8855392005370522796062) (lf 16443023509) (lf 16443023509)) (node (lf 53331750395977) (lf 116009483075620) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510992464) (lf 96768164626470) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12282159251) (lf 878307492936286266) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 1116998268757737518) (lf 1531963) (lf 1531963)) (node (lf 9076798002143725928598) (lf 1728572) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9187586568371679461560) (lf 129753378816036) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12953329823) (lf 6862900447727854010392) (lf 12953329823) (lf 12953329823)) (node (lf 106115288670369) (lf 9150485882748046737466) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892581) (lf 1044931879700856840) (lf 1892581) (lf 1892581)) (node (lf 3375405) (lf 15570698344) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355786375) (lf 3244399) (lf 13355786375) (lf 13355786375)) (node (lf 4093992997) (lf 7822176178857304195102) (lf 4093992997) (lf 4093992997)) (node (lf 44535388872717) (lf 1062965519663857672) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579047833768) (lf 8707601871202370748430) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5435940877) (lf 927848736225869854) (lf 5435940877) (lf 5435940877)) (node (lf 105015777091735) (lf 7822239234749645635624) (lf 105015777091735) (lf 105015777091735)) (node (lf 132506252353741) (lf 1004407181917274154) (lf 132506252353741) (lf 132506252353741)) (node (lf 8892402629997261095088) (lf 104465417109566) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 101715631349909) (lf 1080971125435793466) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126004372998078634) (lf 1080987063388209198) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272265) (lf 15839420524) (lf 15101272265) (lf 15101272265)) (node (lf 16779215084) (lf 96768432242730) (lf 16779215084) (lf 16779215084))) (node (node (lf 1400995) (lf 8264898033328603856920) (lf 1400995) (lf 1400995)) (node (lf 46734143692805) (lf 7600959383852160712768) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047258181) (lf 8707800026287440527368) (lf 7047258181) (lf 7047258181)) (node (lf 3195197) (lf 13153894460) (lf 3195197) (lf 3195197)))) (node (node (node (lf 110512261111943) (lf 3408249) (lf 110512261111943) (lf 110512261111943)) (node (lf 61026049810447) (lf 8264961087021922041886) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062963875027697860) (lf 1004396184921784334) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13429734148749317144652) (lf 9529950222) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 46730922074131) (lf 107214866432046) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953558569) (lf 8265042157312772997160) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400632852) (lf 116011631509572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114405) (lf 1071964474192019524) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269907) (lf 927851485340483656) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 9150449851752004452406) (lf 4362592303) (lf 4362592303)) (node (lf 12765696388744587329562) (lf 8559928836122088685576) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3293449) (lf 11408998442) (lf 3293449) (lf 3293449))) (node (node (lf 819747502366670982) (lf 7527091320773662916632) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8412670172895966150788) (lf 9150539929242110165056) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 1062937482385784844) (lf 15369543845) (lf 15369543845)) (node (lf 3342663) (lf 130854635290686) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155655) (lf 3391821) (lf 129755526299716) (lf 155655)) (node (lf 1384489) (lf 9150404799263056248856) (lf 1384489) (lf 1384489)) (node (lf 15503794375) (lf 7822338331533634011208) (lf 15503794375) (lf 15503794375)) (node (lf 7449927751) (lf 738667308729532428) (lf 7449927751) (lf 7449927751))) (node (node (lf 756688309476966532) (lf 3539321) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11142328850567594819598) (lf 7527109338470707314718) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1695823) (lf 1004417075643023374) (lf 1695823) (lf 1695823)) (node (lf 132507057823949) (lf 8781587005880947834894) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1243039678253408260) (lf 113262784528430) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 66524279136281) (lf 9150503887250951602216) (lf 66524279136281) (lf 66524279136281)) (node (lf 972894631594852500) (lf 129756533489772) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2007253) (lf 13959954512) (lf 2007253) (lf 2007253))) (node (node (lf 12550660251) (lf 1008916278633300040) (lf 12550660251) (lf 12550660251)) (node (lf 34638576082975) (lf 8855337975369133785142) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056403) (lf 765699906710355976) (lf 2056403) (lf 2056403)) (node (lf 3490065) (lf 8560226092389193351210) (lf 3490065) (lf 3490065)))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 97318121824393) (lf 7527172385566955733016) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614601) (lf 8855365009061525962828) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500738633) (lf 1062946278478807052) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624270987) (lf 878301993096364056) (lf 13624270987) (lf 13624270987)) (node (lf 133603213631667) (lf 8855337962174994251806) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712209) (lf 122608298491966) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796814) (lf 127553281785876) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2080579607) (lf 927841584031490102) (lf 2080579607) (lf 2080579607)) (node (lf 136901614297241) (lf 918836583665713198) (lf 136901614297241) (lf 136901614297241)) (node (lf 2023641) (lf 116011227922492) (lf 2023641) (lf 2023641)) (node (lf 66528306077753) (lf 1044931881579905060) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1288063580368977934) (lf 1008922877850550356) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 105015844192414) (lf 7527136375461634375738) (lf 105015844192414) (lf 105015844192414)) (node (lf 193520556802128) (lf 765686707470549000) (lf 193520556802128) (lf 193520556802128)) (node (lf 3522847) (lf 127555160834108) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074183301) (lf 3342691) (lf 11074183301) (lf 11074183301)) (node (lf 8560118005452542083208) (lf 9150539907251877609496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302231115) (lf 9150666041026793046100) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899593) (lf 130851279847436) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 43433863667727) (lf 1116999920173121560) (lf 43433863667727) (lf 43433863667727)) (node (lf 134152767963284) (lf 819747494782418984) (lf 134152767963284) (lf 134152767963284)) (node (lf 6510223433) (lf 1044957720103157796) (lf 6510223433) (lf 6510223433)) (node (lf 132507192107217) (lf 801734202898137130) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759301641) (lf 918841538850160698) (lf 31337759301641) (lf 31337759301641)) (node (lf 94902964506261946789871642) (lf 1080973869248479278) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 5973385241) (lf 14161526846) (lf 5973385241) (lf 5973385241)) (node (lf 1007723) (lf 1044931881714122790) (lf 1007723) (lf 1007723))) (node (node (lf 12953329817) (lf 7822131139562495524888) (lf 12953329817) (lf 12953329817)) (node (lf 106115221553312) (lf 9150503897146556252218) (lf 106115221553312) (lf 106115221553312)) (node (lf 1990887) (lf 1044909887320457224) (lf 1990887) (lf 1990887)) (node (lf 3326259) (lf 114361155321906) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (node (lf 7315218445) (lf 900806791724908574) (lf 7315218445) (lf 7315218445)) (node (lf 100344237589254090412032012) (lf 1004403881369075724) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 765690006005432334) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225023080049508360) (lf 107213658374184) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 105015642841239) (lf 7379535391378320605224) (lf 105015642841239) (lf 105015642841239)) (node (lf 1080987069898670280) (lf 1062972119015325738) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16846315699) (lf 11946688562) (lf 16846315699) (lf 16846315699))) (node (node (lf 6789122479188201341064) (lf 927848738507571264) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362575931) (lf 7527109351664846848054) (lf 4362575931) (lf 4362575931)) (node (lf 16711884953) (lf 5460866824533992112136) (lf 16711884953) (lf 16711884953)) (node (lf 210014640652350) (lf 1071953479746830378) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 15369314469) (lf 864774695634190360) (lf 15369314469) (lf 15369314469)) (node (lf 97926681115943859833552900) (lf 7600977398250670227520) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 130851011411976) (lf 7852564517) (lf 7852564517)) (node (lf 3506497) (lf 15838576700) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3539277) (lf 134154378182736) (lf 1204357)) (node (lf 31338833174537) (lf 7600896311467144855576) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503777927) (lf 7822347338732888768584) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 91268860657676) (lf 15638257863) (lf 15638257863))) (node (node (lf 900812294652502150) (lf 3359103) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16107700401) (lf 8855274911780210950174) (lf 16107700401) (lf 16107700401)) (node (lf 12322920481182758551566) (lf 116010289102868) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1957999) (lf 1062937482922655764) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 131952334995502) (lf 14295408787) (lf 14295408787)) (node (lf 66524279021593) (lf 8855446054063609479208) (lf 66524279021593) (lf 66524279021593)) (node (lf 729159) (lf 1728688) (lf 729159) (lf 729159)) (node (lf 8121147447) (lf 15973220462) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805797005) (lf 1117002669690388552) (lf 10805797005) (lf 10805797005)) (node (lf 4228309039) (lf 8855355989767643299894) (lf 4228309039) (lf 4228309039)) (node (lf 2056347) (lf 1062937482117349384) (lf 2056347) (lf 2056347)) (node (lf 3277077) (lf 127554758180906) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 2483134469) (lf 2483134469)) (node (lf 97318121808009) (lf 8855337958876459368472) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 9150539935839179931724) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 828739301277106188) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5167489035) (lf 864774695634100248) (lf 5167489035) (lf 5167489035)) (node (lf 16443187379) (lf 8265060166213724373022) (lf 16443187379) (lf 16443187379)) (node (lf 5436465229) (lf 1728672) (lf 5436465229) (lf 5436465229)) (node (lf 131957436235982) (lf 828752502127525924) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 2080563207) (lf 1008913531129298998) (lf 2080563207) (lf 2080563207)) (node (lf 12416524441) (lf 1080966172666970158) (lf 12416524441) (lf 12416524441)) (node (lf 1728663) (lf 122609505796156) (lf 1728663) (lf 1728663)) (node (lf 113643491687329514818043960) (lf 8707691955289546227748) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 105014031999119) (lf 1080987066810892384) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047702584) (lf 8855301948771138011194) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013431976446263456) (lf 8560054936911655288840) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309861) (lf 1441852) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3260777) (lf 1006706695) (lf 1006706695)) (node (lf 3959808043) (lf 756691601904173086) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 1004392885984198664) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803241) (lf 828750301896310798) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 86871016292486) (lf 878301993499017246) (lf 86871016292486) (lf 86871016292486)) (node (lf 34638441930791) (lf 1008898681950552104) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085573325) (lf 14161313828) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507191877809) (lf 936842191719497770) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10330573028832560988180) (lf 954865381221548067) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 94905178124557991190806554) (lf 1117004865827602478) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8120901705) (lf 14161576004) (lf 8120901705) (lf 8120901705)) (node (lf 2056379) (lf 107763280150566) (lf 2056379) (lf 2056379))) (node (node (lf 1008911880453079192) (lf 6715371531134182948888) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1614019) (lf 9150512904345811009594) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 8560145008904202862600) (lf 1925283) (lf 1925283)) (node (lf 3178809) (lf 7674728341350577111096) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2751668233) (lf 3539313) (lf 2751668233) (lf 2751668233)) (node (lf 7315365901) (lf 1080950779504082974) (lf 7315365901) (lf 7315365901)) (node (lf 114912724082829) (lf 1044957718492545036) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846282987) (lf 96766553194510) (lf 16846282987) (lf 16846282987))) (node (node (lf 1204243) (lf 878307491728326696) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 8264979106917989695528) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728707) (lf 116010423550002) (lf 1728707) (lf 1728707)) (node (lf 66528306045013) (lf 114359947362364) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 7969822190145161576584) (lf 1008913531800387648) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356244527) (lf 8855274924974350483510) (lf 35738356244527) (lf 35738356244527)) (node (lf 761883) (lf 6789032397843495747592) (lf 761883) (lf 761883)) (node (lf 3260675) (lf 97867943788586) (lf 3260675) (lf 3260675))) (node (node (lf 56628540203047) (lf 954846689523777560) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111478853765) (lf 9150503900445091135552) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 792714907673067532) (lf 15638241477) (lf 15638241477)) (node (lf 3195205) (lf 8560172060188781084734) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 9150422813661565763608) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 8265096218100487585864) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 7674611223571009454092) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 3473791) (lf 2885787659) (lf 2885787659)) (node (lf 11289668611578869858322) (lf 7600923336363444011038) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 114912858267791) (lf 14161182740) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210991) (lf 7010528441314304147476) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268876933) (lf 878304194132918326) (lf 10268876933) (lf 10268876933)) (node (lf 12416639145) (lf 918834384642424878) (lf 12416639145) (lf 12416639145)) (node (lf 679959) (lf 14161428530) (lf 679959) (lf 679959)) (node (lf 16712130791) (lf 6789167521225479897124) (lf 16712130791) (lf 16712130791))) (node (node (lf 10738679956) (lf 954875284275494988) (lf 10738679956) (lf 10738679956)) (node (lf 106115691405471) (lf 9150512902146787754038) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241820749) (lf 792723703497785352) (lf 6241820749) (lf 6241820749)) (node (lf 3473689) (lf 882806693846089784) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (node (lf 128104447385737) (lf 8265060162915189489688) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906121) (lf 8265096221399022469198) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205487591464) (lf 9395732492) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13758472325) (lf 900827138058944536) (lf 13758472325) (lf 13758472325)) (node (lf 12416491669) (lf 8855364983772758523934) (lf 12416491669) (lf 12416491669)) (node (lf 62128917192783) (lf 116010289233956) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 1062939682751217700) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268893319) (lf 1080971125167358006) (lf 10268893319) (lf 10268893319)) (node (lf 136902151184537) (lf 954868679756480558) (lf 136902151184537) (lf 136902151184537)) (node (lf 2023623) (lf 129757338239036) (lf 2023623) (lf 2023623)) (node (lf 1121531563521933528) (lf 107763145932836) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8191210140627843072142) (lf 6198817661073102192664) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691389105) (lf 7822320309438543102010) (lf 106115691389105) (lf 106115691389105)) (node (lf 843877) (lf 801737499822407688) (lf 843877) (lf 843877)) (node (lf 3260711) (lf 12752126014) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9597689991) (lf 3309933) (lf 9597689991) (lf 9597689991)) (node (lf 128654337392778) (lf 7379454321087469649950) (lf 128654337392778) (lf 128654337392778)) (node (lf 1679437) (lf 116007604027400) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 10738581518) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113260302033030) (lf 900827138461597726) (lf 113260302033030) (lf 113260302033030)) (node (lf 93696104703966975552176150) (lf 7379517376979811090472) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132506252353743) (lf 122607359049770) (lf 132506252353743) (lf 132506252353743)) (node (lf 132506789224625) (lf 1098971778305130538) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88520954929289) (lf 1080966172666970147) (lf 88520954929289) (lf 88520954929289)) (node (lf 138001528610987) (lf 1008922871206674478) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 14966980688) (lf 14564368585) (lf 14564368585)) (node (lf 16779215084) (lf 130853024677926) (lf 16779215084) (lf 16779215084))) (node (node (lf 417827) (lf 7527028270378879615000) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 8855446063959214129210) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 8707745983091911983112) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 12751192124) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760605869319544422404) (lf 3309941) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026049810471) (lf 7379517371482252951582) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724033677) (lf 14966423564) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772246187) (lf 7010591488410552565774) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 100059182383139) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 8855301938875533361192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 14966718524) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114419) (lf 1062953976402378814) (lf 16712114419) (lf 16712114419))) (node (node (lf 2080595979) (lf 1080971125838446656) (lf 2080595979) (lf 2080595979)) (node (lf 35738356211743) (lf 7822284278442500816950) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007691) (lf 720654014831771656) (lf 1007691) (lf 1007691)) (node (lf 3514795) (lf 101166478721066) (lf 3514795) (lf 3514795))) (node (node (lf 100616656707719) (lf 6863008534118911098904) (lf 100616656707719) (lf 100616656707719)) (node (lf 7822338331541218279556) (lf 9150512907644345892928) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 87970325954572) (lf 15906676901) (lf 15906676901)) (node (lf 3162439) (lf 114361960628286) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 1335435) (lf 1335435)) (node (lf 101716168335525) (lf 7822284261949826400280) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135164195684672269221896) (lf 9150593976835685220424) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 801737500090843148) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 878288798956634136) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 7527172388865490616350) (lf 12282388627) (lf 12282388627)) (node (lf 8191291231262545068174) (lf 14966718624) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449731119) (lf 9932603412) (lf 7449731119) (lf 7449731119))) (node (node (lf 1745045) (lf 918834384642424867) (lf 1745045) (lf 1745045)) (node (lf 106115288719513) (lf 1080963973643681838) (lf 106115288719513) (lf 106115288719513)) (node (lf 12618104419557378146326) (lf 1044957721445335096) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 1117028513516142774) (lf 93469494558756) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1302559) (lf 954876383787122766) (lf 1302559) (lf 1302559)) (node (lf 105565935583414) (lf 8855446061760190873654) (lf 105565935583414) (lf 105565935583414)) (node (lf 1843297) (lf 91268592222216) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 1098979475960266808) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160329) (lf 8855364980474223640600) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262138234951729288) (lf 9150593980134220103758) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915945) (lf 114358605185036) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2080497671) (lf 1008895936929988632) (lf 2080497671) (lf 2080497671)) (node (lf 101167016476820) (lf 9150539910550412492830) (lf 101167016476820) (lf 101167016476820)) (node (lf 5436448841) (lf 122606552842276) (lf 5436448841) (lf 5436448841)) (node (lf 1657386792662171728) (lf 828753601639153702) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10671546503) (lf 900822184887795747) (lf 10671546503) (lf 10671546503)) (node (lf 34638710399027) (lf 918844280247222318) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777753) (lf 1826876) (lf 1777753) (lf 1777753)) (node (lf 1121531562716496056) (lf 792727004045983782) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 15100813471) (lf 7084261376612771282968) (lf 15100813471) (lf 15100813471)) (node (lf 869299194036617376) (lf 7600977394952135344186) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925349) (lf 11812274184) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 15839133804) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 2885984269) (lf 8264898036627138740254) (lf 2885984269) (lf 2885984269)) (node (lf 59928820162573) (lf 14161084424) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052578913616040) (lf 7010510423617259749390) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5435940873) (lf 954870333990141982) (lf 5435940873) (lf 5435940873)) (node (lf 135802505339063) (lf 8264961092519480180776) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353737) (lf 950373881993625642) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367650955440) (lf 129754184548460) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 119307817394325) (lf 1116999922454822970) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126004372998078618) (lf 1117015860944044078) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711950553) (lf 15839518828) (lf 16711950553) (lf 16711950553)) (node (lf 1999084) (lf 855780697632653354) (lf 1999084) (lf 1999084))) (node (node (lf 1466531) (lf 8855193843688383250456) (lf 1466531) (lf 1466531)) (node (lf 55531042086981) (lf 7822320312737077985344) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 114358336749576) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 1044949469739221052) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92919001325701) (lf 3424633) (lf 92919001325701) (lf 92919001325701)) (node (lf 61027123585063) (lf 8855256897381701435422) (lf 61027123585063) (lf 61027123585063)) (node (lf 936861435992506508) (lf 116010289053710) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175177963) (lf 8781505941087655018510) (lf 16175177963) (lf 16175177963))) (node (node (lf 46730922074117) (lf 107215269134382) (lf 46730922074117) (lf 46730922074117)) (node (lf 35737953558553) (lf 8855337967672552390696) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974708232082422267924) (lf 116012436815952) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712114389) (lf 13154648132) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269899) (lf 927851487487967304) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 7527172402059630149686) (lf 4362592287) (lf 4362592287)) (node (lf 1827019) (lf 78074452492296) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 104465013653546) (lf 3326217) (lf 3326217))) (node (node (lf 1035927981128999074) (lf 7600878297068635340824) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1630279) (lf 8855446067257749012544) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 10738565132) (lf 1892455) (lf 1892455)) (node (lf 3375433) (lf 8707800059272789360708) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440973) (lf 8707908152260916215888) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 7084387477402337886232) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512007) (lf 8265060189303468556360) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 7674584201973245181964) (lf 7449927719) (lf 7449927719))) (node (node (lf 900803497552822404) (lf 3187075) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 132504104607913) (lf 7600896314765679738910) (lf 132504104607913) (lf 132504104607913)) (node (lf 61028331806735) (lf 1044957718626762766) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175177933) (lf 8781695092272004923406) (lf 16175177933) (lf 16175177933))) (node (node (lf 10268876947) (lf 116561319460910) (lf 10268876947) (lf 10268876947)) (node (lf 35737953443865) (lf 7822347321140702724136) (lf 35737953443865) (lf 35737953443865)) (node (lf 1098997070630109332) (lf 129757338796140) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16443547861) (lf 1071984265401319528) (lf 16443547861) (lf 16443547861))) (node (node (lf 12550627475) (lf 1008916274136809539) (lf 12550627475) (lf 12550627475)) (node (lf 4228341807) (lf 9150485880549023481910) (lf 4228341807) (lf 4228341807)) (node (lf 1728667) (lf 96767761776648) (lf 1728667) (lf 1728667)) (node (lf 3522833) (lf 8707800044979138199594) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 128104984289447) (lf 7600959361861928157208) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147913) (lf 9150512914241415659596) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642313) (lf 1098975075497836556) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476885643) (lf 837753097467224088) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 9150485867354883948574) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523156041) (lf 116012436684880) (lf 44535523156041) (lf 44535523156041)) (node (lf 131957436268774) (lf 129752305074196) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1677910023) (lf 927848737836482614) (lf 1677910023) (lf 1677910023)) (node (lf 12953526441) (lf 927843783054671918) (lf 12953526441) (lf 12953526441)) (node (lf 1777815) (lf 122608297689148) (lf 1777815) (lf 1777815)) (node (lf 66527500640313) (lf 1062946280089419812) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10551816850382935736334) (lf 1080980471888609364) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 7600923351756606799930) (lf 1581121) (lf 1581121)) (node (lf 193520556769360) (lf 7010528434717234380808) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178789) (lf 129754184122428) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 13221666949) (lf 13221666949)) (node (lf 8560118009301034123400) (lf 8855446045267516456984) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7181279307) (lf 9150666047623862812768) (lf 7181279307) (lf 7181279307)) (node (lf 136904835899561) (lf 747685508603494414) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81605370723245044522893318) (lf 878294296917508126) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1499191) (lf 837761893560336424) (lf 1499191) (lf 1499191)) (node (lf 7583965257) (lf 1062965521542905892) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107185) (lf 828755800662409258) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 31337759285257) (lf 927843783054671907) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665770) (lf 1117002666804314158) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288969) (lf 14966833214) (lf 6510288969) (lf 6510288969)) (node (lf 1007675) (lf 855775192826740774) (lf 1007675) (lf 1007675))) (node (node (lf 15100813465) (lf 8264852997332330070040) (lf 15100813465) (lf 15100813465)) (node (lf 1597507) (lf 7822347331036307374138) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 1062924286098374664) (lf 1892547) (lf 1892547)) (node (lf 3359031) (lf 1062950674377441336) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1677795335) (lf 3457393) (lf 1677795335) (lf 1677795335)) (node (lf 4093943821) (lf 927828389891784734) (lf 4093943821) (lf 4093943821)) (node (lf 100344827885064449117683724) (lf 116007872462860) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846266603) (lf 7010528438015769264142) (lf 16846266603) (lf 16846266603))) (node (node (lf 149538950201356) (lf 819747502097350696) (lf 149538950201356) (lf 149538950201356)) (node (lf 135802505322675) (lf 7527109343968265453608) (lf 135802505322675) (lf 135802505322675)) (node (lf 1080987069898653896) (lf 1071979318270083114) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9224480056519836713138) (lf 1044936279357980728) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7969714099905612644488) (lf 954868685058244672) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 173727132655674) (lf 7600896327959819272246) (lf 173727132655674) (lf 173727132655674)) (node (lf 9150593986187708924056) (lf 6272523563778688778248) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 1720442135784570942) (lf 1098975077511102506) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 1026913085091496068) (lf 900803493190025240) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 117111747322053) (lf 7822338327135587500096) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 134149546344456) (lf 6778560549) (lf 6778560549)) (node (lf 3522881) (lf 15972810812) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 129757942218856) (lf 1335429)) (node (lf 57728185999399) (lf 7822257240352062128152) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 8265069196502723313736) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 792727002301153292) (lf 15638257831) (lf 15638257831))) (node (node (lf 900812294652502148) (lf 3383707) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131954281685160) (lf 9150422816960100646942) (lf 131954281685160) (lf 131954281685160)) (node (lf 12322920481182758518798) (lf 116008409333780) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584211051) (lf 10738630676) (lf 7584211051) (lf 7584211051))) (node (node (lf 10268876933) (lf 131954482479150) (lf 10268876933) (lf 10268876933)) (node (lf 11511056563710617518104) (lf 837769590141796398) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 974937) (lf 1826992) (lf 974937) (lf 974937)) (node (lf 974963) (lf 16375873652) (lf 974963) (lf 974963))) (node (node (lf 10403094669) (lf 1117002671837872200) (lf 10403094669) (lf 10403094669)) (node (lf 4228309023) (lf 7822347328837284118582) (lf 4228309023) (lf 4228309023)) (node (lf 1126021966727823514) (lf 1071944681372106760) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3375385) (lf 129753781469226) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 128104984289445) (lf 9150485864056349065240) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668971721) (lf 8855446073854818779212) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751488355205487820840) (lf 101164465455116) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5167489029) (lf 864774695835664408) (lf 5167489029) (lf 5167489029)) (node (lf 12013838485) (lf 8855355976573503766558) (lf 12013838485) (lf 12013838485)) (node (lf 53331750412361) (lf 1826976) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407344877774) (lf 90170691387428) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3691241495) (lf 1080963973643681827) (lf 3691241495) (lf 3691241495)) (node (lf 16711622825) (lf 1116994970222805038) (lf 16711622825) (lf 16711622825)) (node (lf 1827015) (lf 127557509644348) (lf 1827015) (lf 1827015)) (node (lf 13872496543862660726840) (lf 936838887815741476) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8191075032088930599054) (lf 1080987068958376032) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 175926223028284) (lf 9150449853951027707962) (lf 175926223028284) (lf 175926223028284)) (node (lf 123709958062240) (lf 8707628889501600137224) (lf 123709958062240) (lf 123709958062240)) (node (lf 3326245) (lf 882809992380973118) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 2617319431) (lf 2617319431)) (node (lf 129205167022219) (lf 6715371534432717832222) (lf 129205167022219) (lf 129205167022219)) (node (lf 15772278987) (lf 1004396184519131144) (lf 15772278987) (lf 15772278987)) (node (lf 132506789159081) (lf 882793497424855054) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 927828394254614662) (lf 878304192522305566) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638441930775) (lf 1116985074618056744) (lf 34638441930775) (lf 34638441930775)) (node (lf 132505178595533) (lf 14966620196) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057856721) (lf 1044928582776586282) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84628054252196339615170568) (lf 954865381221621818) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015911276715) (lf 1008919572671741998) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973286937) (lf 14966882372) (lf 5973286937) (lf 5973286937)) (node (lf 16846315707) (lf 114360350015526) (lf 16846315707) (lf 16846315707))) (node (node (lf 303139) (lf 6862945483724127797272) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 8265096210403906191418) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 104462731952136) (lf 1990851) (lf 1990851)) (node (lf 3211577) (lf 107764488110136) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4899151881) (lf 3178869) (lf 4899151881) (lf 4899151881)) (node (lf 1351139264657915916) (lf 1116979577059917854) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 112713566560397) (lf 1062965519932293132) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 936845489046421518) (lf 16040943819) (lf 16040943819))) (node (node (lf 1543675923) (lf 927848736896958504) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 7379562412976084877352) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990867) (lf 116010826203192) (lf 1990867) (lf 1990867)) (node (lf 1675405039932162148) (lf 127554087092284) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 7969822190145161560200) (lf 1080969471201902627) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35738356244511) (lf 7379562420672666271798) (lf 35738356244511) (lf 35738356244511)) (node (lf 680011) (lf 7010393326728413020168) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 828755793951522858) (lf 3293443) (lf 3293443))) (node (node (lf 88858040197222780681601030) (lf 1008889885857529880) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 7822347334334842257472) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 81373255860236) (lf 15638241445) (lf 15638241445)) (node (lf 3260741) (lf 107764890763326) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 7379562404179991855128) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 8855392028460266979400) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 8560054939110678544396) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 3506559) (lf 2885804043) (lf 2885804043)) (node (lf 11289920813158002606098) (lf 7822284265248361283614) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405666967695) (lf 14966489108) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856700463) (lf 93468420816916) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295441557) (lf 864791194952532022) (lf 14295441557) (lf 14295441557)) (node (lf 12416639129) (lf 927841584031383598) (lf 12416639129) (lf 12416639129)) (node (lf 974919) (lf 116010825252920) (lf 974919) (lf 974919)) (node (lf 16712130743) (lf 765702100633337892) (lf 16712130743) (lf 16712130743))) (node (node (lf 10738679948) (lf 1008918477656555596) (lf 10738679948) (lf 10738679948)) (node (lf 106115691372703) (lf 8265096208204882935862) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843423) (lf 738665109706276872) (lf 1843423) (lf 1843423)) (node (lf 3490073) (lf 936849889374634040) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 9463472261) (lf 9463472261)) (node (lf 101716705222793) (lf 8855355973274968883224) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560262142083443769540) (lf 8855392031758801862734) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205353373736) (lf 104463000387596) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 112159649513604) (lf 918841536568459288) (lf 112159649513604) (lf 112159649513604)) (node (lf 16443187365) (lf 9150512888952648220702) (lf 16443187365) (lf 16443187365)) (node (lf 6510223439) (lf 122607359000612) (lf 6510223439) (lf 6510223439)) (node (lf 62129856913489) (lf 11007164452) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282175639) (lf 1116999922186387510) (lf 12282175639) (lf 12282175639)) (node (lf 136901614182553) (lf 1008911876090232878) (lf 136901614182553) (lf 136901614182553)) (node (lf 1630359) (lf 130856849883196) (lf 1630359) (lf 1630359)) (node (lf 1121531563521933496) (lf 8707800041680603316260) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8191210140077751713934) (lf 711652307095502872) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691389089) (lf 8265042167208377647162) (lf 106115691389089) (lf 106115691389089)) (node (lf 942183) (lf 96766150541320) (lf 942183) (lf 942183)) (node (lf 3309863) (lf 13154779204) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134560903) (lf 3162479) (lf 10134560903) (lf 10134560903)) (node (lf 1053944578863022218) (lf 7527028273677414498334) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535388921925) (lf 122604673794056) (lf 44535388921925) (lf 44535388921925)) (node (lf 8855486620552901755048) (lf 6272631653468280750094) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 927828394254614662) (lf 918841536971112478) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104730989123407757334) (lf 7527091329569755938856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085556937) (lf 1004403883382341674) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919587536) (lf 11409817642) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 101715094462601) (lf 1080966176089964602) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260109995) (lf 1080980466318344238) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711885013) (lf 1062977069569114216) (lf 16711885013) (lf 16711885013)) (node (lf 2048244) (lf 801737502104109098) (lf 2048244) (lf 2048244))) (node (node (lf 1351843) (lf 7600815246673852039192) (lf 1351843) (lf 1351843)) (node (lf 55530505183301) (lf 9150666026733141884986) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315726437) (lf 107761266884616) (lf 7315726437) (lf 7315726437)) (node (lf 3506491) (lf 936856480001851452) (lf 3506491) (lf 3506491)))) (node (node (node (lf 92919001325703) (lf 3252619) (lf 92919001325703) (lf 92919001325703)) (node (lf 34637770743823) (lf 7527091324072197799966) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306155323533) (lf 122606285078542) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 8781478919489890746382) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 100060054863918) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 9150449844055423057960) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632900) (lf 116011228856382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007283) (lf 12751994942) (lf 2007283) (lf 2007283))) (node (node (lf 3959676955) (lf 1116999922857476160) (lf 3959676955) (lf 3959676955)) (node (lf 4362592311) (lf 8265006136212335362102) (lf 4362592311) (lf 4362592311)) (node (lf 614427) (lf 792711608869699592) (lf 614427) (lf 614427)) (node (lf 3547567) (lf 936842186350624810) (lf 3547567) (lf 3547567))) (node (node (lf 127005875314855) (lf 7084369463003828371480) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412634141899923931268) (lf 8265096213702441074752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 936836692819181580) (lf 16443547845) (lf 16443547845)) (node (lf 3211591) (lf 127556100358206) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 92919941079177) (lf 8265006119719660945432) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877768) (lf 9150666034429723279432) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642343) (lf 828759097855115276) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 756694357796782104) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 7600959365160463040542) (lf 16308953267) (lf 16308953267)) (node (lf 8781650092566125297806) (lf 116010826072120) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110620845065368920025317422) (lf 104463537258516) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295408773) (lf 918834384642531382) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184567) (lf 1116992771199516718) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777875) (lf 1062965522885083192) (lf 1777875) (lf 1777875)) (node (lf 2039929) (lf 828759099465728036) (lf 2039929) (lf 2039929))) (node (node (lf 1288046537603203086) (lf 1008919579315667022) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 864796144299327646) (lf 9150593966940080570422) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1585320401323098192) (lf 792727002032717832) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3440927) (lf 12349472824) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 10000375941) (lf 10000375941)) (node (lf 6789194545579406164104) (lf 9150512885654113337368) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769480) (lf 9150666037728258162766) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608430249) (lf 8707908114877520871436) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3154370575) (lf 1008913529116033048) (lf 3154370575) (lf 3154370575)) (node (lf 134152768077988) (lf 8855446048566051340318) (lf 134152768077988) (lf 134152768077988)) (node (lf 6510223437) (lf 1004407181514620964) (lf 6510223437) (lf 6510223437)) (node (lf 1657386792662138960) (lf 1044926383753330726) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12282224791) (lf 900822190994817082) (lf 12282224791) (lf 12282224791)) (node (lf 34638710399019) (lf 927851479636181038) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288981) (lf 950373883335802942) (lf 6510288981) (lf 6510288981)) (node (lf 1121530463204868280) (lf 7010528451209908797478) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 106113677910169) (lf 7379409281792660979736) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115624272048) (lf 7822338323837052616762) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990885) (lf 101164197019656) (lf 1990885) (lf 1990885)) (node (lf 3457327) (lf 15973351534) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3342703) (lf 11208417415) (lf 11208417415)) (node (lf 7315218469) (lf 819741997224280094) (lf 7315218469) (lf 7315218469)) (node (lf 59929625468997) (lf 1004392886252634124) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449976939) (lf 8781397854696597929998) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435924489) (lf 1008913529518686238) (lf 5435924489) (lf 5435924489)) (node (lf 101717107859607) (lf 8855256902879259574312) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008921229322191048) (lf 1004417077522071594) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1085497268139327664) (lf 130853696176238) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 101715631349897) (lf 900825489529700416) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126004372998013082) (lf 1117024657037197358) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272217) (lf 15972810835) (lf 15101272217) (lf 15101272217)) (node (lf 210014909153390) (lf 936845490925469738) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 1351717) (lf 9150341748868272947224) (lf 1351717) (lf 1351717)) (node (lf 46734412128261) (lf 8265042170506912530496) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852630117) (lf 8707908112678497615880) (lf 7852630117) (lf 7852630117)) (node (lf 3375425) (lf 1062963868517138492) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110511187370117) (lf 3449251) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026049777679) (lf 9150404802561591132190) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062963875027697804) (lf 1004403881503293454) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507057873101) (lf 104463134605326) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1243006692703223812) (lf 109962102112302) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524816023607) (lf 9150485872852442087464) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704738771141) (lf 122609506582608) (lf 134704738771141) (lf 134704738771141)) (node (lf 2040053) (lf 1044949473497514064) (lf 2040053) (lf 2040053))) (node (node (lf 1532059) (lf 954873083104755784) (lf 1532059) (lf 1532059)) (node (lf 34638576148527) (lf 7600959378354602573878) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056415) (lf 6272559592575707807752) (lf 2056415) (lf 2056415)) (node (lf 3293455) (lf 7674728333653995716650) (lf 3293455) (lf 3293455))) (node (node (lf 1035920284480454790) (lf 7822239225953552613400) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302198343) (lf 9150593972437638709312) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 6272631652368769122316) (lf 7449944167) (lf 7449944167)) (node (lf 3424585) (lf 114362363281476) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 1106053) (lf 3457357) (lf 127557308317776) (lf 1106053)) (node (lf 22542605918217) (lf 7379535382582227583000) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503843527) (lf 8855355999663247949896) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 8707601870102859120652) (lf 16040927463) (lf 16040927463))) (node (node (lf 900812293645844612) (lf 3219847) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12886352040) (lf 7822257243650597011486) (lf 12886352040) (lf 12886352040)) (node (lf 12322920481182758551622) (lf 1071979316391034894) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15906676941) (lf 130851414065166) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268876947) (lf 123156241842222) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023593) (lf 9150512894450206359592) (lf 66524816023593) (lf 66524816023593)) (node (lf 1098995421161226388) (lf 130856045117550) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023543) (lf 15570567272) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 1008916280780783688) (lf 12550627467) (lf 12550627467)) (node (lf 4228341791) (lf 7822338321638029361206) (lf 4228341791) (lf 4228341791)) (node (lf 2056395) (lf 882793497022201864) (lf 2056395) (lf 2056395)) (node (lf 3178773) (lf 114360618450986) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402121) (lf 7822320290746845429784) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 8265096220299510841420) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 11812306956) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624500363) (lf 837753098071392280) (lf 13624500363) (lf 13624500363)) (node (lf 12416606373) (lf 7600977379558972555294) (lf 12416606373) (lf 12416606373)) (node (lf 53331750412365) (lf 122609506451536) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796814) (lf 747687708834709540) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3691192343) (lf 954863187500105782) (lf 3691192343) (lf 3691192343)) (node (lf 12953526425) (lf 954865381221548078) (lf 12953526425) (lf 12953526425)) (node (lf 1728711) (lf 116011630624828) (lf 1728711) (lf 1728711)) (node (lf 13872496543863466164312) (lf 11812503588) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014166282383) (lf 1117009266760155220) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356260921) (lf 7822284280641524072506) (lf 35738356260921) (lf 35738356260921)) (node (lf 123709622460577) (lf 7231889363602151653384) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195173) (lf 130853695766588) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009301034107016) (lf 9150593950447406153752) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893214411) (lf 1004379691844468744) (lf 13893214411) (lf 13893214411)) (node (lf 128108474212521) (lf 765699907113009166) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113810124955787) (lf 107212987285534) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638441930803) (lf 900812289283047464) (lf 34638441930803) (lf 34638441930803)) (node (lf 7584096337) (lf 1062972118612672548) (lf 7584096337) (lf 7584096337)) (node (lf 132507192074449) (lf 93469226270762) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10330428896601853558792) (lf 927843788759089210) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550665754) (lf 954875276826345518) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120967257) (lf 1004417079266902084) (lf 8120967257) (lf 8120967257)) (node (lf 2056435) (lf 11140562982) (lf 2056435) (lf 2056435))) (node (node (lf 15101075617) (lf 8855148807692109463576) (lf 15101075617) (lf 15101075617)) (node (lf 565315) (lf 8265069188806141919290) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 9127297032) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 12348522552) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1677795333) (lf 3482023) (lf 1677795333) (lf 1677795333)) (node (lf 7315365925) (lf 954849988058660894) (lf 7315365925) (lf 7315365925)) (node (lf 100344827939109294114947084) (lf 122604942229516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 8707628892800135020558) (lf 15906726091) (lf 15906726091))) (node (node (lf 149538950201352) (lf 878301994170105896) (lf 149538950201352) (lf 149538950201352)) (node (lf 100617327796375) (lf 7600896320263237877800) (lf 100617327796375) (lf 100617327796375)) (node (lf 696403) (lf 14161362986) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 1062950677867495480) (lf 2007157) (lf 2007157))) (node (node (lf 7969822190145161576596) (lf 954870336271843392) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564735) (lf 7822257256844736544822) (lf 1564735) (lf 1564735)) (node (lf 761931) (lf 792710509358055432) (lf 761931) (lf 761931)) (node (lf 3162371) (lf 11812552746) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 918817891967942680) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 8265060184905422045248) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 792711609138135052) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 16375513148) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 130857453863016) (lf 1597573)) (node (lf 57727112241161) (lf 8264979098121896673304) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 8855365006862502707272) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 6789167508031340363788) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 131954281685160) (lf 7379562407478526738462) (lf 131954281685160) (lf 131954281685160)) (node (lf 12322920480632667160590) (lf 1004407180440879124) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584211047) (lf 91269397528596) (lf 7584211047) (lf 7584211047))) (node (node (lf 1253525) (lf 136352529055790) (lf 1253525) (lf 1253525)) (node (lf 11511308769138242404392) (lf 864791188308672558) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 729111) (lf 116010422599730) (lf 729111) (lf 729111)) (node (lf 974903) (lf 792724804888477732) (lf 974903) (lf 974903))) (node (node (lf 10805747853) (lf 927853686511222860) (lf 10805747853) (lf 10805747853)) (node (lf 4228243487) (lf 8265069186607118663734) (lf 4228243487) (lf 4228243487)) (node (lf 6510321749) (lf 10738532360) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 130853293113386) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 101716168319113) (lf 7600977376260437671960) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311039013001) (lf 9150593979034708475980) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807456308923179341512744) (lf 936825693676208140) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 630797) (lf 878307490654584856) (lf 630797) (lf 630797)) (node (lf 16443138213) (lf 9150503881753393463326) (lf 16443138213) (lf 16443138213)) (node (lf 62127843434569) (lf 950352990869733412) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 936838893184614436) (lf 1974385) (lf 1974385))) (node (node (lf 10268893331) (lf 1080963977066709046) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 900825483422728238) (lf 16711622809) (lf 16711622809)) (node (lf 2023647) (lf 127558314950716) (lf 2023647) (lf 2023647)) (node (lf 136905775456441) (lf 1062939679261163556) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8191210140627843104918) (lf 1117015865977405536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926223028280) (lf 7527172404258653405242) (lf 175926223028280) (lf 175926223028280)) (node (lf 123709957996704) (lf 8781415865796572561416) (lf 123709957996704) (lf 123709957996704)) (node (lf 3162407) (lf 1044939578966605886) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3342697) (lf 4764803079) (lf 4764803079)) (node (lf 102266058326154) (lf 6862945487022662680606) (lf 102266058326154) (lf 102266058326154)) (node (lf 13893197963) (lf 116010289004552) (lf 13893197963) (lf 13893197963)) (node (lf 136904835670185) (lf 1062937482520002574) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113259295359110) (lf 878307491057238046) (lf 113259295359110) (lf 113259295359110)) (node (lf 34638307680295) (lf 6863008542915004121128) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573321) (lf 116010289250342) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057856689) (lf 1062942981286101034) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10330573028832560988168) (lf 954870335869190202) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001528610995) (lf 1080977167783411758) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901657) (lf 1071979320820219984) (lf 8120901657) (lf 8120901657)) (node (lf 16846250171) (lf 127554489745446) (lf 16846250171) (lf 16846250171))) (node (node (lf 319523) (lf 7084306412609045069848) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 8855392020763685584954) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 7674728314962298044424) (lf 1597603) (lf 1597603)) (node (lf 3277113) (lf 129754720993336) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4899282953) (lf 3195253) (lf 4899282953) (lf 4899282953)) (node (lf 34637770743847) (lf 6863008537417445982238) (lf 34637770743847) (lf 34637770743847)) (node (lf 130305886871693) (lf 1062972117002059788) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 11812323342) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 1008898686447255592) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 7527136365566029725736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728659) (lf 122607895969848) (lf 1728659) (lf 1728659)) (node (lf 1675403390463279188) (lf 129753110380604) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1269787) (lf 1080969474624847936) (lf 1269787) (lf 1269787)) (node (lf 4362592315) (lf 7527136373262611120182) (lf 4362592315) (lf 4362592315)) (node (lf 1007699) (lf 7231754255613330292744) (lf 1007699) (lf 1007699)) (node (lf 3326211) (lf 7010591503803715354666) (lf 3326211) (lf 3326211))) (node (node (lf 88859811084653856798556166) (lf 1080947480969199640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289221) (lf 8265069192104676802624) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 738678309214519308) (lf 16443613413) (lf 16443613413)) (node (lf 3293509) (lf 8560226103384309628990) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 1597575) (lf 1597575)) (node (lf 57728185999369) (lf 7527136356769936703512) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745161) (lf 9150539933640156676168) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 8707628891700623392780) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 11289920815357025861650) (lf 8265006123018195828766) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 113813078204559) (lf 116009483894820) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449960527) (lf 11812372500) (lf 7449960527) (lf 7449960527))) (node (node (lf 1220741) (lf 878307492667850806) (lf 1220741) (lf 1220741)) (node (lf 16711622839) (lf 954863182198259758) (lf 16711622839) (lf 16711622839)) (node (lf 581655) (lf 122607895019576) (lf 581655) (lf 581655)) (node (lf 16577880247) (lf 7674611236765148987428) (lf 16577880247) (lf 16577880247))) (node (node (lf 10335977612) (lf 1008918479804039244) (lf 10335977612) (lf 10335977612)) (node (lf 105015911309471) (lf 8855392018564662329398) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827023) (lf 8707601867903835865096) (lf 1827023) (lf 1827023)) (node (lf 3522841) (lf 1044936280431722552) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 128105521225897) (lf 9150503878454858579992) (lf 128105521225897) (lf 128105521225897)) (node (lf 7969930299079227113608) (lf 9150539936938691559502) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803303) (lf 107761535320076) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1171471) (lf 927848735823216664) (lf 1171471) (lf 1171471)) (node (lf 16443187349) (lf 8265096195010743402526) (lf 16443187349) (lf 16443187349)) (node (lf 7583965263) (lf 1004403882979688484) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 765703206855852070) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546515) (lf 864793393975787578) (lf 10671546515) (lf 10671546515)) (node (lf 9150449853405433495704) (lf 1080969471201902638) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 2023575) (lf 134154579509308) (lf 2023575) (lf 2023575)) (node (lf 1121531563521802424) (lf 114360215797796) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805829785) (lf 6715326495137909162008) (lf 10805829785) (lf 10805829785)) (node (lf 106115691323553) (lf 8855337977568157040698) (lf 106115691323553) (lf 106115691323553)) (node (lf 106994141370981130044981282) (lf 855780695350951944) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 13960085584) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3211631) (lf 11208302727) (lf 11208302727)) (node (lf 1053944578863022218) (lf 7600815249972386922526) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551710789) (lf 1044957718224109576) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150634525732254580904) (lf 738668408241160206) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1006739465) (lf 927831144039825438) (lf 1006739465) (lf 1006739465)) (node (lf 105015777091751) (lf 7600878305864728363048) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178579145) (lf 122606955495466) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919587504) (lf 11812470844) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 88520954912905) (lf 1080966172667043898) (lf 88520954912905) (lf 88520954912905)) (node (lf 855786745484361882) (lf 1117009263874179118) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368537) (lf 15570985064) (lf 14564368537) (lf 14564368537)) (node (lf 2048236) (lf 828759099868381226) (lf 2048236) (lf 2048236))) (node (node (lf 1368227) (lf 7822176175558769311768) (lf 1368227) (lf 1368227)) (node (lf 42336097181701) (lf 7527172407557188288576) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852597349) (lf 8560226073697495678984) (lf 7852597349) (lf 7852597349)) (node (lf 3178813) (lf 1044942872669356092) (lf 3178813) (lf 3178813)))) (node (node (node (lf 110511187370119) (lf 3375481) (lf 110511187370119) (lf 110511187370119)) (node (lf 61027123585067) (lf 7822239229252087496734) (lf 61027123585067) (lf 61027123585067)) (node (lf 130305886822541) (lf 1004392886386851854) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194637) (lf 1062927584633257998) (lf 7584194637) (lf 7584194637))) (node (node (lf 1220629) (lf 107214597963822) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 7527172394363048755240) (lf 1515577) (lf 1515577)) (node (lf 102762089264516544363790356) (lf 122608298623038) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662549) (lf 936856485370658884) (lf 16443662549) (lf 16443662549))) (node (node (lf 1302683) (lf 918844288233209928) (lf 1302683) (lf 1302683)) (node (lf 35738356146207) (lf 8855301946572114755638) (lf 35738356146207) (lf 35738356146207)) (node (lf 1007643) (lf 7674485120582419595272) (lf 1007643) (lf 1007643)) (node (lf 3178761) (lf 1062942977796046890) (lf 3178761) (lf 3178761))) (node (node (lf 127005875298439) (lf 7379517368183718068248) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670170696942895236) (lf 8855392024062220468288) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1044923083876270092) (lf 16443547813) (lf 16443547813)) (node (lf 3293511) (lf 129755123646526) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 8855301930079440338968) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485861384) (lf 7822347340931912024140) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500755017) (lf 96766418976780) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403045515) (lf 83565971005464) (lf 10403045515) (lf 10403045515)) (node (lf 12550824083) (lf 7822320294045380313118) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125265038) (lf 122607895838776) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192090831) (lf 107762072190996) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1237015) (lf 918841538581725238) (lf 1237015) (lf 1237015)) (node (lf 101717107875993) (lf 864793387331960878) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827033) (lf 14161477688) (lf 1827033) (lf 1827033)) (node (lf 66528440393785) (lf 96768029589540) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1288063580369010710) (lf 1080977173353726030) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 105565935583390) (lf 9150666024534118629430) (lf 105565935583390) (lf 105565935583390)) (node (lf 1585320401323098192) (lf 6567806576947399835656) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3473695) (lf 104465416306748) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034123428) (lf 8265096191712208519192) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443753096) (lf 8855446078252865290324) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803301) (lf 127552744914956) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301854223) (lf 1080953530968047640) (lf 5301854223) (lf 5301854223)) (node (lf 134152768077972) (lf 9150593953745941037086) (lf 134152768077972) (lf 134152768077972)) (node (lf 7583965261) (lf 950373881590972452) (lf 7583965261) (lf 7583965261)) (node (lf 1657386792527921232) (lf 1062940782262845478) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 12282159239) (lf 900822184887869498) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 954873077803057198) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385289) (lf 1044957721847988286) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 93469628776486) (lf 2056315) (lf 2056315))) (node (node (lf 123705863954585) (lf 7526983234382605828120) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115624272032) (lf 8265060181606887161914) (lf 106115624272032) (lf 106115624272032)) (node (lf 1876163) (lf 882780298319200264) (lf 1876163) (lf 1876163)) (node (lf 3162419) (lf 16376004724) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13356032135) (lf 3375473) (lf 13356032135) (lf 13356032135)) (node (lf 4093992973) (lf 837756396002197534) (lf 4093992973) (lf 4093992973)) (node (lf 59928551661581) (lf 116010289037324) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 91268994875406) (lf 7315742763) (lf 7315742763))) (node (node (lf 149534520999944) (lf 1080971123556745246) (lf 149534520999944) (lf 149534520999944)) (node (lf 135802102669479) (lf 9150404808059149271080) (lf 135802102669479) (lf 135802102669479)) (node (lf 1080978823360118984) (lf 1044957720505810986) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7852679219) (lf 1441952) (lf 7852679219) (lf 7852679219))) (node (node (lf 119307817394313) (lf 900827140743299136) (lf 119307817394313) (lf 119307817394313)) (node (lf 1126002723126591642) (lf 7084387493895012302902) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711885001) (lf 15973736558) (lf 16711885001) (lf 16711885001)) (node (lf 210014909153342) (lf 1044931881982558250) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 10773348921001831055364) (lf 819738698689396760) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926681079912863791333380) (lf 8855337980866691924032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 127552476479496) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 13959299132) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110512261111941) (lf 3473785) (lf 110512261111941) (lf 110512261111941)) (node (lf 61027123585039) (lf 7084387480700872769566) (lf 61027123585039) (lf 61027123585039)) (node (lf 1062962225558880396) (lf 122605076447246) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726093) (lf 7674728318260832927758) (lf 15906726093) (lf 15906726093))) (node (node (lf 10182981044251920580612) (lf 109964249595950) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772715033) (lf 7600977385056530694184) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704470204565) (lf 127557510234216) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114405) (lf 1062963872007028816) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671579283) (lf 954873085252239432) (lf 10671579283) (lf 10671579283)) (node (lf 34638576148511) (lf 7822320307239519846454) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826971) (lf 81372987424776) (lf 1826971) (lf 1826971)) (node (lf 3375377) (lf 8560172049193664806954) (lf 3375377) (lf 3375377))) (node (node (lf 8486322021408760414342) (lf 8264961083723387158552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217785703672605851654) (lf 9150666030031676768320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 792723703766220812) (lf 7047274567) (lf 7047274567)) (node (lf 3457353) (lf 8707908145663846449220) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p34467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18cc43c508d89d242323e9c8890fa5469e27383d309e9469601a80b48f8b22343e251a38b3215742d651a1821e467e0be8192a33b448443b4823911a208c28d519b8aee44428ccc4e90222155c28251978b2a136c2ac85a88fcb1f9c3f251198f1a44640a551959126204e4338812a32701b40a751918e061d528c7c32702c5463619383c2a3171c2c3a283810ebe462689185a0a30f152c312872ca30b0e3c899512f82ee44ba2cec545098216728c1c4ed0b1946063068654a2ff404c010517d8c6e45bc8bdc7470ea945e628a841ca2ef045c0f25175821e059a8b9c7150e6d45c626c85a8a2df18fc8b485d0a2db145c0a4516b80da05228b4c67b0e921d4a816c5992059459e2a284c30b3d40b61c9902ca27b1f743f1888d10721e6441b913d033d4596885812322c720ec0cf87a38fce1e8a8b0c58b0ea91f1e43e87c6a2bf052c8aec83322b721f43c851598e261c442e8410b8216008287ad0f5033d455e3a58754a2ab1f743f1888d10721e6441b819f22a715ac2d0410d86ea043488d50f1a1e2222a898d1310f31449e3d09127075945462748504a29f0f94280514d8fc643e40d0514b89d214028a4c839106d451e0888504a28b0c5c39b5143a076052a046c1232209022e04580070119450617d83aea0bb181c2f3905ca27f1a2c35e513d8a1e168289dc61b05ee1cea89cc06d083544de14c835aa26b158c0b351338d261d82898c88d105d44be2cc8395027a06ba896c5a1105e44ae44687991116440287ec56321f91e3e2a184e70f1d185e0cb8617057544a641b912790721f8a835c595038a41aa892c55f0c921cea886c5950ab64432891c82f22432234445511f8d0a1d5a88ec715027a0a6418b82f0a2371c3c1ba875ea23303dc0c95117905e409288ac10f0325444e0888192a2231c3c1c6875ea21f0e5c09e902ca21b071c2d6510b8a921682884c75f021b222c44687dd0755041608681050041441e200843ca20b0db40ba819e903b21f440e510389ce14f427c881b8c6a40923c7c4f90296206c444878ea203413c0cf50ff8262059a87ec13502cd43ee14c82f08df31bcc37c85d0a1f320e43d050f7906e20e444050f5875643ce3cc90f1911a1f72877c131205943b62a98502a1d70f9428150e98612153c0a750e78136421a30bc03f03c9185630b86150a7121d60eb861710e943962e585c100ae07f2871c8810f2b20e43ca50e18bce194a86fc5e70d11436e0ec90daa1bb00f401050db8136095286cc0a50b19435e30986c50d4943562af8538a1a719a412850d18d9e179c30682250ca5433e306822510851ea63c5885b0f5143362af864f0e71432e05082528fdf20b43f750c98f5e1e92863c46f0b194316201843ca18711b42c650c18c0218c212bc09b04ad42fe1d9828ca17b101401050bb878e13cc1f050b98aa614e282ec6c10ca921d602f81fe8e7b011482e47358e6a148c39e484990ea212285bc187030a008285ac5c70d491d9e3b380048ed31da400250b38ce216323dfc86f110e211a1fcc3cb08ee0fe21f1c3c70bc213cc1f14797910a1efa3bac7750f2d42c62c3847c8faf1f5c3df50af87960fe2856c7ed10e3216c43847d7910a1f5a421c05b03f91ebe44287ae8ee316dc3b88842a1571994854c6670b19429e33186a4a14b174401081f70ba2008438c90a3827e0bd284bc21903aa428c0f285b90b76425a851c007001207f42e08252a14319a4129429381de0a4a84fc17d06b542761e580470bf20fd284dc3cb008e17e41fb5099874a0a1a3e0c7b1110e1f0221fc1d3041a0b2421f80030529425e0fe801104a5425629282f4a127112c23e50918ac210f2847d053032d42362a98504a117075402385f903c9422633980a704a9421e3378252a10b0744028827103dd420e3bf9081911a1e62069c51b0f3a21f441240d181a20044069507ba0f6420460384ab181d420625f84b7180141fe18382fd0612272a83ec301061627d283dc4c5097612c46115079809a18040f75077864a0f0a83ac5d10d421a22839c51f0a3a027c051858c84af19a412b50718e121cb4837c3af0fff21ec43e87e08cb7219c3ff46598cb616e432c506d8b2a41ae2ad85aca0d3165426584470935419e0bb81aca093165c82450658ce2094a831c66d0d4541861af905f8e9e1d342e8443f8c0207c221cc43f0a4210e282ec3cb09fe17d41fc505b879611cc2fc811b07f119b6336866b0b194166226858d0cd6128282bc56102d141564da80c11381414e0bc817b004141462b0816a8c6b20c4319c889103516ce31a85b30c65205622784a08ee71dcc40a4115865604540b4504f8a321d7a826c5970802111c264849aa097165426790498802127a823c4010b2a133c24d50458b2a13542d450438e961d62820c44708f11aae33782568d531aac2e086a8a07f153c0918309034640f60a7903b8f3222343c650398646158c0b5503782ea1d140d090358ebe0d663d08839112905b6127825302fa19c4339858c82c705b4292816286af0d642c58356a06717f4330869ca06317a4328502f8cfe1a1c2e8502d830606ba815c081087540a62a783030e51409e1958168a04b14f42c785a0a04705dc0d750218b2212f42d1501f825a067a80ec591097a118a80dc4c7203315242d250178b2212f480ac5490b39404e04c809d0b19) (ReplayFast.packedGroup 6 0x46543b0526989ee18cc418859e8ee715e444a46b9890e1ae43b98868a4cf04dc01052658a4a419a931c29b01e949862fa83f4a4bf111c24c525d8e8a0dfc8de525b8b3e18d427a5259826e03d292bc507213a0b0a920c6750eb548263b68826a14707cc85151a3a3461c9a901c625083d462e0a7915b2315468e28a8418a31720cc2d2516fa10220bc2d251038886121a869c2ad043e0bca83ec29905d941e6349838b0ec541d62008434a0b70bfc9205059806e00ec2815037827e223602c8538911304e401048878c6e45ba1f4c4e907d12216331907482db07640b6487d82ea482243dc53f240521be2c7910290cf151c8c5485d8386468a42dc59720b1215601f905a90a30e1c81b484f83ae434a420c1d921a520e6183907c8527074c14944fb841e41e208ac557022907b60e781ec852b074c14a429783a60a5a0f7c1cf03dd0f7e1e383de87c30f1c1f044f989ce13ea27ac4e709f1077e27384f4839b07340ef4579907215e23f9c8390fe51e0e41c8782900320e44004825910e20923b4c8870ed120fe443886e8fd7221c3f547d9910e1f623c4c8870f111e9e44387a6907b221c428480790ce201a3c0c8670f01146e43e851a900721f443d47f991121fe23edc88910051f4644687d08f7722343dd476f8fb61dba416c7db10b920ae3ed884e8fe31f6c3f847f7905a1fda3bec82d0ef91de641687788f9f216c3e7478b90b61e2a2dbc8850b6d0ffe44283fe8ecf22143b34829910a21522dbc83d0b6d209e42085b6904b20fc2db4579905615e23fcc8290af1146e412851a8fe7209c28d43ff8fe60ffa3fbc7f707fd1fd63fa83fe8edf1fe41ff40058ede00123b5c76b0009495638491c18e8a05d48e052538c0207c60e781f0a29f154c8a7525182ee06dc09881aea0531c2c814520d8ac648328dbc1c5236d43f619190fca1df166487750ed89d243b21f1c03107c5432e0ec90ca9087075c42150e783b2439a833c59920cd41960ec9064902b165c40a46ab83b21aaa1f8c3cb07e10fde1e583f68dcb13b437240f589de03d20f2c1d503c907fe0eb81fe8403075c100424f83b2093a2d7c5950b5d16a62ca85a883fb075c0fe41fb83ae07ea0fcc1d703f1141e27485068a0713a42814451879e11421f9c3cb07e50fd61e583f48937165c24d45b18b2a16c2128c1d904a109560ec825484a70764129449d8b2e127224cc5970931127e2cb849e8943165c25042a583b60a9281cc135207106ce2cc81b2a047166481141ad8b3206b20d7c599035d06c62cc81b08b5715642d551cb872e472a927c1b9225d095e0ec8256a19f075c867508983b24222822c5592089480e25d9202a49b1c248df524b815203a20dac599036945f637e917d0e69492637d87368a0b155428246438abe1bf439b87350eaa1c4c32192188a0b13a408d8504a48f100c29c5245833a490e2ba8488a483049c91fc549029e457480a523d8dfa47643aa9235243148ee8ce8728a47300d4041523780c605328dcc4e9023646e291ac6810e021d6a919c597080214e2918c06307a210da3c7c2ff024e1e3a8fec4f31a1116ae2ca84d50b55202641c8808a2e316548b848378bda19523c8c1e91e8d01c68858837106620e443e88810f22153c18580710c5647f2917c3010e161ca2916c54f061601c4315922b829e438c3965229899611e28ddc3152375489e091819ea44b12b48fd47ff8ffe0ea2911c6fd0e6d48868ad814ea43f43c41d7521d8c561cb290dc7dd075948663a487470ba1485e2c587588ffb21f43fe52158d0248528fed1fd029d485633d85d0a3671d148d945ad8b2a16b2909c72d10ee222e446888b0ebd451638a86fd228948463a283810e1e1d7a896d12d241f143c28691bca41b1c54191873aa4171bf41978734a413151c3a283872259481e18092058e161cb2901c62b00de0f4c20f51f18aae47c2900c80d0ff513de27384f68a0316642ae81bf0b590fa6280914f07d21a228ffc06f1b7547f628c872ca3f70ff420e51f9901a1dfa431c6bf10f621f443151df8aaa477a8fbc2f9075d47d60ea82bca3e71cec3058538a2ef0af48bb82be8edb0014416876ca3e31c0c8a3508783b2421a8f7c123029547b6035814ea3d70e3480f51e989ce03dc27c47938cb61e4a3f3c6591e0d1e163f38784901b223440651e78e96479637e8754a1431c248f2415183b242820a3c1510a1e051a8f2c6930d7a1d8c890885ea3c71f143ee51e1a2b61f828efc4e90a09453e274914ea1d713a487551dd8fca0ec2432c86710c9476e29285370e6d476638986370e65475e3808758a3ab0de41d745058df614128e9c7dd075d451e2749146a3a31a4435e51cf89a24122882c8930f7b219c3de50f38d0a1d621d5c36d02460eac8799104a39b02f48a6d14d075947061c391bc8f43153c8e04799a3521ca208ec38f017a1e640d1888d0f4220bc41c85a1112a15a43af410b823a042a8e5c599027a060c0da51c9888e16328e3c74b226d471605981968f331e64445819f238715dc3af46178c2e0afc2fb82baa383052c8dfd0e30e510bbe80990c701690bb6176853705dd45e68bc8726a37b40d40cf51bb822204d42ab8166a3731c0c282510f8b32443a8dbc55d236b04d418a9174a3671c241b79108a363067c8d7d0f3075d46b687883aca3570a6418a82bea353)) (q (ReplayFast.packedGroup 6 0x1e4c20f5409817e0ff428d856d0911501e2a7814aa1c7153c871540582fa0652a01c573090d4a7e94f81b0a803193421e53ff8e5246743ae50eb8aa643aa9fec55308794fee01e80410a0549be34d83fd088649bc3b2482782ee0652222c097019d013e2b68443088a208c413804f0fed4fe60e6862f10561eb29fbc74527514fd60c181b0a7e7149429a843aa6eb4dd481452718b1e49c29f8c1b927dd4b962c7853d25c949660bf9258a7df05dc0c953ed892a1382972c4bd25c94fae221848aa7d31d2c1ad52678276499a9f3c5410a96289a9f2c69b1ca14f8e3128f06a7c3153c036927ca7bf0f4c77d53918b8e1a22936d3910349450e2c983d324d9407e0969143203d4b661fe92d8a7bb093c7d4cfa927ba3d641328e0ca7bb096412d8e1e9f533c7c6ff825f1e213d9612c825d1f4938967d48e2504be3d929edd3db27ba0e3c1c28a6ea7bb29741c38b0ca7b70e2c1c0838d14bd4f6631290a0a7a7151c9e953d78e1e280a96cc06d25b14f562b485a0a7a715042a78a3ea7a3164c27a53cf8c16182429c53cd8b1e13d29e5c53d0a8614fc51453979486152462045e98bd24e5a9e4c4c727514f1e34280b4a78b1c3c9d4d3a90b3d457e8af9016a787049c0a553c187a613da9dfc38d071e2c5a9dec72921ee167a9ddc00904a54ee63a5875702a20d7a9dbc4d30b5d4ed62b5856923794ece26c85aea76315642d6523b8e1648ec90850ed8802134421e43eb898e168a08cc3eb023243b29d7c5210b514dee9bd84349f930c2c1c28fc8a75b1a1482053ab863a1c5489253a9911620ba9d3c6370e6944c6898936aa74b1a1423c53a38abe192421a53a1801202128b9c31d22e549063739240a73f1fc4002539d8d261d8a9cdc6930d794e661c883bca72f179c3ad53958b6e1fa29c9c6d10b514b0e05f83fd25854e4695c848ca71f1d141c2875ea71b1bf41de938ba6fa1d6a9c4c30b23d94e1e04d8252a70b40949c1d1eb105d4e06266849ca6ff015c91c537d8d9e1cd29bdc03b215d4de61e7858c86330c6414283bca6ef0d9c1de5375a1ee40929b9c06f01cd4dc605f848ca6df0e3c9b2536d88ea065a9b5c58f0b3d4da631d9218a3cb162c8f25367817a039a871c06d0c4a438a899c38522650a6e15f82c3053607849a68020a6cb02f40d153638b1a0d749b0c673014e094a87dc5250a460e4487d535f870606823e4c7c90f8e43e49aec8912335471e0c191c6a6b705d41c3874522594d663848728a6af05f48e346478c7a191c2e8535582fa0e448e3476f8ede00129a9c2ab06b54d4641387ef07bd4d3e004934d8162423a9a5c0a9032d4bce05f92f309154d26327873aa68f03840ce80a902de065a9a2c0bf01c14d0e05f819ca68320cc8ad882f0f8a049c0a5814f01ee018c15f82450522079c16952e182ea4b8299fc1e5000e07f282dc06b20b54cf63f887aca6773ed42798e96a673192c39a53378be20fd299ac181018e06b2999c0b703594976096925ca4f702fc93d526d83be49b423451a983be46a439353318e1e4cbe28d8890a5ff4bfc0ce532da2921682995c32b02c54ca64018728a64f4b740cb53258a6610f2991c40109311d4e81792190ea54c862b98466a347200c3fe91a2a63f01041f9531d8ac60cd4987931b8a6e059a98cc0b300414c5e2c4847ca62b01042fa83f6a62702fc0d0531187fa440a987c5630c960cd439d530d8b1e14f425c83d324d149c693884f4a617485c0c95309a0a6064a820c4cd20810a8e15186e48c8b19142e85307816e44fc25053058dce455a981c5f9215d424e34284d70162424a980c13102d54bfe28b8488a5fb129c88152eb821e4baa97dc37f02ea407a97cc0c70192041297bc69125eb1234245851725e715d40ce52f188021382977c61b0d7d4bb63318688a5d70cbc0b152e98b0e1d62973c0bf10a11e663cc84f4a5cb457c2cf52e38d161d72970c387244d4b7e37384f4a5bb01041fa47f3824e1c3c3f988950eb94a7694e8892a5b7121c8ca875ca5b3048c05f814925af456c94a52d58192419a969c09701694b462208460a59f02dc966c4d1250d4b2e26d85590b614b261fe80bf252a1ff420e516d883e1074279916ca58f0adc0c952c5a4424a52961c41b0ffa4a52948c54d0dce141c1e8841f2522106a960c1f50e32186295fc17d0e964ad292ec17524b94af637e8734a577014c04252af8e124aba95cc8130f3d4ade90c858ca56b1d5c3aa858d0bde199c34452b388ea02d28f4c6e723d14ac628c8728a55f1a443ae52ad8d0a447c91a858708fa11e402083f6a5571c5c14e86e4a55315cc3ae52a7a02602d28f5d0812242466e8cd91eaa54b15448dc52a38aa216a2950c44d0d3e126294fc35b06ae1d3c865529d9026122a94dc7090eb940d605e838f206a068a871d27d21c6481294cc1830369498e01b8084827304e493152978142421a94ac79d10224912949d27d21c640a2948c5170e46053a947c035016a0044042528d8cea1aea945c74525131c243af520586064812943c40109354a162a991b8a5071a54940c0c11d0547668ec927fa4321d5293ec1270606053a93dc3fd091120963168825108d49e601d83f2a2f318948bc4889827e222293bc763112a43e40d152758ab616a2939c63503bd49c631988310b4149be8ca8486a4db201c40f526b891a) (ReplayFast.packedGroup 6 0x33bc5288c510c2d29469dc8a510b9203ac2bf857d287a094c1af543d99b2338c67780eb074a166462853b999b2338c67794a7074a026ca404a5181d6426466c83a5294a34fc52850998afe15f46a0c1db03b20d7a699c09b02a1338e0758cd9074a529ca52851f0a6216542cc81cb02d2426411582bb0532076c69f857f0afa0e841ae809b04a617245284cd799c6335c12e8d3299c709641338ce289f7073c27d4d3f8afe14c414f80f49a4b15fc2be859929ae0d6a68dc3af21e21d8a674d155075d336607594a70afe15f43aa82ab197b0d7c651c09b277103ae1d28599073e03aa650c1d904aa17240104c8f839632b2528d4a7074a165429885990a3e52940e58169006a509230bc57f294a185a3d4cd3b19d209846ad40eb8f5203ac10194a714a2323c6a0825719b2096465e8c9f807e50f2647c26104ce336465e809b04aa00fc640c5bb03c929461d28a5c8f530e942ca85991a4a52ac68d831503963282075c3a501d6297469240eb81d61ea464f8ca28f5303ac1d287a9194503ae1d285950b3203ac3d48d2514a251e42ca85990a3e0d8c5758acf149e46e49c294b094a30e94a4880ea8f5352ac1898a5081d70e9429785950a62166428f8cef039652940a0816928da03aca558a5104460bd2075ccef0a5e14c46928c8128de088c11c82f51a7e08ac6478cbd05860aec01786e1054a176c07581cd0f5203f2a37c36328dd33be6778cf6a9bb026c12754db8bda536601f81e4a9af0b5c1d054d58c1a07eaa69c6df052d52462ca8599292131866308cb504ca33caa47c599291d53461328ccca99f18342f394a0a99b05d491354af8bda5332a53d4a7295d533611994c98072079289bc227226d32dea64826904ca34ca628c2990741312e6258c51196d530e1b78a82a94f0e94a534d1ba9863512628cc51042a346aa65c5c10d11532665d826b198d531e2be8758851f08e4369828ea98b1b3c14754c39a420e9c69d54c18b3224e41c388cea97f02fc63a54ab8b3252aca4f94ab0b3229c4915c38716bd44de3068c8580ae07fa62bc1232455297689b8c57070a297263ec61303f531261018c7d18ee084c1088c8529123122a5ec2a706b551de297853128ed527602d81f898af315c89bc379226d315e2cc8a5d071e29fa52ec599293a315c52e54bb8d2229925a7c5970b3229ac05f8b4ea97302fc5984a5da96e29841ba8a5ca96f0dec1c68b0ea26f16641b7837b14bd330e242903298af15fc2be91369897312c10b82111985312e62b8213189552d602b81f8a9670edc656548980ae18340fe4c87a9120e3c2cc8385149d09fe6438c7904fe3392643c27704ea321aa58cae915b24976387925ca1934324a454cef99e60e9c677434d8b320d341cf4c9f874e327aa57c57f032952b636f86eca9571664a54c37b06ea0dbc53754a78afe065ca52c5950b32043c0e554a38afe15f429785310b320d6c17983a0a94307f400b85d0a90f163c9ad4a518b32521c2cc836f070e2942a4fc38d070229faa4ec599163e0e1c530549b809a520aa4cc22300ae525e30981fca92b16641cf5493809a07c2a48c3150395523e18983a0a91b17f4317548b80a209f4a4154818b3252041d054898b322b141c38a4aa90f2b841bd8a4ea90b165c36286a8a90718140f75481a8e20e7aa3fc59927b551f62cb859914be02fc592547b812e0332a3cc32b039551de18882f48d57028435554758afe065aa39c2b9032d51c62bf857d28e14dae29e936aa8e30a641af546f8b2e166452780bf15cd51b62cb859901a151ae317946990561edaa33c053019951963098842a8c715742d654618ac61ceaa2fc669219551760e18198a2df02fc25a916f0341516e34d8760a8b3155437d914aa8af1a84203849887db111c266868307da11e2a2ac68b094110ae21585eb00760fdaa29c1c525954d162559344a28714fc8a154518a8a12b42cf544f8a8a1692899c7452265458e285851722c6167aa26c893112a204c8a484870a16167aa25ce1f1e3e09a47d254498cd250ce2f98688a81b189c3128af8a7ff1c249ff4fa38222140a7afc5471ebe16927bbc86510693d7ea0688349e5f17c42fa875a9e333eac78acf2704ca389a718cfa31e4609647af4e179c2e3c6c70c82651ef1385e70b825f04b2382270bd4331e6138167028f2d04b638ba702c25f04b23812708cf751c26099478b40f3858603cc1524e039c2e38c4708825d1c0538c61318f149c2f38c4797825b1eed381e703825f04ca3c62703ce1704b2381aa23c2631fb951162f9875aa1c31b04870544383c61c0415e5441935e18944c3543f88ea1382a1ec5f303c950ee4d68987095e267292dc53d24b550e61428325077950de3c2883aa26314f48985435899616a2a19ce332863096c7bc542f839216b26f7cdf104b237ba78ac2691e2950b60a280e8a857092c788542984963b52a13c07b284b01d401054238aa216b29ebc70927ad508625e84c714694a7e0c1929ea83f06e4413541d8a8e1682a0dc48b2833159c2cf54178c9a43b2a0ac5910b3d504e06480c7004150462a484c300da16948ae927c8fef0f242ff87f7109a18baa07c5c50b921a9a9c1c12d0e16151c1c693b505a74e0c2d041d3839e074c169540d90ca1aeaa05c35706b6061c12954098f3e204ca04879c8f27153c312806d029e))) (q (q (ReplayFast.packedGroup 6 0x217c43091210fb61d7c8d8c5692641222e384837b075e46c43ee85771115543e1bd950da51215dc913550b86de487ca01503b86da048ca66903b21d15426072877f2a0f420489081a10aee4a22a3fc55128fd54162a783090e59315e2a78c56a29b05d41b683632299202625f80af0cee11a435f880910d14b6e22183fd25b553967928f651ec139de08794e49ccf045c0cc4e599cee396412c8e66aa070f342758538aa0319dc35d514799b2155c930914681eb0a7c09780f4a9ff14742958166a637148c98d54fd82660182a7dc3d30c564002a7cc1db03ae0bcaa7bce9b1fb213cc7f34e999fa23a642798fcca9eb101403054f3887a10dc2f590aea9e3014c01a808687eb043c66c8557228e17d41fa93fb03313f0e7c38fc3067e3f7aa77c17903b60a942e69052a9db139c2c987f8a9d71c24a74c69129cf1d8c8ca93ea91970b0c15d86e10549232646488cb00410596099807702c95396040932aa9c7043c1958166a1bb064c08490dd032953860be94df8236064aa6bc6e70ea94b6e38487450d224b6aa68c559099e16c2a67c5210b61531e08d915087530d8c1d454bba242208c2b792888277164c9e040f1827603c401054b78c4e18944e854a183ae52829c4c54f27114a4e2a79292a39b0ddc8e654b38cd21a22a4fc375293d52c61c794b6a0f31c3c83c525b8b1e496a9cbd3d3272d4e36194938ca40b153c902527d8a9e49f21ffc3c907fd1fd61e487f48c8b17d4322537f84464dfa870c60721c14f9e2a793e6a957028412750fb862243ea8e3c397238d49a629e858f24d152460989490a94f15442815463838a518aa17c55d285d500e3a2836f251141d63a591908fab1a44a018760868f0d1c3ea87d321f2223c83a54a582ee06dc0c954a38b3a1304a4ac83510ca1afaa48c1bd205942e627490b8a91f12b41fe8486a1ff06dc87f4cd5897a11a466a936a99df060c2cc8ceea90b060c0d65481879651fe08d850286d30da447d837d122d0da61b5836911ed51f61bf9479870623daa3bc6fd0eb551d692e892aa8e315242a189a2a8df043c87e522987960f3c914546d8aa2452aa20c0af228550fe08d8703261550f62cb8cf6a817043c0cc53b98e124fda9d2c6a509414e8e11581e4a67f1d542c581929d0b1a4405f8e84a6270f0c36885aea497162c3ab51658d221a6c4865131a88226b2872c58f275142661e583cd0ac210ea708d3f320a138167028e10a0eb05d47d1c3872201356e28c819e9a7f01ac91f4d35850a0f0a697c1dd1c06099c703435186a21632692c4bb2285345e3a587569a0b15841e583cd0c9a40aa67bc3cf09d633ce0be8cef8e961632672c3872625338e2668cde931f128c6648cdf131e129c25c897a931f263c256897699bf0f2c1e793a499b3155c7d14cd782ee163266ac8071069334e1e583cf0d0a11fa664c3cb079a4e8a663c563228932ee1169176996f08b4a6d4cb58ac613ac1e68715026a14e2658c131066644d264dd131033d321e699835e990325841e9896698ff0c24a034c79a0be0d6a63bc4d120e931ae925908e8c8b13fc1fb43458df6455a1a1c3450aee0d0a31dc63b0c8919ae303866b0ba1319e2a3916e98ab15a42bb9164989309fc6244c4d99e632d412c8cd29897001c00880b487f301042f883f894bb09fc52e8c4998c233cc65a825904ce334c6998d04988f2f9c532c4bb17b929762ca859914ba3124a3c857f0afa16646258a6528e20e841ae4a6594ba3124623827f292a299429785950a62166428f82f5043a3132625cc4b188e5374a3a4c4d82d2072a625ca5d1892311ca3a81e103aa34fc04d8c4b004217241294c4b8b2a14c42cc851f039601d40b44c47855a311c15c8c4b1082531a625c52f0afa0ab415c86e514ba078c0ea857f0b320d6ca63866902a200742e894a303ea0e82624c27f1935311e13f857f0afa0d7ca40852f0a620bc4532d4ab19ed297652e81e50be617dca634a5d807e010ca3a47a999ba0964695434d8b2e1654a1f429d80c603a213fc5970afe15f41a68c8106ce0d7452e947f28ee51b414e828504321aa413f87a914ca31fc12c8c7694cb165c3548599169e51f419e8387297634d23d4c5970d5209fc2cc8c7919ca2d3ca3e8691070e299214ecc810afe15f41a6836706ba2974a3f831128ee51b40eb852f0a620bc414e8c87188e31243d48cd51962084466b8213189a337c87294ce8f5315fc2be836706ba321c13a87a91896015c0fe860d18aa0cf4a3e4c559a2e34bc1098cba9897312c633825918aa084468b4c678b2e32ec6648261067a331c59286cf0d222caa623cc810afe15f41a6836706ba321c52e947f062251dc297853105e2319c1578c4703ca318e2f98758988f00fc01c8cb718d6311c10b8d1704be318a623cc4704be3152635cc6b04be34ba65bcc4d19be085c66a4c81869a3514a5994808f5352143d44c678c1a08642f6933e869b320469d834d290a19a4128857d28160a841298009003a319c04d94d118e5319e2f98c67045a0792640c57d0ead31be156835a98cf19a40ec852d0a5e425c2f986190ba131761278251001232021a6c599195a0edc1cf834d18ba528ca47828698bb32b41db834d0b320e7c84b8d25294a0aea528ccb718ce31741338c6e8c2f356c69d8267199903ae65680eb213233641d2859919c6) (ReplayFast.packedGroup 6 0x17ae229870524ae141c1dc83d10be217ac23186d70ae64b8a972d28512d904e60bc8138949716444f9952513ed25b64b68a4b097a066405483110a8e16442cf88310fb620bc89083bf06ce4a2439f94f694cf0e1c9454a4b949612f422991a30b22151c2d0882f22424b945438709271e299a972c5910a8e168441790810e124d6ca8f8b26949712f452551a386220e448d14a4ba5ca16442a385a110621f6c41791210622114ca9491a3149626e4384938f136954a61b392890e7e02bca7bc7570cea46c29fbc0af04963d9ca6e8e26949716442a385a11066200c41791210622114c8d18709077a0a14525830b0e52293e37382c321163a62525ca4f271e292a972d2e50b22151c2d0882f21020c4422994f723464fdaa7bc5910a8e1684417908107224fde384935b261b547c4f052fb817a0392972c5910a8e1684419915b105e4484188845302464b941db828523461c249ad952b071e4e2456252e58b22151c2d0882f22420c441de836718aa4a228d1c17d05320d5c15d819719ab026c8d1496d8e1212f42c885470b4220bc890896d13fa29dc9df952a94df02bc233496d92da164453789b710fa27ca537c5910a8e1684419915b10064bec1b392e50e521b9c3aa875b0b1619d4057819719aa095c1fc84f31d2a53dc8f7833d14dd4b9617b830b077a0a1497252fb8b4220bc89093f72a5629ba972ca4d10fa2b3a4b6c5910a8e1684419880312da48fe982872892db4c144b64b37855e3f024b6c5910a8e1684417908112da26dc4b8d51f13bd25b62c885470b42496c41d87850f93051405780e88dd3048c9b2404f8f92013c2ffc1b7029b05dc88a404f8f9205345fd8a1f009e2f7c2ff941116ed17fe2c88bdf00e22bcc189845300da17fca968bf68bff151c2c884b90b3e20cc8ad87fd24e60f4c8b6841b0e46145c91f404f8f9205345fd8547143e2cdc5bb8303009e03dca94404f824e0c0c385840d0a8e16444b6897102ee16844178831106612f4a9487db100648fc90290290bae1b9c8468bf709ce1ba427988230bfe013c0cb80a920392cde3e4814d17f616442a385a1105e44848e38bab166e1c249c751a3807e02d20a6c14d2346291460c854f27e203dc9278b9b135626b40dc811b022e30fc2c993c11032507c8908fcb072648445e951a3a5f64fc48d1811b25c94bee9f891a325f54b9652094111829468e92793f101ee4c3451592e5170505368d18a45029a30fcaaac11b27e105369278b9b0e16049c181854f135626b40dc84530b264fc407b8117283e3f2c1c98bd32422223c44886331006456c27b872d029a0f4430d806327e6554e9699066a347468c9f892fb01ee151c08d8a41060654a6093915ea5f7493c08d8b96a3474fc408b91a3283e03dc2a38591037212f42cf882f22424b9445f92fb072623047e552fba4222842972c303024e4b928d1c5470b22493c0dc892f1266507c3848fcb06ce0e4c5b58745097a4ea27e5c177204606c404b80f092df24bc49980208f931f245fd8a9925f6554c4b791a30dce55543e48bfb25f62a64aa9896f23461b9c2a3859117be12e42cf88330ffa114c1e9930d01ee0c5416182bf213a0a642728bab2a523f547e581751efa1c8c19e91630831468e2a3859117be12e42cf8833026a114c9398bf7234633624b7c7c917f62a6497d95530a8e16442d0883b0f0a043c4b752f188764bc421c496f8ac204d44b9896f062a05a4031807d00ee12f46355555a3322fdaaa9cb772aa3151c2c882d2a347155c088914707a241648d181690c560c7c57952fb8f922fec54c8a1f25f62ddc80b882f22421644384887d2a562eac1b39356a5f71f2450f8a9917f6405c419915b105e42042a3830325f647bc5d580f72a9f072c8cf554da50a0fe421c554b871e2cdaaa4c5472a8f22048a49530a31f070c087918e877715841dd55458976550e1e98ffc877700d41dd82f50446015c043527389720f4c939859eaa831274250840109c954fe036929095f701b457d553da2a2154c92b553b80ae0802a9bd09d0a0d1f268d287c8aa6312f4a0a552f82f60652a93c1d5057546960e18453021e4454193945d02c605ec8d247c98f922af42c889c70a9e168441788332242200ca938a8b0e1254c2a94d4490eb2162c3a490db032d549e651935514f5328e98290288f93549ca9495272a5e1d2c0be81230a9e1c24a9b8b9b06061f241c682d1203e0a4407b835f1946065aa9bc709202e4e0c41791212a560e3c58d5527a6aa54dc09195270b22405c41791210e1221f4a95838f16554d1e09180f7028a4d1aa9cc24b069154de52285910e12151c2d0882f21024484a9b89ee87d3154c1f45537871e1d7ca9ac5772a6702f40d05531a71e29aaa97d52f17a649745cd552f8b2221f49c18b6aaa5b046c3819256aa5731543af5529948a4e0c5005527a4aa2f4aa92c4b92a470e1c9fb55218cea1b9c3ac551f871e02f49d48577034154764f28b212a37048c8e04e67a63e399c1f955198eb2545ea2482bcaa2b02bc07255138e121a4c68dc3791a35544600380090195543e2ac84cf220d46be05e8377235e068a838c37b1116143c8385321888602fc0ce92b90911218e431872ca3c70ebc8f182d0a2234204890950ea1eb0dec87a85772211407e093814b203e1e342bb912122210eae1b183aa90c3)) (q (ReplayFast.packedGroup 6 0x35146a192b4aaaf467ca02952f807a1f6290ed355243949de06f955e9a430e940cd80710d5e114c7de817d0e96348468f92b49f7b1c2409180df249a49dc5944e69a9ba54bc0b64283a0220e940cd807127a63ef451f82831cd13e6635d872308ae077a141c709097e164c4f680bd0d260e3c85087630c36189c391888f1126276431987810f7a21940ef82830d76079c22f824500c6038a734c3a5033601c47de84bf08a61abc4f680bd0d263e547cc93ed1cd13ef61d2819b00e2048cab187091f7a0c0c58c955724ef02f434992769f7b3ef4ab1901127a61c24aab91570dce559e3948877210244848e19226aacb4d842c65563a6aa3ef609183a5033601c435784530e12470425f8b29017a1a4c7378fb727da3ef262bc0630c36315aab0c4310cb1557e9268b29017a12fcaaec0af2a1103ce07982bca64f025c065508d8082065a808d0110dce1d6c80886e708a61d542c5811b203f141c846901f264d54f605e8b28a6cb046ca9e5011a6ca4042a36c2b9213a51b20fdc123206907e60fc81fb00ba1852aadc55122a24984a535559823606629b2c11b26c9404608d9010997b1d2c65e539190c254022dec5bd2721555e1c7838d16311196232856708d15546381875aa81b44849445011aaa20e940cd80710d5e1c741928703250a503432c9010aaa3114c84a42478a461494179423d848e08f43069030aa8f46748c3553b84b23b3a3d5c7ef0f560732a9bc66904a91e8618187a0aa5b048c3d0552582465492a94c0bf0911549638487a0aa3f014c0414e8b9d163b9aa7bc5410a9e2902745ce8b028a362aa0ac5f729b108fe11f953b048d4fde01a87d8a6ef17d402090aea6cb15440e384530332064c9fd817b01694d7617282e30a714b7e15a930ca43b48741c689fea43b0c0c1c78b18a287147c2c6501f8bde17c42834de98a82152c60949b78fb20d7a36bc443094e1a6ca2687628bd7101421e43db8dce4f42038c3db270601c225cc4a7282901c61ed8071009e12e48a1817d22ae1d2c3ab867b015e0ac41af89ed1a66094c05e80a11bd112e61ed83030a9e01c407b838d203d0f6e038804f07b6164425c86d7097a17aa36bc04f00e20f6c9aa86d68fb3026c05a46d7936e12e62a380f7202e20bc419912122b647bc17b830b09724d54384952b06ce0e3c36b83bc8973048c2a380f7202e20cc8ad91ef06160bdc41791210e1254ac92a8367071e0ef41428ac487b70f6c4ff84b926aa283a1edc07107b605f4091854f01ee046c9aa8b9522ae1d2c2c986e7056213d41ad881916320d9c840936487b7048c2a780f7023649345e687090b26037c59480bd206a068c39f879b0eaa18cc96f40df870e0e3c5944071809e01c406f83db138a0c0c3ec91570dce4a4c0358a5b050a0c947ce47d99512049c90883811122456c8b483252712296a1edc0df0e1601c4027921d0672328c45e88bb22ae1d2c91a90750dce1bd43ab93d3147e468c33d8593100620742e88727245e077c2fd89d907a60f6c142862f108e1f641b28faa9947468c4018ca2a61b4234a9b521da2864974096838d2346456c8b49389064a2baa8d1c79d26b945a6181870b10061f1c81482d10dce0a4415f5143a4ba283a7e4c4090941037e038804f08a6037c53c91a3062227142a78a890e121d147e483672512224440191430616296c1428a6927ee2a228a1ca6915121ca4373916904a2092c7b94fc9863229a47e48a5a81bf01c406f89ff08a6468c527ca0f09731c2442880bd13d9037e0918071009e037c25c812308a6468c92a83110246114c5da92352a5a2f341f8870907a648b457582851f6912e65c084bb097249545b444b982fa455c3a59075032e1b9c3ab8b95015219d48a140df80e2013c90e812308a6468c06f925506224a145e6930d15d6293c25c530d86220a147ce40df8616037c926c12324a9037e22991a302462bac142831906ce2ca405780bd03463a5c3cf81450f02037a90ec1230a9e1c248e08b6922ae1b9c926872911021e549c4921ca49b0c2c90ed21d050a2b6a90ec17d22ae1d2c0cb87571a660d7c1578ab19ece3eac12c8f268973153c926938880e301c40278ab12aa2151c385930d137a164425c859f1066200c90e882f2242114ca9689c324e6535c908874b1371487617b832524394c3680b8833100640a437392050c36456c181870b0a8e49f4986941100d6294a558c071009e5544558870b0a8e164425e859f105e20c441991210fb6200c90889b902fa455c3a581970dce1d5c0548729245e19d417b89b323620a149bb92889563049c18185470b22551c90290290c361b9c84687550eb6162c33a819701520fe42d0883110661f6c8ad927d280e018c21c84a309a211a423384f308862ac29a0c24b1ecd4c3614283252681487690e89b2a5cb01b45b049b78e12151c2c885a126b620bc25e9081261925c61c789e092db02e43b745eb8a8e168441790810e1225c2038c04f12da17ac03889b708a60c4484ac7032a7901c602785eb25ca25b422990950b22114c5398071149a0c94a9652e3a5c22d822f5c04f12da4b942f58453212b0c44a964a4b8a4642522f5c5470b2212f42cf882f22421c242f58a4b27b654aa2f5c7090a8e164425e859f10621f6c417912108a605f48cf8197015217ac96e92578e06141a36bc2851585) (q (ReplayFast.packedGroup 6 0x4e2437380f715e60c4c15f52c38cea119245dc77f01c9202e3a5817d0532321a234c45307b605f4961854f033611a418188bb01ee4dec4058b6d26ae455c1b386e729f620649e8480b8b26048c2a7880aa6f7048c2a78bdb16e601b49ab814906ce53ec3c648bb8e9605f40cb88bb028a324c91848bb88a61d2c9478c5b246120865798b7705320aec1af81e10fb1202e9e088210eea45aa234c3db08a605f496181230a9e4dec07b8197015222ec234870922ae1b9c3948877100653ec8d1836726ae2db2234c5930a9e0f4c9f586e7208619d425d806d08d2202c0a753eb8a9e077c4108775232522ee2a788baa6f70f6c9829524a587046c3c9523182fa16548dfd56518a122ee5ed806d0e12455c0a786e7237d1e4e0cb855127f6556a1edc7c10246153c92683db254a2e9c3c98bab097e54045d088bb174a2b8605f869127d6205c40987a3112606742bb929a917715649528ba706062d7c1858ae1126e24e409184530802133c3848c5711761d64955956b100a191c33386632645315e952854f08a61b9c38086f5100a186c3238727089a21dc43c887f208e42043198781016e4d1c9e84805899e10042ac937b2a1d1e4e5d3812308a6465c5d08d45097601b41e98ffd09a64b0c5d243dba49a153c9528ba707b62eac25f81230e121e4c5d28691017e4fac40b88130f46224c0ce85770eb91e4e38481230f262e842ac84bf0b26100426795670f3a2244402956924621b9c3ac86752ada15d423083d1086a315c21b556d833a02f458f556b8be2179c21a52318a9e1ca443c88810c661e540ef9231029d55a639f858725361a2c99155678a9e200c8ad872d029e186c031950e8f2712fc3c943db974e114c8cb8ba11a8a12ec1e983db09a63ff245dc73f117554062c9880987a61894404479387a61e4a962c3d309763bec2d38ffc852f0a5c91fc7e1075d40d6184854f0e120decab3480b8eea202a527c0b70d16412a288c443017e12ac990819d0a221fe43cd48bba06a2c7a1edc12317422e9403680bf07fa4b12126ca4f07b60a0c50e824d13fe0bf409691af13d909363a5817d01d622ec45e829906be48fc17b830713b2510cab2852b0a5213bc27682f303e607d42e8824d0042078408b82baa47f1c24a80888b0a1e48fa3b5c76b0f1603f2ab1c70b05fa1ca2527c3db149d0a5e184880322b61f1c902902918fe43a416882d50dbe03bc14b43db87b61f06184812311150a5e14b87c109f51c1608d8704aa3b0c24a70c123235d0f6e141956306062dd42a7819b2a3a05f43a5935705320d9c1af81cb233e5014a7080f71a662fd4a7d904310320f6aab1d51d05062cd43a5817d0246153c0cd8709071e53ec43b878d0e52052c37380f72086065caabcd3318a30d7c628835caa3b0a0c9268ba88e0b1c148a8550d86ee0dcc58c550186f641baa7dd08122425432a5bc38f16691dce3a28773280552ce0bd858ca74b0db49d253df8b16065a9ecd3d906ee0db459453d997524e961c18b34a6a7184c12253038c2a07fa93bc5c50b9a1c6ca8146518b7e171432851a58b8a0f342e483cf27490a0e8d282828f3315043cc5011812e1f9a734c57308c53486115941495c704d417a47e780a6032a15bc11119b2070c1988163010200ec8a34283a0220a0c15b8ae3038e16b42ac86af0e3a3484a5b87e69a43071c2d784a30b5a156419283bf06ce34844f286930e1219dc05793909a43189457d859307a6202257dd0a113d52b8e15b81c70b5a156457d8325076a022c5714afb838e16b42ac85af094614742ca83bf06ce114c6a286af257e048c384925515f64f7ca8e80bd2ab92bee5d993d9164d27560239302856f071c2ca84531a422bec2d6851d0ab2351415b8a4114560f4c95f89ef1cd24d4c50842b7838e16b42ac85af0a764edc14286d10eb61d5c373873f0b161d2c0c980f70e120adc1df836713aa4a2444788910c66200c9e887270c56289a57dcd21038e16542d6851d0ab252cc04594fb24ee2bec6c754fb8b5e1b443ab874b15c552ce2298d45050a4afc73494b3176e50a45a154b39df63b541e98bcf04962d529a9c24b1f0134860e384530e3a52cc2d68cbd078214ec2ac82f7064a0ed41b38d451a422904a7d8a2a9a43114c6a293b7011627546908a07144e4d4c5124d218c5601bc6908dd507a628324eac9d7139a27549a9c4e70b264d4aa7dc9db0cb253eaa59c1c7197a0c942d683b50ab2022c1928ae38e1249dc571535382ea1d14221877325112b8e09191c11b1e01b4571527780d6363a7dec06d1b1d3e660458d8e9a8b3cbc1f84cbd838e0f0a141d011074a066c03893d305060bdc1928cbd13b20ed43138a0f1a431c243a28387242532f614183b5074a066c7de8070876b05f43a58cbd076a4d4c8ab4cbd82fa467ca0282a919790a0e1d2819b00e21abc22982831a423514507817d0e96555c1ae91570eae17bca594d459a8a34848088a3f074a066c03893d302ea1d141c39289111e224c31994ed10ca3e644f6521d8cee1afa7ccc5930d2612fc7cc939a9a8b348480883a5033601c49e984bf1a8a283c3a5870913da1a4c1c787631122200ca6b87289a8b1d141c3928913da224c34988652a0134866908283074a066c03886af08a649dc90e8d452aaf1d2c0be83b7233e555c8ab955f85620d7a6a2c74b02fa) (ReplayFast.packedGroup 6 0xd2e22080ab06960a0c22991f117ea1504273810f0492455c373870126ee11945ba8135083e0c5414c9057057601f40f244658e12158409691a30a36200c1fd8727245e186c8158af0888302ac1a58283175205d48f88bf5274a1c243a2875f111e53b4220844317de49745ba8465009e4b3c4284465897e043c4b58969026a107c18a8af120ae189c031807d00ee31ac3c2886b24390d2e1a593050156043c1418bdd23e22fd41a5824901520f4c2c984bb0a96077c40c881f2242201c3b9846286970a0c5d4817517ba02ac8f88bf507a6164c087854b27b21c243a29289111e224444a87d30fb618cc3fe90f903be21ec3738af106560afc2328291068e09841a54793817a0e3ca8347738ae652dc94445138aae451c82c816888d317c41f84467826a0c7c0b4445da1ce0d7222bd0532229107e09a8081063e415a126c39d1de909260be819681570a0c055824c815b1c0437a85d081574a9405683db08a602ac20f845d08ce0bdc17e83070e120dec28984bf2ad2115c3a58773049227ec4fe8a4f2ad6150443b885f0c361c9c35f86e70cea410a124c74b02fa1c2414c835f04925464373879308d227a23c9c709149e55ac43b861b0e4e150457d47738e9605f44fb829906be27941248469817a1a4c3b191050501115e17b8513097e1c242298a07141a22b44e689f308d21504267845710ee217c35e87270d7e1a2c373867525d24c8a289c70908a628aca7b8a11148227bc500817d0e96164c05e82992a0e0d7c43b88192a321b9c39384f50c3603dcab58197147602a4255950888cf1c241bd952d0f2612fc838888b075e188430e812902561f743ef91212a0e1f6c9448763017215a42b987430e821ac42308467078e00b444f920888d31c245038a4f115911761ed80ad254a02ac20f819b232e4f9c50391570e120dec3a586e70eae02bc83782fd13ee202c6389230883f114c1b6841f2a160bf418387092806495442888930a2602dc05e80bf10ca117425f84690b26279482389e888d3289c4fe89d71472115c89f904a88bb49542898a2b148228ec2c9904688af1004267855905ee165430d8723100a55ac38094430b064d747f8441fa32e1c24455885081574a9405683db0a9612ec22b80ab08ba05f43a5870906f61dcc2c983d32ace27bc312846923521b9c3ac86750d7e21a4430880101ae107a3b9ca410c4a2bea22ec4bb14220dec31290a113c102ae22b84bb254a02b41ed819b08ba134c055874b22ae1d5c373867528820dec51c80bf2ab911766a8957108b902ae50688a7114a282c38480aa88bb103422995751419115e25d854b254a02b41ed817513ea542ca019255111e224444985130a2e18cc3fe886525ce290431286bf0832115c22e8772a5cf152c2c983d303be1c8c20c49f5815a0db419c84bb081a4a941ed819b08a627d46a292e7073e3fb2973c3d3101228e24fac36d0672066c269839f1fe522b65089569141522ae05e89e490131c249734793aa5a27ba35cc4d3254502b61ed88ad11561c244048a19017e12ac35c8a1b0f2602ae2c9854109ce12ac22183fd07a649ec40788110fb618cc28d8463278204a409580ad01561daa35cc3db1012286425580bf0e121ae43c9ca15232e287c9a594e88d73154427483db1012286425580bf08861c242ca8453081a152c1fe927b0b5a20444018851140a05f43a587930b1a063c4fa8a1f0d221894abc86b893eb4a8c3ab946d0cf61b44ab9480987b6114cabb8a1f097e4a9450d84e70b26202450a9047140a1d2cab5861b13ea293c42f939aaad710042678559100a10d42fa956b0eb1411e3848175070e1d144289289016e223c82384410ff120261ed92a51436164cabb8809143d46a62a091a893eb0d9c1c6935713e955e6a908726a7374e6c4f1557788a6465c2698a15254612ec50d957587a63ff498f80af1c7555ce22880a71f51293e38491212a0e293c3b155718e9648c2ab7c559099e16a2ab4c4bf017e53a2ab3c37b017a11a6a8388190b26150425d93c108d25422aadc56b0ad206841ac9288a6531c24a0191c11122143c994552d86f602f41d795070fb94fae0d192b927d541be83787288ce719cc2285525a0be1632a80c2fd025a46ba232c4bb08c211942ba91bd0342145c06b841aa9631ff420c53fb8fca0eb29f5c4ab091149ee25d844324f54e263848850a6970e3c4f150bd8c364812651c6252409315e2a8915095e7156420084cf086d218e1e690bc9043456c1b3923e87b71f041ed446981ee4d2a1edc46907b6048c410886315e62b8465182f706160c0c25f817d0e9635042ca8cf70e121abc2ac84530802133c9c48b7315a2315c821956b100a186ca5890a1161d4e263a5870902fa153c14c935706be0d9ca8c94fb0dce1c0443b87270c3620129bdc77f01cd218e410846907b6048c579870915c2218c651c6af03362cc435480d10d2602f47434863897e15640be854f08a610042678ca30dce410c33a956b100a186c4314ca38246153ca96872901ee22040cb8795029e018ca798041086d2b8625f8ae095e74a14234482188d20f6c0be854f08a62bcc17b830b06064a143a5919717ee2ddc9ab829906ce0d7ca7d951910321b9c9e880f71042065a579c46907b6465c5798ca316ed2bce38481230a9e4d5c14c836729f621dc3c687290296))))) (q (q (q (ReplayFast.packedGroup 6 0x14cc03040658dd6139c80d883510ca20cc8ad882f098e048c2a391ef029249a4391871f00da019403383df0d7a208c3f486030d220ffa9a6c1d904a2422412788410b92004400480b108fe4d341e880f724d14bd631783df24fb1fac423476f817e4bd21e4c17d09d24ca408d90c30a0d04e6084813883a720cc8ad8803105e1f142a394110e164814181927d104618740e9806500ce0f243b754e986224d928bcc06d22f14a3622384c9296211f4345928ca99f4d1c0a4532d82ea4cb2a58c44709924c8aa51c06d01cd51b63428447099a4104a2b911f1e5e4862a0cc79f2102204c4179419091151062cb94572305506eaaf8248a7d70e0c9af52318b0e11f426b858b0b0e48c40cb53a5896a16442cf882f210220349d253d987da54928c1c5d120be460a9e0c56b0b3d4e9622180bf25fd4e6e1f290eb031e11ea9afc24b05014bce0ce92f30ad620344179014a6971e7c8408813105e506a996c0bd26bd4ca608d8248a6231c0c08d91910eb6162c80f52fd8a8e1c243b195230d262782974d52313e54b9e31294a296130cac584517f8a5604cc8bf52cf86b2069236bc5910dad481e3139206a56317c4857526182fa3502923c25d1d8d27fe17e830913fd48c623f8645808a1912917c1f300c148ae1b183aca43b44f41d65213898216920c2c877030a2202416c82d0f6d140e281926122a147761ec9208a35f0ff4a27882f101a4bf28d5d32d0fc546a63849212a2a740bc3ac410790ee15a4a0640f5820e03d289fc547227d451e0968373034544fe3ee87e3030b44848a48184a0e3189c83851278156288a62bc70318ad44460f994f4a20b076c0ec8356a1db1c0c3ac50e987fa129420d4817902e1e8c0ce4d51895e0ff40618d50a11b0e3c597504b8e120e3ca955047a08e13042568bc8a08f2ec42598bb69fe3043ca2e4e699122200c3934d5187061a549364bf584963dba5c7d255174506169ea928881eb061407a4b0980f6044c0b14afb873e3bd2575d08301cd293e26180e894171e3487449f582ea3392228d01308a1275e02d80ca939b449c0cf49b7894a4c424c2c54706f61c24091911118aa26064179153237923be1f28cd8915b149c2c648ab8996533c92f48a7899616c2452c4c3289d227e2a393bc91074774441487b8a1e4ac243cc307075d21ae1b383ae90c30c1c17e8ad885070dcc5b540ab8506518c0554513871a48aa220c3d3068d0d2e0e291a0868f15042c981de85072184220834b01560d1c14186e7233237a428984bb10d60bf43918b69172a0f4c452476b87a62e52289cbb524ba2e02141c3470e120a0c43093d908820d2c055814108a61dac43582f705fa144c5b4811f23811dae6f4887b24ba1dac43c8b9490f737a45da887917990d1e3848861088202ac229813510d60bdc289887b068e12ec43584530156110409a82f70a26227c3918de906960a0c43093d907a62294057953d2a11229638494032382224428b94b0868f114c0558441026a21ac17b8513113e1b9c1a5828310c24f645da81750e8a043c15f8291068d144e0888512913f0d2c384828310c24f6422080ab028237a43b5887910f72f3442880bd16a521e625d87090b260f4c0ef8819103e21ec84091212a0e196c06b875f083615dc28b819e8ed737a43848981176a2614609940310a247042c9888f017602e4094863303be4f441ee876a90d70d2c430952d2a162ca2430c17d08820d2c05584530e120dec430887905fa2e0425d854b021e21ac5ca859307a61d2c12480a910f6535c0ef487b9032207c89088071cd21d7a43cc86102fa1104982834b06f61c24055845310d637a4394887710f2200c890863323461d7c5ca8b810ad2469a435ccd9228e044484648618696218418382f7015604d42208453021e0a6428982bb10d6078443d488b9c4e36ec06b8e6e90f705f43a589b7049121ae0be834b15f22c24ab38aca90c302ac430834b08ab0dec4354441869602ac220845510f60d2ca85888b025a2da222ac0ab08aa1b9c141844127b20d2c44f82f7060e043c20f82bf15d60a440ba8745068f0d8c1a3489f815604d422a86e7050611049ec834b021e04e418a841f20ae01f403b82bf03b6227ca858aea913f542c83883af12a2189c3ee908f00422f4ca838097013a02fc9668bc688ab0a0c22093d9069602ac22a886b10f70bdc18382fd15b62da40409255021e047c82b45798102505a22ac0ab026a11041a5887b05ee0c1c08791f1083e415c5758b0911e223bc031807d00ee500c0ba874509ce15042c9888f112622542bc86330f02077c22a8c6a90f754b49948b2890d71c24445850f20dd21863738805821e46aa220d30508812006096888a88cb1c649234441869602ac22984650a1e1504220887b235e47c45a94773817e110c9f544658e960d2c0558453100a455c3ab867508ca1c24a86880101021dcc17b82fd173612fc08791f10492415c054937710c24bbc9f944418e9605f40878440900b02ac2b0834b08ca1c24a86880101021934876880510d61ca443dc2fd23e22e52435c80310ee468ca8380bf171d20161a584651002193405580812a1a1c2422984f120de0bdc08791570492415c9bb93f290031dcc18382fd15b51dcea86870920dd1196055810f0e9605f405584530883092409a83150532415c1af807d0fb1) (ReplayFast.packedGroup 6 0x4bec586891186da48aa47ac447115a1282479cb6b172e23cc0ba836d0b1e4872479c36316d50c660cd859b00ca072c8f880e1113e2d7c5b99025105e420418c489f82fa043c1248a5d0e9602a48f880f5016202cc6a08cf70042227c0cd837b0eae431c1d08d42913f2ddc5b984c7204a20ec41a878510ca039405b80bf16e2111c204904d260e18945b64861898e12d45c848578516342a070c54701c2227c07080650b36066c0e5886123e20dec89f86850a8e23cc812882f10ae448437392890e7e1d62479d22b16cd21860cd859b00ca072c43080e090af20bc42b80bb2a0d2186342874b0eb21b9c0be8d4123e2043c07580f5049233dc05880b300420dec89f80490a8e215c81285a509862dfc1d7813305ee218403a905690af1c24357882f106220cc84091210f26541c319880325121d8c05b80bf01721c9c2bb85690e861a2c2fe869d033e215c09487c9171a248449181df09ea00c43b440e1a70601940cd859b0396245448b86850a8e47c40878b730b1e40943848831106620ec9ad863310061e145af80f50492410c05480b101661b9c01087290e4e077c09982f707a241045b884b5017e0384031841320ae2db244fc12d05fa0dcc6744319a65a2c3a0e9c08120ad01c6031816880cb166c0cd83a50386019435780710e124e0c18c81d313f24d545048851017a279a3fac4c30b49074e032911f0e960c6438481c303a61fd405e879310a220bc8128a0c8feb2784a4389ea8e3f225426191490b490c66384859b03860e940cd80650d5e01c42a3812324aa0c643fa854700ca166c0e183a503361abc03887092706048c18c93550e3d1fd608e8b228e3f0474589431980ca1a1488f875b24621d2c3a480b104aa55443fa8685223e1d2c09192550e12151c08e871f0622187418583188e3f1c7c88b8b2686330c6456247f580ca1a1488f874b0eb65544373812324aa4e0c384891312222d9ca36858f204a2d94417883b096a02fc840878524b64d1c44f47cd8c9a10d23e4c44727011e262748597088e1334a2b93d88d07165c8e44621896a02fc40690810aee15cc97f461d9f8e3f3c1308f7287ff165c22384cd28ae4104341867d230501960e1854700ca0ffc4f780bd071e1e4c417955b0b410ffe032854702460ffc3849383023a2c6a1ffc0650e12048c2a3811d24aa4d54595429b888e13249cd40f9898601b48c540ed817e4bda032c06520ea01940e180f926aa151c26385a51066200c4188633105e1c241d287c90e521c9c31286270c3a188414d93830b2227f418684e724b6077c3e587cd00621e2407e800302e203b49d283ff10450a6e26383a50a8e4e0c4fe830d0b1e496c0ef87cd00621fac1ef40f981f21c0c07c811b0fea01940be80fba03e410a07cc7f50536048c2a387c9098e406c4178831106620ec31988030ffa1e1481491790e12047439487270c3a1c24840812316262c5c47988f515c24f4427380fb01f24d1c4b688228feb01943fa83c98e961c0c8dc851f07911fd6263829b0a8e16944178831106620ec31988030ffa1e143e491790e1253ec39487270c3a18849df908108a6048c273858f24b6077c41180fb268e0f7c05f80bb0fe91f2698280648c0711d4237849885374d54032c1c30a8e0194301942127060a6c38489f90b224ba214dc0650f92070c03286030a8e50842d2882f22420a6a301c19b203620bc30193db29f525c638193648c07019430187c98e0653a2301c971203620bc41d87852242420426385470c06163c92d870920964d6c9de87c9164525c6188901b106a2194419915b105e448484084c70a8e1b9ca7486030eb61d5433a858b0d7e1c8c8f780f7032e0fe474c496d817625b2032c0650386151c26385a5105e44844b88703053525c62a384c70b4a20bc89081c31f2a0a6e4b8858f053525c65338a0c8537151c2d2882f22424bf49ad897080cb151c03284c7203620bc4188833107620d4840863310061ff48ad878510ca40a48bc829b1fa24b8c942936d09ce163c92d81df01f63e6a7e8c0f70236496c9b6429b8a8e019480d88330ffa131c4019179106a219441d878522b620c4319882f2242420414d87030c06139c2c7925b03be03ec07b8f9b9f360f44840812308a602a40cb816f00ce067433a80bf0176035c35f814f0c3a188439083df10461fd63f587f49f3703a40a293589c4b11ac2c6429b8622406c41d8785105e448484084c71f2a180c92d80f705860a6c144822b1fa205146f2429b898e496c9a68e251f3602a4a1641d38e063e52033c589031611fa032c6e700ce131c80d882f106642043fe915b00ca046c8a7953f25c24e0c5b040658dce019c80d883322b6131c2a394d70b16019417b83b923de1d6c14d8fb680cb1b9c263901b105e4204a6b858b26da139c3a3883b0f0a048c229819b00ca03dc07c82bf032e0a9405480b10026039407480cb017a02fc05c806d03a62c448268b14a6db4e0c9708b6680cf1b9c0338f958236141c8c88f938eb6162c23b819680cf406c41780670e3f0d9ca7d4067a03620bc890908129ae019c301d04b25c22c9a033c58b203620ec3c284c706221b9c229806501ee13cc0cb80a901d20514301828900ce0f2c74c46039f2a11cc7c9429b81ee4db2033c2bf0586065c0ed81e1043208ac05480b10536039444490a3016e)) (q (ReplayFast.packedGroup 6 0x1a2c2a3916f10f22b9c4748401102a008207dc37b227e03ec2c7935b10f22b9207dc879160102e68f883470a8e16442d088330ffa200c41886330fb620bc89090810e120dec9ad950725121d8c2bb85730e821d0c0cf8517025604a405c84bd06f64484944873f0ae603ec1e98793164102e62c88547176625344a584bd01720f741eb83d50eda482443985fd0dde1c9a1eec41b01ae118a1a3c3470b1e40949ad882f0f262c8a1a3c547177a300c38f940281f70d1ca908460817701a4220800500ca151c1bd88f323e203ec2c885a1105e44843e48065000a110403488f30ece15848f880fb0a8e16442d084bd105e4204087819b073a0dec38e859b01761d5c3aa8ff31a8619d437a84e108020f740cb816f0b12067c0d0811f016e48cc250860f0e350f7605483dc81770dec2a391f101f616442d0861f105e44843109081021e02ec0cb816f0b1206848b780b7259a500c5b240bb815202ea3b3c37b0a8e47c407d85910b42187c41791210c421d9c93986e70eaa1f2639f92888ecf500c5b04621a8062d9a07dcae90b1e409430f935b16c501a62208065000a248c08782490e9605f40cd87c901f61d2c0878249015201a43ab867506f60f762a385910b4220c43ed882f224212f48d89288817712f42a385910b4220cc40188310fb620bc89090810e124a243b195070aee15cc31087410e8646c434580b7017602e40cf901d0cea177c8e78129078e0f743ac892124121b9c2fe872680d32ba4812882f1076420489087e50c3e0dec94488790aee2b540cf832b023e01a40e98b048c3f20ec3f2895280d3409441d87e512a6409441987fd106218cc41791212102163c2a3891b123a130c1bd92892a0e15dc3a08743017602e40cf9163025201a420e841b0bb2187c8ee4069828201a43b3878722ae03f466d4b05a7062dea574d383170d03ee0be811b0e0603ea4abc5f3058511062208065000a248c8f88ae90b22151c2d08957105d2ba65d1948717c925161e992028883248c08782490e9605f40028065033611043e4c299062a31443b8ccd505751106491810f049247c407a817d0e9635040328a5d19ee00142a3819b0e121f244a29025106220cc319880318a20e84699809b06b61d6415586e726ee110439387710c362ba403e8f9495d315849f9816887070e0c5af4957a242299c7e7495385fa0dcc1d74945a7062dca3e4d38316dd1dc69c18b6c8c4713ac9bc45b784be3d9a070c83b00cf1f9491540059fa2248c03380e100ca16dc1bd87090a8e066c075810f062a407c00286e70eaa1d6c161873f0b161a1c3af8197112a02cc8a490f903ca168481285a5040615ac31181a0800b0dec38484530a8e00142d090250b4a15ac2b4875f1122225440190f90e5206841838623816e131c05f84c30f923052002c37b0e12151c41788311066420489095070c66200c94494030ec61ca439385770e821d0c2fe8307033e04ac0948ae90c4a188c5e7895312ae1dc443781df017200c400245b780ce3f4449180e100ca1a141bd87090a8e066c075810f062a407c2db86e70eb20b0c39f85870b161d7c0cb8895016645242d284a308f2422c2fc841f07ed16de087837b0e12151c2db85a1204a16942b585690ebe224444a880321f21ca40d08307098602dc05e80bf167e1f2620f904d160916de1bd87090282114c2a3882f106220cc84091212a0e18cc401928928061d8c05b87290e4e15dc3a087430d161f2418385fd033e04a4574862316e221bc0ef83c7006203f43c385b7017e25125b8c0bf17892ba60a08ae910de077c01885d916e12ba65d9841f15d1407e18a810f027205f43a58249100a0a6467b8d41016202cc3808c51057600840b681e50a3a119a7e8d1f112453e6e18a82ba9a5309248ab80f719b71b9c9e64c7f896a2fb249bcd2904b2336a3fac47f0902111c271446780ea119a260c68509ae11e222ec17d08b9019e2a389370fea3f4441a88651066200c4179081126e248c08780650a8e019c31284c11f3609240cb816f0b1631fc28c956c80cf20c43198923021e01942a38f9b04922eac8f88685174e065c033858b07a21d6437381de9f3720ec3c2882f126e038449180650152062c05880b314ba130c97d8f9b163d3f46417912114cd3f3e3c98b1e92cb076ca93493781c2248c18a8135021e04e40328547126e40942d284c71f9e43ac82b8bf712ca259c03b807d212600827e7d1f117b524de417912114ce24dc41a886510761e14417892301c201947e78315026a043c1248ba1098e415c03180e7251a02fc5d24937905e4484533882f01c2248c18a8135021e04e40328fcf04922eac5d0909320ae01f449b4fcf862a04d40878139031602c40598a5d126e3e6e18a810f0272201414c874b26ae33dc38082bb1a820d7c1b3802103ca05b4a8381f300ea149c05b94fc926f24e449b8ba120ae3e5603b80209d33111c24e40e1a7060382674c4c70b4931fe39386e70eb227ce33a86be92db1584815492380ca23ce2cd819b0395227e0918c7e86330c244f940e18336166c03281cb01c2227c18c91f101c201942a388f3098e169441d87e51246162c0bd818b12d92dc61ef80fd15c31e2c3f641df8b1e077a4b6c19b06f60e743ab83ad1c6a19fc12f82551ef5248e2a391f111e6131c2d2883b0f0a1f9408781970152) (q (ReplayFast.packedGroup 6 0x6740e18b6700e22e4c282837b174d33960d181a10a1e4f0261bc82f210227d4038819d038620bc61b83468edf2034840876e986f0dec5bdc3eb163d2dbe3cf934b1026142c24648178b4616942b3881696cf06740e18071000a33945b78005033a070c0388ce5070e05d45f98745225a2d9c2c7882f186e229469f4b6f870e2dbc5bd4ce5975a2f2c5e7c37b096a2e361a38b7b905e2e4a5b7d08113e92cce0a0819c9663005400d80ca960b02f49f5471782fa53ba0efc53d03bd0a8e38b82a2958b151c6f4413b8a7e04ea0b2c56102c9283625b86bc93fb12c4a0449a7894a49ba4aac23121a523ce20384a0900b0e1c0ba80bf096a33948b19418883f151420f46218a2a1d9220fc4c3017e2dba14dd3df0ea9067614d88f3033a107c2af925d26b61d141c3894b0b1e20bc5c9862107ca45144fe46218dd2406c44a87610d1652c41f28c34883f0674479829b0336166c0e5925d26b6252c2c7882f114a107c51389f70aaa269a20fc94b105e22949ad858f24ba048c80d91c117063054383831d0aaa49220cec8f30536067431043dd80c6193c21d419d80e20f940ce8a0d204a2554417419d87ca01c40ce84c7179e409441783eb165506762a480710b4a20bc1f58805105e4204091904d016e06742b584c9080215242af841f07ba018c21e864f15892016038880487cb0f94a2c4927898e12d45e448058a9216944179081101a0fac59580ed1649188603888f3124e1884417880512ab27841f5c38f07d5201603888f3124e1884402883510ca20cc8ad87fd0536066c2cd81cb0a920ca4a3b86fd0cea19fc3aa87350e8e186c35f895912aa2edc5e7863b00da45b40458de4934f1bec8b94927898e130c5db491d924e51b45c648f385361a14a3b48058a0a0a6a310c8a50b4a1524503445d896a130c5d8429b8b3601c4002829b100a20bc8128bd1134e26a49cb8387123a2e4ca368c36853701c40028621100a20bc4528b0505362cc422e87a3112e2ccc51e8a49070e02fc25a869111e52cce2a4901b0b4a12d461e4b319426406c5ea4b05983a406c516445d93ea1172402c805129705d489090810e8a3e8a402c00500e24204509812326de2cb2310c6852aa111769708a3c889305f43a58d410a5214bc38987110b1a33dc81784490c41047605f80bd16a101c608e81c303362dec038874b023a070c0cd83a108b904ae223874b1a8204aa1ffc77f105e217c81288a517ee2ccc5ed84c725f602a4946412b8d0a133409583ff0eb217d4a2046218df21d621e4c12d0c4101c608e81c307922c14402807087d74204a9a894a80e3336c3a5911f0ac605f45988071204a0dec5c98b8d186a1c3c09693b507d501c63a5882f10761f943c28d4306f647ac4308925075e0bdc0be8d4101ea29740878249015202cc074917f00e1350e417837b16452c161e4811d038600140cd8b7b160934fe4778c1096f7297480f4b058e9605f45bd8b050d06149c92f8757021e11d41244b05960a20bc81288a5172630444778c36972702fc25a8b5f0b4a15ac2b3850b03424ae4a944b05964647ac5c943c98e9604740e1817d000a0f245828b318d06149c92f874b021e092437e84750eb12c1666d874b223e2cc44179025160a2fdc5f68c7f0ad6159c34885a5102f143c40b4b31a102448469f8bf116620e3ca9a91849a7f203484084b5164603b4aa54cdb8222477a1e4c74b02fa336c34194b10a4e13a45f0925f17f21d5c2a284750791336e5f984b519b64094a278d2997f223bc5f04cdb97e620bc591838f16712e8e2b585a2902f02fc40b848a8feb19d43fa445d88ba2e66087824896f70dcc1bb8b1c96e347ac491428d844a0a325b7c3fd283110ae215803b07ee17d439c4b6786f644aa5b1c1a1034615dc8274805821e20125afc4b50b460d1c41748058ac604d419181690e2a201412482990dfe02cc15d82f3043a0792591c4b5068d2c168128c7f0b452ba62a2853d18152b9625a80bf0a8a459c1fe882f2832203492249818c961cea4a9d08122421d843b185771ab525361bd87dd0fc64554890914927aa413a4a5d12121020e3c827936e924720bc2d14921a2ba052248ed0250b4a131c621491b80da2bf2479c7610ec615dc28c851524d91f563b185150fa922b65ae869116a118fe3c6915b210220cc31f47c98e96447a3b3c66d0d491d0e2238fc8888301ac220471f871e1a4c62a8761112a1ba68a490f90c7f442c2b592268c6b1524091838d0e1e0b4c62a856b23790f2681286351a51074e2f08029241104761e480050b36066c0e5935523ce074c50193d7148627c4096853d0239074e091863f2216074c417463f8ad615a42c78b99071a188638791bc8c3f15548a84463a6de2c6a220c2ff029d107e091883b0f0a20cc8ad882f2102533c0a743dd8a92048c41d87851066456c417908100d6533c69f412b8e9e1a7c09543d7802e00741e680cb09350f5631f8734868f203484080bf062b068c0d085172485074e84091eb163a280c1c786e8830b048c0d1412b8b2e111c26688ad24bd04a62a3818481f702a496140bb98aa048c2a3870929f6260205cc53505e901a619581d2800b01a42208005017604e4491810f23e204d418a89650172107c82b807700fa03ec2c885470b4220ec3f2882f22421c241bd935b2a0e4a243b180b70aee) (ReplayFast.packedGroup 6 0x40f60558bfea077043c995428386da0a0a587cb1f14c20dfc58742cf868209bc1678b0c825f04bc8bf4f6582fa0d4cab24f1f872e4472734c06d2075384689f83ac969b1954329871521a9241e78f8f651eb10eee09a8327236a463c7f88523077521a691b919e8603492418086fd16b51c967e38f31040a3d1a27fc06b0a8640f4a6644f981ee4fc2180c30124d9115e0878ff1231e348415d41198232414c8894301860227b41818b19072a0e44534924d16510c0622b83b309f229a41ca8b1906022b2c1428b590c4a2d04040886889f3115c92483b707660d9c27c8b59050a2b2c180862b16322d0409a856122e913e6392861b0dce189c3128acb16820204708856102c641441e8873d09fe03dc29a8b5309f210f440c84a309920d1c5a64457a4921b9c8dd890708ae27b2483c54f06062c641ca839114d239a45944181830206b222bc3b707662c244848907021e058c03a8456a377492437383b715960c2c18089ed163246ec1ca839116a629a459485411cd31c247348a66a4930ecc1db8ee90766492439a925b16b54a3600582a4a4e70e4c1ca82a4a49349243ad822d0d9e0a22924c3b3057a4924936526f9fce1c8c7f0526d87660edc7745249a4920ecc92d8b5b0e6a2424483938b0eaa1d2431d8288a4b70ecc92d8b1906020c0c56589ed021e463c11582c2a4b70edc1ca839114d22ca43aa858b222a49344f652498dc21b8c3aa52458d3e4c8a913c1a701a10f8601285d7082613cc1f0927d0c6143ee34d80c1253a1d7283ec1c1244d3e560c181171f2a065263cc391065241f438a829921f645cc39d86ff02fa183463c5243872606e41df52378e96345c8ab8d1b8562346a918c303230d489e0c9941f243b045c7ca520fa3560eb2838c30720e148260dd910ea407156c8f7405f80be07f28f7c1bb0b59477607b9236a39301c48d051c38aba16c28dec131226b043c1979134a363072c77a5193862e45f28c5c5472312500a89ec7dd129a44f4890850d2385460e1cb9250a2f30e6c92851558e9605f48aa9404a2db156c8a251638eaa1cd439b8609243145568638d16a2a3049c181814aa2570bec086511f8e120c2488450c99fc63cc4856c25d1ef110ae2159059929620ba813c37b12a6486a76ec52b0a3a409a281d0590a053ae637f85e70e6939261e3935085bb178427990bb215a1bc202ec52505ba017243ad53b1ddd017643a81ff00ba14e20e6d0c90399381e76e8e4904fa3ae2701c0110012021a6fec0110012020a398ce031c0e09ac1308dfc8bc70584219808a81ff03bc07f442d8e6210b432c42958dbe0a52017c5e3005e073287bc5db039916d616485b4a1d70bec9e150d38a9a464a7ccc06d1f31424e4179121226505fe0bf81ac836b05dc0da4d8788a613c41e98e671b0d412e1bd83eb23a5410608881c3233d03f607780fca057371c2098fd8a03f100c21d501d803a003c05a400d8036003405a4fd1889a1282254c4a929d53f3ea1b80e48b6b1ebc3cb94930b6a0a522cec5470c4a167487b87269aaf355c68f87231ac13f267dc87231f7d3e8e8ca848c9f2b063c7e54dff8baa180420a86b70c5d37a62ec84fb1bcb0f7c3f587b09ab708d46a1c15d01051e9e3d381cc974b028412a4ba3974a2e8a6a0c50f0a2e1072694c06f0976376a0a1c54d0a2e050c20e4ca782ee537a338c67104a932966528ca70b19346e0be8c87280933962cc81770c45336e6358c7fa246500a635c5470b490fd6406912109150fbe2a783090e51059e66c85570222070c1fa83271fe2064c1f781670b1605e48bf4c3782ee507c96981ac87ab1c4c38885d10df20f5261ac6690cca0d725e2c499093a10240654ba78ac61cda044c057043a02220d8c17703612e965d28e2304ca512a5d2c26704d2387a5d1cf251bfe09aca254b938e1e0b525bdc67104a12d9e9ef875690d304c40de9050890f217c434880d2292168c2d285670a16121a5b2c37927392d8e26194a295cf0dc41d7448b891a122c28a92a881a7034c3af8891112a146c87c85710349034e2bb856f01a6069240bc1bb25951dbe34d8d1a8aeb12d43b7882f1746205a247c1a30342145c28c85750aee123c8ca8764928f12d45918b6f124f20bc672491d838e16b248ac1bb20451fd601185d508be18a620983de88cf0ccca30445d8e964d8a1ffc10f27e106761bd8b6280fb001403b845d033a18a40e18071114a40943fa894b24ba01f466d846707fd1fd65d088ef174d18a60e188a5204a34a2233cce328d901f648a81350e2a01f222ec82f129601c40ce81c316f620ba03bc467204a01c45b3819d00ee12d426184c708ba336c4cd8c3518164974324920d1239117625a845d11de40945e2446780ee067425a84c308ce18a41b680e08c5301c403b84b5033a249c6a08b6688cf070c0388ba517b223bca438c7e80fb0c8ca7c4077833a070c0388b93186e01dc9b5807d085705d43a2920f0b4901f65e288ef114a2ec203bc82f129620d4432883b0f0a20bc038819d17262d9c2b1859b1292251c8f58b65026a1c541918cdb1a82043c0b4846700c62b9c07480a9032e10ac03e807720a510ae5e48bb1085618a43fa86be88cf04d40b4846700c601ec6354d41928e252469fc56324792d8e890908116c530de1c3837b17492e4e61b8d3f070e2e4a69fcc3726d6)))) (q (q (ReplayFast.packedGroup 6 0x2fc5c89069171614a442d8707125e24cc0558b9f20d61c4c50086f90246455c8e08b6a86972e6c0858b7706f60484383852f0a520d2c0e28a010246068c3d1889707ca1d7c39f92b487cb0484383885116d611244778b9e86972e6c09087070a5e14a4291906d0b622e7c055885117162dac3a58e2528090ade0bb82b7173606ec455878314010ade090870702162ddc15b8b9f06961c6c2248b6b06de1d143af889522924094a278b9707ca2e0a38dc1210e26042c5bb81770e0e14bc294892f12662e2c2c885a3105e20c489087db0e362c6c1bc938f0ebe2dac2b9873f0b1a113437c90430cea29ba38dcb8b02162ddc090870717222c6c36bc3790dad0d2e0908713094605dc09085330a5e14a425e886117161d9c92f42b78e3a0adc2a3810b16ee048438385370a4631ac66d883316d6200c8ab86e70e520fbc1838a0115ba06dca7142b790c2128c0bb8121056e12f45c542b78a6614a492f86830c1e1d1c38d4121856e20cc401810b16ee04845cf834b14020c24384950b07de4c145b5476d80da293a15bc2b7173640944528b97250a2e0a1a5c34b0bfe29ea3a0c1b7222904861a58a7b02420f660db91bc82431c741a58a7b056e2e6c0858b77126224b450085490a0a1bf45cb858f113e20c4419883b0c66456c3f2878510420bdc1828add219a2e0c03684c3134e2dac5b180e9016e02a4048824901ee21bc27b88190bc20f6408f85190242049494c876d06ce21cc9d487410dd9269e1b7922a929b1bf43ad87551d724da439a489f856e40945cd4821821620845bb434b856e2e6c44f8b9723e228040858b77130a0d2c5cf489f856e2e6c1418b9f0b1e479c9ad8b6a850700140858b77204a20ec3f2889f233e2dac141922a913f042c5bb90251066456c07b889f134d0d2e0858b7706f60adc5cd819b02821524091863f129a14145cb90250b1e20c49ad863316d60d2c17b830515ba346c07b88189a37042caa7434b82160ebc5bb42b782162ddc15b86fd173e346c500834b16d6019e1b7940300ce225a68dc783056e1bf45cf86e702162ddc0dd903514f50ade0858b771a3628043c181bb14f61f045cf91e7056e2daa3c1cb1b02162ddc497893320da2e7c38483091b1229ec0bb8195032600f47e5839b0ede1e0c5c8806d29a22e0a6c4d51d16ed346e2cd81c5238641ac087940b173e4c2ca52847514f602ac5c548ab838a445215bc10b16ee0dbc9528b9720d6156c5008737056e22aa4d3c10f140123be08587c116ed22ae1968adc9043475458d4819829213d403686e7219a2e0a3c1c1bb233e03dc7ca8821028d140e8ad923e88c74fec41d42b782460c1427f416792961f7491541198f061f8a085c0f114f6046450081670f3a456c08541678246118a085c1191402059c5cd81c727622e0c03685ad0a76042c0788a7b0246052407b919f0745059e08580f10746046450080f114f6048c0be874b1a2e455c58d936f210220bc80b8b8b1666346c0c9410b81e229ec08c8a010216071c5cd8b3317160adc80b410b81e229ec08c8a010246042c5cd910d173e02ac2a7925517162dac2d5919f170603dc036814902ce1e3215bc82f02cf0fac58d410b81e229ec0858b8b0b224d6c4348b6a821703c453d8cad1dea32ac1c3915516d503c607881b9125e24cc9f8941f007a3f2a078c119140203c45cd8549074a0d9c1c98b6b0e8a042c5c58591097a013c9d48b9f0e0e14649f88b9b1716405c419915b0a9203dc8af814905ee018c036806b17062b742af90cd0c9e1cf4978410b96360e4c5b5824b0372507c058824f1da903c60dc8177023228044978933221a2e7c384816716d61d140858b8b0b562e0ca0f93ef20fa02a405980b106ce03c40368b1b20ce092c05b850311264bfc15b87648a0716ac5c187810f7a038c14084b1056f1a2c4558b90821724cc497816716d61d148868b9f0e1206e458d810b29a22e4422184ab21f5059e0bb839320f9042e0dc817703262e0c0dc810b02cb14942d6410b81ee44345cf8709037224bc499902d20ce408c5b583670e8a2c6c4d38b91018e03240858b970276503440c411982ce2e2c08c8b9b268e217453d411982322e5c0b38b8b02ca2e0c1e9859b09ca12f40e18ef7263e02bc6fa41658b36059c5c583a50ac2059453d810f21fe0ccc9a54165821e04645cb8167171612f49b5883b0f0a070c0cc80a925f62c6a08cc1671716070c497893302220adc2ab8add294a29ec9a3859b097a140c0b281188a072e0c272850300de36220b3c92f12664cac0b390411735059e477859502cd41069958111294a29ec4778b8320822dac2a284c30b4a20bc8409306a657070c5cb83ff14f650bc5cd9025105e4204087919f26554d2e0278b9ea68f2e6c88680ab173d4cae5b59307a65a2c6a97fc3850d361d143b252fd892a1aa2212c539084a05aa97bc1db03ae0bb2314c5d90c514ba629685210a6a149c9e78239084a1952971c1b720cd4b0e1bd81230ee53df638487629aef35dc2098e7e9b533df42098da8a5730014055529d9fca3de41398f4691eb165c47a526d865641460409050a4b704cc96a524986d648aa91bd0890cd2436412a51bb8c4e1af28bfc6fd065a4ce28bad4770e6a19d497743bb83860eea88ec2fd0219118600a801b019d0d860ed81d906c1106623086b10831) (ReplayFast.packedGroup 6 0x43361e99138a187157ca0b50c186ea47ac17d91d29303156c4c050bb9296486a854c4b721511f56890880d0d2212dc3ea50a986f6122a841c13125c5122e348848b017e123a0d1c123017e0dec24581a2a0fb46b43b0505b8d224ffa4fec9fd0a3615c49a150418a9a45aa80bc54d25b1404e1fe92c29f9702fc25883fd02464b5c86943f387e649e40b14f0d8a9a01b49644f078e16451c09689fc9db717a432a4ed388621392764c47d012e2f12113c2f3044e5222762c3d127593af609a82b105e5249e75e82131d4d107e05f841f1646249a761c7130c6e1cea11fc285261e4ce43258713057208fa3c7c58f0f1d32ee65d82bc9d531bf47544ec1878645f44a682889d534e2c1e14c9b8986326a314c0290c513a2603683fd018212c407391f90919374608789649b130b5c63e43f3808a0fca643c5490883049c2204c85a8b21bec79791d8986f467c9f883a2973f1344991487382ee507c61b803d032521c61e9808b1ba121b625e905a9097071ca11483f82fa321c12441a98cc61b14344409f8352027c3bdcbc501a11dde24d86ac80e7051401280728c8b180432246f18bfa18bc42287af04e613ea377c601041e191631794692109177602090c3254d16ce414869c87c3083c1f0443f8f5e21343bd94930c620c0c03943e18c02104c01485df1bd213ec33b946a852b20ac3174001852a000216ec03105b90a561308ef081ff1fb443886ec80033b6c33a8ea901fe10342ee8ec900023b145cf8ec104521bbc1598e88800319d476d8ea901fe10342ee8ec90bbe0f843228ed3173e00fca6d81e51d9a16e439186ef1d120ab476186df0dda21b443987af0f2e1fbc21f8eb70b660f7c0008029052a360c1628c848b6719d476d8ea901fe10342ee8ec90bbe0f843228ed3173e536c7668723007e1bbc74482ad1d861b7c37688711096114c33b85b3042e02d46c1810f1bf91bbea6d8ecd00621bba322c5f703ca00fc5cf43e18bba3b2407f840d1db63aa41018ec1045608646c18eb70052013441f8edb1d523b041168ecd04323adc30085dd1d9208ac6c1820307c23b4a30fc0312175177676d8ea90bf217746c18ec71d81177630f8ec51db63aa4845820301fe10342ee8ed305720abc7448ec3004a05140778ec104323adc02687768c3f3b6c754908b04523b022eecedb1d52422c2ee8eb704323b022eec5dd1db63aa4845820301fe1034026861f1d1200940a280730ef620ac760822d1d9a1c8c86045b581de16d230fc5dd1db63aa4845820301fe10341568ec305923b041168ecd0e4618046c4925281ff3b6c75486751e0e360c7608f0d040608b410c82291d9a3adc76285d50c023f2c76485f9008e0fdc27880ff1da61c8c30f82ad1d860b2437894930f5e21b230fc0470bf203fc769872307ee42748cc8e890c3e051451684151d9611cc5cf40ff808e17e41fb84f10c8a0abc7448ec3004a051407780ff0b6a1e1a7e5cec11db63aa4786822d1d9a086475b86011e0e360c02682291d8a080c014841307c23b4c41fc2b9055e3a24761814501de1dde03985b50eed0f8620985d50e460f843188e89108e0ab441f94ad1d853c3676d8ea90cea3c3476694db173d3c3676d8ea90cea3c347c9c2b90eb53c367838d831db63aa48458ec9082600a433a8e89173e1bbe8458ec90bbe505476984f321761fb443886f10dde1c8c36f8ec5054e3b0a783cec11db63aa401c86751d8e08ac2fb85f91da63b245cf8e03011602d40a0810f08a63a2477bc3e3006213cc5704ee9846a0a1a0aac05502aa020a759c225230137e607794d29be31fc43bd8072973f2e7c6f98df104c237e2756cea91d660984756487590ea3b6e13392469daf1b3c86f4ec780724e8a712c03b266d37d66fa8ea904ca3b1a6fac25f04b63ab26c4d4690c61350608d930c9a373b3412f8eec973f2e7c767825f1ddd2e7e13582631d8d2e6e7868f070e463ba2570cae102052e5e344874920252e467608edb04c23b5a5c5c16d18a12e0e11a808a96ef01b418484c50c4a0ebc3f087fd22b62dae6a090d296bf0d8ca9c495386f6254a407c1c52385122e3d188970f3e204c05f869109151e6e0d0835923090c56407879b06292c6e2af871506424d2256ec3092a1529ee9318085006a0642527d2670a71280638787c70a362e4c1fd81e70c31255e1f5877f26cd23be2b188ee92670ff4258848c92631a6c935492f8e8a1d82496c4b50d3643ec3b18569289923be19a816a915750dc9b9489f8a8e1c242b98567275121869f8919f0735044608894a490b70bf4410d13f075d20662c7918a8f07419c00b801d019d1d9e6768ceb0592333a38dc70916c914be3a392aa8a0f1c0c08d850723223e4c9884449a8a21a6c417880d22424aa4a474125809604940a443e5838216b20a1d29101ee051c0a4872302850dde2b1832f02d101ee03d8168834302f41c781a086973f3c2d142b7856e420c97d42b786ee54ca141c17d2152345a090c1210e0e14cc294810b16ee24bc49982b714f60dec1a58283173e1c4c3888505172e163c812935b105e2dac890819d02fa54ac05b8a0116be2e4442d86fd021e0cbc2e8895720850a0e0858b7706960a0c4c28b9723e228021a5c1210e0e14cc5cd834b02fa2dac8f28b9f10a202ac05b80bf171641a45c8434b869602dc5cd81210a66)) (q (ReplayFast.packedGroup 6 0x44844f588d9030625243a2836f280648443af89a1124a1c1c2ad894483071d2c0c1499b99ee25224bdc06d12070f4c6ea48ed912a43e49b740eb8f26258c075894910ce22dc4ce8b151336163c8c589a126b623643a2836f204a20bc890875f0e0e484449289450abe25ec827883322b61bf418b8b17060a23b448191332672267a58bc86721a622da58ac79312c603ac4a4836f0e8a219c45b83cb28b226841b1911e81d71e4c4b180eb19ed136626c8cde958f01b46b7486790ce26740e28b17124a2c5446c925d158d2c5e43391b713392c56433899d162706fc566c1310f05219e43389a1079633644cd858f0bfe2364002935b158f46844a449f381d632d2433c3cb19b2266c2c7853d13e6219c46c859924a2339465a83670e7e4f144924867879633644cd89f326d620bc84091210f26258c8cd90df124a32d4433899f0d26240a433d20d1a1a1b4c6a941838b32060c311479390ce1e4c4ce89f18b2a33da3c9cb130dce2b344cd8793116e2b1c49289f126ea2682589d15710cd2b3683a8866958f4d54433479390ce27c44d09491285e47c446c899d1336409441787931205219e56389251292219c4ce8017123a1494485925d11b1242e0e3941f088a419a433cac7124a25244f889a12706219c46c858f1336242c6534ac7958e22dc4a489f11342493c92688d8958f2b344ce894923e2266c4f889a10e124094563882e959b46dc92788d9038e22dc007801d002e4ec4066897b010a240c03680bd1ae52b1e890938f1205280606792e293e7263c263899e93e314144cd85cd003e173c194910d133a479c4f88925054a4e1446c81b922d527c637e87550afa479c4a4910d133a14144cd924f196a451446c88b70abe05d41c38123193625ea4f5c3eb120521d643a8eac93c31c544a2c599027a540a485c0650372236247ec5830afa14e242ec54524491fce0918f0c8e4f175c209861e872b06e40a64301808607920a6d5550e4e05341c9839506022d640908b2b16aa1fcc5ae814d121a242c3c747f38b1e219a3c7c3291d810c063c7830107260e5426387f3162e217458e47f38fe648445938b2d10bb4dac19486fd106a21948ba47f391262254432914926d62d5c3e3c3290dfa45d2180c78f0e4e0c048c08b5a8f1f1c9c1c9839506ce1c2442e87f30f1e2c6459483012422049c1818745112248ec8d4915b0f8e1b9c30d862717260b4456581e705220c9412291dd057d1e3e1c983670f1e2c9c945886da246406a3c7c70906ce163c3c7874527911fce393885d07261fcc4368b2890bb151c2a08b528fe70d9c945889522921c9c3f98ce916a51fce1b3928b112a452444888030e4e0e543f9936b07fe27b23f9c4c7098a2c644f68b41240e04c49368aca8e4f4ec41b389e10e4e1fcc0a68b43251622443e38803072a2c44387885d285e0f944f2853b024e0c0c814920705a21b9c56382910eb61d5419294430cca1a2242ec7f30e4e27840a6839506ce16ac5a18b1111fa23fc387928b1122200c3e3942f07ca2794291853b0aa216bc0938303240a40a49038b3f09960b4430d86e7158e139c354829114021d54192944324311fce393910d168a15641f2472790ba27840a6839506ce1c9c09084c50a7e1034836942f163a277c2d7928b0c4a01b444888030ffa25148fd8b1309962c52393c9e1029a4844448915b0e4e41b4a178acd16b91c9e4f092111122200c38787272462223c31989e10e8a21740a6906d0fe616bc2658b4b09f204ea393c9e12422224c432889110061c3c42e853f13d6189439386e70c4a1d6c26289f293d750bc83689f090bb55544f0814d072a2d5458b8ca310ba27aa651c70f242222444019231221a2d5a566d3e113dd27861c98395161a0534595891d0aba156c2ac89e1165a438c590414d829a07049d991ef0a4a21ca4e4c3fd07a6110c8749201091122b645689c900da2b1a456c06b00de27920a6c1b9072622b40a68b292aaa0e4c596886d964e1e3e2c78393072a2c349f880f7021e27840938303280e4574a0e414d829a1e3a3d0c7452512448ca0e478f915a0e4c0bb93f1283e00f43c7830113da0f0c19292c705522b2c3ad806b10824f1c6fe8db51b660cfc6ce478f8e8a4fc407b8177072a0d9caaa878f13be2c7458b85492512163c8c4478f8e8a1c3c3c789f113d6151c944858f2752223c25a84bd0c6627a44f38ec509ed1e3e43686e7258e0f0c14287a116ae1e3c56647a1824e1c3c3d0486d8eb61a1443685910b1e2d1a436c86716963b7c4368285159932166428b5187965162456c3291d511fce3548395163a2d4445683e51aba14ec2ac87f307fa2d1258acb1519462cf2642c5551909461e15a944503c945de8fa91769ba30c9c6e8518186520f0a8bec0b720cd45ae37e94770e6a3ae465d83c2a2bf0bec57351478e8a447a4dbc893102626da816c3e50a4a40b2431c12710c53e5e1ba812721a652ec3c64b6ba32e45c426c8551255922061d791e121a5218e036854d05f6140c0a7479586ea1f548e942978606049c3858375222e542c14b43e7887a10e41f388628cb701b431284c5230e21fc440865b0f2a2daa4c0c2051f2d14be37a852e83430d640d043218e2a0c844c0464b8e2a192c190873aa2731c2418495471ef9445e1849512a1ff0e441dd46d78e1e1b5a86fc953222d) (q (ReplayFast.packedGroup 6 0x4ce439a825503ca1b34702450981d6043428881bd0672173400f85bf12d622f4194892528ee1bf428488dd0c42265c2558731135a4e3499c927322ed1cc607585c90b8a1abc34886a309c24022310c0eb0b9200742e2868504aa1a8c4d684b70d2240247f28f8f08ea097c72145098e8a27d43c18509132e1a144d643c181d6172400e85c5002e0e54060869b0d5a033c10083c08a1302fc3a284b70c41115e06781b0878339c473a82c91cb90eee7788ed5067e3b8a162cd2f0e6108fe09883ba837b08fc0de83c1021e070c1998339003e173416282a502c652bc15d43c1847e070c1998339003e17340de82c5054a158c284853702621ce422b83a30781142611f81c322690eee00e8017140108fe0de8511021a03ac1e5896b096a1d14387838119b2259c29e90e4837b158c288810d067203ac00e8017037a25ac48b8cb513c2530446780cd0e8a52fc284807d12c106f62b18511067203ac2e4801d0b8a005c3fc83bb037a32d438a89e1261e033412a86ad11ce138c11f84b52875239e040864f213108fe6a78c8319ba1a4413c8b4e837b0d9c19980eb001e172400f801d0b8a005c49584b5047e04845c688c9037a04c41ca86a320a2033c3488944847f03ac25a83670666003c00f801d002e341448c841f119206f411f8cb087771fe428880eb001e007c00e8017077624ac25a88e71a0a06cc48c88c9070e107a473c0eb0a221fe41dd892b096a0ccc00785c9003e00742e280170242263c46481bd02621a8c828869109c63c023fcc3330ac6003c00b89290ff206cc47381350e2a4eac8b982f1010e0ac40b448e78b8a005c47381ff12c506ce00e8017037a04c406781b292c7144449580eb001e007c00e8017019a2324a3e80bf096a39cc72d8b2304164dea3fcc92906661444075800f003e007400b836712c624ac25a87f90a6e04c489288c9083e24623fcc92912c61444495836701d6003c00f801d002e1d144cd80871992135c48f8509119206f456645098b22110c25a8175017e0c549d285090ff1266e25a83330ac6003c00f801d002e05ac0de88c9083e2464324909892c70ccc2b1800f0b8a005c09a8715275645cc04381fd1d7a05a2494c5630a2203ac49489ad125612dc4f0896311ba0d9c24549298666158c075800f003e007400b892912c6048425b898f119206f409893010366018c05b869107ea4dea4c7d4791719258e19985c90b9a17142df81350e2a528417a49298666158c07585c5002e0d9c49481bd12c604d465a871522e607f417982af1891258e007801f003a005c09088c9096e2e32494c36701d6003c2e4801f003a171400b8929024212dc5c688c9072a1a8c067869101823942494c3330b8a005c09a8cb50e2a43f40fe82f3055a312234bc3cb28b2236a288d06b021a14448868696904b266c48f4697a406233a288c10d01d61a5c88688af079651644b3859302ea1d14288478382ea164c288c1230a211a5e0cd810d01d6007400b80cd0d2e44344b04697801e005c82280850d2e02fc886895f0eeb01b46bd46218f46225c3cf88130d220e1c310848c8d2f4434457410d821a1a5c2ad87750f0645144514783a0d61a5a3bac77524ba1e0a34bc697021a22f43ba878313e651d23bac697021a1dd490188bc8f071a5c46e810d28c6226a34bc8250f060f2c34b945911b640944179121125122de1b788b69253003c00f801d002e484466388c88d2f0db4075842b26b612cc4c7858f0d2d1e0e086882511360db43c1842a913351449b588b3094612cc66488c0904b043407583cb28b21dd445c874506de1e0c9b5882f2242516c450478381d612cc4c788c08eeb16641d28339196a45e234cc13d0f051a5e1e5945913490f1626d8cc88757156c8b8410d86de1d141d580eb079651641e288db021a2374812882f2242516c463410d8e8a003c00f801d002e45b446482fb06c604321e2c3cb28b20dbc3a280eb240651c41e288971076516c90888b70d2e1a6449589870abe278234cc3cb28b224a234bc3cb28b2480ca3880eb0d2e12b42d24697a40624221e2c77501d60f2ca2c836f0e8a258c4ce83c512fe4094417912128b623fa1e2c3cb28b203ac901947106de1d1438e83c5095a1694417883322421ff43b0945b0ebe22dc82786990d2e1c3444c806d07fa12b442e814f083617641828824933b1f9490192491211266e09393312421258e3ba87e507965164901947106de157c4f0896312560bec1d44963879651641b7874501d6258c4cd8895229240942d284b31349266e90888b70241258e2af83cb079a263c32485a5087620bc03191210ebe413c383814f05ee44924a2c4e325010eae075836d011a1e8c44b83ab116f1d14348876087570234840882f0a0a251445b9471075624a681285a5131e26921d5c9ad0dfa0c5c99c88f1060a0eaa45bd25d116e24a24a2c36d033603ac1d28339003a005c2ad80cd228a02fc1ce8e7c924b0f2ca2c89a291b3035c6e348b7a04a24aa433c06d13911e4e1e583cf08f1188e2ca817d0c4503ae075859510ce22dc3c988d9024624944d09255133524960758595133603ac2ad879311b249748a289248f2703ac3c9920313411e4e43388b70f26258c075899d124a0bec09389450a9e06ec0bb9118933b03ac00e8017027a06ec4a4c0cf20cd2516075879312c6) (ReplayFast.packedGroup 6 0x5340d583b31c0d071600b801d019e0ce4086941f0b92436c1e5924f021616640d192770b7e17140d28653002e003c04193f309c6007c2e682a5037203ac0d881c5096a3f0a0d2c10d064a493c19c801f0b9a0a9400e8017019e06e492780eb03620d9c0a681c5096a06920e2c3c112550696384889f1259068e08681b9003a005c3c1410d834606940758489056e068c08681a50aa615640e286992a160c248da889a838b154c0d181a50376071456e889a8aa70adc39881a3034a237434c81b715ba22f215bc1a501d60adc05f914c856f068c0d2800f003e007400b82b7119208fc56e88a2856f1cc42a981a3034a0bf43ca88df135a05dc0dd823f1182153c09382b722311e560d281a305fa1e5407547318346069407584b519b5154e07581a5021a068c2a983cb079e130466d918b094e163c94289928aa7068c0d28553021a112445e830901d61c242b6c76f1211154e0d1810d034a514c68288f1060e542a246c553229511261e5800f079a005c2ac850909b611220d1c10b034a068c4d780eb021a1f1c4d49025105e44843a2836f28b6243a0d1c10b01d6069408681a31186514c4d88b13215223820d1c1a5021604348cb80eb136212dc1b781a30faa23843ee81bb075e1a6417d8934821b047c086441d91ba02ac4cb411f82360f2c92b410d834a043408f841d0216194407585c90b8a15b44bf89a50c4a12322b6c1a5021a047c20e80eb0ada261c4c484b318fe4daa2b6c11f034a043420e8ac501d615b42c784ad18fe167a2b6c11f0216043432891310b9217144d680eb091b1a8c348900e883b042c07589af136226a4259936b105e448445b441989664dac41987fd10621f6c2c7854507fa110c1e98419235d047e08681a5083a15b439881bb021603ac4c683fd095e22dc34888911126456c409848d016e419c34c8b13023e24d446182fb21a51cc62b681bb01d61a64589836f28061a4444988650ff21cc445947f98d220c2489c8795123115b6085898909b326c4384854b01d60ff40dd869902420bf47cb8acd1181107608681a5021603ac20e88df13621226a01889521f227d220ec1a5021603ac20e898d11c20ff425788b70d22224c4099370883b0694075841d11a6500c348889310ca1cc220ec1a50b9204342e286a302161944075841d0c4a03ac00e8017019a3a1220ed4031126225440990f925c222cc40784a301d904360d2810d091210720dec4a507fa06f2244c00f002e518c04284d9021603ac2b6946307fa166c45a88c30962110ca0180ab1126226c40981bb23de1224292917c8adb042c075856d0f9a0c2440484a50ff120267e588d48ff30ff41e5806d037a37541e9947f11b51f361fe899911c212940de456d8a9a042c07581bb0d3247bc2d794230a4a128c83380b70ada266443389a88adb15341fe87cd091215b422188248f9b204c4499402883b04340d2810b131a166c20e88d3015613644bb441d821626340dd8699083a24623c1c52512911076672873f06c64472086c1a502160434033898c875304f40da410d821a03ac2568545034a042c2d2883b0fca492466d890e821b1074086411986d62d7a086c997021626bc07581a5023204343ee82b7a242500a086c0eb0962042c4d7801d002e2424067836b07520bf44958135021a4b8c46e410d82ea043415b4119896226bc45e830900da24241b580c101ce04641d7441d821626bc0758453094a13743c1841d0f9a104c3fc83cb003a005c0678e7e8f9b03ac08589af08a613742528783083a0f2c007801d002e1f340428909019e03046bb47cd894a0ff43e6854b079620443fe841b07a633644d147cd894a110c1fe8808883b1294221854b07fa1f3420e87fb101a202624487f9818224223e6c06300da22f405588dd036e40ea3c1c9af001e17142df80170cae23c4043862b00de375a224c083086d0696085897501d606944b584b518d620bc8908782834b1f3422488eb021625d41e585c50b7e06940dd88170b5a257c32b84d90aa218ac64090008f9b042c4ba80eb1012233a3e3c55329011e0e47d875d8e8a1c2434d875c8c4305d46a844498892069228bc551290106960758973096e042c4ba87450d224a6c44a9149034a31ac4b541a592e603ac08589750d221d1494d889310262194398895f112a43e425b87830a2e18840ba8387017e0692310c0eb021625d434887452536224c432873112be233c0dd85ab0c4225823c1d103091a258405f85ab0376233a398c6251419188625b92db2762257a224c10b12ea03ac22485091012257c1e5800f003a005c46781bb0b5a1364280855112c202d44578085190202bc563444992ea1c244b584b50e8a11244b084430c4111261e583cf098212d43a2895f0892159c310d0fb11f5112622488fa8a130f2c1e6855909b61f320dec17502464c82086c0a919a5042e086832901d6142425a81bd06720f2c085945928ee1bf428888b90cea1cd4460858f1132186ca4a410b821a0ca40758509096a0ce42a485a5105e20d4890894b10ca484408594770dfa144433a873525de237a085c511249e1f1c085410d8a1206f408688af0a9203ac25a83cb28b21bf44b3858f26d620144178833119e44843fe9211122e0c5c4f0855f12be01b442e861b0e6903c692780f08a230ca400785c9003a16fca3b86fd278e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c00e80cd0b36042c07583cb079a0a7426e855f0c9210ec03181a307660eec46643b3879651641d983bb991233da1d9c4b51286253c9b5883b0f0a02bc9a2429d8796516425a8cc9053a02fc73f8c8319ee250c4a783d312810b361e988fe853b0f2c46a88cd0d2e234c1e98d4719ed07fe07584b50b360f2c1e684e1053a02fc46a88df0d2e10649b581ff11a50a762cd84e1002e007406680eb096a042c2e485c519060a7435186911d050a7667b89588367043403b818302160a7407584b50366144449c41b38216250c2c880eb096a06cc4549015105e44841e59459129e166c166891313c2157c4a084dd2a850b3688d873f19c906ce08589430b3203ac2e6801f196a0a9448981b312721b5c47c41b38b3232d419983c103650a7607584b50b36042c1e583cd09c2256416683b3128207fe41a855f086a219430d91d0838b007400b81fe81db007400b83930372071203bc10d00ee03b420f807108ae03ac1dd88df0d2203ac25a859b11be121c1e583cf19b21af435d88db0c3619d49b5879308fe20ec27180a90f0a0a7484c43bb8776234c25a81a3118e1a6c499880d105e4dac34b441f802e007422b80cd01d6068c63a8cb501d6107c0d18017003a03342e285c90d5a4f9220fc1a3118e23dc25a838d128e107c34888ff077624320d1c0bf0345115e03b8449803a005c09881b7019e5212076c10d01da01dc07583cf09d6007400b8cef19ee033444d8071297d03b608680ed079e13ac677807683ff0e4c0e2c0cf27e903b600b801d019a03ac03b800f01da02140e2814f1f7a234a0e2c00f002e021403b801d019a03ac03888d300da068c6bd40ed80ee152407584b5077603b403888df19d21a4441781a307e903b62e480770b8a0eec3518017003a033407580ed029f52fc67b40ed91be1a446548cf680ef042c07584b500ee25641668941076620cc8ad80ed1152053c46681ff0389053e2a4855f07960f344f08913024e321c474864f0876018c0a4814f01ee0bec9f8893881db03ac085807712b212d41d9882f101a420407687d5119a0d9c92842cd8b3603ac25a840d09c6042c4ac80eb003a005c47c80cf281e4a0a03bc10b01d6003c2e4801d002e0eec4a08255089224e416688a9010a01b403b81b900021a146c54077821603ac00e8017019a233405f80771ae50b36075810b096a0f2c00e8017066608fc66c81c3019a23344a794bf017e107c2c78cb51c962b94166891288930eec4a084570a8a12d4282894f0b1e11244548563091223349288ce513c20d9c39f93c51225122622b882f017e067222bc4b507670f2c1d9444990761e145b180c111f10eee26b8cc887674daca2c894e83ff1a5447c414d94ba33da086c10d0b2a07fa086c14d021a23820ffc10b19ee256a0a6c0eb029a26ba0e2c123017e12d45b792f2829b15d434d890e821b042c0c1895a8217042c086814d038a26c40ff88e1076626bc1dd823f11850eee80d882f224248449278934876703ac085814d038a26c408681ff11c21a442e485c50d4650bc1f281c10ab219444c683cb001e005c77c8f05082602146c641ff821605340e289b1021a03ac0ff89af038e50bc9d888c3131a048c310890e83ff042c0a681c5136203ac2598387091507160a6810b01d604340ff83b3118607144d7854907960f3c1c392e1210220bc25c899919be1304251841f13190ece1e5942f135e33644d4858f0a7a20120ffc14d021607fc47041c5821a071c0a6810b01d607148cb93b30f9a263218ace451c8e09cc72842b7824613fa0a6c3b3062a0adc0a6810d015611241dd88bc8893003c00b8449038e4ecc04289771f7a22d21ddc14d076603ac38492e10f46225c97f89088767053407580050a8e3bc40ba83390b92007412a8ed5067a45ba18ac2b7029a0eec07583150966053482c8c6a862b0c540a682b70765110e06680bf1ca50eee92688c08767493445e4315821a05340e382b701d617242e286a31e161c24348951b11810ade15b814d0336043407585c9003a171400b80cd0d4602fc0e191651ca10ade086814d02ea066c075801d002e0e1c0668c67017e0e1c3a2942f03860f2c66c81750672172400e89a3056e265c12a86850002393a15bc0bf088612aca768314829b043407581ff029a50bc46e84b50796336446d942f11ba163c2a087450e124ea41c288c6829b07fc0a6810d021603ac15b889b0a9e0ecc46e84b50b4a20bc890875d118d0ece44d83cb0b8a16fc22481c70a2e4ecc65e88d311b62354192806d118a195c3158870856f226c086833901d6003c2e4801d0b8a005c142808304aa231446386ad00d6092c34d8dae83ff043400e81b9249e172419c8255003e173415283ba838b04340d2c017038a47ba0a6c10d002e05340e381a50b5a0716292890a834b237c085810d029a071c075800f003a005ca17889b2762234c3288625019a02140368d7903470304463414d81d6053446e88df0966068c46281a5113631ac18586270a8e20cc40187090e59069625983cb19b2236c9b5883510ca1a448dd41a3829a06940d1889a834b03ac0a688dd11be12cc086810b038639dc469865109c6189477e41a381d6053446e88df0e8a1a44436929a829b08fc08681b9003a005c22b85c90b3204340dc924f034a042c0e285c5002e07fc0d192770d46) (ReplayFast.packedGroup 6 0x23ec27c926888af01940a182cd09a223fc26689010796516448283d3035e24242cb800f002e229477d882f2242115c463848711ee32d4450808500da3752243c06507960f3c1e6870f06ea3fb43b181a728a9115e03283cf079a007400b819b12a6032ca2a42cd859a050c0d7890919be12f448042cd828606bc484845711f601942cb8cdf12021644166890f0a8e167c417912128060352166c14319be24041e59459199224141668ffc88af050c0d7890908ae12f41b9890088af3c0c0dc81a487bb01941b4c4d324e906be032814309a60f2c66f86b9232e2404482954511fd050e0328143079a0f3c2e485c50d4a126426788ff002e00741d580cb001e06bc450808500da06ec6c741af835e1dfc8908143002e00741d580cb00ca165c098855d2a061c1c9288ce506ce1cfc3af41af828601941e683cf0b92171435284990996240425183ab016e54520d1c4131bb1050e0a181b1121a24240d788ff034620ec3c283ab016e0e549288b63114106c600e801701960eaa0d7c143121a007400b81af121e0eac065855f1212131c1e583cd072a493c0dc81b124a223dc05b88a1203620cc41d915b0f0a321c07383dd11c506be0a18909121a131c63588331076200c3c283ab0796007400b80b70196039c1ca924f02ee06e40319251035e23dc9f990bd1141050e0a1844d11f1050e484890d098e0f2c22b890f02860da480d936b1142336448243698abe23ec1e583cd003a005c41d87e50f0a0eac05b80cb01ce278403188f706d210ec8fb864f11c5050e22b890f1212243426388ff034620ec3c28b51120a163c1d5801d002e02dc06580e702862d8c03188e3114204c40db88ee88af243448484c719b623ea226d43d00c9112636593ec88870dec89e405d8a6e0172215d4a9161d107e0148de888330db421543d78a9e45420e4c01d03910f160e0902c878306dc92d43bb889a491211dc23b0bc50ece2f0861e811300e404441a5879e06920c1c13f03050eae8d28064814f029c3394399a45201921b9cce300c90a8e0939168847f4bdc852412b99c604aa0ffc5072559072600d934e834b0f5c03241a38a8a484a0c1c0792221053e08d92de829b465449941439156459a086c74d0545042e1cd8395074503e602083f908ee4ff499b40eda6763efa075c6b30241033607580cd1e3a083479140eb9e1e3d041098f42819b08244c040c3897a12ec51440779de63b8476782cf1d7d0196085810d01f2030c076819b00ee03ac00e8017019a050c032896b000a053a032c00f003a1f2405a899700ca50120a1c00f003a114c05a8cf70492455c68b82b918c202fc25586d1190504361d2814d018503e62e485c50d4603e406180eb19ee4594654410b93e2030a07cc10b01861d2c07c8623135903e62e485c50d4603e2085c0ed000a01da07cc0c3034603aa061c10b01f2030c076807701d6254449c9463015622a44a18309208a3f2c4a040f980ee03b4002810c818703b403b810b028603e406180ed0336042c075801d002e0334a178941017e003c00b88a9010a1dd20a1c14312a105962ac891c81f303e4085807712a203b40a1c065021b03b40cd80eb003a005c22140f98216256403b871d123a071c2ac89410ca24f8a076c10b01f204340768951037605940868177021603b407c8951037601dc0ff88a9028624e41848ce50e7e24541b392891122200c2a787090e521b9c0ca91a90e3a003c00e93b10eb625049e3862509b1050e086810b01da03e40d2895081f3060c08640ed821a03e411f80770216050c07688a91282493ca088912828f1c2c0938822828703b403b810b0286051c942894e828f151c27c92708287050c27c810b129e4094419915b00ee22a42a39151249e244a0a1c6e70796123207cc10d03fe060c0858939115203ac03b80f90a8e0c240a185a1105e44840e441438a8e0f2c1e785690b22163c4a1894f229e1304373905b12b103e649c88a906122504256944f1066456c3fe880307fa151c03680f90836051c43d84f30286253a0ffc23f0219072638488f9038b1a6c1bc8762821b0714086810b119a03ac46e81c90946129c66f88d4839333dc68b8d530da234320e2c0eb11be172408588cd0b8a1a8c0d1c6910345043608589f11199030e2ac83cb001e0f3400b92cb0a12136c21b81c9010501de03b81c5021607fc466407786e601dc086855b0b52128c1d980eb018602fc00b81c5003a033403b810d07960e641d583c512be320474043b38186043403b81c501d60f2c00e8017294e03dca3188af019a02fc1cc83c5202e257a1ccc0eb0b9217144b986a30d223a1a1b9c10d221a01da0ffc9f100ed030e086807722da043403b80eb001e007c00e8017018607fc854896e853b12dc24541ff8756247c1e2891907fa4b0ca3188a2818701dc2ca810b0186035667b88f88187005c2e28201003a071406a8373074a03ac2e480c303fe0e6412a8e5b1cca09cc3568e7a83ff03ac0618373074a005c2e28201003a071406a80770b921ab41d08e7b1cb609cc31190651cc901de08680770216479c4a841c580ee042c0ff8951038a112445e41c5838a01dc0ff810b12a204340758f1f12561c3c17d856c83ff06ec836810c838b0434901807712d606e403b810b038a25420d9c3f51245068e6af8cf680ef01dc08681b303fe)) (q (ReplayFast.packedGroup 6 0x1dbc61384b50d322aa409e836f08c6419c2d28b47016e142c49848b38e8a22cc3b788b5170d22ce3a28c27116a22cc5c348b58d322aa488e912b18560f6451848b386de1d14231815b0d322aa409e8b471c2241f4615868b0d26157c38a8c29246616045cf48a18d26409a34cc699170e200461388b5146222845de88b32342001461548a1914230a44008c27098e106245ac8a118522004613837b0dd2315444a9185168d228634c8b871002309c4c98991232630ac4508005146246848da8bbd0ac2252c417815a8d3320046138993132218d49c18a311856158c91e8c29168e04b434c48b386461c542b1813505321bf415f82bd0e72044c2f688ab92aa0792452c175239920064528801185522963b78b8706f647ac3ee906b228228c2400c76f170e0bf440048a1861253845a3476f8ede2284554476f8ede228e9018c2a8edf46dc518876f1852445c5a3476f8e1246dc518830903762d1c9db876f183d22868b68c2b0f8246dc518489fa2360bec90f48998d362d1a440c305110121f6182806b075a44243f085190a1a488243dc36706de43bc5de4871814e050a436cb7b2ac908566e38f31042a3f82433ce331fc6217e1318f7890bb04f40d6482d9eba3c8412c8fa0904b0c9464f48239b6a09646ce48178a42148c30c480d9bd6359c0a28e1c90131d2c1af45b79f5616dc7134805879a0f3c24c80648ff3241c3fc8f2504c23c423fcc90704ce53923ebc74b16f51f3624c87c7a52e4d8424d479586524af23c1d3bb03c91dd612980a503291d7631c85d0894f164c253474d90822dec3ab471782524d6206fc71701be0e1453447318dfa4e9a1eac5631d861be41ea8ba68e5b0004773471781be2a22372c24f295602940d646d78a5614a417846bd82fa0d72359c6b3124e3aea359c6b31dca081475846b38412083475546a380da294a34ec4c71f9e406a34cc8ed20f1004e15d88cb0326004c38b4697a24641e234ac5c3216919ce42f86ba8cab2b2c1c78a5a8ca7030449846518932126c34580b7259e1d92198c331284e058a215c82f20410e261b891e28547456c151838381ee0f5a0c3c25326c209440c3858c86fb52a4215838306fa0e2453f4383870629c217cc61320fe0c1417c8a0280f70cac03d462782ee499c96a90dc8c4702b493f46218ac60cbc911461f8bbe00b41ef46138c26273c83f89dc8c27184c568830315e9184e17d907f15bd10f636486cb0879178e1bc837b14c5125624a84de8b3f17cc76384712136422c116843c8aeb16e4a65456d8de61b922a9c5ed045a19522a2c5ed045a194a2a0d39727a614f42a18a4686833f4c7e083411ef114de0ec84ed09d619a42f985d08437086c6c445178f9e1eca01dc4e90a4e14749588469007610f2288c039045e350a284d27d0c5d13fe15784f98b061d6226dc7d705251366295851d02d2063c0b544cfa82a065a260cc631d8d12e62ed82090c0218ba256c5e70d9a195220fc413083d124e28e9392892316140cb448b8da61cea244c489198a0984657448984ce09646704487991a0514629435399160514627434f8a3a450a175c605291620b434e42e985d20bac70682611c3d0bae13582631eb10ba67118f6104be3e9216dc2b90589056e81088a5180505662dc85bb0d49028e26184c7180d006e0d383b70742489c051801b076e0b6a00dc01b034e0edc0e5831f02b2122485f401b876e069c051801b039604d41cf817d244e12442cb858d0a3a122a00dc3b7050e069c1db801b045208640ad85230a4a0bcc1a7839e82b7006c11481a70146489c1db828b09a6072c09a815a85b3005c00e80ca82b7122c0e5401ba44e028c24983530036056c16c824305d20bac47e415b834e028c1db85230a4a169c0e5831f02b6121c1cf401b8146069ca8883b7244e014c256815f034e489c1db95110146014c2568157026a356c00d44ad8396133c04244a78a7e469a16dc4d305150b6616c82db11f9125e0ce882e8913069c1db83a1244e028c26981cb026a0e7c2488597050e0c7c00d817d0a3a148c243858c88af12fc2638c048147069c0d283b7244e0e7c1d084570912072c2d485210a461494a7c829905e6275c04b80a1014641cc24c94650c26086482f82bd0bde0b12243d511069e121a244c1a7076e0e841cf8299091112362cb8527092e1632244c1a7076e0e8422b8489026a122e087801baa2205a400d87e6891304d40d395110a46056c243c2f30036275a22bc3b7034e0e84189828686a7069c91383b706a21b4c364859706a60e7c2d4817d0a3a148424c8587089e2e2a1a9c1a7244e0edc1a886cf0da61b241a9951108ae161c2c4839f03962e643ec8c5088af069c1db81cb06a21b4c3649227178a025c5cc839e86a7111c7644351876e0a2a166ce951b6205147b9401b8022006c00e8097211d06be38a83a082870d4c1a840d5835e242403282cd01aa23ec22b890f0946165c67b8cdb11f1035606a814300ca0b3426888ff002e0e540dc817724a229ec6c7806d1141035622b890f035e24240328143059a133448085910b2e231c43e80d488af06bc484806502860b3426689010b22134447f83cb079e0f3400e801728b224141e99167106218cc0ef86e708ae032c25086c30eb5115e0d78909059a128c1e59459120a050c03284d111fe133448083d308ae) (q (ReplayFast.packedGroup 6 0xdb44508b2c86db05d41b647fb8f1a238c509478d81561c243c68123061243d23c6c8e314111ca64a289470246196c5f58bad12960e1c8e084bf0ff61e3414e850d0a2a2fccab78be100da410420d80f707a6315c5fc465b81562e3a1d8c94d076224b44e38a8b228e2b021d8c3b111ce24aa1d8c9530612153c38491b30cb60ec43948a810fba1b9cab791210eaa2a1439f92ae92a726e41b791ad2805044e5578113157523164628a86929b29fc1cf8a61070a3f4a4a4c39d14e2527c7e94947a07a2fa24a2ca170156288249ace7901b238ca06fc92701bd24ce12d8e3281bf3bc406f831a8edf518c3b7890e926326fc4e183d313791e9e2ed87a70f6124b64968a9906de2a2a496c37b070e2eaa495c39f1fa524a61cf837d1fa5249e0e38ef08e4b3f1c7988725042252646e3492383963bc2487c39f121d01de0008076923f000477749199c563ca412d8f6c922b11d4925491384f21d821e4c38d0791243e06f8fd2921b01b40358aec92170e141c58b6891d70e144754909a2662cba483c69b09560304a734905855e2022480cdb501ae39aa120c69104810c6617e831891ff1c2c17e906e91072d9487888d28fff0bf43ff95628e53220c39442f9874a0be23a7c6b50e9d0176295805c91f7083c6ff461f88be187a0e4c01103910eee26883ba90e706e443944258ac2109247cc40d1b0d23de2068f9888bb05f422e46f1841e1bc242dc32d129914c61bc885a825f14c409743db82820f6a0a3c54f028d16d610585b48e9f09e4661409f8b12027a141c74f05051fce25887f2912307d4176475d890a09f4175411d823a190653680c115690a7e14f925886c31a6c448415b86c2056c320875c863b0f341e7831c86db0db44e641f3827e07cc17948f1873a52a47e9489f86ea227a477c6cb1fbd23b683c90f115cd23ae34d89b728b523a624d8064894b14fc25289c89183230415e48e786de0dec54645798ac215e2471c37b2175237e37e8299246a45da46ac37906f629a2469c37907591926324855f18ed22de1bc88b69193017c17948c79fa2137a2b6c74b0e220a842b648c595020f4c54148c38d52034434d8e7a8ce712dc34887d50ce523068f482ba8c2b132c92f405f8a72185402f48b786de2ca245ac37906ea277a459c69306f241f2089c3d3154901ee089807a82bb057477844af834e32621c4d04717a6411c5da9047095e2f1a16ad3350192008214ac54f06120dc4093870b10c60ebc1c4906f0fba1f843e2880322b60b54a8290eb088207ac2eb82951bf11f0e28e8682852b0a543e148a38e8a41f2448c0c11265221e17e8ae683430e3c0d0487b826605aa400d54109c11e3e2c3858906b51a662c38754829b4bfc34d80c1029906860d0939c88cf0ee47e3431b9f560edc7e94227826a0c6c2b190390e2a43f423387370562089a280c5470a01143e4a5882f19d2143c28691c08a070e143d044b38bda17dc39c43f59e320e0e6998ab0863b12840324297910e1cd2120c4b307e9070618886fd23b607020adc245297a09020a4d093203502ee05d8be5052e2ef41b1815a817702ec55481b9029107061888715228a4e3437e94770e6a0ef417a855f1d723aca0a4c0bb15520524518813110e5052605d8aa9052e2ef49278b8707020524615928b1122456c1c193f08293264c4c8878e817702ec0e180bb02922e1c14b8bbd28de30ac3848851017a2d1a0a4c29724ba2ef205dc297177a0e1c0e08c2713262644518854925c202ec091879d1856456c2818b87063a1a640a480f70dfa51dc4a682c30eaa327c9ef469980d601b45808b1b1805140e0e08c27132626446438b01064a253214bc1c1184e20048f38c2b052e2f9434c8503155228c4887887b10b62e1a14bc8011326264414b8aa907263e549f84297a3ce30ac0e08c27052e4e0c87f8b86852f070461391e7185628c414b80ba8a07070461388010d322aa48878b8706ea152417d919f01ee140c87548019002228c9aa8be491471a6455491c710032d1c5c388a310022aa2451c38b0382309c0dc81b717ca28c42a482fb113e0ebc44cc569235520065c381c1184e1a645f281c30c6a28c23b7c1c31de114066749129075d0f960dd85ae852f0e3c5a341c183822aa44008be5052e4434615429783822aa44008be5052e30a48cb8c030a0228c4384806d024648b492a8b01177a0c94142915727321b9c9498b86852f0704554850114620a5c601806d098a255c5a3429783822aa4400816517c90706451850114620f9414b8c29232e300c0e08be50ede2e1c1e2c37510c507061f282971852465c601870903820f142d793b7177a128c60f83fd168e4bfc34d80c11f450f962808a3106120c0c5f28b87038244ba14bc7090a0228c432d8c030ab20f945f2876f052e2e1a280d42f17ca1a642808aa882b71a64554815b184e118e0dd8ef082b7056c5c3837508c6056c5c388b50ad21a6455485a10a9228c40db8ef082b722cc5de8699155205dc2cc813d0ede0e5c8e58c271132307c5a38379075a38443f1874b185645242468d230e2a43540ad48998d322aa43b78c27230628c42a491cb016e12d42d2882f11320fd2459c6991552264c4c8836f0e8a22cc60f88b5170e1dbc61384b519b630ac45b81b7146215242d2882f23261f5461448b79166307c3a288b5170e) (ReplayFast.packedGroup 6 0x6241f98fe308c717cc76343f388b6062411581571c660fcc2318fdf086210bc7f082631d8e3de42fb8705212e3f9c05d8f4709e63a6c1598fc70e6a08349378b0288c7098c7638f790b76432c06c8e7888b73eac71985131fc63cc469c8d3b04b63de4a2f8e7901b23f7c368846283133eac6e38e33005a037c2cd8d391a7614642ef85f3035218b4368868908b6199433390ab0eaa13840bd818902ee0ad415795411d36275c7e38fc11e8e05142da878701f9177e28c8dc71c66055c2068fe30bbe187c3f7884d04c63de484b8f470c5a19547f0820f0c02035c3178e790d624a5c7f246558da608b4144462d837a371a28ccdc71c6634e469d8f310a263f8c06e8fdf0da2096c7bc8463a57e2102214c40f07bd105e3038233106d055e7d584290a3238947ec84291c66118c28c86d11fbe105c3678fe10d8a037c20780d9096a39e4600945f02ae3de412d8f308a33118c2148e3301be166c7f185191fbe1b2c26e851302af08ac01c808b010e016402984a10b1206540ab81968a33105c06f80d9098639e4778801b16763f4c1c78379153606e45eb4463885238cc06f859b09ca3f7c20b80a2885338cc6e3842908c63f8c36881bc88c71abc6e380dd1fbe1b4c3658fe51fc2371c2318fd9213a144e1348f3088c719742ea845f0fea1fbc429867888b70664049c2b922c20652048c0930122118c7bc445981ba371a214cdc71c66037c2cd84e50379106e2f892dc882f116c22c8fe31c4a3f621f9c45b08be3f7c2148fd88777371c7988215040e179c7598f468717051408141e98596494a06fc1e901be0e2c7d5439382da026c719438b924e0a1a0dec0dd1fbd037e0f480df037a3eac69c8d3b1de211748cb86af28c634e469d801b1eca39e47bc838b1fc61b443fd8fde87170974798822b045a086484e8dc71fc23d1c81585d50ddd0c2e8468a8e85af08ac11688e6846f196c4de41e98616037c8e3830b01be07a40f5c3930372490c94f82a9233d07a60de830b07e62dd459a81eb0f222bc473c908303d2030416b8f4717de31f48e741eb966a2dd44b5896917ce07ac1c5870f120e2fbc11b9083036e4be498e423797ce2dd41c5870f120e2fbc4b58969143a02bc7d58e33046e08d49479339224a0eec38986f8846f371c03690c317b907ae59a8b7512d625a45fe870b03d6494409881b706ce241c5f783c1266a041443041eb97fa2dd43578a1d06063f1c7d58203046e088411a82291fc23d1c6e38f310bb607ac013806d27f10fce06f91e7037a0c2c06f83f3050e3eaa1f9c17d082e3f1c28c8131036e444c82883f31fb2106c17e8512882f1abc7d58203046a08a411b82211b8e3cc47f08f47009a009c2ed860121ee1e943d687af1056494c27d862d0c5e0dc420b93050ffd190606b8e328a3327fc52382fb1739118ea2f8e788617037c18581bc88372e243b58b80863700d40cb430b9f560c2c2318ef1003639e420d80bd08360c2c4918463063604d469c8d3b169202ac5ad81af0646158c98782991191106e1858ef108c6006c73c817d1a7234ec534874b1a2e55943628f7904f23f9218dc3a108c50c2e1428ef103860ee41db831b05ae3f1c882841b0a324eac32a838f138a0c2c55f4519871e1ca44e2441b81aa2b2c20d89ed05fe2c620dec1bd01bd118e7e9846311aa52da231c8d5152d106e5348b49015631e45ad41bd9a7234ec95f40df81be118c0de42d78ede022c6e3806b0f1906f67d580df0c820b5c0de88b70a3106f620d81bd249e2ea41c285199fa6069c77842d781be190420d81bd249e04f484181b50e8239e416b85190ff63f7c3658fe504f209f47bc8f4729ba088c46c8e328ff7036406d8e33251e371a28cc7fb01163f7c6e386cb01ae3f94719827907610b5e73c80c106ce0eb43ee91210a322f1ca018745271e30ec83e8707224a09f416b47419cf22f9c50e80c117de14645ee806d1256371a28cce79259a13448448fdf1ef2036406d82711c66371c9bf8f46883706f4927817716522cd41b787450e822cd44f683ad223e1f743f08b5b22421ff48ad87150ebe146428685150836449458d82f723da2b2a20dcb49168201b425d841b0a0a242a3b7c08b13b21dbc6e3490b96922d041e98b528f232dd459a949d0f222bc2473d02b1fc1190647380de837b06f432048e7837a0a2c7d5464187363f4c45b890b16690ec6a6e8f78837b06e477840df8762037c48789290c8206f41cf837b1fa5196e8938a2c837b465ca3181bd0642022c4738dc7142a01bc4e741bda32e518c4a281230cb62fac5d68be1037a12ec2698fde8c83518c32046a38d4626f403789b2928f26fc25d89bc8c83465c4a6839f1fa6530c4a384d30c81251e8cb85e309763f7a495c0af251e38ca320c0d11cf2415432083210116371c351c06b0d4519060688e7920aa19041848fc7128e03044958a62928f034473c9055153a24ae0368fab1706371a478c8f1017a52e2478ca93018229820decbeb17c206f45f948e7811624346e342d785ae3d1a450c31b1de11fee04580db1b8d1e360368af88edf01bc514472994b601ac6e38a5b14f229a4a5a87908a2730bc62083d318350ec63b780df12460ec43c6872922da0e742898fd28e531ca43c6d16d11e11ca68b6894887631dbc06f892307621ca43c687fb1142238c5ea48a18246)))) (q (q (ReplayFast.packedGroup 6 0x9bc16581ec80473eac01784531fca014401584631b8e008c7f080911e8e083c0628e3301ae39e4a2f929d083e3f6406fc471037903162fe8dc708a611d423b8fdf1fb240ac35a85d90a1218a2048cfab00a200ac2318dc70432327c71980dd02be3f7a011cfab00a200ac2318dc70be63f940178453196e08b471981e52116024401180431fb23a6c1e3810d1ef2074433080c51e8e4a74302804d01be1ec4a4d820b1f8e0ad41538fe71f8217840b040df83a20f1c3f5876907c603bc59b8fe6818b00ac0288fab196e38cc86781531cf100ae0288fe5005e3cc406f8fe1018a3d1c0158e7928be3de412d8e3308ea11dc0e78fdf1fb21fbc35a840f109a12e2015cf3101be3f840628f470412176c0288fe5005e522c3d887eb039e38cc01581cc839f176c229847508ee3f7c7ec8033085103167f280df1fc217f479885db00a23eac0178453018a3de412d8e3308ea11dc7ef8fd90d6a00cc20783df0fd21fbc414884d0e9e18bc73c81fd042903160288fab28be39e46998e3311b2088c062815f8da20a2206fcf3100a23f947d5802f08a61b3c06f8f47021a3de494e825b1c6611d423b8fdf1fb2057c6e382390511057e2f28033040e01342088de5290504367d5805128be39e40868e3302a71b3c69c8d3b01ae03646e38fdf1de208e421884ad051e022cab0815f02a618241dc91f2821b34cc02840df8bce1b3c69c8d3b219e08943068eb31cf252c403280df1ef2096c71984751fbe036c6e392e9226e4dfc09a8b4c81bf4344306822503ae179c334884f2942535437c810c818b03647ef40519fca3eac0178fe301be01447bc826304ba38cc7988d210eb501467f1865d08a60b7c11594af1d8e425c8458fe10b76174c2fb8f471fb217f48658fe7039e0f1c73c805104fa03140c4c20d1f8e0acc15381891d350316358865d018a520a16fcfe31a7234ec79882690725037e7f28fe30cba3eac01784531b8e09e41098f7903a2098c7198cb71fc217542fe86b105be3f6481580df005239241018217282a3f1c7f382a70dbe3f0216fccb71fc2422c23982191fbe3d1c20a86f08427371c1098e33084e34e469d83f284f33cc47f1825d1ef209a471982139a7634e410840df9b8e037c7ec41fd8446014c22294b129e106267e0816187c61b7c9ca415d80a6021a025c4310095053e82686a681bf40ac314927d03f103163d8883d0cf102568c889d480bb08b42a9854503ca422c206871d0dfa010c7ec8fe705ba3a6a025c6c7082d00be06f814f009600bc7d5805d1e6208ac64f405d9a7634e47d5802f006a02d404a8fe1013a025c0bd87d91ef201747ef80c50d8a023c2ba928720c503162ed8fdf1cf23f9435a84850cc209e481988591092031410182131bfa05747e340c58bfa0bac3178f47081a088c70140958d9e179c5cb405d9f5600bc01a80b5012e39e404e87d91ef2166c69c8d3b0da20254062805d09c23f8479795411fb252640198f470c021e9c842402f9a7234ec7d5802f007e327c65b85f3040608647f081a91fca01747ef86b51fca3d1c01f87d9016a3de494e80970cc239e424282ea80bb1b445cb80b4805f3cc402e8fe10bb608540178fdf1b8e3eac69c8d3b203a00340b08439008217c407c92a7080648620b0c4150b36023c20d84570d8a3f647f285fd0c5e211c3f584bd0c5101760c48faa805f3cc47d5859b0da201742708575214e371c0c48fe102c217bc7978fe70eaa3f642c39541012e02d401e8e9b005e4cf439341619a7234ec0b08688831334e469d8ed702c342ac0c58ef081471b0c976404b829e012c01a8fab014608ac69080b521163f9c7018dfd1fb210340a0810f1d3613cc1d9803115c1028e0518f30818b080c01a8d391a7602547f0821304123f1c7a3815526fe015c0b080872606108c16f853881473f8c01a87d9215902563698ed2811f12f4051404b829e037c6e3842d007e3eac65b8fe1011e080c1078217282a422c0f28f471f8e3f9c7ec85b9212e0a9c15983c70052210c7bc8fc11d3639e40e8809501de1c9c025939e811f371c2cd8fe30312103465b8fe10baa00fc3ec80b51ef2025c73c804b03fa3d1c30086ef04e2421435783e10f6a1edc7ec877d105618c404786b71fbd023e01f80b502f6023c2cd84e1090621540628005032507f601f80b5002208640f285b903f9062684e8fd9196e3f842ea803f0fb202d47bc80970cbe39e40c480db1fbd062627284dd0d5e1b2c0c484831fca21142fe82790b6510b60a78f311fc634e469d825d1ef2084604d816c82af036c73c405d9e62371c69c8d3b0406085410382110da63d1c7e384e109ca1834216805d0802055c29c41f98d6252320c4c6af0da61b2c7f08fe5082652320abc2df03f1053e0c48fd902ae17c40a7845b1d8e3eaa0a7cfab03123f6422489d5008e38cc6e3802302ae17c40f28d41043208a40a7444982ae38cc7988dc704b63de4a2f842781ae39e20abc1891fb2055c2138fab0bf23b1a213cfe30a2638ca0abcfe302ae3eaa0a7c11b029e3d1c7e382af1d361e1c2da8fc082af06247ec8e3302ae144c02389d503aa371c1e5840d01be166c69c8d3b07163f7c2138fe10baa190473c84491fca1ac41f98f790de23d1c02d811b211d0fce050816c87171164719414f89e2053c08d8fc707163a6a0c4cfab08b6) (ReplayFast.packedGroup 6 0x155414c83170dfa3144a8b9042844f070c113465ba192196c79c82611e35196e12c82671f19196625b84b117bd19560fa82468c8b098472a464184ca097c78d43419bea37bc1a045578aae292222dc45b13dd18be2d793b109bd18b68bd80f28aef1a5c6744269a4ba284a0fdc5690791023e0478268834307ec2bb81a08c432bac0c2426984d2306425d8c2c8c3f02ac4fc42a3871a0a8c8d146159ac2352c2798c928bd701e42f5460580ea21ea2f4c381070a2c62212c4250cb117962c8858f01750dfe509800513710ade1bf82b68bbf100c20384de88570fac2154557809e28d208ac549024624848854039998e1bf4310871101e6476ca578376806f00e401b82c280f7155c08a807b284916762ce924125cd176e37f82c2836717142e486a51009030606081b28bab076c8fa45d38d620a0210bcd711c5a085c71f41b3896a1a6c0d945b9a86e1db22d9c4ab068d105e4ff841685ff0c1417f442389de108a0fcc5d503f104fe09f922e8aab0c5c2aa441b88ee106a009d19f0025167e0a088f68aab45fc46f45538b3e27521b5c0011de50466125874506d61a4c899888f11261f4c3de8119050205bc999454b8d363a22221c37b088515168c4921088af0dbc22b4191822e0642221c7dd08864204890856b0ad2440228cc56b0ad204620c8c0b30321145e26184bd17ad0816125942b1eae081479d444980023c22019c033121a1122013d32f25fd0096012802688bf352c6ac845f18e10d1e05f83470efe5452289c6e7094d142638a813506460bca278c54b017e3c1a271cfcb22761fca270c36f114512e61fe84b10a9e048c05f8fcb0fe64a5439089fc829b1c240a64089845e022417943498e8a0d22256c0b5254e025c2959066890f05dc243801714f5121e0bb8a7b078e001c00a805302c1120e25f84c517ad0bfe0a0883905fe2de2240c0ab0175119e3a288ea88af0e1c22b42d5827a53e416a81ac88b31164524445b8d3628ea22cc9c7015628d222bc38514c10fbea01919d07dd114606e8de6889301bc50a443f9072184a219c1bb24ca16c2218c3eb0fba234a216c0011b1510a648d89dc842b145c186417f842a05fa213c47509c9108e0bc858c882f28741818b7482ff3f6c6e084131fa904de09b817e87ff0f341e788e8805719a401543e385660a6a1e3c011274109461c882508777025c95942df85be06620b4c52b02d1018e031861887271bcc8bd43419bea37ca175c0b1020a4c2216fc19702ee072a0aecf75288e38ba043c0551119012e01c804b0862138c043815d0e850b5e2aa855f21350a3e2438d1484f33db47e2825d1e5109a626284568447070c88a421b95ee01b44e94215842a3f5c20a8dbe842b103c2088dc2842736546e2825d1b4507f60fe8fdc8413006c0c942079cae097473141fd9eea097479641ed8e8e17a433541d1831619b40aa41cf86660f0a0e6c9011c3d06f60e5891e831316645274161a4ce419a0aac451005d054e30385ed0cad053e355866f21121dda086c88905e503f630a85212869037e29084a080c71484399405d834e072a028cd371a4e13cc6464033921a273a017c18b0b19009e0a280fc80473eac01180510d8a009c23185f31b8e01747f0802f0406083c0f28f47000e525a017cfab00a2009c2318dc7005e00cc71980df005e114c7d5802300a2009c2318dc70d8a17cc02e8fe1021a3d1c69d8d3901223de47ec841f04de2284145405d8c0e0172019c4631b8e114c23b8cb7193e3f647f0821904520b5c2ec80290c523d1c7e387e90fde1fc40268601087d009e0118fab00a21b140178d391a763cc401382030e4a00cc6e394991e8e08247f085e725d24174870843308621cbc7ef853902c23de4499803502a900ce79886630d8a018c103821507763d1c30390cf029d009e798805100463eac01780271b8e054c7ef81611ef224cc79884771fb2179401986c5051208e47f087ab039d0586028945f1a6624d20a9c051004600bc69c8d3b08ea38cca1880918cc600ae420874b030d009e79880231f560144017806302a63d1c0488fdf04263de401380dd1c65009e01386c508a611dc7ec85e508220f7c3f487af01b639e4778828b0056119a048c0631e62014401784751c6650c4028802f08ea38cca2f809082a7008c028866321ae3eaa048c8d91cf1014613c802f1f56008c7f180911fc201440a98dc704560584845848082c308ac365828882a700bc7d580231fc602447f080511c6606f40488fe1005e3eac0118fe300a238cc2138fab02a6008a028c5d508a6439c7bc81d10cbe01447988161040650548458fe71fb20f1c0e68dc729323d1c3008188839b080c8458fd9041e085c3148f471f8e1fa410d82b3054e1e5c74d8fc1068237e20b0c0511e6200fc8738f790baa05846e3949904563d1c8458fd9050e0a2435786cb1fbe103c3228e7920220ffca8f416180a23cc4229810d1e8e07347ef88fb02c2211c7e387eb045218a48458fd8839b439c7bc845308e63f6420f827102a639e20b0c04d0c0223ec20a815f908a21343d78779292601cc1648e9b055a3f020a9c6cb25f9043610c94651cf2036c477828881233eac01180911c663f8c0868f310bda08b442f866f0f0504367d580230122031671982691fc502467f18cb71e62014687390ac80570134778801b1fa6)) (q (ReplayFast.packedGroup 6 0x7b600781ec85d7003c175410d801e04320c4c00f03110586007816082b7003c0ad4297801e0a5a1eac00f07a9189e00786268c47003c3114647801e4562198c00f0661190e00792148c77003c3a9462f801e216a056c00f0159180e0079266825f003c09745e9801e34fa2f2c00f2325174600794408b9f003c3c445cd801e48722e4c00f21b9171600788888b7f003c31d45a3801e4ada2d0c00f216d167600786468abf003c9844515801e486225bc00f2479125e0078642820b003c082444d801e221211fc00f047d1076007908e87bb003c82943cd801e41821e5c00f205d0eae00785d08043003c010439990120e8a1b9c5630e710c7605880b306390d2e67c91fd19150c76007926720450c2e2f1830a83670864a6c40c3818628ca062c0c51e6238241358f38818b031413381b285b73bc416cceb504b23b520d9c2651c8106c665f8cc10b1906ae0d881ab095612d461641b1896e12fc2638c20835730e425e8c2281bf24740e380df0c5d06960008efe823f151c1bd871681e71b4416240778e964982032c1bb27dd01762a4915f1132227a00fc0f322ee4a340f2401d801e1d6c75c855b22c5005e00783271fe244548c7810f1ba2162c0bd8179006a004c19881e5193e475a007c11f00ee0194007801709a6069200bc0770361003e007844d00ee017400b88e1119e236c466881911b9005e007844d002e259c49c948712d5005e2268077003a005c00f895101cf0d8c471401f889a017424b84191152256c002831d0152502a00bc077002e06ca00ec4a30349005e2f2800f089a4d6c49c894f0b46437c417868b0dde0672007c44d00ee003c00f801d002e3284335800f0b9200742df80b50356039c34441ab801e16fc17486ab0d62079203bc077003a003c05a8017003e113465085c90b7e06ac34486c70b6d06ae41381b70372035400b801f089a00740078ca105be0b6c3ad40d582ee06ec0ca407780ca01dc26583e480ef0f2c03293ad00ba0d2c00b801f089a00740078ca100ee25444d69131130e13141b9895100ba26bc92780d50bd2428203bc3cb00ca4eb41a582d9002e007c226801d001e328402e85970b9217341e685c5073206e492782a504021a941d586030bfe159493b81ab00ed0f3e7c9865a87330f2c03293ad05b202a400b801f089a00740078ca1063a0dce06a828b26810d2e03285c90b8a1a94a58431d879601949d6844d00ba256c4a789590e12163c263834b0b3a02dc826837285b30f2c03293ad002e007c226801d001e3284a0f828b0b6d06ce02e841d135d039e03283cf079a0b6202ec065001e005c34b81b307321adc28a808501ce0c744c3896b00da0f7426686790f26201406a86c500b90f761cc851501ce0c744c3899709761adc0368697001e005c04283cb003a16fc492844d07a6373c8bf81e5016a173a02ec3791b0a01746db431d87ba0e62073c39900ca0f2c9d68505063a1adc2a485e50b4220ec3f280e7089a269c4a140e7863a1adc2a485e50b4220ec3c287e5105e44843788697001e005c1cc8515010a172400e84bd0abe25fc46d844d00da33944a7825501aa36c439f836f1226039a2afc6b70d2e003c00b83990a2a02141e5897b063a0e6428a89a706e5145603283cb0c910dce2268940863b1bc435b8549073206cc1e588cf28b20dcc06a896712c2113425e953119ca24e441788330e7e0e1489087fd063a1a2c3b285150e1e245c4f0855f219a257a18ec5492a6220ec3c28065079e0c745cf80b716c6257a378c6b70a920e640d9849706e62584a98882f21024b842268938892f15241bd86e918aa22543b0868b100a0c7425180b7092e169235bc3990d2e01941e58369117a1adc44d9459089a0dcc2f2935b11511bbe05b831c8d6f1a5c0d988af079651642269203117222a445e85b986de13ae29e858f06c6483a1ffc40f1b950e660d980650b920f342df83990d1213ac23a86030d160a2c34b81b3015249d41ff80b70b72113435b86ef12a11ade34b81b3015249d41ff80b70b72113435b89590ddf0d8c27046b7898e3eda2dcc8af12e61a744b544eb803a1134275800f002e007c65085b689d706cc145439983660e6414580650b2e003c1e784eb003e007400b82e919e63282264d29705d10e6628281b30d2e0194054901d07321e4c264844d00461adc1b188a912a225044a785b920491ade457897312d6257c2dc901a8943099c79342d9834a0b6435b84a08d8f1b4436288048d6f1b0c36582e88b9f00749ee86d10d5506ce1e580650b9e40749d6947708ea06ca358c2850361173e35b8017003e0074007844d194217342e785bf06521bf43ca86b1054a32ec2db46b18dfa0a6c19491db0f2a003c2df871503820edc45586b08d6f47940ca46b1889a00749ee469780ca165c65a85cd003e113415286968d57172400e825305891a9e7d58f6704c23eea34bc32f021e1bf415f45a38bca168a33cc065075613341ff466d9eb609847d8466b80ca06c426681a48cc30e741be8ed889ef11d42d444b38966297c1bd8b1e89670e3c1bc8a7e81eb03d408781c926322e620e9c6ff09660b0a092c5472771045607b8115024a21bc0e984f681f7092407d90428bb7078c2ed448f9cf2069c7e9435986b2123a329c4b506f203042b485670ca6145487d465f897a02ea2aac17d0e96) (q (ReplayFast.packedGroup 6 0x59612589ee829b07ac4e3802700e221a209dc17d01fa0a641af8d33024b1bf482140fd823e292407e8a1f004e166c2c780050aae4d6c5088cad1956455207eca49033603f40928459146a10ac4f74125995632b48aa812514ce284207eca4906f60e94384819b0396001422c81251efa1a2c07e8a3b038a27ba092c37b112e1f9491583ad14220494098c80b1a2d04961d283631422455c124828b05723c5208fc0170073141c52040178072374400b404f8072070c6e888690ac60ccc11381cf077e0e8c144941f009e1814175404f826221ca01cd463004600e402a814d009e04948ab8d1702ca2e64405812105fa151c09d86e7023e4d64aa48aac82cb04948ab8d1702762b042838b991016310c9c28120824b05340928bd5186216449ad85ff158104960928bc1280622542839149204a02ea092c5ff0b2224b40b28a8b097a04920b2c92d02c9013e5f4804f17fd053628385ff029a0adc5fb8a99290e2eaa15bc5ff029a24b41b18bd5151605960028afa829b17fc8ab8d1717324724373880b15322b04090854706ea23fa01cd1e7021e482c1978038802f070c0878017231a445409c828902f60cc209dc17d036e52941868826824f4a8c8ef86fb28b21d543ad80450e9211c41f4933681c7076c0ea810f065e0aea013c055038e44342ca942f0b5a059428e80f1004e292460e806d0b3e363c19283c7197a093c11582da804f01540e385af0b5a14942ca851d01e204ec0b2942f004e28445db8a8b015612e45e084cb1791009e02a910d038e212c2d785ad0a4a165428e80f10276128c29d942f024e009c22c8a41138e132c5338a3b111e224c1fe8633102654a42b380e282774fc4413887329ba11d41e7402780aa049c926806d038e16b42928165109650bc01388731cce2ab455c80af07a638dc9478dd4824f071c2d6852502ca50bc51587092a362a8c013887281e3455495f40e381c61b9c3ad9161032a064c23a80f7027628d2071c4a709ea28d407b8193122a0662013c595038e16b428e91550b5e132c29d852502ca212c88680e31582310c60e8c3d17aa03c481184e707fa049c38780270729038e2ca81c70b5a14748aa85af0996128c29d85250a4614840b2814d01e2209c811817720ce1c2418180a908ea11ac1ca834f016e4bf43ad844508c21d24373870100b6188c30c861b0e5621dc43f91210f02038c0368c0f25fe2eda0a6c595038e16b428e91550b5e132c0b28aa315662a2c0a68a6a829717349f840559356052c02a8c2d074a013c62282a38c5e51dc3ca8329092e15d476d41c1a9ba345c8ab85750b7a19a42f783aa833f3ae437e80cd8a2a1d5202ac14b033e0c9c0e089ab0386043c8c78ff1222a0bac8c0931b29fe015c02a857f00ea109410580cd1615067e0e0814b13560a8c5e9819f02ee06e4a0f819101620c743018627072a1b943548c3904961a6c7b1419f957a0a8c5e98a450296141c61f819f05ee0c941888b0b056e04820cfca45157a048c1518bd302ea07040a583bd06ce067c3cf87bd16b21d3412580bd160a3984345951101a252c460c92bb00da3672151ca450296479c0f59355188a2af409083b5054507060a589ab0382070c8c78ff105d601d414441c1948a0d945e981c116b21d34a1441c186ca2f4c0a581b9076e141c55e8c3f02ea048c27385430e8a0e1c970879d0f46225c1b6812103823114384851b0eca0fec3458b59067602f422394b10ca23064251806d0c410db61b28bd3029606e455e83b725c21e748ad83870a0e30fc2a183b913561104585862f188a2d643a6830317e90d9613f814b0e96479c62281eb02fa4d5455e8121071a005c52283b506060d941db87551a2e0d6c68c82b1218e09221b2cc9d22a9005e0e1801686772af45ac80bd071e230c61c42d186c60db20a5c33b02fa29743a5814b0242471c62888572ac9052e5fd8b5906e241d461f874b06720d9455e85ff148a0a542a182fb024e31148af86fd0fba1f8482187c522b61c3c168814b052203dc41f43658e9605f45ac8bfb03360d9462286fd18a2410c8608d33173229121b2d50117f50cee5fd8b5917a6092c1b1833b157a16640bb828b19e221b47ac433b97f62f4c1b188a516b10c361588d3310110bae05982ea8303060401042ef94562f7c60e87c115450a4e6738cf104b232ca10bc03d031a0bba105c6ab0bee079400494d929921bf415782b90d2e19bc5b382492a6e008c10b830d076e0a4c105825f1ed50c3670d825f1ea9085e35585f729b20ae433781c7004607940048b67049254dc37e945d042e4fc4163833f067616dc1db8f7a858f0dfc50742178d5617dca6482b90cde008c0f2800929b22d9c12495370dfa0abc34b8217076e0a4c163825f04150b1ea9b82cc85270e94186825f1b4235f46cf8da5058e0cec149430d9ad235946b58d631ada0cfc163829389b60d9210bc6b1101a097c35b420b874a37ec70c8ded1c5a38a41db8261028a0cfc71a8e41058e0a4c3cb87cb061a085c10590d11c151b1e6e38db104be35c235bcf57028a3a42358cd6704be3672355c75b0be6327c0f2804305351a966208bd11886143c55d469785660ad48c3803f053519e66fe80b48cdf06640c98c9f29b217dc90b40f58cde0eaa007c00f01e919ae00791528c93003ca09407b801e01ea16ac00f05a9) (ReplayFast.packedGroup 6 0x16a40968d450a3a061451b8709035e282442880b7017a0e3a0d7c5950e9605f419d8cf2830b02ac25d9543148504765b5859b046e0c844fb40d38a0e034c8cb946316d6166c6a2811d0902290a08ecb6b28c604749628184823b2daca31837b023a061651b8a2f0e1202fc1ac89e6823b16a4251859b01560f4c08e412d8c3e280a069c06f06f601aca318b6b0ab6192c4fd85b313f101be037853b0b52134c8cb946316d6141c285812d06f64304069853f01761dcc51c40d394461dcc512406f80d645fc096806f234620748cb838728c62dac2cd90c1046e0ff406980ab2a02279a069d1970b362daca318387046e28f41348a370d72455c2898a4280df01bc2b8856f079101be387851b234501ae069806b28c62dac2cd806f13a62274055818513b901be0359197070e518c5b5859b035e01bc4588185046d06be069837b00d6518c8cb808b1b9a363c6dd801b1af602f405f838f13d1034e0359463232e022c1c38b6b1366251c4de86a323fe376c36584d31bc6270434d89b480d7518c8cb808b070e2dac06986a300d6295452992350a0e0fc44818a5880d7518c1c3919701a61a8c1c981af01162dac035821b153612ac6ed86cb1bc61a6c531421b870e518c8cb80d30d46022c0358393035e12c42a58ddb0da61b446ef862b070e1d6c37e8a6c830b156c25b40d386f60e4c0d780bf030a42043ee80d3060a0eba069c37b072606bc8cb838728c62dac2cd821b0ab649d406984a3068e2bda10dc0bf06f6086c81f8afd20262c0a1cacdb10b2a1b1c12c92a7007e36621c9c38728c6465c1b483a516d6166c1438394835f518c8cb808b070e0e945b5859b035e0e4c143806a835f0e1c2ad83b524ea156c1c380d1232e048c1bd81af167a220456443b591ae12da1cac08b00d6086c6dd439394ae2c1c0558afe81a7153409184e307fa02fc38380d2835f0de41d280bd209639f473782f7035e122a08ec3871ffa3fb477d84d3244e0474740438f89a6203c1b48b6b276e4a8c2d485210936161c34c87570dce19d41c78b4b206a279a1c7d2b9168a2d5c0578d24871b1bdc1d5406b80d636ea1c5c3eb16890e1e03280d5007a06ec5b585ad0a4a554a1c0c1c902190dfe5ec806d14310dce08f86ac86e3208c6c942ff887e0be417f861286db339c67882611a050bfe17f8a2086b30e3c34d83590ec50d96030802086c311f49b082c4868b094c628433b85320cea13cc279068a3c4c1338f70868b09641308f2a867716042ca835f1eca1e3a19accb319e2099c681425d8912339c698825d19710cce844802e83bf4d848438bc481af035c0ef8dda863b0c74194c0a109a61654193d36102da149c3e6431d89a64d840f5d3af0935077e0f58d7481af035c0ef431ba4c60c6c0424117822e0424010421b8d46086c0558428862b2bb425d8aee86230e2c7ef430d880e0c0e31c92c085d74ebc24f42b7812e016c01040fd805203f2151ccff1a0216320b4c51d02d103d630380f484b70a647cd4251862a09c413e8ed0844f0cd41b94205817612f42558c3283d703646b340d781b6035a0efc4511cd9073e25e8a64838b131c2618aa283231d2c35e40d79cda035c71041658cda3e7a09dc6bf1eee169208fc63926a503f62ec840f0bfa4bd2070c5f303aa062c85594330a2a431a064cf811c6e096c79940399036077a013c17d0ba1007e0648d170cea455c3738039004e271c0708a2b003e28d495c8a49068a2904234859307a6129c6a58d4d103e33cc40384bb25a1007e0708a2b0192455c3738039003e287c01389c706f601c402a92a523ce290452480fd0a7e23fc09040e1819200e401389c701c201c4822805481c3032401c8027138e28d495c91e7149103265088027138e49744a58121105e047c07e902522da015201cc0c901c2032451a8027138e01542c8935b14221d2ca02813b02420b4c29e803881c3166c836802708b1032601389c70192165c22380e1114e1474290855b19e641a45248a11016e4e22070c0c900aa047c01389c7003e287c2c790df204a4d6c345882f142206740be874b016e23d2064c027138e007c50f8a3b01922f3c02a40c9947616ac515906d004e271c00f8a1f149203f42788120804f007c50f8177004e28440648055241206ec090870f13de1d2c07085ab1456053451d8361232a07120a6c7c3114d03860138a11019201540dd874b00ca035401e85990959032600f8a1f004e28440bb89ef06f2194c51d874b238e0484387853114920a2c1a28a410b1e4094092882f106219d489087db0ec6446c3458573019228d4a108a6e81931a0c47a84af19e9009e00f8a1f0192009c51a836f01c24082064c027146a007c50f836f067205dc45f80550376019406a85cd007a27bc1cd813d035a025c0648a490e12241c3138a3a8193480c02a40278672007c50f88bf004e01540dd806501aa00f4058836302c252ac14581651eb1009e01c801f0b72287a00fc027029a064400f8a11039e048490888930f7a0e0452480c92706271a0e7c14d0322007c92780fd138d007e50888bf072651dc37e8795065218bc33f8687033e476c304820b13b6007c30682f504a227bc1448204832322fc1518190829b05348f38191804e166c1d28556819322fc0dc8177283e4fbc0c8831d016204240b08021072a02dc064845b26bd))))) (q (q (q (ReplayFast.packedGroup 6 0x8c06f820b0c81037e1db800b00460ee40dc80df055e385a06fc25f1c2e118c15c821905da4f6c1f88e931ede36947b480258b6a1e1c01240cd8416385a04acc710055020e6658ccd0b190066192820a8017020c0058019004600f43ec83b9104a0b62041c00b00320ee48cf8257104a0b6a00ccd3300162094558400b8016175400c8575010617cc06640838706020c1db8019001645840c9803d25a617542ba87550a2a17cc19d8d3302b2037a041c00b003215d43aa83bf0b0615f40c780e1058500666998019038e4c4a00ccc4b0016455c3aa8747033e0064161862d057a063c01e810f07860efc69a80830d9e1b4417080232a9a0eec5cd838f04d21acc20a8afc8033002c3aa87470afa160c2ea805922ae312c01f8d4113aa327c05a8285287234d431c80190386063c15f82a505c60b840358245010a00ee232842f1f6e03b4102400b8bde1d4400583c3197a070c0dc818b1896003469981af0cf6070436186c10076074428f852d189a00fc04a8c9f0c4610d4042811e80771b04361800d1896147429384ed00760a4c21a844d007e327c042837283a307042f7875100160f0c00681d10dea11320e0c00b077a34cc1e181b9031600342f78751197a06bc13f81c1254e00fc55841c18cf617bc2968c4d055e327c0e0862284ff149c27682930c860abc64f81c186060e620d7cc4b25da1a2419d81af28f64b4c2cb803f052616320d7c33b10020f5405cccfb19fa42aa005c7510bde06a40d781c7076e06e40c5800d00161a2419d81c1186a02e401f82af04fe0fbc95386d727b502e619d84250b1a017e1d08d38801706bc0068c4b031e070c2f781a90ea219ec14286cf0da24e1c91c8023001602d400c954d00bd002e9c3818f0016010421c805f876e0644142820b0386071c31186fd2322312415d88cb0e32159405c82e700be0e866738259199502e638c80b90c3106be2f781a90ea20efc699827f08524fc40c9858507423b5c3448d350da2312c953820b264e30dc15b80350082008c21c8269115a0aec0d782e11d6e096475343a18852064c2c4858527e209fc69985ef03521d4433d8c4b254e4c9c1d080df81be20041ea83ba88530ae401e827f1a661d449538393872634e2212c5970afe15ec2ca81ab069a34ac0d8825919b90e3e1c78eec880f10dc11c8434847f14bc11f431d863a38aa014c4130c5200a46f843fb9bba370c1308daa87e33d1412f8f3c842b0b2c10a818480c30f743bd806081fb1ad407e43efa5a64a9c1ea88011a790fae0008e8a87d30654a02817b049d0f5625181ab2092023a1e4c51d0a4e10d21e2c3a103c90eee7658eeb04b23aba1d0c043007e06621b2c52b0a4e13bc1b240618a42149403042079cb2081c13383a083fb07f41dd826104ce3c5a1ddcf8504b23cd21dacd9104c2365a1d0c6451cb10e5671c825f1f090e4e6738259192d0c062f98300871f346c7668df704b2327c758436986d238541358f8886d3098412f8e3c868f3c4c70782651ed90d162e680648677199c34c85ef0d1105660ac92ec82874d840a1830c81e703cc7d4432d869e16a2190c2611c810c7670782591c010c369b08b7b21b2093a13dc27b1f1d0c1600c800b01690ade01a803d02c50a5e15893e885071f5c3ab42699b0609646c042519a2e53745d1423581421b9c0a8904284370c8c09640598eaa01643ad420d86ea0ebc3ee87e3224245249ea911a83d33bc478482671d6904b62b183d51d8616ec2e3812c83cf0dec8f587dd23ed076e0c9952f0329075e4058124835f079c12840638e26018a0cfc5d5052d052e0a5941e830b08340f4416783ae0ada07ac1d901e9044e19685da819300fc1dd40bd83b61b841d540a78dfa1d6c39885d5033d012e119804a80df175465d406b8d420c3202cc7470c8500568cb838728c601bc00a89bd0a0e2a7c2a1805922ae1b9c8f38aa50e120c24837836706ea4d5c539405980de465ca318387002a26f40358a8122fe2b7455240158a0e01bca318b6b070e465c00a8947137e35144988ffd09a6270402c874b1372119c4da40598eae1b447da401580de01ac8cb838728c60e945b5859500da45fc2838d45002a1d5c3aa86e700b202f46e38c5b072a33cc18e80a6817b05f43ab867b078e0d1202cc1131a9637547da9237251e118c0644015a32e2dac035806d017a141c6a2806f22fe0e1ca31858b0e8e1d2c0b380151b8e37541b188c4802b0f1c18d928f2a6e005402c85b70c861b1418141678e921d2c2c585870b06351403694630b2a1d6c37381131baa3bec18d801500b2014c0b385a7206e1c6405641679ffa126c25884bb154d044e08988c50e120fba096c64301a714543ab40bd8a0e2dac1c3806f078a29d4035917f14fa0c2403691971a8a29dc1e98dd51f9a08d47da406f80d645fc07380bd01a601bc1bd8b6b0b2a1f04096874b1a2e1b4433d8d0b1dbe3ecc0aa88710b6d04b65e585b3178502f6069806f06f6465c5b5859b254649d46a2811d02ce02f208ec5a90a3a16bc5b585950e9605f48ab8cf30506029c0aa941a81a701bc0919197070e0e945b5859b09a60c741b486b90b52351428e82d1017a06440d783a0817b02f45dc80ab175d02f603680bd178655145e840bd82460deca7d8a0a80df01bc0359197070e518c5b5859b023a034c26983690d72) (ReplayFast.packedGroup 6 0x394c06c8dfa826b3cdc1328e3a823f3fdc1308f7a820734e466582671ab104067f18fe11fb23d1c1f08dc6812709e49e3809281ff345c12740938126246207ad04301e30ae41244001834a000421680db1c9d03be28b8c46815f211c3f580af0c51037e2ef8618819b317c6788265196502ee0bb88270b9a064a037ccab195a03c2028c56306461c540e9813506ee0a6412d8509043a5322021c6fd0baa18ba018cd0b005b14ac28e80ef0062010c01681c302d500b6018851d09d200b448e80ef0b0a160c2948051076e06e405d819705720ab4637873700de03346ab86a4819b00c42c28197050a0c0462e80de817700c4294805109d200b40dc851d123a010c0778cb7031e1cec0cf80cc80a3161407f8192808700c4001822b01161614111403189d2000c84d80bb007e00c41158d211c06022c05a8141021e114c6a58c931dee3582018c0bb01de136401684e9017600c465b803f015201440778003213607542c085290a5614740c7804301ea09846739097013633541b28479016e006c25180e505ea0a2c3c08b6b0e7620d42a085a51a3e105c62040f5817600c40c78cb700a200b407784e90006426c6a48d1d1aaa31646488413028a289a021c02d01de13a4001909b1a4e314c1478d2d0826289a018c051008600c205dc05109d2000c84d802d09d2160423f845f0175014601684e90006426c2c0852705161b1424986d10932047c23d84e9017608140578c68805b03bc028846301fe05a42f9858509da13bc294852b0a3a04040818cb7036603d46738159001613dc39d8d39032606e41db82f5054a00b40cfcc931a3e051462d402d805a0b1a0acc10300a2047e2f981b3196e075414584ed0a4e14a436286190c85040e07f8490820303fc02884630be607542c285830a4e14a40c98197007e32dc0d981030c3214dc1af82af0201040e2c2858321ce06a41ae80b100360d92080c0ff09d2000c84d861481ff160c15c875480a313fc02840df81be339a028c043092203bc0ea85850b0600fc028804301fe0d7c1ad9097013608241b24051808603d46738cb701de13a4001909b01fe05a40808d491a3a32446888d5518b2104c0a28051067e281a080c26100a103fe69082be81eb00fc0ea90970136436ca5585bb1d8e0d92028ccb701de13a4001909b0a5214ac68a80511a4e343c69685f7282a34840d98edd18a60a3c1798cd108260b244fb40ef84521614159819307720a1a06fc1031a62098c632400381de03d400182b521160404157822d01be340a07ac0ef0006011c27489d503aa0ae407f40ef800603bc07a8231211503d6001804701de13a44ea81d521160acc07a41018a4e13a428e80030aa6422c080863d0a6d03be00184e901de13b44ea81d50b06422c31e866a820313a4673836d07f2047a077c0ef055a000c02384e913aa075407fd08b01eb1614277851d032e072423985eb004103be001858309d2149c28e80ef0aa61d62077c00301de422c101840d09d234246768ceb1a061b7c1fc811f19ce14dc2fd863d19fe1c8c2eb86310f7e1bb2077c58301d719d43ac40df8006422c33a804709d227542fc81d509da13bc294851d06da037c62f8473013633ec01081f30bd6193410f80f50ece03ac683402d867e344a001c003055a0ae415985270a3a00b4037843b08c603ba037c5ed00dd03be0018043857213e2016c043000600b4180804b81be317a016c5290a3a012c29384350876010c08f8ce7005a078c10e8c5f01be03bc29b40df99e209ac681404b8086047c6738003057200b42c185270a3a52bc21b80df0eb1010e016804b008633541b640438006010c01685270a3a32dc21d822b021e19e2025c0030a4e1474180804b045a118c21d404b8006063c76f4003805a16142c185270a5214ac28e80030bee0abc15a80ff0876415c0808491009632dca6c8ce706be0db46768ceb043e193c0058353067e0bcc50983191409040e130825f18d9040600180ff0a3a149c21d858519e208b426740ff80060abc07f846319d633c415a85f7005a07542c285270a5214ac28e94c9295e087421a8ccf05e61d9c0518d070c3214dc1e68ce7067e09cc58640ff800617dc7638cf11a060db4135804b18bd03be051861881bf1b34a2440318b0a064a001c03100063422018c4910b06149c28e8cb7098210ea001c491009600b4206834b191633e41d980310fd21fb43d7878b1916339c01f836d25a6327c63d82030206040400180ef19d60a9c6768353295e087467f8ccf0c0209c40f7404b99aa00b62c2802d032e037c2c184750ead00b615c85830eb20ab415982b901be075427685270a3a17cc23a8301005a10ec2ce806f0cd2047c673402d85720acc06f8475055a135426b8453081a012c2318c5f19f234246768ceb19fe178401686df0e4603fc1ef411f98be097c67840df8a4e147421b94af0869024e18e825f068d002e06f80930cd2002c08f83b70ee9047e049884102fa002c124829722ad037e04981d90016037c0a880110012107415c91571081037e0058f188127002c04985b6819b28fc4e180051485024e00580cd0332024c0058341019b037c00583b7077206e40c8811f0cca03343aa8e17055e086417693db1c69047e005811e819b002c06640df8016037c3aa8749023f385c2f9820b050a1a2206fc3b70322)) (q (ReplayFast.packedGroup 6 0xa600c80f122ad008e009800a803300a40a580190416010c1e181c30a0e0ef41b381b90046087c005802f00aa007c09f8b3315722b042c787a0805f008c0c18d0d001602c423a846f08ee141c0a58019077a0f0c0dc81c31f6e131c685802f01662f345ca925d156d00be0c78d0b01da1d4401741838b6e2104011414b829600a4558414b8046095c78c8029804621040118029001504fe00f8b331515008e01180c9827e1a9a011c75b24961d5c3808283005204341e78193076e0ee400685150296082c15788910046032408f414b8506196a09fc75b24965374a398250827751cc3ac410d84d2219a085cf8704be38ea07ed15702fa2412064c36702964f6a04fc515013e1bd43aa40b384160784021850703aa078c297809f03ea1c6405987550afa170409c8021021a102c156935d0536159423a81ec8167075415c82af0701027e28a83cb0ead00a6009820b050a08ac10c822d013e0edc05980291ef600641058203074a3dcc7c58f3f1b621804165804d019207c2014c7950416008c00c81d504be0984014833d01fa2ca45968b2b0a8e131c09d8f5f0c4a1a2ca588b2081fb09dc13a826f1ea63d4472f8e0b0d2a025c1e5814b0196183c85193da8053114c6e68ff51e923fdc71a804d08ea11dc21c825b1fda107c014824b04e22ed434e8bb68167027c1db8013041608b43ca82850046086411584530d5202cc12f826101fa37347fc8ff51e923fdc71a827308ee107c7f640fd8d520cf407e827704de3d4a07ecb29165a2c9459584b50d223d7a059c0190416080c1d280b31ee63e2c79f8db11ef613ec165804d01931ecc10a87cf059a0c3c15c87231f2102ce3548f7b04f63cfa04fc013041608b410c822b050a078400c820303aa077422983bf06ce027c1d1810b186e507c15c80a901621d6c31381610cea11d423b80b7087202cc13687b90f760a047c58db11f0203f47c340b38d52092c1c48f4d04e6402204fc1e103aa14bc09f81c903324cfc0c980b30b8a0abc92580c9013e0bcc30783ca827f14bc0f081e303aa0ae415681a503e618ea059c1d503924cfc2af82af027e14cc08640138cb60b9c70b8013031e0aec161818b016602c41718c490cfe11bc3a890c708460a4c15583b70519004e17682e71c2e02cc05882e318920f0c28388750d0a19fc34384750512010c0c1858522c206340bc86f512ca004c2af86230662171438c840b0a7215940f6c59d00f255320c1c2e705c621d434283c31c2e0a2423784750d0e19fc15582ed016602c462482f50326042402183bf0e8e1d442ea82bd0c5a060c31185c924e607dc3f3877b03da090a17ac393218d0bb670b82e3038e098c43a42e785c60b6c1dc8ab08557455c3a5817d05550b9622594b2847f1aa440b4183862604e411f85070eaa175416182bd0c4600842e2810f05ca060c205856511f90b8e164828b15610b86164828b0ff10b26342865a858f166466b42ab8d7a20241c883b7056230da146c6e1054a1c04155823e84d70d9c1ab837c8053083c014426585fe36f2072c0e50efe1e0489088350ebe14342d240a5a0620a3430482f2812b0bec476409184323a3c1158d7f045a3a8c0488e951d36098412f8ea51bda1b142f992ed08a611dc74f841f04de3a741a88e8c812332546498e9b21ce37b413580911d49020e70b8151014a21049b0874b01060994639809485833edc7da84111b750ad67db8fb5081e3ee2159cbe317d62a445eb84b9142d0a9e1e3808b04564a3c0b682c484cf518c00f423984520a1a104c02f06aa082210bd09d13aa099c85c41b185723c6415c838283571b0c47984dc82ab2a045dc8985140d029e05386fd07c5038633f800b0cf60a2c0aa8ede817305540c98665017219fc00586690cf60d34070821682ab02e433f800b0cd219ec0c5834d21560386070828b0525038629386630192000c46340b98cfe199c331867b0cca17040aa8595054e06ac0d8818b01c2000c016907b017106c601f85950b62147495341ab83561994331866702aa0a9c33f867b20f615642d441ab82aa06ac0c585ae8357199c3348665036224dc3d490aa82ab199c33182b3264619fc00586690cca297494283f90356062c0aa834f0a4e000c1498435086e08e4a6241ab8cce198c15993230cfe19a433d86650b96312c0d58ca5077600fc1ee42b38cca19ec33f800b0566297404782b5007e161495342b5a15600b405c42b38cfe19ec334808f04b10a9e24e8499091a14840c585b084b33cdc7ef82591f0d070616082c30dc6070214bc03d01690a3e13f865b03d3026c83293610206185c01781e884ff0b148218b7b0eb109e62c2817d061909a61348f8d04d63862134c25f0641099e291932484c7002c23a85ae82bb05741ca826b04c2384a12dc25b1bb63fa42098fee84b7096c6e484151fd5096e20883fe83e71c640f941a587ba069408b424f810a035a124cd33032109166d382631add08c645a81d2844722dc59a83851751087e342800a83f72dc42b581fa84270e7c525420981364224338802e840b062c1ad833283df2ce41c28bac83a7278c1c28a0483a3165464741c186260a920d9c457096506be32c8bf1098a2f620d2c0b10329067e27484cd088e0fb4a2b85a280670054019416b807e4b4a0aad0ab218e05520acc213076a099c12c8dac81b3) (q (ReplayFast.packedGroup 6 0x2e6202bd083018e050a002c00b00ae003c0a58083000a0dec77a812b23420e7a041c54719d220bc890871b14c5015e0a5812b001e005c055805715020dbc3d0858f23e22a7a02bc12b002e02ac0a5800f00160dec0949383000a151c52e810f281644542c2817902f605544b282b702c64c6c9e38021242e01d43739359060e021c02b82130105055617b80de829717fc095c00b00ce1c74007812b0396055405581d10296261400f8d17280a131c2138f02829702ac655800f038a3c0c8aa84e48257019c007812b029605a650391171641050e05b81428297471c2a3814b13ee0bf4106414b8612445c58883750a0104ae0a5800f140e0c240958b20829702ac0078547002e455c00f86e706124d6409483791685050e120808c82272a7c5bf81fb2392197a082c0ab23ce010a055c71d022617fc8e380ab05fa0c244fb40ab801e1c7408985ff238e04144fb80ab162104162a3820c81570de405540c7a1060f04a5280c7020904ae1bc88208227002c021800f02fa044c3a581430396178c531913f10f214c43298a5314e6023418f812b021e2e6462882990ee1050e0be85e3015644544de41138086003c005800502fa1d2ca0281130dce555c8214113800a467c07b898502fa21bc88a9075144d02ae18488208087003c0218aa5179e0234055838b105d02ae0be898b204a408460b85cf181102268e38b8480a312d4046404380a2010c8e385ff170a0bec516405186f22d12021c00f02fa2d1432983af011a1f8c095914920423022007c00b17ba010c5da8051001e2a82028c00b00862ed40558b8117ba0e5c8e5805118360224514854f061206445a0870906f208d483740ab8016014460d8bdd011228a41848b412a26002c5a0805118362f740448a2900860a52044c5ff1542002c5ee8043001e2ed2028c04323ce2ed2021c00b0086014460d8bdd07b2039c55040518016010c5ee9403112a43e42ff8aa1265a2d02021c00b17ba28a40218add1835010e51480511702010c5a0405180162f743a2889e8087002c5ee808900a2010c4138aa08113002c5ee833904960d8c1d840518016072c09e8bdd0a0a304c9e583170e2a28a43a2836f2492092c1b187dd0fbe21f43e8863315f20d0c28c829105e20bcc4608089034e08640e64043801e2ed4514812305a1003e00780431835003e0078a29028643040eb8b8080871f04514800f80a2306c0558c050e96003c57c9071060e01540218454801f02ac602874b1306003c384810f02fa0cac03a81690d06023405f8359168101460878b9902fa260c0288b8103ce2be408986fd0ada049405c802e8287002c0a0819b0396501209fc00b0515023609f8c0d28c628940a18c1124062a7404691e71761050e005813f181a518c5128143153a2f64a8e8b3c8287002c09f8c0d28c628945ec830912f20354032834501ee0d9c1d787e122b60f5c5be9209030504fe0058143181604fc6088bd90296289418490750307542c5d8414380162f6409f8c110b1e409441d87e502862df44438b3c8287002c09f8c1117b2050c54e91c723162ec20a5c1430bfe2a7209fc143153a04fc2ff8a24827f002c2828c0b17b2409441d87e5027e269c5d8413f801614145ec8ae902862a7478f813f16f9050e0a18bb1290e141c605414380162f640a18a25130a18d46088b7d00161d2c0be819b0aaa04940388195016205446284143a39230042158b3c811b0234606925d22da2df2046c00b17b20234840882f204a1414605413f85f60832093c82d1c6210541b841039e9e104c7a540f1801646c206fc37b01e1020e005808315b62b4447280df02062b3c1b78127190a13ac56c412782062b3c06f808315b604842878a4d07b2272c0a48ac28207479c06f40f188860eba06fc00b15be020c56d8ad1050e037c17c85ff149a00148d0866081bf002c56f808315b62b440788a4d130a542c00280df139503c6005859901062b6c5688adf0bfe0cdca858ced159e41d456c902510761f941d7836708b9037e8d08ace8107002c56894631396020c526920315be005409091171585020e0418ad50b36037c0558ade81bf002c0418ad528c6272c56880150242049c8548ad915ae55bc569808b1a8a25ea041c00b15a22dac0908083149a037c56f9275099642a456b40df8016020c5268ad128c61f044e5408380162dac090946313962b4447281bb01aa0d1490185ab06ce2b7c5bb8ad280871b9c87940299f5e36dc2098fac8047002c0ea81d905c500661fa80de801700a4005865b003200a400581e88033010c005c019001600a401185950106004a00cc019004600a41f48e16810700ac0418d3880330064011817d032e1d2c8ab81b1076e0ac484f40239a6600a401140df9f5612847dd40d3a6c2031408190b3270d010e06280298416034c83b804301a600a46868d0b028500a601480d30d4d00a606f8019005234cc0c58809055e455a06fc0f101a7010c1db80d30052098c016859502861122069c01900860edc8ab817d0572064a014c029027e078c02183b704520864142822d03aa16b42d793b10a4614940a5800b01a61d6c9258d1701be0abc24a8655035a0e8a0a5c09f099608fa09fc02901e30c9465e40ed81421dea059c7510b19010e02180290166092468b40b38032010e19281c7077d00be2df8647044d) (ReplayFast.packedGroup 6 0x74037404380920054082402f80160e6a00ec01d23ce00ba00ec04900860d8c00e404f8faa023200ecb21003a06dc50380490376003c1bc805d16c2013c5db84c700ae406c349882f106a448443287610d761cfc075404f927a17940174043809200740dd800f036e00bc021893d140e152459083790106483c5db858f190a2eca021c049003a06ec007874506de13841d687dd0fc61f4489091490ebe143490785a50ad616441a4824b09461a2c7d58fd3091e006c2428b3b1d32023200ec02f0a0a012400e9463001e010c06f82f728c6003c01780e3025a013c02880678a1e2eca028c02f01c60bdc096804f0092518c007948721be1a4c5904043803a518c0078a8100a22a7c8128043105e2a8c8908065a266298a028c505005d010ea31800f005e038c29e858f0a8a086c539401d8016012400e8a810086014455140438e8a26f40178049113e29cc2828a9f14c644cc44a9149204a45b4007401d80ca00745db8a0700ce010c0074067805e012450390c122da2d8200ec04906f600bc4a587dd075e0bdc033800f0dfa175400e40678016166c0e5406580160124028c0150395010e38f8b20805f012401780050376518c021806700922a043e08a068087002c024802f000a0054a3181bb05de0144021809480a3002c024802f000a0054a3181bb05de445c043402f809200bc00a81bb183a2a940738bb9008701948ab402f8092010c55280e7005e2ee2021c0490086307400781b7145a152480d883b0fca269c5dc8051041a0222028ca2d00920bec04440438092003c4c5804317720dbc1b180ab154a16640bb81b7145a48ac2a4920f0fc6163c2c89149182e302480c819f00a102ae024804301ce2ee2052c01504cd025602489bd154a518c00240878092298c3e08b44805f002c024802f0395020e1bc8883116614342b4920e80ef05d43a2879b16890196024806506f61f04854808d024601dc005817d0e96020c35788570b2a4afa041c4cb0d0605342938d3d19f6006c83440778092128c25f92751812111c1688bb902fa1d2c196406580ae0124032800f28c626f4854808d00ee281c0be874b0106128c25f8a23088e0cb2041c065001e518c03b8a070e9605f40248057137a42a4046837b0d5e1bf411b86830996053469e835119f501de024805700ca003ca3180e71379019600580570dce166c2638065204a21bc41780f700ee072c4de919f1296281a03bc049204a20bc2cd800500ae00bc37e8aa512962ee2032c0490b36001404a802f010e106455286fb153d015e373817700ca01c400784c700ee020c07b886f012a420c08881b7016e25f40ca8057015222ea04aca2d0df6289a041c07700ca529437e8a2c80ef002c0328071001e131c02481410a92406c419883b22b61f943c28083012a01dc07b82df015203a40a283af041a0dbc972409580160194038800f203620ec3c287e50282131c02486e7012a21bc07b82df01521a7407480b7028a21ac1d4409581060194038800f010e052437e8b44810f2ee437d8bb28107471c005806500e2003c80d883b0f0a20cc8ad85490282131c03b80f705be02a407481450092083437e8b8480ef152402486e710de43ac5c286fb16fd01c60249463240628b40388bb924122e1404a8b4480e30124a318a2d03761d1444f8b85027a04645a2406580920014a31806500ee22c456e893c80cb012400281bb0d5e02ec1b380710092001403280f728c606ec243870902ee1b9c9f392c702120ae41588083144e021c9ac81070f31021e005806501aa00f40dd94630e3a05dc024830705fa27444fb823d027a02940d681670485020e184906e80e306eca114049801601242838bda8093002c0248be10dfa002c0389157174101c6005804917c2020c0079025105e448429e858f0a8a2db4005895d0bca24245ef40498016020c00790251066456c2c78071009217fc50a83d716da471c05c40498016020c00790251066456c401882f0a7a163c273807102ee257407b94a505be28540438bd7016247140558ba1238e0a7c5b68021205248140a38c87165e0124375857701821fda055c00b0106003c2c780aa810f002c041800f0b1e021c05ccba10157140c5974087801601c407b8083039e529450a800f204a20cc40188310fb6471c5b690290dce13cc07d407d8d360232038c00b00fa2a3c041800f0156021c038806e810f002c0418a8f010e003a055c00b00fa2a3c041800f0f92021e5eb842b165d01f60058a8f0106003c5d0850f26b62f7c2c7859117b62f5c342807d287d020e005808701061c3c8b68b6c8107002c0418a8f01562e84a31951b142902ae8f380878016021c5eb8083151e518c50a83db17c1021e00580870996020c5479463142a2dac5ef927517c21c240d08b2e810f002c0418a8f16d62f7c046800b06160a72041d20300160e1c5ef895d01aa0d141b38065007a02a40dd8be102121c240418bd70906021c219906702c2137c29a88150cee1a2c9c84087816e1924254808c8107002c3848bdf12ba02c41458b2f02c2189c349939d016e02340d786a9112619cc8508fa70f7a09842e9402f805e003c83a85ff0106044a017c105002e01dc0be8005001e163c29e9025105e015c0878b990106021c19786fd024a15b416180b9193e17cc0174087954a0b4c5c240838262)))) (q (q (ReplayFast.packedGroup 6 0x16c03280330c5634a400a8bea8067002c2698b6b28c600cc6ed801506290196a3180331b71016ea31808a80a7002c269800900a600b42ca843302fa46fa029c58703d500265b58009232e42740168037004e134c2ca9197000a2daca318433054e0182004c03709a6009c5b586d90d3e1a8402982e9029e09542908409080200242d88005213a016ca31808500c1016e26981bf049d014e01384d329ba002c21981b3073e0592024c1d50802156421a89d50bf20e34a63403789a649d45b58595232e00dc02485810b0e014c119822d01ae00fc95340538bda195c0a9860b093d012626981ea806f0ca4024802705d208b42699275232e009c2f68657006e515a024cb6b02d5009e00584d3004e1b042d782eb0092069c1cf874b0b52517c29084990b123142024c4d3004e1b04ab782eb0bce16a4290855d2542016c029808b0476498c31c82330091016e00580270d82134c2d485210932113c2c485872542157493a956f05d61b3c1c380cb00b601946998ba5032e427c15082990552056c019826480cb002c01386c109a616a429084990b0e1af42ae956f000a01940368067002a074a033c4d32ade00145b592a308d23fb42088ff280cb002c1c381b31b99012616180bd0575009e01385870b122dac26980492a1e00149518469070e01842d48521254214742ca8187009f002c628402789a616a429092a1070e2dac024950f254611a4002849909361b145989297009e17cc013806180160e7c0d9825a80bb03b424e40498092134cab780468093134c5b580610092075423186db0cc61a8402e844c809301943628fa9019a0122032c4d300c9018626985f300c20196175945f1c2d01862f986c507e901760ea8747015a1d52024c5950055011e5b5880f251d00e6342800f0072162c02493171746135c2fc804721da0fda024c039001e02642bf858502da062c5c8400f8016017401c858b0b1215fc2c28b6b0092018403285f9211608a476382c7042205f40c6818b001e0e7c1f581bd06d6074c1d3872c80cb00e403080490afe1614108818b10e9018602480390afe09e4086404980ba00e42c585890afe16145b5847708e217c433e86cf0d8a0194845804704323b1c02482e502ee0182024c00b008e422c2c5857f0b0a0b940bc817707ba0f9c1fb95590092072a032c57f0b0a162c0c38e1680bb07540ec82c8809304cc03d40398d0a012402e84d7213600e4032800b14ba0434994830c80bb00e4858813b009300e41628a5101a500e602e806703aa17e428a847700ba019c037803908da010403886110c1e01d447e81d50afa160c05881890b8a33cc02440758c2211cc2fc8ec7087a07fa038c067211618e423984770bf200e436c8ec7218a46e484d406f8afa160c108403980ba15f42c1821100ce422c2fc81d500ba00e431c8514807300e423b84730db900e623b875b00ce422c65b82d708ee11cc5b583d10dce0ae415784fd10124c542b086d5001608641148247073600e47bc8fc11e8e0b3c7e9403980160e6c114861d0122047c1118231074e07bc01c814525262dca033c00b08ee01742be858304220b8202ec00b08ee11b42398041069e017429384ef09d2019419a825d03b2026c147828700424c5403c940080cb13a4001909a80bb002c2368a5d0b19015e5289565058900ce005803280a303cc702404f824e10e4002404980160df41ce81648087002c14340378b0e1d5a00ec0ad00b1003e88a903b1612003a00bc0e12865003e03a83dc800b0074002800f20da010c01b8049177201dc00b4049806e001400780430092518c0b4804f009200140079463006e0074028950b05fa27dc09e811913c9014656e8048809f0124a0188970fca0dbc0278309075d013e002800f28c6012448889bc806f012401b804f000a003c56e80a4809f00140078043009200545db4037803a0014007906d0092005460e4017803a0014007906d00e22a92002c0570a0e001400b902500a22a7a00bc0570a0e001400b882f2242252c032401780ae005c2a480490086007449d893f17662a042c7902506f618fc3748c5521be44b44178831112a1d7c346868f02de05c40b9819d0c661c3408a8192800b015c00280170a920124021801d02ee209c0c9803d01ee042480d882f1066456c8758037127a2d8405d8715062e0d9c16a804e806f012400b8057203620ec3f289a6800b01242cd80050086007401b8bb880af012400b859b000a010c00e80571772262c3a2805d02ee209c0c9803d0212227c5c2813d168a419c32986490119017602b80490b36001460e80ab1549015e024805700862edc1b780170a9200742838c15290e163c8128aa30a8a20bc0bb8827024244840c9803d0e2a04e418b82d5125e01f45a1405780860074778917f246a1d341e282d8802f0124021801d002e281c01bc3631de1005e01b80490b360014021801d002e17fc02b837b0156002c071821b0499015e2ff80490b36001446885e9154900de02b80490b36001400e805d0bfe234455292eb226a4454a05832f0b161bf401b812e80bb015c024859b0086007450389bd0e8a0dbc2838177104e289c05493cb0b1e151426380e513ee02dc42e40578086015c50394870a0e289a02bc0490b360014021801d0a0e0144a43858f0a7a2ee4169946f16c1014603380438086) (ReplayFast.packedGroup 6 0x3c80640119d2a36c40128f6a801f3784209900280173e0c80282611fb500260ae8cb703f9001e01e875a8003001c0008b6b027d00060038001000a1314261804309460154342800f08f24d840228012800f000400284b10976130c02184a30012308404780a50b2e018c6178b49002a006c218800b04562aac0bb8011036e0c6c06183c7000e0c241938092802b000400480a5000a12ec261808f132a12c46108b4906f2165c2518363177e1d2c0be80150b024d84227845d009e02bc1cb81b71712218c06140158b2e33cca2b852709da00b43e6864304b900260008005096212ec2519463002a0f1c00d813f0012047403e83631775005625192750002001425884bb098a518c00a81bb027e002408e8a2f00fa2a9c6128e6917750056a319275002a02bc03d8c31003e2b745e04045845a08ac00d805307f6017420882611efd00f6381909a800300042518043007a01040098045008e012402b84350a3e084202bc001094600f4020801300860114023852d04210126021864d027d011e28e8527080d01160608000807b0004251803d0083030402d403d8002128c1b08685027d00de65b8097087100062518043027e465c32680010b3205dc00881b7006e022401e822b00fe01141e48041017a015a022c73d009209fc27480418056385a01ec4a30872011405d8048806f00040bb8599027e010c32684a3006e00f421c85dd008213a4024403d808608ac03f93f700be4a9a01bc0010022063c182813f00861934251874b0fae00dc11581c10ea2196a01bc43900824a14024401182ee16644138193001a00f42e680b5095a00443a58046800304fc8cb8043094600042cb857900ca020c03782da8003010c09f91970946034401b8083027e010c32684a3010a01bc00080d905b6118caa64001808621d4115800080df09e40ed40378c9a02048488535006d019620085970086016c115822d042e1494883405b808608ac1168438802b005404c8b6b259616b42a88d450a7616bc251800520da0e1ca31800900b60194048807707a623e41e39467010e3932032c065014e01c2032d27b10221ff41fe84b9219a01ba02dc00500b6019403a806d010e129204cd06d25960e1ca31800916d6005404c40a7817e0f4c0688e4c80c71bf43ad86810d0a029c00680b900b20fd431b804303524df41108062814f029c8bf8042814f029c00c40b9a2fe327a057d405052e467a046c22f193d022e0338ae280d336a413081a31ff501766ee84111ffd014e20a840f1ba609846d3404d811a022a023c13d005d00de08780688067040c6cd4027a8be16da00dcfab027e3eac013801b0085009e0268fab006e011c0138033008602bc110813f270e53742e080530fb2312c01e820105320aea026cfab006e011c013803300ba04fc023804d0201009e7d58043044a080c013813e815f432402680b8806f02e401b80c5009b011c0268faa806f011c7d580370172013636886cf006500de7d5813f008e032c0198fab0d963f8c0638dc7009a00dc7ec8fe11c663f9405781f881973eac1168042818f3eac10c804281531b4409f404781523eac02180470172031400dc203043208a400d40a99f5602a4060c00f027d02a67d580c1015225c44ea401b80363f1a060c0410fb2011c32d40bd8fae0b1205dd2a5023647c40444047808e02e609f8faa808f011c7d586d10621011e2f88fab08ee011c05b86d10d9e03e2023c41b080a10042108445008d02de07086888157427404bd28513a901ce042923680c30214679405d827e014c62586d10d96239c7a38fe50cb6001413e809b09a2033c73c405389ae239c002404d9fc2371c1078f468093275495890af0bea0a3a023cdc702ae3f7a00dc027008e3f846e38f471fbe036c06e8415009a3bc473c8e3300363f4c0c287b50ef201cc0c78e9a808f009c17b86d10d963f846e38f471fc63f9402686010086090c01b815f03f100de20688e7001e4272013cdc71e8e1b247f286d31fbe1abc3678fe30cba1d7473c8d3b1a7203747788e33003632dc04b865b26c2419410482048023004404b8026806710e40bf8004804f04dc0c040098012465c0024009881a002401984d328c60e1c1e381de801300cc004802709a6011c1624033870e012400286b9004e134c5b580331a2e35140304033806e00cc00480270d92439c5d14049806e1ae4004802709a62dac200855915e653cc21e8041174500de01984d3070e4d8402e40338012009c26983e502b2002401382c509a62dac0fe8c4b01b64c9c1034009801200dc01384d316d605ac01980430456543c2698027006e00245b5816b0066010c115802d0b2a001484e83f302fe05741b4840f082a09146e9403389921b62004c03709a607540138b6b0012014c36c869f0066012401f8c4b016a168422781e30ba1012601b802709a6014c36c869f05d2035c3e382530802518c1e34033806e009c26980530db21a8434f8b6b009200ca005c00b1dd102a60058238814b002c077409980160aca04ac00b04d50246005837e811b002c22b408b801612ca044c00b05bd021e00588f0810b002c52e40838016072a03ec00b17c501ee0058be880ef002c5f6407580162a4a038c00b143501be0058bf880cf002c1cf406580162a5202dc00b137500ce005800500a600dc269927516d6)) (q (ReplayFast.packedGroup 4 0x16dc0078c9f007e0754005800103c61a9c05b847508ee19fc04f82c10b8600140048438801f0004353400b8002003c00587570e921d2c86d86a68017002c007c0010032003c0ea86810d0a00040088643002a312c182803f19aa05ac64f80ab004203f404e801b003a0014201954d12da4fcc05192c1005e0a940da809501e1007620681ab0569006e0009197070e00140268067005100560428006801f075400086cd001e327c01380d68023170c37a8058801f19ec31c801c801700040258ba305d203d4042830c801317b42ce81e4800f0004685802b0b6d0006003800900160004028813e801700240038001008604fc115801b021a1b440854009a6c21f5c3ab8009005a018403940098eae001c000813f0da204d47ef4007800e026c07f8d33000f010c0078001000e00440fe8009001608ac01b8005213a0052008c0070086003c000825901c23b5c000822b006e376c002909d200e104c7fe40078022063c0c58043001e00042298013010a00b4116822b0082376c002806d000e11dc23780b320163ff477b8ea0800f001400980010016001c00ac0690035004600780011e05003e054813f0d961b4c3ab87490eb6010c32d81d504560864114803f055e0ae42fb9551015a187440b800f007242ba007c01b203e0014019801104c2) (q (ReplayFast.packedGroup 3 0x14206807907ba045c0598fb51f3a3efc74b8fc905b9001600584770002002400994af000a11d415a4003a95e000c00285850b0633e467d840f0545002e0048035016a0274005800d00620182006c001189a0a4c679400b80022ac40048035016a005c0059463232e0f1a005c009193e087404280ab002e17cc625800b0a2252bc0c78035016a027400680e125a60c14000800f254e13b400183ab003a0012007d095010a002400085830e8e1d4428a82bf054a01ac38c800f036e04f401d83c6801f022c041400b80023b7a004c00900020062004c009001e026c005400f8012000444580a10017054407f40098002) (ReplayFast.packedGroup 1 0x400187570e960322001c085000e34cc00080090016008c009847508ee11bc0018035010a023464f94af0162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34467 : (runProg 6 (evenMask 217) (s34467,get4 s34467 0) p34467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h24 h63 h64 h78 h87 h90 h94 h126 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s34467 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3658,(R (R Z7826 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R Z988 u87 87),Z4998,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1815 107),Z5789,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),Z6936,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z187,Z3863,Z187,Z187⟩,⟨(R Z1172 u24 24),Z5259,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1995 u110 110),Z6140,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R u126 Z2771 126),(R (R Z7157 u64 64) u128 128),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4392 u87 87),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1422,Z5391,Z1422,Z1422⟩,⟨(R Z2202 u110 110),(R Z6476 u24 24),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R Z7385 u16 16),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4601,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u63 Z1585 63),Z5675,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 Z2322 109),(R Z6764 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3395,(R (R Z7617 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1020,Z5018,Z1020,Z1020⟩,⟨Z1864,Z5818,Z1864,Z1864⟩,⟨Z2639,(R Z6976 u24 24),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z232 65),(R Z4068 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1287 90),Z5280,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2048,(R (R Z6260 u16 16) u94 94),Z2048,Z2048⟩,⟨Z2819,(R (R Z7282 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u43 Z516 43),Z4485,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1448,(R Z5533 u87 87),Z1448,Z1448⟩,⟨(R u107 Z2228 107),(R (R Z6568 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3061,(R Z7428 u24 24),Z3061,Z3061⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4664,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5708,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6808,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3465,(R (R Z7654 u24 24) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,Z5043,Z1038,Z1038⟩,⟨Z1890,Z5854,Z1890,Z1890⟩,⟨Z2667,(R (R Z7033 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u8 Z310 8),Z4108,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5307,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2066,Z6328,Z2066,Z2066⟩,⟨Z2867,(R (R Z7320 u16 16) u24 24),Z2867,Z2867⟩⟩,⟨⟨Z565,Z4520,Z565,Z565⟩,⟨Z1477,(R Z5554 u87 87),Z1477,Z1477⟩,⟨(R u43 Z2245 43),Z6616,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R Z7502 u24 24),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨Z813,Z4930,Z813,Z813⟩,⟨(R (R Z1675 u94 94) u128 128),Z5728,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2511 113),(R Z6850 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3555,(R (R (R Z7704 u64 64) u94 94) u128 128),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z139,Z3827,Z139,Z139⟩,⟨(R u22 Z1104 22),(R Z5225 u87 87),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1964,(R Z6056 u24 24),Z1964,Z1964⟩,⟨(R u49 Z2694 49),(R Z7095 u24 24),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4244,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1397,Z5363,Z1397,Z1397⟩,⟨(R Z2099 u72 72),Z6434,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u113 Z2928 113),(R Z7349 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z611,Z4560,Z611,Z611⟩,⟨Z1518,Z5654,Z1518,Z1518⟩,⟨(R u107 Z2277 107),(R (R Z6710 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z7574 u24 24),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨(R u90 Z923 90),(R Z4968 u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1755,Z5758,Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3616,(R (R (R Z7790 u64 64) u94 94) u128 128),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R (R Z7841 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z993,Z5004,Z993,Z993⟩,⟨(R u107 Z1828 107),Z5793,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z191,Z3875,Z191,Z191⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),Z5263,(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R Z2018 u47 47),(R (R Z6168 u64 64) u128 128),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R Z2783 u86 86),(R Z7175 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4404 u87 87),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1432,Z5403,Z1432,Z1432⟩,⟨(R u43 Z2210 43),(R Z6486 u24 24),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u78 Z698 78),Z4608,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1589,Z5682,Z1589,Z1589⟩,⟨(R u109 Z2326 109),(R Z6773 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3413,Z7623,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1026,Z5024,Z1026,Z1026⟩,⟨Z1876,Z5824,Z1876,Z1876⟩,⟨Z2647,(R (R Z6991 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨Z247,Z4080,Z247,Z247⟩,⟨(R u90 Z1336 90),Z5286,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2052,(R Z6284 u16 16),Z2052,Z2052⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z7294 u16 16),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z525 43),Z4492,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 Z1452 90),(R Z5537 u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2233 107),(R Z6578 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3075 u64 64),(R Z7444 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z764,Z4684,Z764,Z764⟩,⟨(R (R Z1647 u24 24) u64 64),Z5712,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R (R Z2482 u110 110) u128 128),Z6812,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,⟨Z3493,(R (R Z7658 u24 24) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3795,Z88,Z88⟩,⟨Z1042,Z5051,Z1042,Z1042⟩,⟨(R u109 Z1924 109),Z5960,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2671,(R (R Z7056 u16 16) u24 24),Z2671,Z2671⟩⟩,⟨⟨Z344,Z4206,Z344,Z344⟩,⟨Z1362,(R Z5333 u87 87),Z1362,Z1362⟩,⟨Z2076,Z6340,Z2076,Z2076⟩,⟨Z2873,(R Z7325 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R Z587 u16 16),Z4528,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1490,(R Z5561 u87 87),Z1490,Z1490⟩,⟨(R u43 Z2249 43),Z6638,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7545 u64 64) u128 128),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z822,(R Z4938 u87 87),Z822,Z822⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5734,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2516 113),Z6856,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3578,(R (R Z7747 u64 64) u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3831,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u22 Z1114 22),(R Z5230 u87 87),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1969,Z6078,Z1969,Z1969⟩,⟨(R u113 Z2714 113),(R Z7108 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4272,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1403,Z5367,Z1403,Z1403⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6448 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2949,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z615,Z4570,Z615,Z615⟩,⟨Z1573,Z5658,Z1573,Z1573⟩,⟨(R u45 Z2300 45),Z6720,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3319,Z7580,Z3319,Z3319⟩⟩,⟨⟨Z941,(R Z4972 u87 87),Z941,Z941⟩,⟨Z1771,Z5764,Z1771,Z1771⟩,⟨(R u113 Z2550 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3632,Z7797,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,(R (R Z7848 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1003,Z5008,Z1003,Z1003⟩,⟨Z1850,Z5799,Z1850,Z1850⟩,⟨(R u113 Z2613 113),(R Z6962 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,Z5269,Z1254,Z1254⟩,⟨Z2026,Z6218,Z2026,Z2026⟩,⟨(R u63 Z2795 63),(R Z7215 u24 24),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u78 Z498 78),Z4470,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1440 90),(R Z5523 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2216 43),Z6518,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3028 107),(R Z7411 u24 24),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z4626,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1599,Z5689,Z1599,Z1599⟩,⟨(R u45 Z2331 45),Z6780,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3434,(R (R Z7632 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1030,Z5030,Z1030,Z1030⟩,⟨Z1882,Z5832,Z1882,Z1882⟩,⟨Z2652,(R Z7005 u94 94),Z2652,Z2652⟩⟩,⟨⟨(R u78 Z282 78),Z4086,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1343 90),Z5292,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u8 Z2056 8),Z6300,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2841,(R Z7302 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z545 107),Z4499,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1456,(R Z5544 u87 87),Z1456,Z1456⟩,⟨(R u107 Z2237 107),(R Z6586 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3098,(R (R (R Z7460 u64 64) u94 94) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z774,Z4712,Z774,Z774⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5718,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R Z2486 u128 128),(R (R Z6817 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3500,(R Z7663 u24 24),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1090 u86 86) u87 87),Z5198,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1939,Z5992,Z1939,Z1939⟩,⟨Z2675,(R Z7065 u16 16),Z2675,Z2675⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4218,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1383,Z5353,Z1383,Z1383⟩,⟨Z2081,(R Z6366 u94 94),Z2081,Z2081⟩,⟨Z2882,(R Z7329 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R Z591 u16 16),Z4536,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1506,(R Z5569 u87 87),Z1506,Z1506⟩,⟨(R u107 Z2269 107),(R (R Z6670 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3189 126),(R (R Z7563 u64 64) u128 128),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4943,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,Z5740,Z1731,Z1731⟩,⟨(R u113 Z2521 113),Z6864,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3589,(R (R Z7768 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z161,Z3847,Z161,Z161⟩,⟨Z1160,Z5248,Z1160,Z1160⟩,⟨Z1981,(R (R Z6098 u64 64) u128 128),Z1981,Z1981⟩,⟨(R u113 Z2725 113),Z7125,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4296,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,Z5377,Z1409,Z1409⟩,⟨Z2155,(R (R Z6458 u24 24) u94 94),Z2155,Z2155⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u45 Z631 45),Z4575,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1577,Z5665,Z1577,Z1577⟩,⟨(R u45 Z2308 45),(R (R Z6730 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3328,Z7593,Z3328,Z3328⟩⟩,⟨⟨Z960,(R Z4976 u87 87),Z960,Z960⟩,⟨Z1778,Z5770,Z1778,Z1778⟩,⟨(R u113 Z2554 113),(R Z6919 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3641,Z7806,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1016,Z5014,Z1016,Z1016⟩,⟨Z1858,Z5807,Z1858,Z1858⟩,⟨Z2626,(R (R Z6970 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z225 65),(R Z3918 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1281 90),Z5273,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2043,(R (R Z6246 u16 16) u24 24),Z2043,Z2043⟩,⟨(R u63 Z2804 63),(R (R Z7256 u64 64) u128 128),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u78 Z503 78),Z4480,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1444,(R Z5527 u87 87),Z1444,Z1444⟩,⟨(R u43 Z2224 43),Z6538,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3045 107),Z7419,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4640,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R Z1619 u87 87),Z5695,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6792 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3460,(R Z7649 u24 24),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1034,Z5036,Z1034,Z1034⟩,⟨Z1886,Z5843,Z1886,Z1886⟩,⟨Z2661,Z7023,Z2661,Z2661⟩⟩,⟨⟨(R u8 Z302 8),Z4100,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1353 90),Z5299,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2060,(R Z6314 u94 94),Z2060,Z2060⟩,⟨(R Z2861 u64 64),(R (R Z7308 u16 16) u24 24),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4516,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1466,(R Z5548 u87 87),Z1466,Z1466⟩,⟨(R u107 Z2241 107),(R (R (R Z6598 u64 64) u94 94) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3102,(R (R Z7485 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z806 78),Z4926,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1668,Z5722,Z1668,Z1668⟩,⟨(R u113 Z2506 113),(R Z6824 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3527,(R (R (R Z7681 u24 24) u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3821,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1100 22),Z5202,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1956,Z6014,Z1956,Z1956⟩,⟨Z2679,Z7078,Z2679,Z2679⟩⟩,⟨⟨(R u8 Z357 8),Z4228,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1392,Z5357,Z1392,Z1392⟩,⟨Z2089,Z6420,Z2089,Z2089⟩,⟨Z2889,(R (R Z7335 u16 16) u24 24),Z2889,Z2889⟩⟩,⟨⟨Z603,Z4540,Z603,Z603⟩,⟨(R Z1514 u94 94),(R Z5577 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2273 107),(R (R Z6698 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R Z7569 u24 24) u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4947,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1746,Z5754,Z1746,Z1746⟩,⟨(R u49 Z2525 49),Z6870,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3599,(R (R (R Z7781 u64 64) u94 94) u128 128),Z3599,Z3599⟩⟩⟩,⟨⟨⟨Z177,Z3859,Z177,Z177⟩,⟨Z1164,Z5253,Z1164,Z1164⟩,⟨(R Z1990 u110 110),Z6120,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2755 u62 62),(R (R (R Z7144 u64 64) u94 94) u128 128),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z463,(R Z4380 u87 87),Z463,Z463⟩,⟨Z1418,Z5385,Z1418,Z1418⟩,⟨Z2178,(R Z6466 u24 24),Z2178,Z2178⟩,⟨(R u126 Z2983 126),(R Z7380 u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4594,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u63 Z1581 63),Z5669,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6743,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3357,(R (R (R Z7604 u64 64) u94 94) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R Z983 u87 87),Z4994,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1782,Z5776,Z1782,Z1782⟩,⟨(R u113 Z2558 113),(R Z6928 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3651,(R (R Z7816 u64 64) u128 128),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3672,(R (R Z7829 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z989,Z4999,Z989,Z989⟩,⟨(R u107 Z1818 107),Z5790,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2587 49),(R Z6937 u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3864,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1173 u24 24),Z5260,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1996,Z6148,Z1996,Z1996⟩,⟨Z2772,Z7160,Z2772,Z2772⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4396 u87 87),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1423,Z5394,Z1423,Z1423⟩,⟨(R Z2203 u110 110),(R Z6478 u24 24),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4602,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1586,Z5676,Z1586,Z1586⟩,⟨(R u109 Z2323 109),(R Z6766 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3397,Z7618,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1021,Z5021,Z1021,Z1021⟩,⟨Z1870,Z5819,Z1870,Z1870⟩,⟨Z2642,(R Z6978 u24 24),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z233 65),Z4076,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1293,Z5281,Z1293,Z1293⟩,⟨Z2049,(R Z6264 u16 16),Z2049,Z2049⟩,⟨(R Z2834 u127 127),(R (R Z7286 u64 64) u128 128),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u43 Z519 43),Z4487,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1449,(R Z5534 u87 87),Z1449,Z1449⟩,⟨(R u107 Z2229 107),(R Z6570 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3067,(R Z7429 u24 24),Z3067,Z3067⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4676,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R (R Z1624 u87 87) u127 127),Z5709,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6809 u94 94),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3467,(R (R Z7655 u24 24) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1039,Z5044,Z1039,Z1039⟩,⟨(R u45 Z1892 45),Z5857,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2668,(R (R Z7035 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z320,Z4112,Z320,Z320⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5328 u87 87),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u8 Z2067 8),Z6332,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2869,(R Z7321 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z573,Z4524,Z573,Z573⟩,⟨Z1487,(R Z5555 u87 87),Z1487,Z1487⟩,⟨(R u43 Z2246 43),(R (R Z6626 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R Z7507 u24 24),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R u78 Z815 78),Z4931,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R (R Z1677 u94 94) u128 128),Z5729,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u113 Z2512 113),(R Z6851 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3561,(R (R Z7722 u64 64) u128 128),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,⟨(R u22 Z1105 22),(R Z5226 u87 87),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1965,Z6064,Z1965,Z1965⟩,⟨(R u113 Z2708 113),(R Z7098 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R Z4260 u87 87),(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1398,Z5364,Z1398,Z1398⟩,⟨(R Z2100 u72 72),Z6436,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u113 Z2937 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z612,Z4564,Z612,Z612⟩,⟨(R u22 Z1521 22),Z5655,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 Z2278 107),Z6714,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7575 u24 24),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R u90 Z924 90),(R Z4969 u87 87),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1756,Z5761,Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3618,(R (R (R Z7793 u64 64) u94 94) u128 128),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3679,(R (R Z7842 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z997,Z5005,Z997,Z997⟩,⟨(R u107 Z1830 107),Z5796,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2604 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3880,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z5264,(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R Z2020 u47 47),(R Z6186 u24 24),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2787,(R Z7184 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z492 78),(R Z4406 u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1433,Z5408,Z1433,Z1433⟩,⟨(R u43 Z2212 43),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3009 43),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z699 78),Z4610,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u63 Z1590 63),Z5683,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u109 Z2327 109),(R Z6775 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3417,(R (R Z7626 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1027,Z5025,Z1027,Z1027⟩,⟨Z1879,Z5825,Z1879,Z1879⟩,⟨Z2648,(R Z6992 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u8 Z251 8),Z4081,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u90 Z1337 90),Z5287,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u8 Z2053 8),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z7297 u16 16),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z530 43),Z4496,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u90 Z1453 90),(R Z5538 u87 87),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2234 107),(R Z6580 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3076,Z7449,Z3076,Z3076⟩⟩,⟨⟨Z767,Z4694,Z767,Z767⟩,⟨(R (R Z1648 u16 16) u64 64),Z5713,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2483 u110 110),Z6813,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3495,(R (R (R (R Z7659 u24 24) u64 64) u94 94) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3797,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1044 22),(R Z5194 u87 87),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u109 Z1925 109),Z5972,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2672,(R Z7058 u16 16),Z2672,Z2672⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4208,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1365,(R Z5335 u87 87),Z1365,Z1365⟩,⟨Z2077,(R (R Z6346 u64 64) u128 128),Z2077,Z2077⟩,⟨Z2876,(R Z7326 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R Z588 u16 16),Z4529,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1492,(R Z5563 u87 87),Z1492,Z1492⟩,⟨(R u43 Z2250 43),(R (R Z6650 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7551 u64 64) u128 128),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z828 u72 72),Z4940,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5735,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2517 113),Z6858,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3581,Z7748,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3832,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u22 Z1115 22),(R Z5231 u87 87),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1973,Z6084,Z1973,Z1973⟩,⟨(R u113 Z2718 113),(R (R Z7109 u24 24) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z406,Z4276,Z406,Z406⟩,⟨Z1404,Z5368,Z1404,Z1404⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6450 u24 24),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2960,(R (R Z7364 u16 16) u94 94),Z2960,Z2960⟩⟩,⟨⟨Z616,Z4572,Z616,Z616⟩,⟨Z1574,Z5659,Z1574,Z1574⟩,⟨(R u45 Z2301 45),Z6721,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3323,(R (R Z7587 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z954,(R Z4973 u87 87),Z954,Z954⟩,⟨Z1772,Z5765,Z1772,Z1772⟩,⟨(R u113 Z2551 113),(R Z6905 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3633,Z7798,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,Z5009,Z1004,Z1004⟩,⟨Z1853,Z5802,Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z6965,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3884,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1275 u26 26),Z5270,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2029,(R (R Z6230 u64 64) u128 128),Z2029,Z2029⟩,⟨(R u63 Z2796 63),Z7219,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u90 Z499 90),Z4472,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1441 90),(R Z5524 u87 87),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2218 43),(R (R Z6530 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3033 107),Z7413,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4628,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1601,Z5690,Z1601,Z1601⟩,⟨(R u45 Z2334 45),(R Z6781 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3436,(R Z7645 u24 24),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1031,Z5031,Z1031,Z1031⟩,⟨Z1883,Z5838,Z1883,Z1883⟩,⟨Z2653,(R (R (R Z7008 u64 64) u94 94) u128 128),Z2653,Z2653⟩⟩,⟨⟨(R u78 Z291 78),Z4088,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1347 90),Z5294,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2057,(R Z6302 u24 24),Z2057,Z2057⟩,⟨Z2843,(R Z7303 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z547 107),Z4500,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1458,(R Z5545 u87 87),Z1458,Z1458⟩,⟨(R u107 Z2238 107),(R Z6588 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3099 u128 128),(R (R Z7473 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z775,Z4921,Z775,Z775⟩,⟨Z1656,Z5719,Z1656,Z1656⟩,⟨(R u49 Z2490 49),(R Z6818 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3503,(R (R (R Z7666 u24 24) u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5199,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1943,(R Z5994 u94 94),Z1943,Z1943⟩,⟨Z2676,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4220,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1384,Z5354,Z1384,Z1384⟩,⟨Z2083,(R Z6404 u24 24),Z2083,Z2083⟩,⟨Z2885,(R Z7330 u16 16),Z2885,Z2885⟩⟩,⟨⟨Z596,Z4537,Z596,Z596⟩,⟨Z1507,(R Z5572 u87 87),Z1507,Z1507⟩,⟨(R u107 Z2270 107),(R (R Z6672 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R Z7565 u64 64) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4944,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1742,Z5743,Z1742,Z1742⟩,⟨Z2522,Z6865,Z2522,Z2522⟩,⟨Z3591,(R (R (R Z7775 u64 64) u94 94) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z165,Z3848,Z165,Z165⟩,⟨Z1161,Z5249,Z1161,Z1161⟩,⟨Z1982,(R (R Z6100 u64 64) u128 128),Z1982,Z1982⟩,⟨(R u113 Z2726 113),Z7129,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4373 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z5378,Z1410,Z1410⟩,⟨Z2175,(R (R Z6460 u24 24) u94 94),Z2175,Z2175⟩,⟨(R u126 Z2973 126),(R Z7373 u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u45 Z633 45),Z4576,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1578,Z5666,Z1578,Z1578⟩,⟨(R u45 Z2309 45),(R Z6732 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3337,(R (R Z7596 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z970,Z4991,Z970,Z970⟩,⟨Z1779,Z5771,Z1779,Z1779⟩,⟨(R u113 Z2555 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3642,(R (R Z7807 u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1017,Z5015,Z1017,Z1017⟩,⟨Z1859,Z5808,Z1859,Z1859⟩,⟨Z2628,(R Z6971 u24 24),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z226 65),Z4056,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1283 90),Z5277,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2044,(R (R Z6248 u16 16) u24 24),Z2044,Z2044⟩,⟨(R u63 Z2807 63),(R (R (R Z7264 u64 64) u94 94) u128 128),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4481,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1445,(R Z5528 u87 87),Z1445,Z1445⟩,⟨(R (R u43 Z2225 43) u47 47),Z6552,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R Z3047 u127 127),(R (R Z7422 u64 64) u128 128),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z724,Z4652,Z724,Z724⟩,⟨(R (R Z1620 u87 87) u127 127),Z5698,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨Z2435,(R (R Z6805 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3462,(R Z7650 u24 24),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1035,Z5038,Z1035,Z1035⟩,⟨Z1887,Z5844,Z1887,Z1887⟩,⟨Z2663,(R (R Z7026 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u8 Z305 8),Z4102,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5300,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u8 Z2062 8),(R Z6316 u94 94),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7310 u16 16),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4517,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1467,(R Z5551 u87 87),Z1467,Z1467⟩,⟨Z2242,(R (R (R Z6600 u64 64) u94 94) u128 128),Z2242,Z2242⟩,⟨(R Z3103 u128 128),(R Z7489 u24 24),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u78 Z807 78),Z4927,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1672 u94 94),Z5725,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2507 113),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3536,(R (R (R Z7684 u24 24) u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1101 22),Z5203,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1959,(R (R Z6026 u64 64) u128 128),Z1959,Z1959⟩,⟨Z2680,Z7087,Z2680,Z2680⟩⟩,⟨⟨(R u8 Z360 8),Z4232,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1393,Z5358,Z1393,Z1393⟩,⟨Z2092,Z6426,Z2092,Z2092⟩,⟨(R Z2891 u128 128),(R (R Z7339 u16 16) u24 24),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z604,Z4544,Z604,Z604⟩,⟨(R Z1515 u94 94),(R Z5578 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2274 107),(R (R Z6700 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z7570 u24 24),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4948,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1748,Z5755,Z1748,Z1748⟩,⟨(R u49 Z2526 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3613,(R Z7782 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z181,Z3860,Z181,Z181⟩,⟨Z1166,Z5254,Z1166,Z1166⟩,⟨(R Z1991 u110 110),(R Z6122 u24 24),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u126 Z2762 126),Z7149,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z474,(R Z4384 u87 87),Z474,Z474⟩,⟨Z1419,Z5386,Z1419,Z1419⟩,⟨Z2179,(R Z6470 u24 24),Z2179,Z2179⟩,⟨(R u126 Z2984 126),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4596,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u63 Z1582 63),Z5672,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 Z2319 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3359,(R (R Z7611 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R Z984 u87 87),Z4995,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1784,Z5779,Z1784,Z1784⟩,⟨Z2575,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2575,Z2575⟩,⟨Z3652,Z7819,Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3674,Z7833,(R u1 Z18 1)⟩,⟨Z991,Z5002,Z991,Z991⟩,⟨(R u107 Z1819 107),Z5791,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),Z6940,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3866,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1245,Z5261,Z1245,Z1245⟩,⟨Z2006,Z6152,Z2006,Z2006⟩,⟨(R u126 Z2774 126),Z7164,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4400 u87 87),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1430,Z5397,Z1430,Z1430⟩,⟨(R Z2204 u110 110),(R Z6480 u24 24),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u90 Z2992 90),(R Z7389 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u109 Z663 109),Z4603,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u63 Z1587 63),Z5677,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u109 Z2324 109),(R (R Z6767 u16 16) u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3399,Z7619,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1022,Z5022,Z1022,Z1022⟩,⟨Z1873,Z5820,Z1873,Z1873⟩,⟨Z2645,(R Z6980 u24 24),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z237 65),Z4077,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1306,Z5282,Z1306,Z1306⟩,⟨Z2050,(R Z6270 u16 16),Z2050,Z2050⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z7289 u64 64) u128 128),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z521 43),Z4488,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u90 Z1450 90),(R Z5535 u87 87),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2230 107),(R Z6572 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3072,(R Z7430 u24 24),Z3072,Z3072⟩⟩,⟨⟨(R Z750 u47 47),Z4680,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1625,Z5710,Z1625,Z1625⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6810,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3488,(R (R Z7656 u24 24) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1040,Z5047,Z1040,Z1040⟩,⟨(R u45 Z1898 45),Z5863,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2669,(R Z7054 u16 16),Z2669,Z2669⟩⟩,⟨⟨Z326,Z4192,Z326,Z326⟩,⟨Z1360,(R Z5329 u87 87),Z1360,Z1360⟩,⟨(R u8 Z2068 8),Z6334,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2870,(R Z7322 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z579,Z4525,Z579,Z579⟩,⟨Z1488,(R Z5556 u87 87),Z1488,Z1488⟩,⟨(R u43 Z2247 43),(R (R Z6628 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7531 u94 94),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u78 Z816 78),Z4932,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1678,Z5732,Z1678,Z1678⟩,⟨(R u113 Z2513 113),(R Z6852 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3572,(R Z7737 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3829,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u22 Z1112 22),(R Z5228 u87 87),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1966,(R Z6066 u94 94),Z1966,Z1966⟩,⟨(R u113 Z2712 113),Z7099,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4266,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1399,Z5365,Z1399,Z1399⟩,⟨(R Z2101 u72 72),Z6440,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2942,(R Z7357 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z613,Z4566,Z613,Z613⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),Z5656,(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨Z2294,Z6718,Z2294,Z2294⟩,⟨(R u63 (R Z3237 u47 47) 63),(R Z7576 u24 24),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R Z932 u86 86),(R Z4970 u87 87),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1768,Z5762,Z1768,Z1768⟩,⟨(R u49 Z2532 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3619,(R (R (R Z7795 u64 64) u94 94) u128 128),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R (R Z7845 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z998,Z5006,Z998,Z998⟩,⟨Z1837,Z5797,Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R Z6959 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3881,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5265,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R Z2021 u47 47),(R Z6198 u94 94),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u63 Z2789 63),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4408 u87 87),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1434 u26 26),(R Z5521 u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2213 43),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R u78 Z702 78),Z4612,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u63 Z1591 63),Z5687,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6776 u16 16),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3432,(R (R Z7629 u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1028,Z5026,Z1028,Z1028⟩,⟨Z1880,Z5828,Z1880,Z1880⟩,⟨Z2650,(R (R Z7000 u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨(R u8 Z260 8),Z4083,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u90 Z1341 90),Z5288,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2054,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2054,Z2054⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7298 u16 16) u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z531 43),Z4497,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1454 90),(R Z5539 u87 87),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2235 107),(R Z6582 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3077 u64 64),(R Z7455 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z772,Z4696,Z772,Z772⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5714,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2484 u110 110) u128 128),Z6814,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,⟨Z3496,(R Z7660 u24 24),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1088,Z5196,Z1088,Z1088⟩,⟨(R u109 Z1930 109),Z5980,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2673,(R Z7061 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R Z348 u72 72),Z4212,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1366,(R Z5337 u87 87),Z1366,Z1366⟩,⟨Z2078,(R (R Z6348 u64 64) u128 128),Z2078,Z2078⟩,⟨Z2878,(R Z7327 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z589,Z4531,Z589,Z589⟩,⟨Z1503,(R Z5567 u87 87),Z1503,Z1503⟩,⟨(R u43 Z2251 43),(R (R Z6652 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3150 109),(R (R Z7556 u64 64) u128 128),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4941,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5738,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3582,(R (R Z7753 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3842,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R (R u22 Z1118 22) u24 24),(R Z5232 u87 87),(R (R u22 Z1118 22) u24 24),(R (R u22 Z1118 22) u24 24)⟩,⟨Z1976,Z6086,Z1976,Z1976⟩,⟨(R u113 Z2719 113),(R Z7112 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4288,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,Z5373,Z1407,Z1407⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6454 u24 24),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R Z7365 u16 16) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z617,Z4573,Z617,Z617⟩,⟨Z1575,Z5663,Z1575,Z1575⟩,⟨(R u45 Z2306 45),Z6723,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,(R Z7588 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z957,(R Z4974 u87 87),Z957,Z957⟩,⟨Z1774,Z5768,Z1774,Z1774⟩,⟨(R u113 Z2552 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3637,(R (R Z7802 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,Z5012,Z1005,Z1005⟩,⟨Z1856,Z5803,Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z6966,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3885,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1278 u26 26),Z5271,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2032,(R (R Z6232 u64 64) u128 128),Z2032,Z2032⟩,⟨Z2797,(R (R Z7226 u64 64) u128 128),Z2797,Z2797⟩⟩,⟨⟨(R u90 Z501 90),Z4474,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1442 90),(R Z5525 u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2222 43),(R Z6534 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3035 107),(R Z7414 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),Z4630,(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1604,Z5693,Z1604,Z1604⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6784 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3437,(R Z7646 u24 24),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,Z5032,Z1032,Z1032⟩,⟨Z1884,Z5839,Z1884,Z1884⟩,⟨Z2654,(R (R Z7015 u64 64) u128 128),Z2654,Z2654⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4092,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u90 Z1348 90),Z5295,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u8 Z2058 8),(R Z6304 u24 24),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2846,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z548 107),Z4504,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1459,(R Z5546 u87 87),Z1459,Z1459⟩,⟨(R u107 Z2239 107),(R Z6592 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3100 u128 128),Z7475,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z776,(R Z4923 u87 87),Z776,Z776⟩,⟨Z1657,Z5720,Z1657,Z1657⟩,⟨(R u49 Z2496 49),(R (R Z6820 u24 24) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3505,(R (R (R Z7672 u24 24) u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3818,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1093 u86 86),Z5200,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1944,(R Z5996 u94 94),Z1944,Z1944⟩,⟨Z2677,Z7069,Z2677,Z2677⟩⟩,⟨⟨(R Z352 u87 87),Z4224,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1385,Z5355,Z1385,Z1385⟩,⟨Z2086,Z6412,Z2086,Z2086⟩,⟨(R Z2887 u128 128),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z599,Z4538,Z599,Z599⟩,⟨Z1510,(R Z5573 u87 87),Z1510,Z1510⟩,⟨(R u107 Z2271 107),Z6674,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R Z7567 u24 24),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4945,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1743,Z5747,Z1743,Z1743⟩,⟨(R u49 Z2523 49),(R (R Z6868 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3595,(R Z7776 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z175,Z3854,Z175,Z175⟩,⟨Z1162,Z5250,Z1162,Z1162⟩,⟨Z1985,(R Z6108 u16 16),Z1985,Z1985⟩,⟨Z2734,Z7134,Z2734,Z2734⟩⟩,⟨⟨Z455,(R Z4375 u87 87),Z455,Z455⟩,⟨Z1411,Z5379,Z1411,Z1411⟩,⟨Z2176,(R Z6462 u24 24),Z2176,Z2176⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4580,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u63 Z1579 63),Z5667,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u45 Z2310 45),(R Z6736 u24 24),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3339,(R Z7599 u94 94),Z3339,Z3339⟩⟩,⟨⟨Z971,Z4992,Z971,Z971⟩,⟨Z1780,Z5774,Z1780,Z1780⟩,⟨(R u113 Z2556 113),(R Z6926 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3644,(R (R Z7811 u64 64) u128 128),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,Z5016,Z1018,Z1018⟩,⟨Z1862,Z5811,Z1862,Z1862⟩,⟨Z2633,(R Z6972 u24 24),Z2633,Z2633⟩⟩,⟨⟨(R u65 Z227 65),Z4058,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1284 90),Z5278,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2046,(R Z6254 u16 16),Z2046,Z2046⟩,⟨Z2810,(R (R Z7271 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨(R u90 Z505 90),Z4483,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1446,(R Z5529 u87 87),Z1446,Z1446⟩,⟨(R u107 Z2226 107),Z6554,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3052,(R Z7424 u24 24),Z3052,Z3052⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4656,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1621 u127 127),Z5699,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6806 u24 24),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3463,(R (R (R Z7651 u24 24) u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1036,Z5039,Z1036,Z1036⟩,⟨Z1888,Z5847,Z1888,Z1888⟩,⟨Z2664,Z7027,Z2664,Z2664⟩⟩,⟨⟨(R u8 Z308 8),Z4104,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5303,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u8 Z2064 8),Z6320,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7315 u16 16),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4518,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1468,(R Z5552 u87 87),Z1468,Z1468⟩,⟨(R u43 Z2243 43),Z6606,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3104 u128 128),Z7493,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z809,Z4928,Z809,Z809⟩,⟨(R (R Z1673 u94 94) u128 128),Z5726,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2508 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3540,(R (R (R Z7686 u24 24) u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1102 22),(R Z5223 u87 87),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1960,Z6044,Z1960,Z1960⟩,⟨(R u49 Z2682 49),Z7092,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z366 8),Z4236,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1394,Z5359,Z1394,Z1394⟩,⟨(R Z2097 u72 72),Z6428,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2892 u128 128),(R (R Z7340 u16 16) u24 24),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z608,Z4554,Z608,Z608⟩,⟨(R Z1516 u94 94),(R Z5581 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2275 107),(R (R Z6705 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7572 u24 24),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨Z883,Z4949,Z883,Z883⟩,⟨Z1749,Z5756,Z1749,Z1749⟩,⟨(R u49 Z2527 49),Z6874,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3614,(R Z7783 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z182,Z3861,Z182,Z182⟩,⟨Z1167,Z5255,Z1167,Z1167⟩,⟨(R Z1993 u110 110),Z6132,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2763,(R (R Z7151 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4386 u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1420,Z5387,Z1420,Z1420⟩,⟨Z2195,(R Z6472 u24 24),Z2195,Z2195⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z7383 u16 16),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4598,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1583,Z5673,Z1583,Z1583⟩,⟨(R u109 Z2320 109),Z6751,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3388,Z7612,Z3388,Z3388⟩⟩,⟨⟨(R Z985 u87 87),Z4996,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u43 Z1789 43),Z5780,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),Z6933,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3654,(R (R Z7822 u64 64) u128 128),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R (R Z7836 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z992,Z5003,Z992,Z992⟩,⟨(R u107 Z1827 107),Z5792,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),Z6942,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3868,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z5262,(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R Z2017 u47 47),Z6160,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u126 Z2777 126),(R (R Z7171 u64 64) u128 128),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4402 u87 87),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1431,Z5400,Z1431,Z1431⟩,⟨(R Z2206 u110 110),(R Z6482 u24 24),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2999,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u109 Z664 109),Z4604,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u63 Z1588 63),Z5681,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u109 Z2325 109),(R Z6772 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3412,(R (R Z7622 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,Z5023,Z1025,Z1025⟩,⟨Z1875,Z5823,Z1875,Z1875⟩,⟨Z2646,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z239 65),Z4079,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1335 90),Z5285,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2051,(R Z6272 u16 16),Z2051,Z2051⟩,⟨(R Z2836 u87 87),(R Z7293 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u43 Z522 43),Z4490,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1451 90),(R Z5536 u87 87),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2232 107),(R Z6574 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3073 u64 64),(R (R (R Z7433 u24 24) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z758,Z4682,Z758,Z758⟩,⟨Z1626,Z5711,Z1626,Z1626⟩,⟨Z2479,Z6811,Z2479,Z2479⟩,⟨Z3489,(R (R Z7657 u24 24) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1041,Z5048,Z1041,Z1041⟩,⟨(R u109 Z1918 109),Z5956,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2670,(R Z7055 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z341,(R Z4200 u87 87),Z341,Z341⟩,⟨Z1361,(R Z5331 u87 87),Z1361,Z1361⟩,⟨(R u8 Z2069 8),Z6336,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2872,(R (R Z7323 u16 16) u94 94),Z2872,Z2872⟩⟩,⟨⟨(R Z586 u16 16),Z4526,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1489,(R Z5560 u87 87),Z1489,Z1489⟩,⟨(R u43 Z2248 43),Z6632,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R (R Z7538 u64 64) u94 94) u128 128),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u78 Z819 78),Z4933,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5733,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),(R (R (R Z6855 u64 64) u94 94) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3575,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3830,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u22 Z1113 22),(R Z5229 u87 87),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1967,(R Z6068 u94 94),Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z7103,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4268,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1400,Z5366,Z1400,Z1400⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6446 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2946,(R Z7358 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z614,Z4568,Z614,Z614⟩,⟨Z1572,Z5657,Z1572,Z1572⟩,⟨(R u45 Z2299 45),(R Z6719 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3317,(R (R (R Z7577 u24 24) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z936,(R Z4971 u87 87),Z936,Z936⟩,⟨Z1770,Z5763,Z1770,Z1770⟩,⟨(R u113 Z2549 113),(R Z6889 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3620,(R (R (R Z7796 u64 64) u94 94) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,(R (R Z7847 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z999,Z5007,Z999,Z999⟩,⟨Z1849,Z5798,Z1849,Z1849⟩,⟨(R u113 Z2612 113),Z6961,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z194,Z3882,Z194,Z194⟩,⟨(R (R Z1253 u72 72) u86 86),Z5268,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R Z2022 u47 47),Z6204,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u63 Z2792 63),(R (R Z7214 u64 64) u128 128),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4412 u87 87),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1435 u26 26),(R Z5522 u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2214 43),(R Z6498 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7399 u24 24),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u78 Z708 78),Z4624,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u63 Z1592 63),Z5688,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u45 Z2330 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3433,(R (R Z7631 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1029,Z5029,Z1029,Z1029⟩,⟨Z1881,Z5829,Z1881,Z1881⟩,⟨Z2651,(R Z7003 u94 94),Z2651,Z2651⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z4084,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R u90 Z1342 90),Z5289,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2055,Z6298,Z2055,Z2055⟩,⟨Z2840,(R Z7301 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z542 107),Z4498,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1455 90),(R Z5542 u87 87),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2236 107),(R Z6584 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3087,(R Z7457 u94 94),Z3087,Z3087⟩⟩,⟨⟨Z773,Z4700,Z773,Z773⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5717,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2485 u110 110) u128 128),Z6815,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,⟨Z3498,(R Z7662 u24 24),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1089 u86 86) u87 87),Z5197,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨(R u109 Z1931 109),(R Z5982 u24 24),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2674,(R Z7064 u16 16),Z2674,Z2674⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4216,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1371,Z5352,Z1371,Z1371⟩,⟨Z2080,(R Z6354 u24 24),Z2080,Z2080⟩,⟨Z2879,(R Z7328 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R Z590 u16 16),Z4532,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1505,(R Z5568 u87 87),Z1505,Z1505⟩,⟨(R u43 Z2252 43),Z6664,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3151 109),(R (R Z7560 u64 64) u128 128),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4942,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5739,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2520 113),Z6863,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3585,(R (R Z7765 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3843,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1159,Z5247,Z1159,Z1159⟩,⟨Z1979,Z6088,Z1979,Z1979⟩,⟨(R u113 Z2720 113),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4294,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,Z5374,Z1408,Z1408⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6456 u24 24),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R Z7366 u16 16) u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z618,Z4574,Z618,Z618⟩,⟨(R u63 Z1576 63),Z5664,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u45 Z2307 45),Z6724,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3327,Z7589,Z3327,Z3327⟩⟩,⟨⟨Z959,(R Z4975 u87 87),Z959,Z959⟩,⟨Z1775,Z5769,Z1775,Z1775⟩,⟨(R u113 Z2553 113),(R Z6917 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3639,Z7803,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1009,Z5013,Z1009,Z1009⟩,⟨Z1857,Z5804,Z1857,Z1857⟩,⟨(R u113 Z2617 113),Z6967,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1279 u26 26),Z5272,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2035,(R Z6234 u16 16),Z2035,Z2035⟩,⟨(R u63 Z2801 63),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4476,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1443 90),(R Z5526 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2223 43),(R Z6536 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3041 107),Z7417,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z4632,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1610,Z5694,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6789,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3439,(R Z7647 u24 24),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1033,Z5033,Z1033,Z1033⟩,⟨Z1885,Z5840,Z1885,Z1885⟩,⟨Z2659,(R (R Z7021 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨Z300,Z4096,Z300,Z300⟩,⟨(R u90 Z1349 90),Z5298,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u8 Z2059 8),Z6312,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2852,(R Z7307 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z551 107),Z4514,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1464,(R Z5547 u87 87),Z1464,Z1464⟩,⟨(R u107 Z2240 107),(R Z6594 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3101 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u78 Z804 78),Z4925,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1659,Z5721,Z1659,Z1659⟩,⟨(R u49 Z2505 49),(R Z6821 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3506,(R (R (R Z7677 u24 24) u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1094 u87 87),Z5201,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1949,Z6012,Z1949,Z1949⟩,⟨Z2678,(R Z7073 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u8 Z354 8),Z4226,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1391,Z5356,Z1391,Z1391⟩,⟨Z2087,(R Z6416 u94 94),Z2087,Z2087⟩,⟨(R Z2888 u128 128),(R (R (R Z7334 u16 16) u24 24) u94 94),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z602,Z4539,Z602,Z602⟩,⟨(R Z1513 u94 94),(R Z5574 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2272 107),(R (R Z6686 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128),(R Z7568 u24 24),(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4946,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1744,Z5753,Z1744,Z1744⟩,⟨(R u49 Z2524 49),Z6869,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3598,(R Z7777 u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z176,Z3858,Z176,Z176⟩,⟨Z1163,Z5252,Z1163,Z1163⟩,⟨Z1988,Z6112,Z1988,Z1988⟩,⟨(R u22 Z2750 22),(R Z7141 u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z459,(R Z4376 u87 87),Z459,Z459⟩,⟨Z1413,Z5382,Z1413,Z1413⟩,⟨Z2177,(R Z6464 u24 24),Z2177,Z2177⟩,⟨(R u90 Z2982 90),(R Z7377 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4592,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1580,Z5668,Z1580,Z1580⟩,⟨(R u45 Z2311 45),Z6742,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3351,(R Z7601 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z982,Z4993,Z982,Z982⟩,⟨Z1781,Z5775,Z1781,Z1781⟩,⟨(R u113 Z2557 113),(R Z6927 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3649,(R (R Z7814 u64 64) u128 128),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,Z5017,Z1019,Z1019⟩,⟨Z1863,Z5817,Z1863,Z1863⟩,⟨Z2636,(R (R Z6973 u24 24) u94 94),Z2636,Z2636⟩⟩,⟨⟨(R u65 Z231 65),(R Z4065 u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 Z1286 90),Z5279,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2047,(R Z6256 u16 16),Z2047,Z2047⟩,⟨Z2816,(R (R Z7277 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z512,Z4484,Z512,Z512⟩,⟨Z1447,(R Z5532 u87 87),Z1447,Z1447⟩,⟨(R u107 Z2227 107),(R (R Z6566 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3056,(R (R Z7425 u24 24) u94 94),Z3056,Z3056⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4660,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5702,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6807,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3464,(R (R Z7652 u24 24) u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1037,Z5042,Z1037,Z1037⟩,⟨Z1889,Z5853,Z1889,Z1889⟩,⟨Z2665,(R (R Z7030 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u8 Z309 8),Z4106,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5304,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u8 Z2065 8),Z6326,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7316 u16 16),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4519,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1471,(R Z5553 u87 87),Z1471,Z1471⟩,⟨(R u43 Z2244 43),Z6612,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3105,(R (R Z7500 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z810,Z4929,Z810,Z810⟩,⟨(R (R Z1674 u94 94) u128 128),Z5727,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2509 113),(R Z6849 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3553,(R (R (R Z7687 u24 24) u64 64) u128 128),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1103 22),(R Z5224 u87 87),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1962,(R Z6054 u24 24),Z1962,Z1962⟩,⟨(R u49 Z2688 49),(R (R Z7094 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4240,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1395,Z5360,Z1395,Z1395⟩,⟨(R Z2098 u72 72),Z6432,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u49 Z2902 49),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z609,Z4556,Z609,Z609⟩,⟨(R Z1517 u94 94),Z5653,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2276 107),(R (R Z6708 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7573 u24 24),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4967 u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1754,Z5757,Z1754,Z1754⟩,⟨(R u49 Z2528 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3615,(R (R (R Z7786 u64 64) u94 94) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z183,Z3862,Z183,Z183⟩,⟨Z1168,Z5258,Z1168,Z1168⟩,⟨(R Z1994 u110 110),(R Z6136 u94 94),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u126 Z2768 126),Z7152,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4388 u87 87),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1421,Z5390,Z1421,Z1421⟩,⟨Z2201,(R Z6474 u24 24),Z2201,Z2201⟩,⟨(R u90 Z2987 90),(R Z7384 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u109 Z657 109),Z4600,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1584,Z5674,Z1584,Z1584⟩,⟨(R u109 Z2321 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3392,Z7613,Z3392,Z3392⟩⟩,⟨⟨Z986,Z4997,Z986,Z986⟩,⟨Z1807,Z5783,Z1807,Z1807⟩,⟨(R u49 Z2578 49),(R Z6934 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3656,Z7823,Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34467 ok34467)
