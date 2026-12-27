import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s26785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 954873077803057180) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644899552838074382) (lf 138546787516480) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946257) (lf 104466221613076) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 92919001325701) (lf 917539) (lf 92919001325701) (lf 92919001325701)) (node (lf 8929061901273685835922) (lf 9371864810638310735902) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1826967) (lf 12617777235) (lf 1826967) (lf 1826967)) (node (lf 16980598971) (lf 1099008062188847212) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422724115) (lf 711652311524687896) (lf 3422724115) (lf 3422724115)) (node (lf 1135011022429913260) (lf 123157785346106) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1585320401457315920) (lf 747685508200841224) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326223) (lf 7674701316454277955634) (lf 3326223) (lf 3326223))) (node (node (lf 10551960982613777399822) (lf 918821190502694940) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729259970569) (lf 1144016572148334650) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040680) (lf 747674507715854348) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375437))) (node (node (node (lf 7158066364012550996100) (lf 1135014318682636312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167038635) (lf 1144030862041055260) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192783) (lf 1144026463994773580) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727329415221) (lf 1071946882005975076) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11476787339) (lf 139651064447102) (lf 11476787339) (lf 11476787339)) (node (lf 103366241173668) (lf 837769597523804200) (lf 103366241173668) (lf 103366241173668)) (node (lf 1007643) (lf 950352991003951142) (lf 1007643) (lf 1007643)) (node (lf 16980549869) (lf 1071946878650089508) (lf 16980549869) (lf 16980549869))) (node (node (lf 1677910023) (lf 123155503644696) (lf 1677910023) (lf 1677910023)) (node (lf 139650796044470) (lf 116561923440716) (lf 139650796044470) (lf 139650796044470)) (node (lf 1892547) (lf 8781388844198808289288) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 1099008059235991608) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 92366493253660) (lf 303139) (lf 303139)) (node (lf 936859236700815496) (lf 1135023666544738388) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449960491) (lf 1071960074803331084) (lf 7449960491) (lf 7449960491)) (lf 3359067))) (node (node (node (lf 13221601413) (lf 138551552344092) (lf 13221601413) (lf 13221601413)) (node (lf 11611234445) (lf 123155906297886) (lf 11611234445) (lf 11611234445)) (node (lf 1008921229322191048) (lf 116011094310920) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16980549813) (lf 1062942981286101034) (lf 16980549813) (lf 16980549813))) (node (node (lf 918828891447050372) (lf 1135017070347386952) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638497305) (lf 123156845821996) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956932425629850) (lf 114354779979832) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783983) (lf 846770199574429734) (lf 17114783983) (lf 17114783983))) (node (node (lf 10330573028832560988180) (lf 7527109335172172431384) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 46734412161093) (lf 139653010145376) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 855787292420718600) (lf 7852564549) (lf 7852564549)) (node (lf 3309867) (lf 1071986466303623276) (lf 3309867) (lf 3309867))) (node (node (lf 125906229502117) (lf 17046683676) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551710733) (lf 9298086856935755857978) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 936852086116188174) (lf 62129722466349) (lf 62129722466349)) (lf 3211625))) (node (node (node (lf 40134926082057) (lf 1135014319085289502) (lf 40134926082057) (lf 40134926082057)) (node (lf 11289668610479358230546) (lf 1144014371514466334) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 729159) (lf 1098994316951322636) (lf 729159) (lf 729159)) (node (lf 17114783987) (lf 114361827065936) (lf 17114783987) (lf 17114783987))) (node (node (lf 10805698697) (lf 100065758904344) (lf 10805698697) (lf 10805698697)) (node (lf 105015911276715) (lf 139650057355316) (lf 105015911276715) (lf 105015911276715)) (node (lf 16980353237) (lf 1071979319612260414) (lf 16980353237) (lf 16980353237)) (node (lf 3326211) (lf 1062942977796014122) (lf 3326211) (lf 3326211))) (node (node (lf 3959676955) (lf 9298077831044803428376) (lf 3959676955) (lf 3959676955)) (node (lf 7822338331541218279556) (lf 1008905279020466228) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986815079) (lf 738678309214519308) (lf 7986815079) (lf 7986815079)) (lf 3375425)) (node (node (lf 1035927981128999074) (lf 139650191573020) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 130306960629957) (lf 1144024264971190336) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413527748780) (lf 801730896981164052) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3195253)))) (node (node (node (node (lf 155659) (lf 3539327) (lf 155659) (lf 155659)) (node (lf 128104447402121) (lf 927853678659469340) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405532717199) (lf 8265060189303468556360) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657386792662171752) (lf 134153036005396) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 110512261243017) (lf 16913031292) (lf 110512261243017) (lf 110512261243017)) (node (lf 64325255864371) (lf 9371900839435329765406) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568218308758) (lf 122608298491966) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 16846315707) (lf 8781397866791225835556) (lf 16846315707) (lf 16846315707))) (node (node (lf 945853788618670227) (lf 819747501359038488) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 138551150149804) (lf 13422362688) (lf 138551150149804) (lf 138551150149804)) (node (lf 843877) (lf 882793497022201864) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 127555966140472) (lf 3408153) (lf 3408153))) (node (node (lf 88521357582479) (lf 1134993975837704220) (lf 88521357582479) (lf 88521357582479)) (node (lf 99135754527523827993837576) (lf 116560447045696) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13282160193960214593576) (lf 7010528436916257636364) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3359055))) (node (node (node (lf 2483101701) (lf 1335324) (lf 2483101701) (lf 2483101701)) (node (lf 1053936882281627786) (lf 92369580261406) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192777) (lf 9372081009808703979598) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727329169461) (lf 91270202982438) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7453250302387237781643) (lf 1008913531397734458) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134153036538020) (lf 8264979106917989695528) (lf 134153036538020) (lf 134153036538020)) (node (lf 1810635) (lf 116011094589482) (lf 1810635) (lf 1810635)) (node (lf 16980484285) (lf 936852087592583204) (lf 16980484285) (lf 16980484285))) (node (node (lf 12282175639) (lf 7379508360984463310872) (lf 12282175639) (lf 12282175639)) (node (lf 175926223028280) (lf 139651667968076) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925283) (lf 8560036922513145774088) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 1071961177536184382) (lf 3227941) (lf 3227941))) (node (node (lf 1351843) (lf 94565516541980) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 1144052856032051324) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 87970459844622) (lf 15906726091) (lf 15906726091)) (lf 3318163))) (node (node (node (lf 1006706695) (lf 13087522846) (lf 1006706695) (lf 1006706695)) (node (lf 11611185293) (lf 6862999530218191224862) (lf 11611185293) (lf 11611185293)) (node (lf 1990867) (lf 116007872135180) (lf 1990867) (lf 1990867)) (node (lf 139104664461525) (lf 882803394237464626) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1216014781350232070) (lf 1144026468625399884) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 34638576115755) (lf 7527082324569524437036) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389402717) (lf 122608298721342) (lf 8389402717) (lf 8389402717)) (node (lf 17114833121) (lf 1062940778772758566) (lf 17114833121) (lf 17114833121))) (node (node (lf 87971199107208) (lf 9297996766251510611992) (lf 87971199107208) (lf 87971199107208)) (node (lf 97926681115941660810297348) (lf 837769598329110580) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 1062952875280138248) (lf 16443580645) (lf 16443580645)) (lf 3195187)) (node (node (lf 8412526040113757855906) (lf 927840484519739420) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 59928551661581) (lf 1008908578629353530) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824868412175078228012) (lf 91270202834964) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3178861))) (node (node (node (lf 79791760605869319544422404) (lf 1491107) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 133602945179827) (lf 7822257243650597011486) (lf 133602945179827) (lf 133602945179827)) (node (lf 974931) (lf 14966587412) (lf 974931) (lf 974931)) (node (lf 2023669) (lf 134153036365940) (lf 2023669) (lf 2023669))) (node (node (lf 1712271) (lf 927825091356753944) (lf 1712271) (lf 1712271)) (node (lf 102816351084699) (lf 13691699276) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 1099008065611399276) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 1044938479052324906) (lf 3211529) (lf 3211529))) (node (node (lf 12550627475) (lf 9371900836136794882072) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 954862084565925940) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 87970325921804) (lf 16040927463) (lf 16040927463)) (lf 3506497)) (node (node (lf 1384489) (lf 1008908577555300380) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132676) (lf 1144026463994478656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324303) (lf 1098968476816801812) (lf 69826438324303) (lf 69826438324303)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 13087473688) (lf 1204357) (lf 1204357)) (node (lf 15637749897) (lf 1135019264605519900) (lf 15637749897) (lf 15637749897)) (node (lf 8781650092566125265038) (lf 927851481917931592) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 747687708834709540) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885787659) (lf 1135014320561684532) (lf 2885787659) (lf 2885787659)) (node (lf 31339638464533) (lf 1144001175227334686) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288969) (lf 134154579869812) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050675347548) (lf 7674611236765148987428) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 46731190542357) (lf 98966247473176) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823350956063) (lf 15033172032) (lf 69823350956063) (lf 69823350956063)) (node (lf 106994141370981130044981282) (lf 1098966279136378888) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 936853181466918968) (lf 3391773) (lf 3391773))) (node (node (lf 8191210140627843104910) (lf 100066832744476) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595147973) (lf 918844287360794696) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 936825693676175372) (lf 15638241481) (lf 15638241481)) (lf 3539279))) (node (node (node (lf 4630618117) (lf 13087719452) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 98966650126366) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448525) (lf 1144030862041284692) (lf 14027448525) (lf 14027448525)) (node (lf 112434676543674628493180980) (lf 1062940782262845478) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9887797121270128132100) (lf 112163272884288) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 855784546461073558) (lf 9298113868637915480104) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056415) (lf 1044951123436044330) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 1098981674178215972) (lf 2089087) (lf 2089087))) (node (node (lf 12282224791) (lf 9297969744653746339864) (lf 12282224791) (lf 12282224791)) (node (lf 21475369016) (lf 138552290541646) (lf 21475369016) (lf 21475369016)) (node (lf 1876069) (lf 7674611221371986198536) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 1062957276816310340) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 524316) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 102262098100282) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 103364831592462) (lf 16040943787) (lf 16040943787)) (lf 3473761))) (node (node (node (lf 10134560903) (lf 900827138461597726) (lf 10134560903) (lf 10134560903)) (node (lf 15906218125) (lf 7822230222052832739358) (lf 15906218125) (lf 15906218125)) (node (lf 102762974726248130400632900) (lf 116007872430092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298262528114529304756) (lf 12617777208) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 13892706439) (lf 1135030264486920288) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124557991190806554) (lf 12080119860) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241820701) (lf 122609506680912) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 936852087726800934) (lf 3162371) (lf 3162371))) (node (node (lf 10738671752) (lf 954846689523925016) (lf 10738671752) (lf 10738671752)) (node (lf 112713432342661) (lf 1135007173736103988) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 7674728314962298044424) (lf 15906676933) (lf 15906676933)) (lf 3178809)) (node (node (lf 1368103) (lf 1144013269854748700) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 1144016568390123578) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 12617777172) (lf 139104127590605) (lf 139104127590605)) (lf 3375473))) (node (node (node (lf 11342520455) (lf 1597504) (lf 11342520455) (lf 11342520455)) (node (lf 102816619585683) (lf 900806791725056030) (lf 102816619585683) (lf 102816619585683)) (node (lf 581655) (lf 116011630624788) (lf 581655) (lf 581655)) (node (lf 2056315) (lf 1098986071956291652) (lf 2056315) (lf 2056315))) (node (node (lf 14027071629) (lf 1143997876691763224) (lf 14027071629) (lf 14027071629)) (node (lf 9224227824150619963546) (lf 1491056) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 7231754255613330292744) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 8707718980185845383210) (lf 3178765) (lf 3178765))) (node (node (lf 10478164980977407000588) (lf 1134990677303492632) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490512007) (lf 9298167918430513791028) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 1044923083876270092) (lf 16040911047) (lf 16040911047)) (lf 3195205)) (node (node (lf 31338833174537) (lf 113254932676636) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854107422429315212) (lf 1135020364117164096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773452495) (lf 97860293378068) (lf 140203773452495) (lf 140203773452495)) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 918841536568459288) (lf 1597575) (lf 1597575)) (node (lf 10994736873683535806474) (lf 1135020364117164060) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750412365) (lf 8265069198701746569292) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846315699) (lf 103365100175396) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403029131) (lf 112163273752652) (lf 10403029131) (lf 10403029131)) (node (lf 103915996995749) (lf 11274813480) (lf 103915996995749) (lf 103915996995749)) (node (lf 1007709) (lf 116011094540324) (lf 1007709) (lf 1007709)) (node (lf 1711436585663037532) (lf 103365099323428) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 83418980840614172431630340) (lf 109961363914776) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 140200551866551) (lf 112163608428616) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876163) (lf 7010501413119470108680) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 1098992666072973368) (lf 3522845) (lf 3522845))) (node (node (lf 123705863954585) (lf 918826688060915740) (lf 123705863954585) (lf 123705863954585)) (node (lf 128107132035269) (lf 1135019268498227276) (lf 128107132035269) (lf 128107132035269)) (node (lf 1049465172316979368) (lf 882808890453426188) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424597))) (node (node (node (lf 9463472261) (lf 123158389325852) (lf 9463472261) (lf 9463472261)) (node (lf 1351139264859291684) (lf 109961766567966) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 123709085556937) (lf 1004392885984198664) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662517) (lf 103365502828586) (lf 16443662517) (lf 16443662517))) (node (node (lf 11610988677) (lf 138549404860480) (lf 11610988677) (lf 11610988677)) (node (lf 1107989974220062870) (lf 109962706092076) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728667) (lf 950367285460631602) (lf 1728667) (lf 1728667)) (node (lf 14093884494345342271550) (lf 8707800041680603316260) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 31337759285257) (lf 918834389742878744) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 138552693194836) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1044909887320424456) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 1098992670905106512) (lf 3326247) (lf 3326247))) (node (node (lf 99517413531813) (lf 14227767324) (lf 99517413531813) (lf 99517413531813)) (node (lf 8634004080183119200394) (lf 9298059835337991585850) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 765690005736996878) (lf 1941613) (lf 1941613)) (lf 3162467))) (node (node (node (lf 11208417415) (lf 954870333990141982) (lf 11208417415) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 100066161852446) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098999269653364932) (lf 1004407179904008204) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023667) (lf 129753110380600) (lf 2023667) (lf 2023667))) (node (node (lf 927828394254614662) (lf 1144052856904466556) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 138001528627387) (lf 116560312827956) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101305045) (lf 129757338894444) (lf 15101305045) (lf 15101305045)) (node (lf 3252619) (lf 103365501976618) (lf 3252619) (lf 3252619))) (node (node (lf 1946378251) (lf 1143997876692058136) (lf 1946378251) (lf 1946378251)) (node (lf 117111747289221) (lf 9297996781644673400884) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 8781695088973470040072) (lf 15369543845) (lf 15369543845)) (lf 3522875)) (node (node (lf 10847144904496058220550) (lf 112162400469020) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121510062301381) (lf 954873077803057216) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413930598604) (lf 127554087092244) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3482023))) (node (node (node (lf 110512261111943) (lf 14228676692) (lf 110512261111943) (lf 110512261111943)) (node (lf 6863008549520194945170) (lf 1008893184392560670) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2023635) (lf 116009483894820) (lf 2023635) (lf 2023635)) (node (lf 8523833403) (lf 1062977066146562152) (lf 8523833403) (lf 8523833403))) (node (node (lf 1712265) (lf 7379409281792660979736) (lf 1712265) (lf 1712265)) (node (lf 139100906021045) (lf 109963645616186) (lf 139100906021045) (lf 139100906021045)) (node (lf 12986944728738600517712) (lf 87970057191432) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162383) (lf 855787295239290930) (lf 3162383) (lf 3162383))) (node (node (lf 1279072873654419468) (lf 10603446300) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8486430125394151096454) (lf 918836590779400250) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 846766899294666764) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 57728185999397) (lf 138546787123228) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465414) (lf 1135023662652096576) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139654017663182) (lf 114354578456596) (lf 139654017663182) (lf 139654017663182)) (lf 3473789))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 128104447402149) (lf 1008916274136809500) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912858300615) (lf 139646433361984) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856913489) (lf 114361826410516) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11342651529) (lf 917571) (lf 11342651529) (lf 11342651529)) (node (lf 1482805) (lf 8265096195010743402526) (lf 1482805) (lf 1482805)) (node (lf 2023623) (lf 14161510560) (lf 2023623) (lf 2023623)) (node (lf 17114816755) (lf 747687701855387684) (lf 17114816755) (lf 17114816755))) (node (node (lf 10403111059) (lf 9297870665461944008728) (lf 10403111059) (lf 10403111059)) (node (lf 138551150198964) (lf 12483166266) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101304993) (lf 765699906710355976) (lf 15101304993) (lf 15101304993)) (node (lf 3178773) (lf 104466221613112) (lf 3178773) (lf 3178773))) (node (node (lf 10551960982613777367054) (lf 927828389891653660) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729796874249) (lf 109963377180736) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 846767998806310924) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391821))) (node (node (node (lf 1089541) (lf 1144021517937393688) (lf 1089541) (lf 1089541)) (node (lf 129204227498123) (lf 1144037459110920220) (lf 129204227498123) (lf 129204227498123)) (node (lf 53331750395977) (lf 954876378217087054) (lf 53331750395977) (lf 53331750395977)) (node (lf 64329148440629) (lf 1098968479770247204) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 13624270987) (lf 102258876825635) (lf 13624270987) (lf 13624270987)) (node (lf 1098981675319574692) (lf 100066832941096) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 104576584825608356753915930) (lf 116011094556710) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549853) (lf 1098968476816965668) (lf 16980549853) (lf 16980549853))) (node (node (lf 10268893331) (lf 10201464856) (lf 10268893331) (lf 10268893331)) (node (lf 139650796044446) (lf 123158993305676) (lf 139650796044446) (lf 139650796044446)) (node (lf 1892515) (lf 747672308692598792) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 936853188714823742) (lf 3522847) (lf 3522847))) (node (node (lf 319523) (lf 1144006672784883740) (lf 319523) (lf 319523)) (node (lf 1044945627757707400) (lf 1144030865799495764) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7181262891) (lf 1098981672567603212) (lf 7181262891) (lf 7181262891)) (lf 3391835))) (node (node (node (lf 13221798021) (lf 139651063988252) (lf 13221798021) (lf 13221798021)) (node (lf 15906218155) (lf 10604118046) (lf 15906218155) (lf 15906218155)) (node (lf 696403) (lf 122608164077576) (lf 696403) (lf 696403)) (node (lf 16443547861) (lf 1098971778305130538) (lf 16443547861) (lf 16443547861))) (node (node (lf 1171471) (lf 1144024269602144328) (lf 1171471) (lf 1171471)) (node (lf 35737953443865) (lf 11543642156) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810525) (lf 127557509644344) (lf 1810525) (lf 1810525)) (node (lf 17114718399) (lf 103365233541158) (lf 17114718399) (lf 17114718399))) (node (node (lf 10330573028832560988168) (lf 7822257240352062128152) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 55530505183301) (lf 16912449648) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852564517) (lf 882808890184990728) (lf 7852564517) (lf 7852564517)) (node (lf 3326251) (lf 1099008064067895404) (lf 3326251) (lf 3326251))) (node (node (lf 125905692565637) (lf 98960341893148) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928820162629) (lf 8265096210403906191418) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 1044938477173276686) (lf 68726792233005) (lf 68726792233005)) (lf 3228009))) (node (node (node (lf 9740061028098481635332) (lf 1144021518340046878) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11289920812058490978322) (lf 837756396404949022) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 974937) (lf 950352989393338382) (lf 974937) (lf 974937)) (node (lf 16577880247) (lf 127555966599272) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171593) (lf 837753097467166744) (lf 1171593) (lf 1171593)) (node (lf 105015911276699) (lf 12483739706) (lf 105015911276699) (lf 105015911276699)) (node (lf 16980353229) (lf 950373883738456132) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 855787294702420010) (lf 3350935) (lf 3350935))) (node (node (lf 10671579283) (lf 9298086838244058185752) (lf 10671579283) (lf 10671579283)) (node (lf 8412634141899923931268) (lf 9298059832039456702516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 747685508469276684) (lf 7047274567) (lf 7047274567)) (lf 3408193)) (node (node (lf 1035920284480454790) (lf 102258876825628) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793800333) (lf 1008918473160097856) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 90163711868948) (lf 1957999) (lf 1957999)) (lf 3277173)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212987195422) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342749833) (lf 954875276826345500) (lf 11342749833) (lf 11342749833)) (node (lf 8781650092566125297862) (lf 918844282663174216) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657386792662171728) (lf 1062963868517138452) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7379454317793297612932) (lf 17047249022) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 29140480991253) (lf 9298167906335885885470) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288981) (lf 116011631378500) (lf 6510288981) (lf 6510288981)) (node (lf 16846250171) (lf 765702100364902436) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944596496403) (lf 7379454317788934766616) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564735) (lf 13690830912) (lf 1564735) (lf 1564735)) (node (lf 827459) (lf 936836692550746120) (lf 827459) (lf 827459)) (node (lf 3424537) (lf 129754989428792) (lf 3424537) (lf 3424537))) (node (node (lf 105014166282383) (lf 1144001175226662940) (lf 105014166282383) (lf 105014166282383)) (node (lf 99135754527527676485877768) (lf 123157516910656) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257865) (lf 7674611223571009454092) (lf 15638257865) (lf 15638257865)) (lf 3408207))) (node (node (node (lf 4630585349) (lf 548892) (lf 4630585349) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 7822176178857304195102) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12396644407632502292552) (lf 1008922872280514644) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 64328208916533) (lf 103365234393126) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1155085) (lf 1135014320964337722) (lf 1155085) (lf 1155085)) (node (lf 105015642841255) (lf 9297996775047603634216) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056413) (lf 1004407181917274154) (lf 2056413) (lf 2056413)) (node (lf 16980353213) (lf 1044938478649671716) (lf 16980353213) (lf 16980353213))) (node (node (lf 10671546515) (lf 7527082313574408159256) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028280) (lf 116562057658446) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990851) (lf 8781397851398063046664) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 1098982775300456510) (lf 3260709) (lf 3260709))) (node (node (lf 1368227) (lf 12080021532) (lf 1368227) (lf 1368227)) (node (lf 5302231115) (lf 918836583665762362) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 738678309348737038) (lf 15906726059) (lf 15906726059)) (lf 3375457))) (node (node (node (lf 2617319431) (lf 878300893987373086) (lf 2617319431) (lf 2617319431)) (node (lf 15906218149) (lf 7379508364282998194206) (lf 15906218149) (lf 15906218149)) (node (lf 1728659) (lf 116009215295500) (lf 1728659) (lf 1728659)) (node (lf 139104664461493) (lf 936846589766008882) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671480971) (lf 1008922877850550356) (lf 10671480971) (lf 10671480971)) (node (lf 11585104751532957909018) (lf 918834391085056044) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321693) (lf 116011631607876) (lf 6510321693) (lf 6510321693)) (node (lf 2089185) (lf 1071947978161717286) (lf 2089185) (lf 2089185))) (node (node (lf 10738671766) (lf 9371783742546483036184) (lf 10738671766) (lf 10738671766)) (node (lf 97926681115943859833552900) (lf 918834391621926964) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 1071960074534895624) (lf 15638241477) (lf 15638241477)) (lf 3227955)) (node (node (lf 8412490009117514285188) (lf 954862082686615580) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114947140) (lf 9298167921729048674362) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639757) (lf 93469226123284) (lf 139104127639757) (lf 139104127639757)) (lf 3244397))) (node (node (node (lf 9740205152083657170950) (lf 1597622) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 102816485367955) (lf 837756399626174494) (lf 102816485367955) (lf 102816485367955)) (node (lf 679959) (lf 116009885581332) (lf 679959) (lf 679959)) (node (lf 2023657) (lf 936856485370658884) (lf 2023657) (lf 2023657))) (node (node (lf 10805682313) (lf 954846689523630104) (lf 10805682313) (lf 10805682313)) (node (lf 7010609527555859234970) (lf 13825917006) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1040479) (lf 720652915320127496) (lf 1040479) (lf 1040479)) (node (lf 3227913) (lf 1062952877561839658) (lf 3227913) (lf 3227913))) (node (node (lf 12550627467) (lf 1008889886931681304) (lf 12550627467) (lf 12550627467)) (node (lf 5302198343) (lf 9298113875234985246772) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 103364831576076) (lf 16577798375) (lf 16577798375)) (lf 3522881)) (node (node (lf 31338833174565) (lf 1144016568389681180) (lf 31338833174565) (lf 31338833174565)) (node (lf 8117504253868195217548) (lf 954876376337989696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438291535) (lf 91263223513108) (lf 69826438291535) (lf 69826438291535)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 83567178965016) (lf 1597573) (lf 1597573)) (node (lf 1044928033423917192) (lf 1144026463994478620) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8781650092016033906830) (lf 954873079682203720) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 765702107344224292) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033271307) (lf 1144021519816441908) (lf 5033271307) (lf 5033271307)) (node (lf 64325255864357) (lf 9372080983420424912926) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288921) (lf 134155385176180) (lf 6510288921) (lf 6510288921)) (node (lf 1711436586065756268) (lf 801730897383931940) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 46732801155093) (lf 12215058456) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823216705567) (lf 917568) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892581) (lf 6125057697579801018376) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 1062957271447273528) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140627843072142) (lf 837761893560287260) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 110514274869385) (lf 1008916279908368456) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241449) (lf 1044912086343680012) (lf 15638241449) (lf 15638241449)) (lf 3342673))) (node (node (node (lf 2483200005) (lf 13086752796) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 12215107614) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085573321) (lf 9372081013107238862932) (lf 123709085573321) (lf 123709085573321)) (node (lf 13724936101521842143284) (lf 1098969579281874982) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 11610988683) (lf 116561319460928) (lf 11610988683) (lf 11610988683)) (node (lf 1107989974220161190) (lf 1008898683024703528) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826971) (lf 1062965521945559082) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902529118) (lf 7674701308757696561188) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12282159239) (lf 837769596450062360) (lf 12282159239) (lf 12282159239)) (node (lf 1597507) (lf 139651802185806) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 7674647250169005228040) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 1044949475376562256) (lf 3211559) (lf 3211559))) (node (node (lf 88255274378863047984037892) (lf 13422362652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980235) (lf 1135009369000771642) (lf 13758980235) (lf 13758980235)) (node (lf 16846250155) (lf 1098966279539032078) (lf 16846250155) (lf 16846250155)) (lf 3490145))) (node (node (node (lf 11208302727) (lf 918841536971112478) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 8264952079822667284510) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762089264516544363790356) (lf 116011094343692) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 107762877497400) (lf 2023543) (lf 2023543))) (node (node (lf 13892837519) (lf 1144037463741677664) (lf 13892837519) (lf 13892837519)) (node (lf 105016045559987) (lf 109963242962996) (lf 105016045559987) (lf 105016045559987)) (node (lf 8389369933) (lf 127557510332520) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 1044938478783889446) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 1008889885857677336) (lf 1269787) (lf 1269787)) (node (lf 125908377215173) (lf 7822257255745224917044) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 8560226073697495678984) (lf 15906676901) (lf 15906676901)) (lf 3359035)) (node (node (lf 1324080283297005574) (lf 102266795671580) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 130305886871749) (lf 9372080998813587701818) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 104464342564884) (lf 139104127590573) (lf 139104127590573)) (lf 3408241))) (node (node (node (lf 13490004103) (lf 13423370312) (lf 13490004103) (lf 13490004103)) (node (lf 133603213631667) (lf 918821190502973470) (lf 133603213631667) (lf 133603213631667)) (node (lf 974871) (lf 116012436029460) (lf 974871) (lf 974871)) (node (lf 8523849851) (lf 1062963872007028816) (lf 8523849851) (lf 8523849851))) (node (node (lf 1712269) (lf 86871619387416) (lf 1712269) (lf 1712269)) (node (lf 9224218816401005428890) (lf 16912924796) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2089183) (lf 7674476113383164837896) (lf 2089183) (lf 2089183)) (node (lf 3195149) (lf 8707800044979138199594) (lf 3195149) (lf 3195149))) (node (node (lf 1279072873654468628) (lf 1143997876692451352) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15503843527) (lf 9371954894725486215220) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 1062937482385784844) (lf 16040911015) (lf 16040911015)) (lf 3227973)) (node (node (lf 57728185999399) (lf 116553870213148) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898083468) (lf 1144027563506122816) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983758) (lf 103366038798356) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 954870333587488792) (lf 1204363) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 1008922871206674460) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843434573) (lf 927853680941187148) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056519836713138) (lf 882795697656070180) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476770955) (lf 116561320263764) (lf 11476770955) (lf 11476770955)) (node (lf 134702859460787) (lf 112161460944936) (lf 134702859460787) (lf 134702859460787)) (node (lf 761883) (lf 122608164306980) (lf 761883) (lf 761883)) (node (lf 16980599029) (lf 936838887815708708) (lf 16980599029) (lf 16980599029))) (node (node (lf 1237015) (lf 112160387203096) (lf 1237015) (lf 1237015)) (node (lf 140200551866527) (lf 123158724870216) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876131) (lf 7231862342004387381256) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 1062977062656868408) (lf 3359007) (lf 3359007))) (node (node (lf 15100813471) (lf 927833887449874460) (lf 15100813471) (lf 15100813471)) (node (lf 114912455598217) (lf 1008919578443251790) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 936852085981970444) (lf 1925227) (lf 1925227)) (lf 3473749))) (node (node (node (lf 11074084997) (lf 13087146012) (lf 11074084997) (lf 11074084997)) (node (lf 1351139264859242508) (lf 112160789856286) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 14027432137) (lf 950352988990685192) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576181) (lf 882798996190953514) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13758472325) (lf 138551552344128) (lf 13758472325) (lf 13758472325)) (node (lf 9076653868811560468630) (lf 112161729380396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 1062965522482430002) (lf 2056395) (lf 2056395)) (node (lf 17114816759) (lf 9002947946860493013028) (lf 17114816759) (lf 17114816759))) (node (node (lf 48929945329673) (lf 954863186761908248) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630403) (lf 139652204838996) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1062924286098341896) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 1062977068025610344) (lf 3162411) (lf 3162411))) (node (node (lf 125905692598437) (lf 15033171996) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679437) (lf 9298077849736501100602) (lf 1679437) (lf 1679437)) (node (lf 62129722662989) (lf 846770197963816974) (lf 62129722662989) (lf 62129722662989)) (lf 3309923))) (node (node (node (lf 13356032135) (lf 1008913529518686238) (lf 13356032135) (lf 13356032135)) (node (lf 1417385) (lf 954863187164561438) (lf 1417385) (lf 1417385)) (node (lf 120960574963908) (lf 950367282910494732) (lf 120960574963908) (lf 120960574963908)) (node (lf 2089207) (lf 134151156957240) (lf 2089207) (lf 2089207))) (node (node (lf 10805698701) (lf 711652306021744664) (lf 10805698701) (lf 10805698701)) (node (lf 103916399648939) (lf 123157382692916) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305037) (lf 130856045215854) (lf 15101305037) (lf 15101305037)) (node (lf 3285391) (lf 882798990016839722) (lf 3285391) (lf 3285391))) (node (node (lf 3959660571) (lf 7527172385566955733016) (lf 3959660571) (lf 3959660571)) (node (lf 125907840311429) (lf 900818886352961588) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041038983332) (lf 846754804666581004) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162431)) (node (node (lf 100616656707719) (lf 113261912113180) (lf 100616656707719) (lf 100616656707719)) (node (lf 130306155323589) (lf 1008916274136809536) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598572) (lf 129753110380564) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3506545))) (node (node (node (lf 10268778629) (lf 15033172003) (lf 10268778629) (lf 10268778629)) (node (lf 8929061901273753084066) (lf 86868935311390) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728663) (lf 122606553661476) (lf 1728663) (lf 1728663)) (node (lf 17114833147) (lf 1071984265401319528) (lf 17114833147) (lf 17114833147))) (node (node (lf 1712289) (lf 7526983234382605828120) (lf 1712289) (lf 1712289)) (node (lf 139100906021037) (lf 112162668904506) (lf 139100906021037) (lf 139100906021037)) (node (lf 12986944728738600517712) (lf 74770548949000) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211535) (lf 936852088532107314) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 100066161573916) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 927843790034157626) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 7010501415318493364236) (lf 62129454227529) (lf 62129454227529)) (lf 3408201)) (node (node (lf 57727112224777) (lf 139646432968732) (lf 57727112224777) (lf 57727112224777)) (node (lf 100948774286038799349235726) (lf 1144030862041055296) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139654017630414) (lf 129749620293652) (lf 139654017630414) (lf 139654017630414)) (lf 3506557))))) (node (node (node (node (node (lf 90119) (lf 3473791) (lf 90119) (lf 90119)) (node (lf 11342766217) (lf 1135017065582231580) (lf 11342766217) (lf 11342766217)) (node (lf 131405666967695) (lf 1144052852273938496) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722695761) (lf 127555966140436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13490135177) (lf 1597552) (lf 13490135177) (lf 13490135177)) (node (lf 31339638579237) (lf 954849989938020382) (lf 31339638579237) (lf 31339638579237)) (node (lf 1630359) (lf 14966816928) (lf 1630359) (lf 1630359)) (node (lf 17114816747) (lf 846768000416923684) (lf 17114816747) (lf 17114816747))) (node (node (lf 12013723795) (lf 9371657641756916432920) (lf 12013723795) (lf 12013723795)) (node (lf 138551150198956) (lf 138550948364346) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101206689) (lf 87970057486344) (lf 15101206689) (lf 15101206689)) (node (lf 3277077) (lf 107764756545592) (lf 3277077) (lf 3277077))) (node (node (lf 86441664369572064459407374) (lf 954849988058529820) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135754527527676485877828) (lf 112162400469056) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282128667113555558440) (lf 765688906225369100) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457357))) (node (node (node (lf 872488965) (lf 107212987154460) (lf 872488965) (lf 872488965)) (node (lf 837764100167843978) (lf 138546787516444) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62127843418185) (lf 1008919573745631310) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727329300565) (lf 765703206855852070) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 11476885643) (lf 102265520652346) (lf 11476885643) (lf 11476885643)) (node (lf 134153036538034) (lf 954863187835650088) (lf 134153036538034) (lf 134153036538034)) (node (lf 1827037) (lf 950357389318963242) (lf 1827037) (lf 1827037)) (node (lf 16980549821) (lf 855787294299766820) (lf 16980549821) (lf 16980549821))) (node (node (lf 10671562903) (lf 138548666662936) (lf 10671562903) (lf 10671562903)) (node (lf 139650796011678) (lf 13691125836) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990891) (lf 846767998537875464) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 1044939579771912254) (lf 3178789) (lf 3178789))) (node (node (lf 352291) (lf 11543085084) (lf 352291) (lf 352291)) (node (lf 1044949476249747592) (lf 123157517041760) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 8707718963693170966540) (lf 16040960235) (lf 16040960235)) (lf 3490139))) (node (node (node (lf 882795696314450053) (lf 878294296917508126) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 130303739125925) (lf 138549069316126) (lf 130303739125925) (lf 130303739125925)) (node (lf 1745107) (lf 1044957718224109576) (lf 1745107) (lf 1745107)) (node (lf 16443547829) (lf 97867272749106) (lf 16443547829) (lf 16443547829))) (node (node (lf 43432789794823) (lf 1008918479804039244) (lf 43432789794823) (lf 43432789794823)) (node (lf 1405154423310975000) (lf 138550008840236) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6510321749) (lf 127558314950712) (lf 6510321749) (lf 6510321749)) (node (lf 9408965512754617893054) (lf 936839987327336486) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10330573028832560971784) (lf 8264979098121896673304) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 97926090784102505085681668) (lf 17046683760) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 936852085713534984) (lf 6778560549) (lf 6778560549)) (node (lf 3391789) (lf 9002947961154144174142) (lf 3391789) (lf 3391789))) (node (node (lf 125906229436549) (lf 900818886352863260) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388872717) (lf 9298113878533520130106) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824881924623630630988) (lf 1062952875682791438) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3309929))) (node (node (node (lf 9740205143286557491204) (lf 13087703092) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 92487031319405306755432466) (lf 7379535385880762466334) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 729111) (lf 116011094360078) (lf 729111) (lf 729111)) (node (lf 17114783975) (lf 129754989854828) (lf 17114783975) (lf 17114783975))) (node (node (lf 1319055) (lf 900803493189877784) (lf 1319055) (lf 1319055)) (node (lf 105015911211163) (lf 1491008) (lf 105015911211163) (lf 105015911211163)) (node (lf 1135030266232471756) (lf 1062965523690389572) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3514795) (lf 882808892466692138) (lf 3514795) (lf 3514795))) (node (node (lf 10671579275) (lf 954846691403137048) (lf 10671579275) (lf 10671579275)) (node (lf 8412670170696942895236) (lf 9298077846437966217268) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 765699906978791436) (lf 7047274535) (lf 7047274535)) (lf 3440961)) (node (node (lf 8486322021408760414342) (lf 900822184887795740) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886822541) (lf 112157702848576) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574827) (lf 103365099159572) (lf 69826572574827) (lf 69826572574827)) (lf 3309941)))) (node (node (node (node (lf 1106053) (lf 107212584484888) (lf 1106053) (lf 1106053)) (node (lf 15637749925) (lf 1008918473160097820) (lf 15637749925) (lf 15637749925)) (node (lf 8191291231262545068174) (lf 7822347338732888768584) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657386792662138960) (lf 1071971067906097172) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1138699) (lf 107214598996020) (lf 1138699) (lf 1138699)) (node (lf 64324987412517) (lf 9371954882630858309662) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385289) (lf 116012436684880) (lf 5973385289) (lf 5973385289)) (node (lf 9372081034555501134010) (lf 846770199440212004) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 46731190509587) (lf 7822176175558769311768) (lf 46731190509587) (lf 46731190509587)) (node (lf 35738356244511) (lf 13825065024) (lf 35738356244511) (lf 35738356244511)) (node (lf 876647) (lf 1044923083607834632) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 130854501072952) (lf 3490073) (lf 3490073))) (node (node (lf 8191075032088930599054) (lf 11274616860) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485861384) (lf 138550679928896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257833) (lf 103363488710668) (lf 15638257833) (lf 15638257833)) (lf 3457359))) (node (node (node (lf 1409392645) (lf 1597468) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578863022218) (lf 94568603549726) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912858317001) (lf 9298167936022699835476) (lf 114912858317001) (lf 114912858317001)) (node (lf 13724936101522781798452) (lf 882796797167697958) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 42334217805837) (lf 109962102112320) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015642841239) (lf 1008898681950699560) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810587) (lf 950367284923760682) (lf 1810587) (lf 1810587)) (node (lf 139104664527037) (lf 1062952877159186468) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12282159251) (lf 7822230218754297856024) (lf 12282159251) (lf 12282159251)) (node (lf 21475369022) (lf 123159127523406) (lf 21475369022) (lf 21475369022)) (node (lf 1990819) (lf 765686707202113544) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 936856487249707076) (lf 3309861) (lf 3309861))) (node (node (lf 1400995) (lf 1490972) (lf 1400995) (lf 1400995)) (node (lf 7181295691) (lf 927843783054721082) (lf 7181295691) (lf 7181295691)) (node (lf 16846282987) (lf 747685508603494414) (lf 16846282987) (lf 16846282987)) (lf 3408225))) (node (node (node (lf 2617368583) (lf 100066498166814) (lf 2617368583) (lf 2617368583)) (node (lf 12684992653) (lf 7527082316872943042590) (lf 12684992653) (lf 12684992653)) (node (lf 1744981) (lf 950352989259120652) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 1044932980823097394) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13892706443) (lf 116561319690324) (lf 13892706443) (lf 13892706443)) (node (lf 11585104751532957843482) (lf 12215287860) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241820749) (lf 122608701374532) (lf 6241820749) (lf 6241820749)) (node (lf 2072801) (lf 855787294433984550) (lf 2072801) (lf 2072801))) (node (node (lf 10268885128) (lf 918817891968090136) (lf 10268885128) (lf 10268885128)) (node (lf 117111747322053) (lf 954863188640956468) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 7674701293364533772296) (lf 15638241445) (lf 15638241445)) (lf 3309875)) (node (node (lf 8412526037914533249156) (lf 1008905279020367900) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939109294114947084) (lf 9371954898024021098554) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 97867272699924) (lf 139104127639725) (lf 139104127639725)) (lf 3285391))) (node (node (node (lf 9740205152083657170948) (lf 13087752250) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 133603213615283) (lf 9297996769550045495326) (lf 133603213615283) (lf 133603213615283)) (node (lf 778263) (lf 14160429076) (lf 778263) (lf 778263)) (node (lf 2007273) (lf 1044942876427747396) (lf 2007273) (lf 2007273))) (node (node (lf 1155209) (lf 1008889885857382424) (lf 1155209) (lf 1155209)) (node (lf 9224227824150620029098) (lf 14228570196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778271) (lf 630578718380752904) (lf 778271) (lf 778271)) (node (lf 3293449) (lf 1071960076816597034) (lf 3293449) (lf 3293449))) (node (node (lf 837756402512576650) (lf 9298167903037351002136) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13893181639) (lf 9371900851529957670964) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 882793497290637324) (lf 15638257863) (lf 15638257863)) (lf 3547567)) (node (node (lf 22542605918217) (lf 109955995140124) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707800064226900869260) (lf 1008919572671742016) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503521126143666995278) (lf 93462246801428) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 83567380529176) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 954876376337989660) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1008916275210747976) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 801730904363253796) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885804043) (lf 12215148608) (lf 2885804043) (lf 2885804043)) (node (lf 64325255864341) (lf 12215189544) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973286937) (lf 950352990869733412) (lf 5973286937) (lf 5973286937)) (node (lf 1711436586065756252) (lf 846774597486788644) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 46731190509573) (lf 102264782405656) (lf 46731190509573) (lf 46731190509573)) (node (lf 1432213954964701214) (lf 16912449600) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1925349) (lf 738665109437841416) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 1062963868517138488) (lf 3473693) (lf 3473693))) (node (node (lf 8191210140077751713934) (lf 92363272028188) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035271) (lf 1135017069474971720) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 1062926485121597452) (lf 128108474212521) (lf 128108474212521)) (lf 3375445))) (node (node (node (lf 4630683653) (lf 116559171977244) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964941) (lf 102265185058846) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448521) (lf 1144052852273938544) (lf 14027448521) (lf 14027448521)) (node (lf 16980549875) (lf 801734202898137130) (lf 16980549875) (lf 16980549875))) (node (node (lf 13758472331) (lf 10939662400) (lf 13758472331) (lf 13758472331)) (node (lf 1107989974220161174) (lf 12215222316) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728715) (lf 1071972721200316458) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902398014) (lf 8560145024297365651492) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6715326495144419672198) (lf 100065759199256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 565315) (lf 123159530176596) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 103363220275208) (lf 7852597349) (lf 7852597349)) (node (lf 3227943) (lf 1062963873886077008) (lf 3227943) (lf 3227943))) (node (node (lf 88255274414891845003001860) (lf 13690830876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893197963) (lf 1144016568389730362) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 846766899428884494) (lf 15772246187) (lf 15772246187)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 954849988058570782) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 810734801861902366) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632852) (lf 122608164110348) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800691) (lf 114359947362360) (lf 8523800691) (lf 8523800691))) (node (node (lf 113810124955787) (lf 138551552344176) (lf 113810124955787) (lf 113810124955787)) (node (lf 105016045559979) (lf 112162266251316) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241755165) (lf 127558315638888) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 1062952877293404198) (lf 3219847) (lf 3219847))) (node (node (lf 2080612379) (lf 83570400428056) (lf 2080612379) (lf 2080612379)) (node (lf 117111478853765) (lf 8264979113515059462196) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 8707800026287440527368) (lf 16443547845) (lf 16443547845)) (lf 3391803)) (node (node (lf 1324114368224616482) (lf 12214337564) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 112713566560397) (lf 918844280247222336) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 107762877497364) (lf 130307497500845) (lf 130307497500845)) (lf 3441009))) (node (node (node (lf 92919001325703) (lf 13691805772) (lf 92919001325703) (lf 92919001325703)) (node (lf 133602945163411) (lf 927828389891932190) (lf 133602945163411) (lf 133602945163411)) (node (lf 103367511432038938879508502) (lf 127557509644308) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8389615731) (lf 1071971071261786192) (lf 8389615731) (lf 8389615731))) (node (node (lf 1319049) (lf 6862900447727854010392) (lf 1319049) (lf 1319049)) (node (lf 9224227823600260169882) (lf 17047142526) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826975) (lf 720654014831771656) (lf 1826975) (lf 1826975)) (node (lf 3244301) (lf 103366038847538) (lf 3244301) (lf 3244301))) (node (node (lf 1279072873654468620) (lf 9372080980121890029592) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13893165191) (lf 1135006070466281524) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 1098966279404814348) (lf 15503777959) (lf 15503777959)) (lf 3260741)) (node (node (lf 57727112241161) (lf 123151745286172) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 1008922871206674496) (lf 1695823) (lf 1695823)) (node (lf 139654017663206) (lf 1098976173398310932) (lf 139654017663206) (lf 139654017663206)) (lf 3416479)))) (node (node (node (node (lf 1597579) (lf 1008913529116033048) (lf 1597579) (lf 1597579)) (node (lf 10994736881380117200906) (lf 116555749425180) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750412361) (lf 1008918474234003532) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 936838893184614436) (lf 2007157) (lf 2007157))) (node (node (lf 13624254603) (lf 123158390030432) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573477) (lf 138549740404776) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007691) (lf 1004407181514620964) (lf 1007691) (lf 1007691)) (node (lf 16980599021) (lf 1044925280483213348) (lf 16980599021) (lf 16980599021))) (node (node (lf 1677910035) (lf 113259898847256) (lf 1677910035) (lf 1677910035)) (node (lf 140200551833759) (lf 139651399532616) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925351) (lf 7674584199774221926408) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 1071984262045827128) (lf 3408159) (lf 3408159))) (node (node (lf 15100813465) (lf 954855485616750620) (lf 15100813465) (lf 15100813465)) (node (lf 128106595131529) (lf 1135020368009855054) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 1044938477039058956) (lf 7449976939) (lf 7449976939)) (lf 3490133))) (node (node (node (lf 13221568645) (lf 138546786885660) (lf 13221568645) (lf 13221568645)) (node (lf 11611234469) (lf 113260301500446) (lf 11611234469) (lf 11611234469)) (node (lf 15101206733) (lf 116007603994632) (lf 15101206733) (lf 15101206733)) (node (lf 16980549861) (lf 936842191719497770) (lf 16980549861) (lf 16980549861))) (node (node (lf 13758734477) (lf 139648916504640) (lf 13758734477) (lf 13758734477)) (node (lf 35737953542185) (lf 113261241024556) (lf 35737953542185) (lf 35737953542185)) (node (lf 1663131) (lf 14161510456) (lf 1663131) (lf 1663131)) (node (lf 17114816751) (lf 8781695104366632828964) (lf 17114816751) (lf 17114816751))) (node (node (lf 10330428896601853558792) (lf 1135007171857055768) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1663171) (lf 15033303136) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1071931485487300616) (lf 7315693637) (lf 7315693637)) (node (lf 3195179) (lf 1071984267280367720) (lf 3195179) (lf 3195179))) (node (node (lf 99517145063557) (lf 917532) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928551710789) (lf 9371864826031473524794) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 103363622928398) (lf 68727060930637) (lf 68727060930637)) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 107212987826206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1409192) (lf 1008906382693105694) (lf 1409192) (lf 1409192)) (node (lf 134155184283858) (lf 950373879980359692) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023655) (lf 104466222415934) (lf 2023655) (lf 2023655))) (node (node (lf 1171597) (lf 756688302966538264) (lf 1171597) (lf 1171597)) (node (lf 103916399648923) (lf 12080513076) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980386013) (lf 134154580099188) (lf 16980386013) (lf 16980386013)) (node (lf 3293443) (lf 936842186350592042) (lf 3293443) (lf 3293443))) (node (node (lf 2080595987) (lf 8265060162915189489688) (lf 2080595987) (lf 2080595987)) (node (lf 125908377182341) (lf 918833285130879028) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 87970325626892) (lf 1892455) (lf 1892455)) (lf 3244351)) (node (node (lf 127005875314855) (lf 116560447045660) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724033677) (lf 109958679560256) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 130852622024724) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3539313))) (node (node (node (lf 11342520453) (lf 15033172035) (lf 11342520453) (lf 11342520453)) (node (lf 8929043885775664726162) (lf 1134993975837982750) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827015) (lf 116009886548010) (lf 1827015) (lf 1827015)) (node (lf 16980599027) (lf 1099005863165591656) (lf 16980599027) (lf 16980599027))) (node (node (lf 936836692953890952) (lf 7600770210677578252312) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 139100905971885) (lf 113262180548666) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401457348696) (lf 936823494652624904) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244303) (lf 1044938479589195826) (lf 3244303) (lf 3244303))) (node (node (lf 10551960965571011592206) (lf 86865713807388) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729796874309) (lf 1008908583326974010) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129453998121) (lf 7231862344203410636812) (lf 62129453998121) (lf 62129453998121)) (lf 3424585)) (node (node (lf 57728185999369) (lf 918844280247222300) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929465358) (lf 123152819290176) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696983758) (lf 130849266139156) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3539325))))) (node (node (node (node (node (lf 155655) (lf 3506559) (lf 155655) (lf 155655)) (node (lf 15637749927) (lf 1144024264971190300) (lf 15637749927) (lf 15637749927)) (node (lf 131405532717255) (lf 7600977402648716738632) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577312605488510992464) (lf 129754989428756) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13490266249) (lf 16912769148) (lf 13490266249) (lf 13490266249)) (node (lf 31339638579221) (lf 9298113863140357341214) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023575) (lf 116011228725310) (lf 2023575) (lf 2023575)) (node (lf 17114816699) (lf 8560036937906308562980) (lf 17114816699) (lf 17114816699))) (node (node (lf 12013756563) (lf 6641584554839210524696) (lf 12013756563) (lf 12013756563)) (node (lf 1135011022429913260) (lf 139650460008506) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1013431976714698912) (lf 103364831543304) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293461) (lf 114361826410552) (lf 3293461) (lf 3293461))) (node (node (lf 88521357615255) (lf 1008893184392282140) (lf 88521357615255) (lf 88521357615255)) (node (lf 99135754491495030974873608) (lf 113261912113216) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 13282160193960348811304) (lf 846770197829599244) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3490125))) (node (node (node (lf 1409359877) (lf 286748) (lf 1409359877) (lf 1409359877)) (node (lf 1053944578930204834) (lf 1144052852273938460) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62128917192781) (lf 1144027563506401358) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727329300533) (lf 801732003874881574) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13624500363) (lf 102259078201402) (lf 13624500363) (lf 13624500363)) (node (lf 134152566751396) (lf 1008906383364194344) (lf 134152566751396) (lf 134152566751396)) (node (lf 1810643) (lf 116009885696042) (lf 1810643) (lf 1810643)) (node (lf 16980484317) (lf 882808892064038948) (lf 16980484317) (lf 16980484317))) (node (node (lf 10268893319) (lf 139648178307096) (lf 10268893319) (lf 10268893319)) (node (lf 175926223028280) (lf 138552156323916) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925315) (lf 7674593206973476683784) (lf 1925315) (lf 1925315)) (node (lf 3195173) (lf 1062953978281427006) (lf 3195173) (lf 3195173))) (node (node (lf 417827) (lf 918828887084204060) (lf 417827) (lf 417827)) (node (lf 1044949476249731208) (lf 1135030263614505056) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16846266603) (lf 8707800028486463782924) (lf 16846266603) (lf 16846266603)) (lf 3539291))) (node (node (node (lf 1105927) (lf 10940039198) (lf 1105927) (lf 1105927)) (node (lf 12684992677) (lf 139648580960286) (lf 12684992677) (lf 12684992677)) (node (lf 1728707) (lf 950337596096102412) (lf 1728707) (lf 1728707)) (node (lf 16443416757) (lf 103366039699506) (lf 16443416757) (lf 16443416757))) (node (node (lf 1215988393071165446) (lf 1135019269370642508) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1531963) (lf 139649520484396) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 129756532932664) (lf 6510321741) (lf 6510321741)) (node (lf 2089213) (lf 1044926379994841126) (lf 2089213) (lf 2089213))) (node (node (lf 88520954929289) (lf 837753101091291160) (lf 88520954929289) (lf 88520954929289)) (node (lf 97926681079912863791333380) (lf 139654889193596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1044938476770623496) (lf 15906709733) (lf 15906709733)) (node (lf 3162419) (lf 8707800059272789360708) (lf 3162419) (lf 3162419))) (node (node (lf 6641602578041397330052) (lf 918833285130780700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928820162573) (lf 9371900854828492554298) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016382146554406048989228) (lf 90170691190804) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3342697))) (node (node (node (lf 9740205152082650513412) (lf 1490979) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 102816619602099) (lf 7527109338470707314718) (lf 102816619602099) (lf 102816619602099)) (node (lf 680007) (lf 14161281044) (lf 680007) (lf 680007)) (node (lf 17114783927) (lf 130854501482606) (lf 17114783927) (lf 17114783927))) (node (node (lf 14027071631) (lf 918817891967795224) (lf 14027071631) (lf 14027071631)) (node (lf 138001528610987) (lf 13423263816) (lf 138001528610987) (lf 138001528610987)) (node (lf 794719) (lf 1062965524495695952) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 936852087995236394) (lf 3178761) (lf 3178761))) (node (node (lf 12550660251) (lf 9298113859841822457880) (lf 12550660251) (lf 12550660251)) (node (lf 8412670172895966150788) (lf 9298086853637220974644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 801728703997820940) (lf 7449927719) (lf 7449927719)) (lf 3473729)) (node (node (lf 1035927981061849222) (lf 918836583665713180) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306960629901) (lf 1135019264605519936) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826572574799) (lf 936838887815544852) (lf 69826572574799) (lf 69826572574799)) (lf 3342709)))) (node (node (node (node (lf 1138821) (lf 878288798956634136) (lf 1138821) (lf 1138821)) (node (lf 128104447385737) (lf 112157702848540) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297806) (lf 8265069196502723313736) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1657386792527921232) (lf 1098992666072973332) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1006739467) (lf 1008913530995081268) (lf 1006739467) (lf 1006739467)) (node (lf 64324987412501) (lf 1134993975838375966) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385241) (lf 130852622024787) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 7010528450110397169700) (lf 2072701) (lf 2072701))) (node (node (lf 29139004497941) (lf 94568200896536) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823350956091) (lf 14227767360) (lf 69823350956091) (lf 69823350956091)) (node (lf 942183) (lf 1062937482117349384) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 134153036005432) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140627843104918) (lf 810740295393411100) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912455614661) (lf 139650191573056) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608430249) (lf 882782497342423052) (lf 128108608430249) (lf 128108608430249)) (lf 3490127))) (node (node (node (lf 2483134469) (lf 12215148572) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 9371720695450234617886) (lf 1417261) (lf 1417261)) (node (lf 123709085573325) (lf 1135023662652325972) (lf 123709085573325) (lf 123709085573325)) (node (lf 13724904574675183108148) (lf 1044926383753330726) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9887797112474035109892) (lf 109964249595968) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 100617327796375) (lf 92366493450280) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827019) (lf 950373881993625642) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 1071960076413943844) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10671546503) (lf 810731503327019032) (lf 10671546503) (lf 10671546503)) (node (lf 175926223028280) (lf 13825343566) (lf 175926223028280) (lf 175926223028280)) (node (lf 8929278100447367282850) (lf 846770197561163784) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 1044942878306795588) (lf 3326245) (lf 3326245))) (node (node (lf 1466531) (lf 12482723868) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 954865381221597242) (lf 13893214411) (lf 13893214411)) (node (lf 16040943819) (lf 765699907113009166) (lf 16040943819) (lf 16040943819)) (lf 3440993))) (node (node (node (lf 9597689991) (lf 107214598815774) (lf 9597689991) (lf 9597689991)) (node (lf 15906349229) (lf 7600869293167915466782) (lf 15906349229) (lf 15906349229)) (node (lf 64327135043605) (lf 950357387305697292) (lf 64327135043605) (lf 64327135043605)) (node (lf 134705544077493) (lf 1098976176351641650) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671480967) (lf 1144030866671910996) (lf 10671480967) (lf 10671480967)) (node (lf 11585104749883086422042) (lf 102266661453876) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8389369941) (lf 116012436914256) (lf 8389369941) (lf 8389369941)) (node (lf 17047716064) (lf 882808892198256678) (lf 17047716064) (lf 17047716064))) (node (node (lf 87971199107208) (lf 927825091357048856) (lf 87971199107208) (lf 87971199107208)) (node (lf 125907840344261) (lf 1008906384169500724) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 8560145008904202862600) (lf 16443613413) (lf 16443613413)) (lf 3326259)) (node (node (lf 8412526040113556504708) (lf 1135006070465789980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939107644646129676) (lf 1135009369001164858) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307900154029) (lf 10737877012) (lf 130307900154029) (lf 130307900154029)) (lf 3342703))) (node (node (node (lf 10268778631) (lf 1335360) (lf 10268778631) (lf 10268778631)) (node (lf 133602810945683) (lf 9371783745845017919518) (lf 133602810945683) (lf 133602810945683)) (node (lf 974919) (lf 14161510420) (lf 974919) (lf 974919)) (node (lf 16510779624) (lf 1062957274937262148) (lf 16510779624) (lf 16510779624))) (node (node (lf 1319053) (lf 83570400133144) (lf 1319053) (lf 1319053)) (node (lf 9224227824150620029082) (lf 15033876576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 846753704886501384) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 1098981674580869162) (lf 3326217) (lf 3326217))) (node (node (lf 1279038238836817932) (lf 9371954879332323426328) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15503794375) (lf 1008905280094470196) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 936836692819181580) (lf 15638257831) (lf 15638257831)) (lf 3178821)) (node (node (lf 57727112241189) (lf 112155286831132) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132620) (lf 113257214492736) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773485263) (lf 103365501861908) (lf 140203773485263) (lf 140203773485263)) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 107212584779800) (lf 1204359) (lf 1204359)) (node (lf 10994736881380184383522) (lf 1008919572671741980) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 44535523156041) (lf 9372081006510169096264) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880243) (lf 90170691354660) (lf 16577880243) (lf 16577880243))) (node (node (lf 9597722763) (lf 13087719488) (lf 9597722763) (lf 9597722763)) (node (lf 64324987297813) (lf 102265856147496) (lf 64324987297813) (lf 64324987297813)) (node (lf 761931) (lf 122606552809508) (lf 761931) (lf 761931)) (node (lf 1711436586065690716) (lf 9002812838871671652388) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 46732801187861) (lf 10201071640) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911309471) (lf 17046683712) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990885) (lf 846766899026231304) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 1071971067906097208) (lf 3490077) (lf 3490077))) (node (node (lf 10805829785) (lf 900812289282998300) (lf 10805829785) (lf 10805829785)) (node (lf 128106595147913) (lf 1008918478931624012) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638012073) (lf 855787292689154060) (lf 15638012073) (lf 15638012073)) (lf 3391829))) (node (node (node (lf 4630814725) (lf 116561319460892) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 10603724830) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206735) (lf 116007603699720) (lf 15101206735) (lf 15101206735)) (node (lf 16443662549) (lf 93469226237994) (lf 16443662549) (lf 16443662549))) (node (node (lf 112711552835723) (lf 13087146048) (lf 112711552835723) (lf 112711552835723)) (node (lf 1107986125593821334) (lf 11543248940) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056403) (lf 1098994318964588586) (lf 2056403) (lf 2056403)) (node (lf 14093884496544365527102) (lf 8707718976887310499876) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1253401) (lf 900819991233363992) (lf 1253401) (lf 1253401)) (node (lf 614467) (lf 14227996756) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 936823494652919816) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 1071971073140834384) (lf 3309863) (lf 3309863))) (node (node (lf 88255274414894044026257412) (lf 13825064988) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15772246155) (lf 8265042167208377647162) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 846767998940528654) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 954849988058832926) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884109) (lf 837769596852715550) (lf 130304812884109) (lf 130304812884109)) (node (lf 134705007206597) (lf 950363984375562252) (lf 134705007206597) (lf 134705007206597)) (node (lf 8523800679) (lf 127554087092280) (lf 8523800679) (lf 8523800679))) (node (node (lf 113810124955783) (lf 139651063988336) (lf 113810124955783) (lf 113810124955783)) (node (lf 105016045559963) (lf 113261777895476) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389369885) (lf 129756533588076) (lf 8389369885) (lf 8389369885)) (node (lf 3227907) (lf 8781695105466144456742) (lf 3227907) (lf 3227907))) (node (node (lf 1946378259) (lf 1134990677303099416) (lf 1946378259) (lf 1946378259)) (node (lf 125908377247941) (lf 837768494254080052) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 9002947931467330224136) (lf 16443547813) (lf 16443547813)) (lf 3506491)) (node (node (lf 10847144904496058220550) (lf 109963377180700) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130305886871693) (lf 927851479636181056) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 114359947362324) (lf 139104127393965) (lf 139104127393965)) (lf 3457393))) (node (node (node (lf 110511187370119) (lf 13826023502) (lf 110511187370119) (lf 110511187370119)) (node (lf 133603213598867) (lf 954849988058808350) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728711) (lf 129756532932628) (lf 1728711) (lf 1728711)) (node (lf 8389615675) (lf 1098992669026058320) (lf 8389615675) (lf 8389615675))) (node (node (lf 14027071625) (lf 711652308303462424) (lf 14027071625) (lf 14027071625)) (node (lf 103916399665325) (lf 12482773050) (lf 103916399665325) (lf 103916399665325)) (node (lf 1843297) (lf 7674485120582419595272) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 1098976173398360114) (lf 3293453) (lf 3293453))) (node (node (lf 10478164980977407000588) (lf 756691601501437980) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15503777927) (lf 102266795720762) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 738667308461096972) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293509)) (node (node (lf 31338833158153) (lf 7516717084) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028331806735) (lf 116555749425216) (lf 61028331806735) (lf 61028331806735)) (node (lf 131407344877774) (lf 12616925204) (lf 131407344877774) (lf 131407344877774)) (lf 3441021)))) (node (node (node (node (lf 1597587) (lf 107212585173016) (lf 1597587) (lf 1597587)) (node (lf 102815948431499) (lf 1135023662652096540) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843434569) (lf 9298167931624653324364) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727329415253) (lf 1044925284241702948) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10403045515) (lf 138551552819324) (lf 10403045515) (lf 10403045515)) (node (lf 134702859460773) (lf 139649252048936) (lf 134702859460773) (lf 134702859460773)) (node (lf 614427) (lf 1044957720103157796) (lf 614427) (lf 614427)) (node (lf 16980598973) (lf 1062939679261130788) (lf 16980598973) (lf 16980598973))) (node (node (lf 2080579607) (lf 116558433779736) (lf 2080579607) (lf 2080579607)) (node (lf 105015844192414) (lf 113263388508236) (lf 105015844192414) (lf 105015844192414)) (node (lf 1990887) (lf 8560027915313891016712) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 1071986461069115448) (lf 3473695) (lf 3473695))) (node (node (lf 123156108132504) (lf 1008898681950502940) (lf 123156108132504) (lf 123156108132504)) (node (lf 1044949476249747652) (lf 1008922876978135124) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315742763) (lf 1062952875548573708) (lf 7315742763) (lf 7315742763)) (lf 3359063))) (node (node (node (lf 11074117765) (lf 138546787147804) (lf 11074117765) (lf 11074117765)) (node (lf 12684992683) (lf 116558836432926) (lf 12684992683) (lf 12684992683)) (node (lf 15101206729) (lf 122604673761288) (lf 15101206729) (lf 15101206729)) (node (lf 16980549845) (lf 1044928582776586282) (lf 16980549845) (lf 16980549845))) (node (node (lf 112711552835717) (lf 139651063988288) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737953542169) (lf 116559775957036) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056347) (lf 116011630624824) (lf 2056347) (lf 2056347)) (node (lf 17114816703) (lf 765703199876530214) (lf 17114816703) (lf 17114816703))) (node (node (lf 10330573011789929414664) (lf 837753097870065688) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1613893) (lf 138553498501216) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1098953083654176776) (lf 7315693605) (lf 7315693605)) (node (lf 3244331) (lf 1099005865044639848) (lf 3244331) (lf 3244331))) (node (node (lf 99517413499013) (lf 16912449564) (lf 99517413499013) (lf 99517413499013)) (node (lf 42336231399437) (lf 927843785336537146) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 936826793187803150) (lf 68727060930605) (lf 68727060930605)) (lf 3178857))) (node (node (node (lf 1122313) (lf 1134996726899245086) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1135007172259708958) (lf 1466419) (lf 1466419)) (node (lf 134154714497220) (lf 1062965519932293132) (lf 134154714497220) (lf 134154714497220)) (node (lf 2023607) (lf 107764757299268) (lf 2023607) (lf 2023607))) (node (node (lf 14026924173) (lf 10200776728) (lf 14026924173) (lf 14026924173)) (node (lf 103916399583387) (lf 138550545711156) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832804045) (lf 1062972120357503038) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 1044928579018096682) (lf 3318163) (lf 3318163))) (node (node (lf 2080595979) (lf 918817894384107544) (lf 2080595979) (lf 2080595979)) (node (lf 8412670172896167502018) (lf 954862082686713908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 103363488415756) (lf 7449944167) (lf 7449944167)) (lf 3350935)) (node (node (lf 819747502366670982) (lf 123157516910620) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 130306960662733) (lf 1135017065582231616) (lf 130306960662733) (lf 130306960662733)) (node (lf 1135037413930401964) (lf 134151156957204) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3178869))) (node (node (node (lf 13490004101) (lf 15033983072) (lf 13490004101) (lf 13490004101)) (node (lf 8929061900174174208146) (lf 1144001175226941470) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2023647) (lf 122607493185586) (lf 2023647) (lf 2023647)) (node (lf 16980599019) (lf 1071986464424575084) (lf 16980599019) (lf 16980599019))) (node (node (lf 1543675923) (lf 7822131139562495524888) (lf 1543675923) (lf 1543675923)) (node (lf 103916332548268) (lf 116560715481146) (lf 103916332548268) (lf 103916332548268)) (node (lf 1585320401457348688) (lf 738678308946083848) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293455) (lf 1098981675117740082) (lf 3293455) (lf 3293455))) (node (node (lf 10551960982613777399830) (lf 900806791724777500) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535120437257) (lf 1135009372893577274) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 7674584201973245181964) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490121)) (node (node (lf 11342766245) (lf 927851479636181020) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929432590) (lf 1144037459110920256) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946281) (lf 134148203675668) (lf 62129856946281) (lf 62129856946281)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p26785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18f42974fe58f6a1c827f1cf6502e51c463fa87109fc30cac7efc71b1fbb20043b04fdb8252199c15a4fd98ce61a527ebc1731fab1c6c7e9c8010e1d178627785e09fa3137c1a6845a8e63019c39887ed0dcd3f3e2d885f49f4706ac2ba8fa28fcf19743f34fcd8a4a14a4083827e8e1b1ed43864fcb8a8e17727dac5671f693f2605284c09f8f16ac1134fc58cb619ba7e1c487029916862d08fbc9f8315bc1038cf69f7f15a42fa4fbd812a08620c5c18b063d3eee26c845c9f73197c7dbc5970cdd3ed60d081eb03a93ece05082289f630cd41e4834a8eef1ea43bb43e78f7a1c921ebc3d707ce13027d7c36f07493eb61b880209f4f0cd4227834899fb011c68e8d37052233f27d1c05b03c91f9e2ba84888dc71b8c3f347c38fd21f0a7d0c5a50bb53e660b5816900411bce3f786f29f2314942fa46d18da2002a7c7c16905dd3e362b4873c9f0f1f843f787c086cf0ce41f283669edf0cd42a0844f0695355e1f083d309811d1e3f687468fcb12ec1f746df8dbe1f923a5c74b0fd21cfa6a9c33906cd354602d84889a9b15a42cc4d338eea1f8e3e687e29a63184436dc7750db61f8c3174d27835200fc12981c699ef015c0f14cf383523e32564c1a91f0d1ef63f687308e6b06a4021855903991b6636c87348e93144437187bc8e7b1b0c2fa46d58bb21b4e2d385a909810c0609982b8838b1efc2c0404783523e6469b8cfd008e0a0c1438f8f052a07146998d311a8a355c0f481ff041a06942ab8d271aa6073c2b28011007e3e5467982c703aa2b2439987ef0e79011e67e8f9903520c040ff8f931aa207147d186d51a9a011c0e5800d03c6077c2b782ab1aa634cc29b81011a8a0a7c6ab844f0c221b4c13146d586023e8c0ff81c51f221b52023ccfd0aae355c7cc830103fe3e4c2a683a71f4e14c42898f9b1a623e8c0e28d51006a0cd40d481e103c6011c02b8cf7012a3e843a48d4d055634cc0808611001618bc7b786d09f430c040ff8fa30daa07127cdc1ff03523e840e585130a2a3e6a7d1c1ff038a3e640d481a5034e34c46998fa10396144c28a81e104ce089a7d0c00d001e078c28e82289f2307fc0e28f9903520b1c3a48d31044e089428a800f03951d261648748838b3e647c98d51035207240e281c69edf1fb43ef47499f4634ca36acf99060207fc7c98d510daa3e8c67e8d57089e1504699861104c21b4e3a386d30fbe18ba36ac30103fe3e640d4855703920a7c6a243078b5608a2180ccfd1f3206a469381a31ede355c2ab83011a9a351414f81c9039e07a4106800f002200fc6a98cf30aca0c1c0ea87330daa1cf43a48ac91a6209847c88d3284c304041304ac9812208742cd859f1aaa1ab42ed4307858e3e5469982c9060d0c067b78d57060235146aa85571f3206a414f81cf001e00fc0218cf31aa20fb41e48ac9046a34c416a822486033dbc6ab85571a4e068c67e8f990352351414f86ad03920c040f4820d058e0b541698d531a6234cc2b2810104c21d2436a873303ae3e823a8c7470fda1d427d5c73b0de13ea619c80430ab20d8a7d3c44d089e35447d2c339008615641b24f6f9a4e3dbc6998cfd1f3206a47d2844f1f4d3e966938f991ede34cc0d48fa51f4f354402185591f46073a7d2ccfd006a3e9c1068d530aca3e640f481a31f4a1b4c39881d49f4b0cd429a876f0f7e1f7c1a585810c660eec2de868f1f493e9e7cc825c9f4b177c6aa470782321b7e36f87069f470a646a2473b8fda1cea7b7c1a319fa3e64080861104c61d1c36987df1ede3e4c6a88541089e18ba7b7c1a30c2233f408082630e921b5439981e9041a354c7b7804d1f43342c0728cf69f3f13841844f9d889a18ca7cdc1e3002a08a21f9c65f0cdd0fb61f984a907d93e661238d448def1ea437b4f978dea1dce3f487729f2b185413f4307844a34c20e2ccfd007e33cc011800f066a06a428a85310aa6155c0e28d551aae0f24227834b0ede1dcc36986d90e761f2c1148d31034a167c048823504361724163868f060e35127c9c1a9008615640e547298fd21ca27c8c61505b609fa7c7ccfd1a6e0a1c14a8d451a66355c16d8f8d8aae185413f8011039d3e2e0508f898b6208a22e3c5c70e761fb43e44f8784f209ec0088517039d178626c85068bbf177c28a85e083af069402681d69f0b200438d4e059d560a5c7024f8380963dba7c0c0a7098117f62d285fc9eff13bc21f85069efb11142444f7b89de10bc1d7840c9ebf13c47af4f798722122262cc5b10bed315e62b8c5909113dde2d685f29eeb1a2c344852e9ee73d340ca8f7182ca00827b7c56503b116b62d785ad09813db63d685898fea1e5a2c3c5890a12161a7b5c16501513da6268845302e23d9e3cc87eb0e253d963888ba58fea1eb23c7cba50b7a2e9a35dc4f309121aec26046e58dca1e3a236c47308da1ad27b1c4f106da0ebc216840c9ec313bc2198f5f86da10427aec36d09de10cc2064f5b8d021aba7acc6870c3209fa2fdc5b1045917e62fd851d0bf13d5e33383229eab1ad47a9c7210f6a201a7a8c15b05950bb62da84c085d70bb425f82ea9e9f157c2d085ec9e9b04ac0b181949e97172c2e8852e9e93059c0c74d7d866a10a421383469a37180c3008f3a813b139c24584c509f9026604c809d098106ce0d081b299e3346c017802919e1346e6be80251a35) (q (ReplayFast.packedGroup 6 0x1d7e3af87ce8f4f1d7c3e347938ebe1e4a3bcc75f0ef11bfe3d486fe8ddb1ea437647058f9a1c12288c7ed0a211b463f686d08eb71fb43ad46f98fda1be2288c7b90a211e963dd851089471e9c25147a38f4a128a3d0c7a109451b863d184a280171b8400546d78dae002a867c56503b3068c0ec44f989ce13e20bfc4ed02fd13ee27384faa19b0b841138525044a006c13f504589be411235cc4eb0d710d4e2708352a0b713bc82d4f6f806a3dba2d0c1a50b413ece0d68fb299ef06ac67b4f95835e3e52679c29d19e53d660d78f588bf706b42fd41cf8352073a0e6c1a903990d7e19c835e86cb0ce41b2461b8892186a084c44b021107260d481c8839706a40e541c78352071a0f2c1ab03c9079e0d581e6844b06b4112450789de141a0f1c1ab03c507860d581e083bf06ac0ef445b888a116a1dcc33d07710d8619c836086c70ce41b1440d89e210321bcc33b06f108b60d6822c844f06b4113422b835a08aa114c1ad0451103e278840e881713c4205441189e21042209c4f108251b1627986c49a3b011c68e427f835e09fa140c1af050109f60d7827c84f306bc13c427b835e09ea83cc129029d064e27a8192831b13d40c64f4989ea3d220c7c4f5031d064627a8190a0330c5c83c46618cc240627e0c1ab1f813e6e11e8f9a9e9b13d47a64149824605220cac4f50329432e1b78488a1930db421a83a4a18f0ebc1f74353888a19241a950c589e20db424450c3852a0a5c74c50c18eaa1c72810c4f520410e5e1cb84888fef18a43fb50bf89de136c21c85069fdb135c81c47d58c523fb23bec60d0faa1df23c3c7fb0f6a1e1a3fbc44309ae1fda85ec79d0ff542ee094814c8fef1a5408b87f68ef71dec1c2500b89ce402a85cc0cb019e00827f6c4d71fd942de092906689fb139c27e50b589da047c0bf50b389a2044481c4fef83523fba858c70b0285422e3b583288cfb19fc33e852e9ecf12b425f86ae8fd71fac3be44538886044481c8f6708a5415682a813c864f0c9c8458142a15f12540a147198eda1c623ffc80109d61ffc35a50ad899619e40ad83132047408c855c46508c63d52825c4f506da10d482550a986820e3205dc0bb0041429e2218452a14b423419850a386d60e2a3eac7eb0fa9428613382a4a1130be48444fed822e3fb284fc3410709427608b8172a1370a3c0b946dd80161ea436e44598632116284cc4cb02aa4176276905c9f1306b47c45097823e050284ac3110655424e0b583b309811e763da879ca123356469081ef1a551e264008788860f1a0417c9026828b06b4183413d828a119409e508f894212640b9508d8282422e385876488bb111422e5045888a41127e8c4451fa11f5e3ec87d688b3099c7ed435386a611627c5c6671f164132844c2670c820a9222ec63f08b9421e098865f057141ae247906aa10b111422e5083824a065c0a547b38f661ed43b48330a10304440b94fe189da3f827efc30d023e0cac7ef8ffea0ff40043b1507d89ae043c830907b8e1205027c5c6870632059c7c590789eab13ac7aa500989d6402283cc4f50262059c0ca507782b6418283ac48509060ad2839c4e10d5d0ace1d784c085630ac424382b2a0e31c5c3da87fa9eab3d540bf500d89ea40323cfc319202501be03d806f00411d563fa875488eb20043cf8474a0df1984332852e8ed71db43b5506d900a1e363ec878ca0d704440a05069888a193422e4f8b9f160bc2833c4f506363d22832c295027d13e6248842909f1418e2b78598a0c3043c0b9505f88e204fa7f7c54d03913f4e0aa8673062605cc7e98fee88bb138422e500b8996402a818c25f05691c6e3b0876910021ed438d87b3206205fa7ddc4451f754176805811f0f6e05fc391c76d0e45416e26d843d0a0d416626584932016415e0a090558f5e1c2e3f5870aa0a7197432c852e9fc33f840bf47f38fea1fcc34b50518ec21da440087b50e361ecc0bf849b09f93f767ee87fea03b13ac265901ca04b409438d504f8d0a1a0c297501988921a0c30d445f888a117a390c72120320cb2826c4f30d0e0c6c362504b81a61032824c44509be1172823c44508b941161a68458a08710c41d783eaa0831d84196503f8a8e176a81ec44508b140ee3da87b2a03b124c80e84fca073056c0b947098e221c2281bc155023e3f5c0bf5035823e3ffa819c5e30c1940c623284fca05f18e4322852ea05b04447f6c4431fd940ae13382eaa05319dc34a502784ce0bba811c4eb2045409640087aa9fdf13ac7f7502389fa1eac4008fef8e361ffc7f7500789d6401a7f8c4d71fe140860b280cb0319407e04e901d8656406e3d990198f6a1da2808c4c52021405e40087fea02b197c098901384ce0ad2808c1131fe93fde08b8ff6a01f1eac04e500d862e04c47a44ff186223fc2805c49309f9402635a87ff10021d84195500789923f647f987f308c61fd43d684fca00b0db41d25003974a1a52800c7f50fe53ffe276830d02c205fa3fbc7f70f3211527fec7ad01393fee3ce87b50ff61a523cbc38d0ef71e5c3fa877a9ff31a545d2809c8f331fac3cc4ff789a23fd6221848b08aa3db404e4ff389d619cc7ec86b50fe61fd44014ff189d619cc7ec87f30fea1c744018fef82fe11cc35a4fed88aa3fae3cc87eb0e2605ca5d2cba50fe53fa6094814a9fcf099c184463d8c6a) (ReplayFast.packedGroup 6 0x124420e84faa3b712448ed51ef892214028f6c2f722f5201621085e7100a1acc231846f09f647ae89d83f8900b2014403878d20760fe423084fa9d8f164c3374e878cbe04a4337814d1a7300f42a5839d06c534a607580f707d5347e6948e9d1d0e07c468f4d299a7207ac0fb8d289a7334e40f68ec6a3d31f5c3d851e789c2138c6a94e8d9a1a38bc0f68e1e9b0f3aa41188d9a9af3479c7468d87046635e2746c2351d19479e6cf8ead04623baa8f0c2351e693c9e06e80f308193b8e7938ee3046a365a8c9c553039541ee2459192a0ef155c0e44e8d846e3a3277bcf6502e93a5e2d882269d2708cc6ed4df5a31241da6f8c20b038d3786249907a82f305e46f88e97052a37826f8c293052237d20bccef71be20a5c749416f82de126c0bc412f890a04ac09791e10819479626384faa3c7131c21384faa3c3035401051df8086116a8eec5210a4e17da332c5150bed079e0f386650ae61b128edc4c909f544d689a871ca3b312741fc51d7900a1e347fc51d5876a00828e9c04108b542e68e490b91ee347240c98191025e3dc203ec07d00e200828d0c03f2341474625d83e8a39f059c0c851cd890a0e8a8e5c37501a21032860d0c1059547260b1812b031d471e31487cea1ff131487f50e382c6438a8e2c58300ce470e37687c4a3831eb4805507b821e132c83d51bf82c6130283dd07b20ed46f620c83ab07f943ee2f386b8a1b704bc87d4ff9884a0eac1b58ff88f3710941d590db0f3546ee2dc8696a373055485a51b78b7a1a5a8dac5bd0cee1a5a8d9c7a30ff53fee7fd8454a3631a1436251af8b861a5a8d6c557039d46ae51991a986262b8a8d3c49909f946961ca84888ad715b42b58488a347131422a51a18aa609540e7519f8682429a110c2210a5d46760ad84d702e9458e2659162a337043c40051998e7608628cbc70b20d546563ff87aaa32740948c04ffd8e223ff23d2c5eb0f494646800871ca31f1fec38b87cca31b1e84387400b8ef2002a7f1c11109a205547f1900aa3173fb48c4cf652015461e04d8228a30b0cf42605183867e0faa8c0c4c509f545fe2da80a704510c1e0b38306a2fb058418986792045165601f81ce8b1f163c2ca852ea2f7099c8bcc68705dd44be0b0912e934f16f44d35177839600340f151758be217bc297517382aa05fa8b8c37909110fee2dc833f07e105f61fd817c8eb30b2c3ac87fca2df458c7b284fca2db40ec27e516b8d0e1b128b4c36d0815459e3d690f58e22400487a5165893a0f328b1c15502e545863fd903b09fd01d603a915f824e05328aec3ab0f41456e32c861aa2b301041b05157897a0fba8aac55506c9454e1b590d0a2a313142458423068243f28a7c0d1004143fe87f8454a29b0d942a883eea29744943575149810605428a3c083029d45160a98194a28709cc30d5141890a053289fc5930a5d44f62ac8d52a2771e343d85139824a053a1fdc47107f544de20c90d0a26b1c440b85133863a063a898c5690bed1e5e1a084cd0f2e429a897c313216942f685e8690a0db0fe483686b2a0bf0e341c5844f20bd44b62f3912b8bf239fa894c1310cce449e18e82b4a24b12ec1f851238cce0c7436251218cfa130288fc6730d6544762fc8f16a237198c134861aa2331274359511789421ad288ac30b2227059c0ca51118d0e1302887c0a11f11102630e9046877316b420483b8a21b0db4206510b807a0d82884c54f0cdd441e2a785daa20b0ec42604fb182663ec2881c11f02aa05f27b6cf6d08a1440626584fd02aa1eac7c2817ca193021c2cb90c8a1ff16243d684fc8f370d0485383cb0f0a1e6a87ed0a70b121eb427d477b899a0d043bd90a68dcb0fe430386e50fb543ee0958020a1f319cc35a50f7831a059c19050f5a11e1a52879c597206f40dc1d150f18af219ba877c55506c543b62f190eb875e102a874c36b07fd439e1d583faa1cb127c1fd50e382560422870c5ad0bed437e36e87a4a1bb152c1b150db8bfe0fe286cc4d720510c060ed8300a1af16f430350d5808615640e750d39f0a1eac28050d187560fe2830c7110f99416613382b0a0a3165c1d29037890619ba37ac6f5016140b61d7840c9ff3179c1fc4ff58b2e0e9a7e9c54b06bd1bd636b86f49f8f00f422d4fbd80aa12221abc35720793ec609680209f070f2c1fc87890f013dce2d285dc9ed313247fc4d3189ae3f4a400c4e720b11fd627390508fdf13b481b47ed89a240b238dc4e70e351fa61448d308fc313d47b947d988863da23e7c4c51fe91f3626b90608f8f135c7ec47bb835a3f1a3dcc1a31f791ed629e8fb084c3069c130476d83ea3e0a0c0c4ed0301074e0d181d28a03139c2804263834e098a132c1a704c907560d181d48433069410c421b834a086a10bc1a5042d08760d2821c868f0cd41a34349866a0d221a2c33506890d2e19a834a836f06840db43fb89d20fea22ac44308a91146221845089ff139c27f46b589d61ad20c2c4ed030905f6276817c830713b40c146b789d61ada359c4eb0d651006274840087ff13a41ff43f989d20fe21fec4e907f906d60d081b48eb31db43ac47a38f6a1e8a38bc7b50e2d1dfe3da877e8daf1fa436b46eb8fd21baa3d4c7ef0fc11dc63f787708e4f1fbc39347858fb21e12370c7f50dc11e0e3fa87828e8b1fd43a247a190021e823a9c8010ea5))) (q (q (ReplayFast.packedGroup 6 0x4a7e2ab8249247d4a766ed81391a1d0ef61de87a0a5370ac415c812d04fd4a6633b867317a14a5e28b85250bb14a561b883a4a527154c0e7514f819a453a948c21f05e14a3e2ab81cca51b2d041898b009edb2e94814479b86da1e6a27dc42306823db427d51b1a3f246c42ec522989e61a1c7c082f097030c345c04835a45220d4537528b865241fc34951b589a646d4944d07f065940162199004a5034a04728528786223f842509008a50b05841868fe0a2cb1a5c24c9164a50716f434952818a0a3c1a93fc33b088e122293ec5c10c1549ee05980b9004149e613581098246042293bc47b029549d6093805c94c306bc0d582b6906f11e4224827f056d20d61868a609063152c6a944cd8886133437045bb906a20dc010406d906220bc010406b80d600040364343884a16ec1a183ca909f04a48a3484d909a213c010485f90be21840105273886a4432372c3ab06d61b92938c191095a141a4f0c30f13c1498621b8506a33f13348cf4a61861e29828fac4d323691e5e24687969ed318a47b451778b5645da605cc07181530262108c089a9f0a546a751ed863247b28bdc31922f53fc60aa8ff0a26713cc93043b5876a47d26f8c03b1be11ed60989132860f0c5c183461980621ed230bc6170a4a147c2fb86190d8943f624584c521f949be1368660a3b3179c8ec86b6a4c7045c93152518ce60c4481151d585961d5c3aa8fe5100649421bac411081e0dd48ea526d89f210a43d8926b8fae183a1dcc41d06d60fe2051c4c101460ee23cfc6670f3d3e0e1d58f82a4d31f5425087f6a4cf059c27a868109c61302932c167031901be0cb8125029e40840375263898a122c8b75261888e0cec32d8488a4bf19e4402525d8926123c465525b890e19ba92ccf0b1e860a4c7564ffb8c523fea92bc4d9207937fe19e85270676148421b8dfea1230ce419e84db087a0fa26accd59212207d40fd8e88a4ab10ec91652538d1a13026ffc5f5081537a60bc8dff050a37a276bc5f508253af610581ca9ab3356476b81ed1d7947368e6814e9b0f361c773525182c2493e189924d8d6a492e239817e85cb0b9426052098cce4822916c339067602141d04ef7898a3bdc8c05227841a4902905c4470676197c904c129091141ee83d817ea40704c415c51778486177289fcdcd051a371a85ec2f703720a8a3cdc0cd076a10323bdc36b09aa12541a08111214e1dec3ca87890f35409626790bd08a9338626c845a8fdb163489f4699891e1fb2349c69309321a62664c5bf0c15327e27f90250301322624c84a120b9315639188090d6d31161b283e886cf01042a88366890312cc2588481188a0c2c1788cc8988b480c6228c55193e179c6444c9f995613cc58b4c8999562c4a62accab09e22c32622c4812412338231dc56f03fe15348bb44818c7612046558c9f191118ee27984f5064648b49138c85245a13d42798325188a32ac55b81ad1f360a8c0778c550b5608a400e825d0a9e0774297863b0bb531569058c54a49306bc0d682f2a48f16dc297476d83461db2922c47f0d4219ba8c9c03f2325490e04d8224a483153491fc03f039548f63d9809ca47715bc0f042658c220992655c4811955325e0b090b4841f1534107803b039530fe1338324987330e461f8c96a417326c11b8cd8998b1cb43768062987f30fc0fd8cc4a04f019c376872c99bf14742ee448181ea13bc24084f5241532ae6428cab19be0be464e4cdfa04e3222655c4f309ea327417c8322993b13cc27786ce98af29dc1a08a708e971d2c13142198b3e0862622c4f509e6311417b8323045e0a0c23e847f090248ec813823f048e09341278cab193a315c66f80910b3e00bc10c873f0e5214fc0db523b89e613bc27a89b116222c5c51b90ad15ed2cc62f38b30a44b15cc0f052118bce26da664d027193f13cc27a8b17244a327c90a4c45988a332462284f309ea484464f921515e9409e27984f5204e2c1c1888a34a04f13cc27a830d061e291a7a7c3f71e9d327e25984b1204d311690484f509e60c8c1928267247530e661c81fd03ee327a61ccc4503f230e291dc23d054148e602981e2a46f014c0ef523580a648ce2b781e2a4630124031522f86f611021f3c3e7242d48b627984f505c20c8a915c49117b148a6188830f14ad489e25984b108fe13cc24084f505de0adc192522589e613d4911caf7146e0c4c58b522186460ad290fc71b0659483e025920ea43b0814029921b8ae6078a90cc04b03b1485e026920ea41313cc27a920906494856519921386222b92908c4f324222c1c909921106222bda909d21109ea28d2908c4f309ea4844909830f146d484e279921109ea291a908c313061a2c5a907c56703b148269048322a41b173c297520b829a067a904c4b309624822743c6471d0d46062459180a413099c17952078b0648163d38738a40713c427985f89d6b15cc67b4d4f85223ac268ccd1903f207dc6a74d199d6a07f468c4f9780620d1c7cb80ae836700a40d952018b56090c7d951ff805e06ca8fec7790ddd200608782c1100147ee0ce905a983710841fe4c118c2a09f2605cc111816107460d4c07884e301a604c41b083e3022603c4210852301a608c419084630428fcc5a50bb147de270863f207947d606a8f6aa243138c89051f3873a152c01e83649d0f4124743845ea3e3) (ReplayFast.packedGroup 6 0x113c7d38d330c651b6e22786db1f4d4ec6145828f1c450b2672e82c91c714ebe28e85989f47167c10d41e58ade3e8c0f2805909110f9e1f381b49dff35743188d669d633bfc6f28eb1051e3a5277fceff1be60a347044eff852e0a2c77f4119820204629d6c61104c54eae2a18297006606d23a0c0950b42032437f8740a75314e40da53a783d606d29d2c13107fe12fc0ca51a386221fba3f9c16303191c162de84d70ce63fe43f9878a8dbf10dc8d146318202113c30881190dbe18c21a5c1190e0a0d2a9d1c5e707f9282e26284c70996282a60fc4d509ae307a93ad2a924e9327e0aa8c9ea743066c7bf539f8f7a1d1c90c850f04c547f68fe8346a73b3d947f6539b80924e660128066a72f14cc2b283830c0a160a9cac5370eda0d1c3b8873287171194238838aa727059c343904d221e0bc2115c5b304554e463d5875320620b2a3ffc67306220554390832d08e61ffa1fec789202e0ff29c7c3110ce61adc7a990b4a71b133c9be53038fe24c0c86c420180a60804045538b9bc60a3c75151718fce45c29c2c5b3044d446622284490ca143de0cc812521ee4e121ffc6670d890ff61ff83fd08de44629c4d00b0f6e1dac9c3c30f0659468e06991a3033612a4256840d090a06329c2c1250332064a896c0250a660f2455ec381068d2aee0aa872095732aec3668ac51586177c2de912d1ce6109420d8ab9157a432412e512d95862aec2de8ac7086e44b455e538386220afc1955381899613f29bfc13305694df608887eea6db0c449b64a618252197c530537b8b22162c82750ab82c219e48558500a6db405c7c2936ca54b2ed42f38bb0a4c3132427f50d38f5a40047efc4c926890d5e3218356992f434c64b4b81857e3f7a41acb811069468e0cd9260a33f122c8d1410982d20422228c48b08a1450e33191428b6b0f4c952448d891a467a053c5b5014d417e24a905ea4a31324928477b88361dea922d24519394be697c83eaa6f30ec42db4f6d89923db49675377853a1854328534b89924d2a927c161202e3e1433c924ea6eb0c442f386b8a6e715cc7e7537186222cea9b7c31117454db60c08183094211b2925c2bd0661469e15f8b8c8fff1ffc3b046b99f0a405c35b86b90942492a3fac3110ec21da43fa90172076469c236536b8afa49b29b4c2d305714d9e2a78650a6cb19cc34b5065a0ca050a9b1c44b089209f29b0c47708191446288862ca6bf0dcc2065337a66e4c945ee533788524cda9aac5bf26a9439623890e4a6bb047c0c1535b89264b3a9acd01b0a011e6e21a879aa6af0ecc05453558842182a8c2c44723094d4e2b885f6a44304a4910410984e2042203bc07702994d46218934f875e103a9a6c5d70d5d4d2e5d286968e0b1c143ba4451898a11429a4c30d15c54d1e225844905014d1633b93438b7e1a5a159c4f1056505f63c48f85094212740be534186b2116a99fc48300b94cf63b887c0a6770ebc216916897df0ee45f75339893a0ee2992c429264945be265916ea66f10845eb53358af2181a999c5e713e111560888454a66304448b152ab85fa4aaa997c09901814cb61df84cca6571c2c84b5329875e472a993c429084e2f52992c41d17dd4c8e2a88d52a64308cc71c531f805214fc0da530ba6160caa98ec1db00b94c6e12f82b6a6331dac19851ef885247ba98bc4290a0147be3d591eea62b0dac8f787ab0f1244da8b6d16d0ed14c4e186831113d54c4688d8f4b0d5d4c3e80d809ca61b02744dc42bb835e06ac15d530b8ec64c26388908e97030c445c05307a3d21832982c71b06554c0e30e8fbaa60327440898a20a5ff06bc0d682eaa0e7193483952fd82262712888c3b302d6444297dc5510a9e40f297cc5510bb54bde26b85c325ca41c434b502d886240b297ac61d08bd4bce8c4919c984714742ed4c0d981a10a420e8c22981b304c2108c0ca5e31cd41f852b5899e4ad2977c43b069a0faa82ec4c920b9013e0278020a5db16fc30752eb805206d25e2cbb9178a2eea974c61d217949e60b49278a29b45341f552e7887a1782288c5110fbd4b9626a80ad02e94b660b091d48e0f040438340ff81fe040496c52e384be0a9a970c3af08620fba383c7070e994b7e1e488e6836f15140db5289861a4a2296ec49d0d294b6e2df86928d230f2c95c86908e431c840bf51658e2a1c643c287fd22c947b68f6822905e9454e20b9152a5b343047ff52d7817a0fb296ac4cf20514a2633b92890d294b4e1868acea5a310fc2f052cf899213f28f5c36b083a47aa1e0c3c10d2d4b361868b04a597134c34b849d07954b264d581111221439e20c90e6a58f0c345ab52c58cce0c648b552c38aa20d7a044c12901120532960c4d3235d46d618691b4a57f1f4c30743cf8f0e0f3a95ed2b9079d4aee1b6843307413eb619d8fac978b0d045e252b9867e187492b52b7886e178295ac1131ff54ace339867717694ac61d584cca55f1db40258730987f0bcc61f82f08c9319242e986aea55b00fc9474ef59d323bd41458df68eb31d6481452a38a264a8a929c52b0a4e0cf49294ed78a420cec293833d1dad44f6105929e85a3010c89e41a7834a069c16852ab83720aa228dc51b0a521772954c1df03c201643f340a7814e08b2935d26b0ff14a9e12f82cea1bb0e6486e52a58aa216a42ec52a38a3a1762950d29d1cb1)) (q (ReplayFast.packedGroup 6 0x1ac70c9401007e08bc0e39241253e398c6e88e6905061f8c01ac0350a7a24c431986db0eee16fc287857f8f8a15fa3f1c38101da341a3bac53d005607f43ba83470b8617043168f870b0d1dd63ba87770fc61f1431685bf0b0d046671b892b1c7614f408c837b00d6384c2dc822f1aca36bc7218e390fd2071c0e4803b0a9a372c68191cd1c7e0a540fe8139120d36be11792190aae1fa40e5803f2801359671c81e9125638ec29e811906f601ac70985b9045e1fa490c8fef278a07fc7218e3f1a0638942b283491b9524c601a8fa68fd31fa401a8dca925701ac709822f0ab224ac75e8d02925738dc0358e13045e3e4c49581ff1c4924ae0358e13008608bc2ac81cf05063e4c0f4811906f6012c6e58027027201a437386191c6a0a6471c461982024e7a08cc06b1c261864681892b03d207fc7128e37126238ec021822f0ab2073c08c83650e0741247d441198506010c2ac8365089a0a746e58e35004e04e40808119273e1c0a498c06b1c2624ac1068e3f0c3214cc2dc8e391a060e0401587e9243224c23f4c29f1b96390c3f48fa6925701ac70985b9045e3e4c71d853d125638fc7f792412802359414f83c91b96390c3f48f6e92571864681806b1c2608bc7c98e3b070200ac29e85b91b9624aca008d65225a1fa483b89319c86372c6818e3702a204e414a89288fd30a7c721844f0fd124ae7c98e3b0a7a00fc94f81c71c86113c7d38e390fd30a6471a87e91c6d18660358e13045e083c71f85330b7237c475e85570ab2390c71d80ed2802359414c861880d708cc11b8d6500d603b4681472b840e418a035c5b9046624ac0358e93027238da132c10104c901ae1198dcb046608dc6b2853f0e560a0c035472b80521cac0da492b83ee38da395c72d0dda018c02480dd1b5d01ae0d8940303ee0a4498f872d0dda017c0a88139126201ac11982371aca16e429f8033052204e40fb931f0e561cb43bb94132642504448386ed0fc60dec49583dd1c7a0e0c71f82071c4a3e760258062925708cc11b8d650a7e24ac8ac85c31f394c869d980f31c7924c6a0181390522017c0a885b9264224bc2df86a51261500e70b82331c6d486611790770aae46b42ca81e90046010c01d9415281e3fbc0ff9419280639e49508e310aca012c03486e70f7a4862a0cc2351b9638ec71f8e371c4a0e0489681390096505e3bc86ef00d150560f4822f1aba35cc6b68ceb1fde07fc29e8d711ac635a41c08565009604e403486e90dde160e3b887a7068e17042c15401a80235aaa09ce4304663a02a08ce6f046638ea749ce931b954c869908e648c33372c71a8e37089e1fa430c540f9a1e08d46814ebd80763af2a06c025078a1ee2a05ce3904623862a04c5250ca1470e2c291c300d148169028584a80f1a84a02c22f0bbd500e73c83811cdd500673282351c714ffe14f91aca7fb0afc8cd53fb82aa4fe6265921e8def1bdc05853f7833640327aac3110d7111ae23584691ea911b6401871d0cf211b47ff53f582b64e428a9d1530919448e3da84bf22451fbe2688111061a1fba9f9c3112083493c82053f182c21c829f7c6790d6d0ff61fe9180a7db0554390832d08e61d843b190170e22423c35a51af89ae46ba9f5c111214d4fa61889098a57b0124090813ea2a71e543c491528f0f1e1c34b47858e2a1c643c287fd0d2e1a4c24e92bca5834b9425092c088ab134422a53e78e221d8c19853e58c8e41220b8c4d1022205c29f1c59707494f8632d8fb6a31b13ac268844302b642cc33c918ca4a305549285071a0e21f1a9efc125032e063a040c08102994f763239046a7b715ac2cc53d9982219ba9ebc08302994f5623292cea297138c2eb914aa77304949dc4abd835e06ac15847b98a6e2af2004c1670d0e0c6c178400580120014131850f03b114363de873b03ae14343dc4cf1805633c29e9c5470bb14f4626f834d07d10b1614482c4a79f048c0a55055a0aa13f20f3c1e704254f360d781ad05e94f2e224827e870b0f2c2ff8384a6a74d2451952eb8ef21bbc0324f9787023e5a904c4f32411308e2898c229583150c9754ab9891216b49a94a2d95822ae4516819d121d28b656086cb158e2adc3668ac51572140c4d284d7279628b41888ff126fa18748238abea797066c55c5015862e405255cd05b0d962ae29e4c65f0911346e9e48d1b1e6617fc79a53c99e6e3cf43028f40a78f03bc06e818ca67b05940c650c383ee07c47424f0f9bee430c7874fef841a3fba948c0211f324a4284ec4d12139456e0cb90b68ea314bc7ba863904da456a162c2c50ea24eb21a4c0270a6a0e042278349267a16129e2c2471be14f0e16d827ea3ff14fc11b91fea7831e2480b90d1277f11bc359534382520ad28f2c4d72685475621384fea317144c2b786510cdd2e965d291e4a2db043c8c54f518cee3d423a7d16d06591b8e86c825f0c3a0a9a07fc677061a05847f88d3109ae475492780ff051e4eb430887f10e9e4d94371853b0c5d4ef6882852ea77710bc9a753b98332052a809c65f2025445e02d81e28eb319dc3ac43fd87fa1eaa3fac7610fea1c6c80b8463222d42ae855924f0f5502fe23d814c816f02dc05f8020a76f1b0c2fc5247888e112425a84b7248d18ce2a08632a6f74dec36253b58a960d929d9c3c306fe0d1a699c39906bd177611785dc8c67) (ReplayFast.packedGroup 6 0x13cc19c91f724fe33e408d86cb08b6117c69384c30c3a191c4489029111a1fec087903b2016223a448c891234e466c468488d913a223424982bf20ae4b3a693c013003e007400c806c9a4b0ce46704d1d8cbe3402688c48f2569343632f927e9a17196c8ee904c9a13191c22f4d0382f237a4143828b1d453406277927e99ff197c67cc4f5026249fa3aecd771b0a08cc6ca46d78dae1d7267ac30d17a133ae12383d698f7138481e4b19815a3bda3afc75f0e8506962ce81a492631b4c81f492d8a6a0e04498492ba016043c8b3490b8aae4dda3a4c23d1d79159e0878dce8347068c2b387488fd3138c15947e3824a451a3e1c5e727810ff621085e707f914461d283a706a23eb222ac45527d6150428847a9a032059c96286870f511f067aa900e8f7f13f42328ffe8f73191c7dd47a99f16443c7f382f48f2f106c2de867326ca179c9e087f08eeb46cc8fa4739824a0c840c746d9857e044c84b4633a3be46b2318c4f7145918b626890808bdb35448b845c582aa1a622c3c15522c63f540bf4583889646fa176c2ed05e9082610492348aff38bc0fc8e1087af0a7c83b434b8e1204fa16cc70920d504d600c801f026a49fa162d0c31a49099621d83ee843b0184857420f803a007c0b6918483af01840888796838b13449be411982aa047c83e40c78e2242ca035c2d705b20f5a01ac3dd21b9002e063806b023208d401a8d610016386c70c822f0b3e037417f80ed01e633fc70e81c51b560b1c0248095043a1cfc36c86eb03a638440eb820f00cd031e0358119046a00d46b0800b1c360104a018e190b3e08bc0798e1d01da037467f8dab04ca0b1c182868f038a031c70f85330c0a0e0c35582c501820eec2e287cb0f86161a162cc7b18f20b12063c0ed19fe03746d5804104ca0b1c18281c518f631e42a591e7018e0304162c69f0131031e020854b23ce03b467f80dd1b560f5405a82c7012a31ec63c869f0d4a13041078dc7009204e41538063020e1b9c0b686f902f6031a132c0950092167c0e282650dce1cec10e4265841e33d4031420f804e371a0ebc37b0706387c2a5872a838b07a412e40358016046411a820f006a35b40e280f31cd5071611782351ada489c7368605007e4ffc7388e530a76375414a81d71a4e0a6472481c501da34220e2c1fd0389075e11782351ada489c73681e9041607fc68481d71c5900d6107811900d600d20e2c6110706161c3df87c10e8e1ea4132862d058e1a3c1824035808608bc2ac81cf05323e4c0f493ff046a3af401a82c501e633ac6b48d751aba07146b342c59caa392c73b8d1d038a375a01ac22f1f2608342ac8ebd0086073c14c81e927fe00d46ec8e7d1c9a34340e28e56806b08bc7c981ff0ab2010c0e7829903d24ffc01a87391b9238cc7138e29038b04e408082c4806b181429981e90aca075c01a81c483af075c9cb420f801616e411794011cbe39442ac8f931d7a07a410681ff1a0e398c715804b01e639841c193970f8a1bb46e88139004e01a20ebc7bf0f7a1db20d2c6010ace0fdc06485ed0ebe1c02005c1a50016046411a806b03ae3584a018e1f1b8e04e41078e111f8236ac6818049005614f41bf92eb2765083e6e38139046a3584015853d009607c40798e1d06fe505c9d941d7834a002c3198119046a075c6b8822f007e4ffc73e8e570056017c19f8dd902a204e414a844f041e393414c892d1f3e40f2107c44f0a7a083a0ebc1a5005618cc29e8119046a08bc1a58d691aba3fbc09c8283053e0a646ba8d67089e3bfc08081d6869708bc913420f820218c40ebc5c3069506960058119046a08bc0d281d719d6489c68641d7845e083c0768d70834b01ac3f18cfe806b1ef40f487390aca0752005c00b06fa0e0408c8235006a33ac07c8d6e806b03b40798d0a8017075c31981190afe08d4117800b006a071c9e281c9001a33ac28981e30db6358a01ac283053e357401a8d74801715e429e833f066a0694693929f05060a6407680dd01e605442c183a70eea02546828e551b9e391401580492766040400547758eea377c688813903fa242a3bac03519f2373430887748b0736cc01a8da88aff075c08c823500d635843f48e110f7215e42c181e30ae615fa2c1c33f00a603cc70e83a707862c622bfc5831c4215fc1e18d028aff14f41a3855f0bfe1ddc2bf47b98776046403582351ac203746d580ed19fe00ac02487b90ef21bbc03381fd1c2d1fa603587e319fe1b6e0fa86da8fc701ac08c82350fd1160e01587e283af046411a806b0b0600ac0eb8d610fc703b467f41d78e7215940f4853d046a082c3f1920503ad160e2c185650a1e18cc08c823500d608bc39c892b03fe38a46b1803f27fe38cc3ba82951b9124ae0358119046a160c49585650e7201240f4853d1ac2500c68093b31a0703cc70e4d018ef21bbc0348cf58272371a495ccf50aca340a2c1c5831256046411a8d011a0707fc6b180dd1b5934060358583023208d467acd6101ba36aa2c1c1e90b06046403581d719ea1f1437687390092019a67ac1e90a7a161239cc7391a0207fc67f4739840a082c70845838a7a1ccc2c18738925707a436d8119046a01ac3f1820b0fd303b46b047e399d6037467a463380d6386431981e9041608340ff8d071cc638ac36dc565070200ac29e93950eda170490346338b72)))) (q (q (q (ReplayFast.packedGroup 6 0x136c252cd29074106060aa8180883b1b2c40e43ad909e0cc2009c41d002621dc25283ad103a1b3444288891073134c3cb481d883a21fa1d6c33d088e21440cd81971152231440e845b075a20e4933925d1196234408886731ff6223c80a889c90a321fc82d8cff1131213e8cb8764894b1294685888a883b107467f886a883b107443a801310da213c32d887723ba45ac1858419098e13fc3db876b065a21c2427c88510ee212420c84c709fe1eac438937511152116042814c907705543e6482589ee1b3a20ec41d094b004c436441d90d6107490584a502520ce419e889b1fd11f7e07d80ef07d5107643b84f7075a1074416883b0f5a1c4422d815510f2214c408441d89ee218444983ad10d621dc412889f083a203c22d88590222218c43b85270a4217cc3ef885c883b495483c884f10a2017c4228491083a47c43d787eb10ba22862be90a2913f218443584f706720cf40cf920b0252129444dcd290299116e19c84df08b5224e8ee888da58a21aa430c5270a42218432d85f72099218627b833d088e499c367483ba01620ea144c10f0512224a42fc339067a10f426d83ea90b741843d646b38ca61aca429c4cb210121366ee85051c1920861f483eb103f02f42ed481ba31242ca40cc4d71fda1c643fe9028870b10848c087af0fd61eb43c184c509220dac1d58341070a4c52405c25b06091dd633b84e907561dd2317c19b25cd13ee18e93a48027004c43844cf891613ea144c3390222342446741799a0605e4144828d271511ae1488e44875b11ac41c84d709a20eb2235c4c910150cce0cd905a81ff210c46788d70ef6230a036cd251165006636588be802703fc199801300321b34410401980260ccc277920b0d9a227a009c3330c5e03fc43b80130d1e13bc1638447003e007400c881909b605b4426401989a6207c3cb86cb1045004e199862f099e21dc277920b058e004c00f801d003205b403684d70d9619dc34784ef02c20b1c274844724a6228426d846b07562262406c67709ae46747f68697005a02440588fab04311f8e36588d6866703fc199881d0c5e0b1c2958447003e0cec44e920910bd18be19980ff09ea1f8c317881e8fc70ccc07f887709d21f8c40e8d25101a206c0ad844309a2066c82d86cd103220841d586770ee9213636592528fc713d4199862fa4164ee444e45eb832e1f8a2ddc7110ec60cb2267c33301fe203c00c801d0026007c42d84ef24162132199c877099e17ac4298339066621848fb8859013a1eac80b885d08da1b1c431446d861e083a199c877099e17ac429833908da2234899811b1ffe3e143d5809d0b7618bc27f91f7066516ee26585ba88db0c3443b84cf0bd6214c855917d08421314236488d858e14ac00f88a110bf482c32f8cab04fe4882429c6770992214c42f830d02c2408c38d88410656119496788a10f561eb49058753200232ac16590290512224a42fc8530cee0ce4009801f003a0064431830f200e1874426920b094a32ac81e884b1ed22162429d13302360cec22392090026007c00e8019109a210618693f0907720ec27f45eb81fe2042267c0ff0bd6133c408483b8842207a2f5c0ff10ee17ac408867709ea049493f883b0f56405c680483b813a13d490584c923e213d4092927f0ca60ce427f841510760c3c7f9861d08be226a41dd22d118517ae27a80ff0bd62084905889e9017132c26285ba8c5f21dc8f888c109fe105491645eb81fe204427a812524fe194c905833923ee228444d8679061e465404e44cf824a44ca236c339119a47dc46a40ff8c5e03fc43b446b861e11b423586e086671084466420f8cf2179c35b40ff841e0c3481a872310120ccc3f7909901fe17ac1d686790d6e34942f388cc81ff1fbc44680ff1a4a233a199c20f206a1c8c404830d108619e435b85e71075083e416880b041e0ccc2f584cf27120eb22f5c339119e47dc46c43ad86722102199c33321661c443d6900b0bd619e41d645eb91a622840988d1c875b13a4859870f09a2110c0ad87a1075a1c443b187130f32405c3a9848f061e1adc0d386b5065617ac32a84549017083c19c83330026007c00e801910162094431885f02b619e418791f710b2123c26886992166463438787130e220eb43a990170f321d8c16586b7065618442f58455857e1152107c20f10a6209469388590f5a3494805885a90a713d4267885302623432429c33911362274450830f25ea401a267cd2519fe226a107c82d0cee344426784430a560b1c293868f0d1a13a40ad90b302221c3c38890170f421d8c3d683ab2016083c429938711a5214e33b8d0109ea1a3c163844719f2226445084db061e1adc92985e310a53406329865f11420c3c35a48539a0233e40c38af111421f7e2f38ddc841f212c429885b1956136c107462f8c5e1f7c41286c710c2349c3d6900b0d96216a693c3390e22400485990d925ea21623efc339061a349c36587df0b764264420c8d123ee232a2ddc3390026007c00e80190b7647dc42047dfa06a3e143d587ef0fbd349e365888d82c20c3482e90350e3a40043888339107242cc86c92f5119518be44686cb1a4e18bc85987110f5a027436388d09a4f1b2c446848f105a42cc38887ad259e21fa3efc09d107118be36388408a7714ec31791990fbd2236446887891230b0c198488d8cb6) (ReplayFast.packedGroup 6 0x6ac0298021097212d407680e3015100060008ca8806716942fb400198fa03bc01c8c4d005e013c61d81f7000232c49d4872d0dda21b2000c04f187607dc626802f006600e40008ca11f82318c024808f012e00d4431409783421b9c3748727036a2b042858cb70da20a6c652810118d5013e07a8c7c8067013c61d8c6b006600e40008ca1243a32d41048cb10a7207e49d4855f0e5e1e9c04b8005196617fc2c0404f98d600e40008ca108f6017c0fb8139029a241c0278207012f11e4337404f807211ec02f814d18d604e40fb8033000232840028cb3263e1cb4376804f189a025c9188c62812f017c0d58447089611dc02b8097004201046568fc119620e8c1c08928809f00e40fb800519664c7c39686ed18d604e4055886318c6013c2aa86a52231013e65685450072313401781f7036a1cb43bb8001194232cc8968fc1196100e61488c6a800b1ab4416400183a200040028283050a0a0440e8ca905a63292002c1eb088a013c39686ed000a151429f8539195a32cc658836723e6313461d802f0096018c01ac13918d500160028c4d009e1c943a387bd03d600d461d804b03a500d60ea81d30a1e001c026826318c632940d78038800b013c01a8cad006e1cb439287470f7a00040f581a110ca32a463e83350eee31ac002873d0e6632da002c1d108f211ec15b8ca5000a040413086dd058e01340c58c628e7b112422582d3053609fa399cf6f078a03dc6574543896a11142538732806b1cb43768035189a21c439787a7000207ac222854310b230ec8f9839b221632c41b283db0aca144c28a8cb30b0217fc39e8cb490e307ac01e8c3b10db31ac09c886318c6039463e4543806a313401781eb0a8600f4432cc3b10b331ac02588648a871cbc3d3872d0dda12d422284a70a8632c42b2858506f61cce8a683608a8711148f993b518760dec284c04b00cd00d639787a70e5a1bb40f58445008200d46578509196247cc9da8c3b06f600a4025806918d500d60208445006a0f7465883610aca0dec2c24509888a0d9c65985650c0a1602027c509009d000600085098a8614e465b866d1961000600087330e4e11e423d81d105720a04027d3a7006631aa000c47908f6074415c828103d6111402787470e4a000486781d9196214249d38037005232b48f98c3a800307ac222800100964e9c9d48c3b0a8a32c48f98cac85030a0c14293631949013e0f581d5195207ac287804f194a098c00381d2809f15946588fb5196a11e423d81d1057207ac224844b035e0a0413e829b05f20bdc6358cb710b24eac659872d0eee074c222804d0096318c61d91f3007232b462683c91edd00e601c84470896025c027486b98de04e4620486583da00a41488139198a4e9a426c6190dcd1bfe1fb92170e6e1bfc06448498792338a416c54f2231208628985150be920461e38ce48a4f146416981788a430cbc7ee86b68a333c3c6a78de505263822252cf57063d0b9e32f865b06490b9617382e4834b013404781a4880b1b3c33686ae867b4d2c280433b82ce45e200cc33b0d96006219dc84300332214009833d0a4e0cec290887f10e200642fa884d1116102c06180d3086a2124439936d23dd00663638889110a21fc009833d0676006442480d32096104c20688730bc6105444c889323b50066438888510fe004c19e833b102221cc214840510ea10c400c840d105a21b4061830d0949101628c8527110a21fc444881110e610a48ed87b10fae1eb48008013067a0cec1dd91f50b7a17644368821080a104c2f1860a880b004c202888c9043004c19c833d067610342058e731e8e178c070860707023552408c013067a10d4939922d01862044249811f220220b200cc013067a0cec29085190a4e21fc20585f506722224410882d095a137c43c848b24d2219400c886a9133004c21888850b7a21d2449c7b10fae182a3fac3110fe9223e9a98ae490ef0c6c9c94863804a48c2036c48b00d9218626b936490bf123c9f5485d8a7a4eca267c4c7099d2076225881c90b3169481f485180be33c2100c03b0401213e2658c1e909b3b5c00948439bfe004a41bc249244d095612a919286af137c1ab482389c64c4240fc16b2451207623d8836902f124498b47f789be4bba3f1c1610992487a3c6c689228501a609c80688e3f3a740fa8e8288d7137c9a040a18a2a502200ec1ad001e00740508f70836714fc0d9428b851611aa37ad2e709b642fc62244a58996327a237c19b087a49c2062c08f018a1bd220ec48307490a2624587f681ff19cc97b406d822243fa00cc3190d0e099c293801d23d9004e0098849103a03fc00c881d00da136c07f887711620a2420d88b6851303fc40e806d09b222cc419815510ee13a426e88bb0ce6136c45883ab099a200c3c588b70bce4344237911e80db1ac407f881d10ee149c29088b70be613bc144806d2416225a144c339067a0cec20a841b083e141c45884a5115d01b62f3806d102e20cc088884c81ff1c7c40e84ef10d6482c43b87e3083a149c28c80ff1192424442f86cd103d03fe411841b051210fc69280fe85130eec41185270a321b3446c85d9108616f41448e0a8e3f221443b8311103a21ac68e811b0e3e0c448b9882c8e3f179c19c833d06761c7c391878d101243ec35b846f0ce6476420a841b083e1b3446388c120b6)) (q (ReplayFast.packedGroup 6 0x406418380d301ce2b645878b371656043c15f84211bf1159e84484f7033e1b1c6358bfb0ace2db2635cb0f27d228fa631c7ad2701306e32d86c4981b178c2bc866d0b26165c306926f22ea303205dc0b50175189e24291128c43179c60d410182b63d4426b90d91fda467484d81008b3b047c18886732706188431382bf0ec21d8c3b290091fc23e147aa90010e16118c32b815d02be4d749b29065212e1674024802721bd313619690090eca11cc23190b0988b3cec75582371b3930ee0fd8d348f0307bc69146918bce19cc26985bd07564f043c087f10d21307e189820e9143125403088a0974f2cc45a34ba5833244e2551cd5f1c0e08d46f74a0b846a34ea486ca0b09f9242655182bf121121d68e583af12191d7643a8ee10eba08c474f4aa1802613c48c24929888a474c997490d801a00540604907809615948e248ef895212b405448e384d63e3a46cc6812709235e01b854507cd0b660aa811f05b205c246ad28d1481234e27492b08cc70a5471142758a5a198c01082750c3523460058e40919f4b2456c463389c243543198c7a919b0c4c0e2416d820e05b2465c5a51f7d013e048804f23fd232633c8161062643048974801823e2002463c5570b29231673c8e6f06fa39ca2bfc8c50afe38a2462c8c51cae07ac70f48c583de07cc70b48c38afa42a2460c4db0a0d07860f082b0917f4164962826703c315cc0f048bb8cce04c415c91231d6a064a459c51f1f2122c67288e1905223742457c6811153138c9a6489f897a12b412492f083c307840f1866726fd01de0938076913709b430d48998876175c1f6488b911628a2446c4c923ea109c8b0488b954e2a8455187e3861a1f8a444caf30d8e2bd2443c42721ad221604390f290ff1a1c17a4227845245fc113816b098121e643c887f1d1e08d46bd487f846e08cc6c448799b4a3adc1188ef090eb1d7411a82371d15207e113881f045121ce2e883f090e30584186930490db135c87a433b86360cea432c53d00620d1a2a1c03d0a85218e58e8311147121662a9824b1d7a0f6c1258fa51f2608341d2484d91da109c477484998ee0f1c639482d8462326240ec51319bd20460fa87868fef30541a08c2a8c6b18d430d47d589c60fba3c3c025255d09be137861a8eef1b6456d473186ca1a1626f90c68acf0afc2b346838a9a08342cc464f89c60faa31dcef31b4e08c475c458180961db41c180270e610f3624f84a10f0e0f322afc64f208d14fe9ea817e85930b2472344fb817a0fba144c427174a47d200fc6bf0d961a0c2c0867b0abe14fc00f86850c7619c45c5828917122bc426b84bb07ae1eb427f84f9082a109c5c184fb17091d1e2488f6c8e7b3f7c383d1f510191b4624587d48b031b2c2c086830abe14fc00f8b1122da245a356c3d723811a0e00f8ad08b03007c3438af68abf007c4d8453f8cf6007c58a44fb8fee4f4482280bd220d0a062658df4803f0a0400f8acc82030404016870727590a06140801f0d0e13ec9698a3089f70c2c25f853f0f690a0633d868706061afc72e86cb0d7e1af431d819f01ca13ea00fc67b0d0e0c0c14086830d5a06bc13d8f59003e041432d86830d0a1a1c25b84f30d7e157c94d8e01052a0a447958ea50aae1602356c67b0d0e0c0c14086bf0abe3be41438e008b031f9c2974281897e0a0435687b50b0219ec34383031ba21b44087868711e60c3448a46d1897e0a0435687b50b0219ec34383030da21cce15f8e508e5f044c47646d191c60c3446d46ad8d5a160422346ad861612fc140853f826214fa2c0c6870d060c2c2c082808c771a1c34185818cce04a425b84f3253605343f3808324710a062c08aed0ce20a043658f6915dd160632d867b0d0e0c0c341827b0d0a12ac2c0903d067221a43378eb10fda1cd22c0c2810b0218ec30e89ad1226056c8c790d88c770c2c25f93df0d0e4d4a2c0c68715c50f5e26b867109564004204869486930c345bf428187ae0d2414086870cf60c0c35e867b148a1a1c582830d02aa006444386830d0a19c435f8f031e520afc57989250cce1b2c3f6812916862cfc79293910c06132c27f43d786921a1c33d8303148a19ec54e82bd07ae0c342afc6bf1e05111e365819e869312fc1a4844702620c7429fc0e5032914d6102814c8a1f015c3f381e28a174be42ef44478cf62bca1a4c34907af19ec3438b04869312fc3da82810cf60d241eb86bf031d0f5e08d8125127a0afc6f04349897e1ed433d86cb174d0a0633d89be84c3112c9e542198b7a49ac8fa405380a6212467341d988f211ec15a41d58a9634ca0e9cc7719d2113c67241d1896a111425382d11f4a0e641f741a1835a112422385ab0aa614ba0c5cec70a5d01a6222847726464b0c01e83a480a70f14408404f8e4a1cec10c4001800232540298001192a062c02783d71951013e0278c3b000232540c58c6b004e07a40ff820d1942329c658804b0aca0684656838100d21b9c3de81d88343012c0008c9518d6009c2228fa521aa0dec141829d00d22134652418b996e329c0278c3b18d6009c0008c95088a11ec09c814d031607a40ff820d194232c402585650a6a0d246568fa506f6470a0c5c04f187604e40008c95088a3e4c656844f121a07c40fe8ca10c7632c204bc5570cdd014e1238ca8807300f499140018002329a01ac4470896) (ReplayFast.packedGroup 6 0x31e02286b1018e2bc444484d120161eb42c4885f02221edc3b590010e220b1c0bd86b1211e214c0b791e50d2e056401885bd01621bc43ad83150659031e0228aee8127034c81640458cb61344098831d0d8e01140e183c108ea031c24584fd0f561eb43a987112002024c4b8894702b6338c33b8697056a097c16782351019024e36389250916134427e87ad20021c443d5875309ce110c93484cd021a045448a815b19c64b5433b8fdf0c3e1cf43d082cf01261bdc13144cd8916134427e87ad20021624388831d026205cc853908f02de054c19f87a90d2d11d6268895d12c225044af848b09fa19dc0ad87ab0f5a1d4c38890010e7a4a9c15a43c18386011436384d1018e139c24584fd0f5a1c44800847512e2251c33b919d02b60f0426644758916134427e87ad0d8e109c23a8ce7124911d624584d109fa1eb42c487112072429c6748948818f2484022c6c7008a070c23a8777167a402c3da87ad018e2f3a3bbc4750d8e1ddc80587ad0e2242cc58287b589a2402c3d6858910be0cfc800871102220c74098908f10a605bc34b81530f5302ac2dc87b5032a039e07383ec8eef123c18e86c709a22c0485984530e320cfc3fe8b3f0cee4d1434b8a2d0b7202f41f6825b01f622ea272c41f114111d6591900b0f5a1c448598afa83870c7409880a3a22603947a440698ae60ae2022c111091e1b1c268844d077613940228069167a402c3d687110b1242cc42f8bcf19d20f140b7406987760444247831d0d8e196c09882bb09a21134034900b00da109c3d687b10c3a43f438887d7067e42cc67488ab178a3ee455582c320aa017c81b857920664dea034c6c7160242cc38c87fd23ea2cfa022c3bb063a1b1c32d8131057613cc0b3868722263d2482687a91542036c06780e10196039c051844b1892212401091b10b4a4f4c03481c30089062e36386cb08ea1ddc48984750eee23cc491818b121d294e08b88ce921f2484486d2631221062e0c58921124a122c9c087ad20021c443d5875302aa245418686770bdf1cf4166418b8cb60c649628abd20b2178c2b9892109164e043d887d7124a22fc00c818b0bde16c448e902b26aa0bdc48747778d961ddc519819f0eee044424786b109a22434529900b0f5a1c442c490b310be374454583030de20c643ad83151ba52a3e547926914a92a2e6e8817302de0c240ac8031045e02c2529ca8b24d2294a486c7771482402c03687ad0c3a1c448598ce50fef196c18c9059117e3ee4763872b0cdd1dde7f186cb0eee1fdc577477782aa044424784d102e61c4c38587768fef1fbc580865b06324b1482c8abd0ae6006445f818b0a2a171430e866f1f721caa0c5d02f0f1a062a23ac6c708e91896213860a88eb243423a86cb148111d6554890d08ea2eda2b1c61d250511d623a86cb167d11d608f8111091e0554276865b09a21134221938d0b8a05cc185861d0c4a1c3c38987150d9645ac7c2870b0f321f5c2f19103212e04fc42f848d257a0b0c015833f00ce1bbc3d384750ac21fdc4428ab28ac316f430444758b0a15842b184749553243455488f319f21c643fe8a45146a47d45214cf9a16628d2554caa9176f1b2c4904aa982aa134424781110fde05cc34c87130c3a1c2c3cc9097091a0b0c3658aa927c22eda678c59122e933a6847816f07920cf2673d0010f0616f4673490d889a0eec245890d0f5a1c44674842714864cc44914ce9889a0eec245890d0f5a1c4467488f3148633c45224ce9889a0eec245890d0f5a40043c187112662248c674892499cf339c9414cf1822216f4847833c99d316f4941916319cf113c9654ce5922a4cc451a46e38dc63d4202ec0cf00b9338e0ad817499bf043c0b74cc5a0161eac3c491bd165532de9fb8b34996b107c5f54cb38c3a43c2609c4270846304a658c019217103fe0aa80fe995f10fc20d8e748a47148c29485f6995b12ec25e82ee9953400438892c0994f056c972483b9d6a065208ec83b023a32945764c9f863a049433382bb032e327c0c980d3002532960cb8fe8994319bc0a682090571327e18e8197217201ec83c4c958d86399a08eca3f023a31cc5874c7d895612ec1f547bf8e1e1c447c287ad0f7d31ce186815b27f131ae8568bfa986710c41f6474d8f56405c33c830f0d6a194c9fa46f78dee1d3241dc11d15da20ec333891f20161eac7c28b0f166e40d451f8131063a1b1c59c82b50cee402c3d6900109964d14388815b0f561d4c12f880d059d20ee48f900b0f6e1dac5879387167504063d587ad0ea61c448008100823b26e457f811d10762bb451f8c0d832e4032457c2fb115d20ee41d811c812f153404b483b95da197c094883b258a0c645afc2b90ae62a2642a8857810642ea42ad239029920ee58784cb16761fd436bc3110659159e59d9251167104764dc8aff123e2bb408e9015161e402c3db876b15b2050615f8330823b2bb448f8567023a31ac59d92c5063241642b98abd20161ec43eb87ad2002197c59c8019166e22fc606866f0c3a40bc34985b10b7e40ac17b8abe823b13dc0cf8aed123e159c2498c6b15120c6480587ad0e2220ec56c900b0f5e1c2c3d687110926132c08782bf1ba605bc0a09055212e05cc18a8025023a048442b885502b21b5a41dcbf916be20ec53b4a8997f62a245b68c33057e04622b3c567201a))) (q (q (ReplayFast.packedGroup 6 0x115404e87ad0e2242cc036861d0fde2b8a310c6b5008a20344338921013a1eb438887ab0f12244c4889019213a030c24f862101a62472433c0450d6a2034088886710f64064069809d0f6e1dac3d68711022213448478853093e20140a08ad690f702743d687110222134456682bf213a423c8cd901d093e046c18588052226034c575486795de2b6c80c82bf01a617e459685e71bf920364938b4115ea406406180d3013a1eb438887ab0f122b8459982bf213a1084872919a8d6b011435a86d9101a21823f3c7e710c3248404e87b70ed64e1c48a480d808a04fc35a86d90fce02743d6871121662b8c32087ef89a202743d6858910be0cfc38890b30f6e1dac088908f02e605bc448849f01562a5c4028fb915fa2be42d1915115f51f9e09f868f08ab2c0443e887b08a91ad609f83071226011409f83070d6a044432084d115de02743d687b70e2216243b5908f02e605bc42f8891093e02ac19f8a95100a22145758ae70b46454457446b5860e2bd22f7c117207116ee2dd809d0f5a1c442f790b31fc629ba2ddc5bb12dd1a6624584d106221d3a32cd04116f918d6340865904da18d22f7c48b09a2252c482830d0e9d16ee54687ef1799168e271904288ab056c859918d061e19e434c870f0e261c443a990170f321d8c166845505950ef6188811727d90cde21790ea834f12243f3911683170c3c582413f808a04fc406819d03163fa40ce88ab175222ec52f418b827e20340ce8fe910cd04fe1de85ef027e16ec0c589711292056c18781a72082240a0d3c6790dbe066c4b1905b08da21844b0418b827e17bc1de85bb0316056c859830f0cf2463434c870f0e261c4419b8753202e1e643b182cd0596069c22ac5a30c22123c26886b50656195c22a418b822204fc2f783bd0b760114268818b234629b20c5cbcf0dbe066c5988bc120b617e40c58caf177516ee2dd8915121e248a430c8d3100516ee43090b3061e16ea430cb0309a204448d18a3510931b7c0cd8afd20b61e5c57d445394ae1b7c0cd8b7b20b61e5c5bc43bd8bde04fc02284d1077a2f4c4ba8c350fde123c54984530dbe066c614905b16520d0420d8c170bf22e9c42443bd8bde04fc02284d1088621845e889732532056c3f790b3091e2a44387871908a61b7c0cd87fd184e416c34b84e9077a3082430c13f0bde011449384d1091e2c1c3f786772166114c38c833f0ffa4d148fa86970b7221840cd905b165121865178a810e2b10f496b45ef827e1c542f78925167e02743d6871121662c122f7c4d10bde2cf42458861128e0c3c3a74861a7122c0a2f7c861128202743d587ad0ea61c4480089150ce6056c18785ee92832484430c67309a204444878b01013a1eb438885892002214c0b7885f10c2127c055833f0b7216f44028afb18662bf2487c4d1062b0c3c18a4715808a04fc36ccb41124e206c583413f901a243c246813f008a2d1c36c8311038a249236cc80d121e4fdc09f8a448b8b055424786d8827f2034487813f091b06747f443ad9fd6123209fc90f008a2034421813f075a1ffc9fb8a42875b1ffc33993f711e6123c95a8a310b8a28a41618331075a1d8408d8473202e404c18590f88b8b19cc9fb8111108e13442e28a3b0b7a1e5c9b28a3d0ff643243ce848d1471171627b84db087a25042df825b145904fe0228b45121e0114406895f027e249c0aa84d10222123c0b9895d153d04fe022892702aa197c2688111091e171408f817324d21874389871515c23ee4337870b0f321f5c1338b1d0af204fc42f90bd06fe4bb4563495fa7ee291a4a0c48f0222197c2688697204a1fec30e87170f3a1e34337816f10be1fb4055833f1281257638982c326551cae2a3872a92830ec41f5490f90ce2bca45dc31102aa1c8408d814a9157067487b80e32271219e40684d110ce1ffc5788a3311431b7c0cd905b15d61e5c5744867808a2bd2424c43f1ce9203602286ce82fb1d540be47b58baa483236cc6d90e1242723d4c4db0f3f10bc863477782621e7a3adc0f501c6473a39ecf4d04f91c1e333831d24051bc618d816705e91b8e2268a5284c7400c96740458d960112063c51f018d05f680086e2808b01140be82630de21b1c383848b151e498c56e4707993e2bc2378c0450d8e1bc48418a4316061f8c5a146f188b22bc2131cb3d02fb0114378817d2106122c26884fd0f6e1dac13186d182523fa407a814c84c74d4c196417da2b6196c22686c702fa098c094827386323f6c15c827323162a22131c26302aa2b343688af284c728c41318a4482fb1b1c8ad848b09a213f43db876b0f5a40042c487110f56196c22c87070c3a191431c87cf08a2043408a833500320cb41858a3315e621a4433916b02aa1a54941869322ea05d42df8aeb084203140be470788b2122c26884fd0f621f5c3db876b0cb619bc93780190af2196c1968869061645ac2f1860d085210845738cf115d51bde17d825c8de3011436386f109a21bdc2668b3e8def1bdc64f8a408def420c52e46f18cb62bbc18c92c502522d7a30fc0f907d913361e08b0088eb1a4c659860887830c3418ac67702b60cb43b087630ea61c4480082cd268a1c1a131c117238d0116365804483172f045dc91531775031e29285f6808b062c02280c71225070e0699350818f01140638aef20161eb438890b315c5) (ReplayFast.packedGroup 6 0x247a211caed2032030c0698cb720161eac3c48ad916564ff423890e682b3405457640138026056436686df03361b2c22a8b2909aa1a6436a830319021b74583815b260619dc2118b328dbb066c36f8c350bf22e9c73346d582b21ee422a4699a7ee2bd22bac44525f61b5222ac15900621b2c59d41598062056422a845d167511d689d84fe88ab05643674269884e13fc3d6878320021a620acc6c70026213c32d845508ea09a400f8159193e0c741ff85e30aea189436e84f5088a04c4244836920161eac3c491370dca1d1c5ba8281179d1d1e80587ad0e2204c43a3916d15b91d1e5ab8bbf0f9a034c8a246e5a0161eb480087830ac62c141408ade8c4b246c5938afb22da2b522bacb2312422cf459f8b0102b647d43fd87170ac31f3456d415988ea004c22a82690606213c2b0815915d22bc421386d9032e398407c913882b324842f5815906621d8c5918b3d167e40048fa8b008ac31584577900b15e21eb457987832002158e2b1862a8ac32e5c5a5828116f109a6222865b09ea191c2b08131063a343415d84890e0e0ad4337857500b6069c13493e10b26413c1bc917507fd1586841884f0ac2189436e90831235189684189208ac3191c5778ae915e6402c3d690010f0618ac578447588aa004c427915b08ea188c2b089210c4a1b7649186d9884e13fc3d687832002249434cd2830c3a189a311d00d01ca40622b0c56120161eb48008ae915e2188c30e92831111188e80587ad20021e0c31588888ac3196c82685e316462cf4311815906621d8c3b3871120021f5c2b085790cde18749418b3e8ac31584306860916e20f1c66f46238cb6188c12d831b06120cec43b8f4d1821188e32d825b209a0c6c1848009067621dc8bf85b104523d34007827d08be145c30b927306c511d63bb84750c46456c4894625a2b6246a311c65b209a178c3bb86470c461894578900b0f6e1dac3d690010f06224454e862b884e189e2de92cb067e117a312c62320161ec43eb87ad0cb619bc2bc825b0c4a2d0c6548ac28c4b109c443927d1589188e311900b0f6e1dac4488a9a8c474f8412d8b251732402c3d887d717222b2c2148cc888eb191c8ad8b3f1242196c18d904d0eee1a1c0b38b23279a18943bb862306621d9c3eb876320022cf432d904d0bc616f423a4625a4de178c32d93e11d8e19bc2bc889d0f1e2bc45c99175084a1b945cd462385862a9a22ac0130062115459085c5210617a480587ad20022ce457f91f5166d17a64b28967111a250a2e2c03116691156590865b22b641342f18b3515da406406180d3198a247a034c5bd0c49004e19990830062004c22e84e88027004c36783bb09ea196c22a844508b60d5c034892127ca007c2f48131063a0aec1ff90490c6e3f448ba85c48bd3412430e8fd1127a24cc3a3893680d30eec22a84df0cb64f942f484cb20161eb4388806902a6058c0b990471f2a043c3118acc80d3007c26f84450cb613d415984c1076201a480587ad2002132c824861d0c4e043c5a890d91691189e388903910da2dfa2f4c3bb08aa4f9426f865b0bd2058c8238f9515de188e09891268bd30eec22a93e5003e137c222865b09ea0acc26083b115de01a6098831d07fe01a42fb4455806211522e2c5ed0e0d004e00986ce8b771b4c2ed40138062004a274c3bb08a9004e3438167077613d422a844509be13041d9865b09ea1114826831b09d2059c26f85ad0bee15c4244868700264f3423590da89d3034c313809288ab047459a43ad89a20eb2200c33f0801108e274915c88030ea41f443bd837e0a821bac423213d0c1e185901282b32a9c15e8b4e82af08dc6b5413f89720652090c01900410116185874e806304fc3668375008a13445a28b3d091602743d587ad0f121c442c4830715ba045c3e790a72072498c0b9816f15e2187431586231606290c24f815902ae00c432f8131062e406465080c3167a22044418923057e034c8cd8b2f08e2048420086dd0bd21e92183c045168a02743db876b027e0c1c52190ad160642245784307827e01145a28af1060e4e1c58143758b76171422a80450d320ef404e86d902520dd4191874d146a498c567437588aa17142dd80450d3204fc1de86d914c202743db876b0f5a1624388848b003213441ba811724961f3c0b790a724c642748478a290c3a02ac19f849f1f72201451c8a3d22a2168c51d4375808a1a6436c8129013a1eac51887c126da4dd42f180c315ae04240a5814d00f603dc1ba46d9959a498c51943bd95b60ef4520469995c22d049318a468b8b115409f80450b8a16ec34c8323013a1edc3b586410d1e1b6432c91ab06591b66191865911111a662dd813f2112171434788890d3228ca310c65f2685171609f8455008a16ec5a085c50646235431046598cbe04a4650462194822c0433c865925b2197c09490308b8b422457745bba106115622a85bb0b8a248448688f28b8b16ec22a85c5013a1edc3b58fe30bdf050451845c595b6171452045bb827e16ec022892710c20be432090a1122516ee22a85ef0b7602747f187ad0e2233e22ddc04508aa17bc3f385ba8bdf04fc22a80450bde0be432086211fc6428451946b5834e0ada310c11109a2468c52045ef96823f8c52344558c421ad422a8921013a1eb438884d1122a17bc4884455808a188436c813f0d1e)) (q (ReplayFast.packedGroup 6 0x3f4457388170f561eb47c2900127ae01d4824846b0236048c30e8fff22e6304496d8ae306160d2455a435786ae1b3a134c4cb04d10d5e5218a33148a0464094865b09e6132c2228857034e0ae415b830b04be0cb43a787610ed212443a9903b1ea213fc53284271fa2299a1a4cf990042087c43f4175a036205a08cc4450252196c2798118826b04043688aee82330c6415c8857034d04063678013008a09cc08c813502ea0404492811f21324ff41868b58820301140098273023204d40ba8155099604041a4892f128e0c3443887bf20720a542d64349823e42649fe92c68203004c1398045023204d40ba819f06060554265834902021874728891512220c3434c410184e601140098119026a05d408090490c490d2608f909927fa4b4a0bac175124a047c9fe8ade82eb05d4491811f27fa2b720bac4cb02ea0d2430e86370c86244c18c92c50bc61e3c55e8019123645d47e8891d092a24621a4c1750202412448d4101899604020bac4cb003e196c08f900b21324ff43d587ad06161e243c190010d8a158c2f18ad508b60d5c8248fd10c3a18dc34a849d159a2af48ba8ad707722b4a09ac119148a04d40ba8a6b14aa0a0448041758692187422088f5111a3db40ba88fa8883132c805892b0f5a2924800902886930d2447a888d209223ea1a4d00b0f5a1e0c800862b2092299c1408a4c826b04d452a8475120104d6265813506324b142f183490c3a18dc321878f157a110440788fb22ea3f4447e88f9092b205c3d587ad0f12400496e83b88883178c265900b12561eac3d6884b149a1e2480091751fa21a54527933914950d2682488f320161eb43c190010c5628ea09ac1350c3a0d2447941759fa205d21a4c4cb125628c209ac13511e505d624888f8826b04d48054119833e290408c817512da2f2c5c08b7082eb05d44b58b6f17022f220bac4d7060605d41a4861d25110d2682491b5164505d65aa87331289046659f8a4115de2cf40aa81750c3a046459192830ff61c5c2b0892082333f444908adb16360afc24a811882eb4b142f1865b20922c8c2de817521e218220bac4d702aa1f4c3ee871120021dac0b9928306620a5456d404584e613340228e8715e6191c74393e515e2132c5748101884e13fc3d687832002189a022c6cf0026133413980450ace040449292cd21310406139803100261334080864707e601142b3865b033e05d42c38c73128d05d60aa84cb0926047c80590990d5a44043d6830b22361b140618711157a05d4055904908be0ce42a58d3922ea03f41cc8440820301142b3864702020d2484c893c820317145788101208a246c4468932820324cc49b830d0202205a2e2d3492131159e2b386470fed159e5798af10ace161e26586d927ca246a2b3c64720162bc409ac7ad0f064004315904915d101160228a45026a23d4480888d27ca23ea09aca4320161eb480087830c8e18ac9f28a3a808b191c3fb8a450c8e49bc655865b026a19bc479865b0996124c2b38569008a45aa2b3ca4320161eb427490010f0618ac42384191475133613985670d9e2cfc2c38b3d09ae13322c3c6470fee2bba2b3c013148111968b185870e22119463143c192d21e5c5b6433d94b61d6449d427380620f040098aed0b8a0474139874d0bd2047c84c93fd061a2d4a139c11d09962bb419e812904e630bc5b5842709fe1edc3b5924b27ae2ac2139caed067a04a408e865f0ace49443c7827318611e961b683a08f1f132c32f842709fe1eb43d890010fae4a0c30e866f0d9e15e496285e3110d159e08e84cb150a294421384ff0f6e1dac92593d714550cf608e84cb15da0cf43d2842709fe1eb42b3871112ce2dac08791628acf1e943c785668f4b2da44b28797823e4ff23c7d2c50bc6047426584270b7a224c27f433d823a2a1c5428a5111fe109c2de84932016043c19e93090f591d6608f93fd16990f06018801315da1d641e0811d0e9a1e3c2f4c5e9167204a457f811d09960c3408084ff108a304a3a6c74d150d1e3e80587ab1f0a40d457f43c180621d640098a83185a2f0c61584d707811d66367803115da2cd413392c508b20c640f08b39123e047480587ad166e4004654928325d22afa3a6ca85111a29a20ccc1991fd11d1e3658b468dcb0dcc7bd46dda0d22cd236ac4df08111a6640c85ad850e1d6223ad00b08ab0afc3d944539f9a16b220cc44506ae137c18acf752779083e32e90531eea44120c5c41908ea46f20acc35508bd004e01880130d62056436686df03360ccc34c818b08a61364107865f02624f7418a85f90606399c0a58b3112e1083e0cd92d10dbe05ec10744538062004c0ac83330dbe1b3436a418b8d320ccc0cd86df0d9a05ec36e92d109b2083c32f93dd06061b7c35885f903364b4418a818b08aa399c15f8b3116e90c5627a86df03364b4422281310bda135c18a884916050c5618793030ea64c6c7a8420f95e20c545bf8b9d17322e5418791d7041d0c5626b831508a51b7636f86d596422ce426a8b370f2e2caa34cd3f70d9a2bc49fb8af309ae228222ac32b08aa1d84087878916ea2d9c5b28ff916c513a6256904682b300c40ac801288e30afc566415982b2117435886ce88ab4c2c211415982b2420c48f4159966a05649c48afe88474024195847308c642320acc4e9164205642118aed181a) (ReplayFast.packedGroup 6 0x237a490c10504f1247e7998d4507023cb23ffcc070ffd1fce69782311a2d04ae09587f2923716ac48d87ba923b004c5f6491b8d02089a48cd0c102fd20b6000882d18a524567558d9d04623ba2479d40b1ad51d7e91d923300b623ca2b3c75f0acd08a611782288a1b08cc2864913890e4cfa0d9c1b30096409a488cee723c2366a487c0e51cc9243607d8e648e4b03bc732450d8a1a1c940d946998d3226f2482c0511f7906960d28dbc9207012c9cc49019b0636340f88cee914345fc2fc8fcf221e22823f2c4ab0fc923fe255912491fb12b48ab48fb955e004c4d048f9962223d600989ba91e701649e448d58a9a3532469cd2f1a9208d4677486b90d632f245dc1eb1e1522ae2b485f90bea20842d7910d1a9922862b8840c91070a4c79c42c591060b147614883910607b48618e989107345c0f58d3483df220c0f78f0903d63aaa424c00d1091227644e8f2f0706350a44ec37d06fe351a444c8891e75226e44d8e95050e379244dc285052237ca0f7c1ef110521fe43f8f34913322647558d1703fa3a6244cc89903ee07e46a3489998763c220f7c1f303de3a62449cdc51ab608dc6da48899d5608cc77448839da63a140fc8ec291033cd475482371b3521fe77382331d5121f62d891309033023c40c487b8ad23f3a43bc015001e022a439d0db032921c67d882b690db0f244a64869807e010c1f8486799ba332c2278c6e90cb0dec1b148618b4a090c3dd82270d021a1c41085da90bf16c4427485d80920322427c241230d212e8f491e29093144c0f148478aa6092c75e48198a660f247cb459d8b3a3f6483f9382901f4ccc4fd480d93aa27844e9480593620c3e4d7830f1381200e90889c08fff3024607842518311fde98989b08fdf47d48c890348fcf134c9b247dd94e616f453e47cf8fba1f3c67a8c028c6318c45f4830d17791f7653d8a91061e29aa3e7c31106262ec2318c31106262eaa2e1c6311352283c2e18a248c631f3c31885c114211f3e2df89a68f9b35746b6844f1ae91efe00984d509ae2f9a3d9c0130dbe1ccc89540ff80262fe459080ff14ed1e5e62b8a728f1f1b7c1998bf117ce1e161d585e708361e123c5c4a92396453c010927b047e23ba378cbad0de2128e20d93c08803110c24a8401094505de088844302b6135c8fa87f10ff61e8438b879d02ee0efc24a43fb8886135c38787130e321e843cc87fd075212541fd86968f0b13ac370878b10064efc1fc477b8016399236ecd8d1d3208c476c41579cca055c70c46438c8616fc2e08be68c8730042e18be48c5f3abc6d082311dd910267eb910284d318bc13486370c86004c56884090dba1b3437a46dd80261b74587440980261b3458a84d902aa1f3438c87fd08121f1a3acc6cd171909a632186cd04d11d1e0098b0c84d318bc34a862b0c6e189437a826902aa004c3a38b0e84d30674134474fa49e2eba3a6d24f26051d1e314907121391b6626d824f049a1e7a317c6d90c5d1cce58985e716191bc69528bac8d13004c57b462f8d12190c31386950026043c31b862f0e662fe436f819b20b62fc45f38c010836179c3bd8bdf087e1bc2399c6370ce6344438dc013161d18be31786f580262c52317c62f0c6e1a6400986f50dbe2c3237ac3f50bce066c9fb83030bf2399a317c63709b218bc34c93a100261bd45ea86df17ae1a4620d86908deb1b7c0098b8700261c145c246f18bf23832217c42f21d91b7624792688db31b343214407880e122234cc01316251a2631586430d12189234ac01315a11a260098199146d190e0098b108c6f004c58b462b80262b92313c013146d189600989168bd3003c2f446198ce647922f7c937068224e22f6c4d109aa2c82044c0890bd917a61d9914c8b8b191476345ad89c621ca2c3c0bd1131013e119804e88830a1c22045678c063d3a2b1c1f5272d158634386f0899b0f24432449d8d12226a24ac4d110bd1236015885c88eb147c8c5447189a64592235c43d0de9116e32d937a888307c430c43c18b860f021e7cf53183d0f0626b80ad0f0a4b9209ec2bf02790cf632692aa84d31784022c0f920f100c695c92828027011419e848d00260114018833d0782055413483cf0c8e18fc2208311124a04d456f44418c7e1d1a134c013008a00c419e83c1079e187432386cb1fe2249c0aa826915c10f3e0188fbb00890f0624683c10f723eec30e83cf11e6043c51843cf90da1d8c2f788f2867b01140098a33079e1b2c19e43cf8d9a2bca1e0c6cd14890d5e0ce92b6867b1ffc57a4273810e3fd2018c0450d9a00c402282730026123451f86cb26e22ce43ff8abb023e25a2139c045002600c451f86cb17421ffc5d14045808a004c018833d08ba09ca1a4cf7927b509ce1398b35147e1b1c368834907810cf600980450062117413986c7173e132c08e8a5b02aa4dbc19e8af10e36109c27f87ab1f0a45cc5a6811b24964f5c552427388ba1b7413986c7099628fc844835722fa2bfa1abc11d099630c421384ff0f6e1dac5e3830d06590d269f4891e84e711745764269857e4f9c3e6417588e2244a09ac11f057e3f82080c5c3015a4bdc8d7849f079d0116367801304e60114080813506ae13cc32d8175025211149eb81a705720c2c9fd417586ae2bc4579826906922b345748a951fa2492c0ba8ae686930064134886915d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aca023c4d709ee09a417b884309de011c096c12d038b1ee45fd412d917a055408881c502e60c2c3898799092a0cfc5c7865f04ce404c0ec812d026602ec1f583ed097a11ca023c4ed0ce6100416c402589ee09a4085819b0a06141438780250b3a011c3df874b08d21d9427b82690b3a4acc38d91b70c6111a60aa87f10ff63e1438b91b902e604443dc846917f5011e58a8a37256613dc13484ed08022c5c57b84d71a6244bc189924f0e9a04e438e87230fe22fdc0be880926ca011c30086b682171c3c012859d09ee1b2c366826920b6042c17b8ab70bbe190c94e41818bf2128c73f410ba0b61b34365870f0b3a0c143a786df0eea30046028bb317ce2fc408586790bce0eac20d81808eeb1c3c36683050e9e416c27b86cb04d2167437886988e9f1b3482d84f70d9609a42ce874b0e9e1d96602810d97662334086474fa0b613dc36582690b3a1c6c31885bd049e4a823a5c4f704d229ec53f8a7d0eea298a387c59d0e1e1d2a062c93f018a493c4a687f106551d2e2ce8151122d1cce3df8a7f14e61e5c33981008e1f067448b470da3061252272c57d0efa1392384c48f02220d2c7f646d985f22c5232ad3b11c9e0a5c70a44a38e662c5a233c467171d11ce49891090b7511a653b8313175d119e8d48a58804b195401283fb89ee0cde3658268830b0be457b418188ce11a4836410b86661efc0ad86790f1d0096012810a822b1b3458a410d8f722fe2085c6cd0b3a2c52012c655094606142ce86cb23f6009448b40c5a3f6135c26d83bb0d1e0c1449f80bd249e1d343f8895126ca03142dc879f129d031640a88130d1e0c1449f822f1a620c4c9278c1f022a04343878807233a3f940628180804b0ccc21e84db066e0094239810b27ca2e2219bca7f02164f945fd410b823e13b4200811120d61c248474025887a136c2758673066e0fec01282f7156e18643fc87d708e610043dc8beb0216179c664402587f60cdc33984eb066610f426b84db07761a3c1418305045e02f436c84010e9e16e41f783a9004a4f94085ccb517b100960aa867309d6135c69b8cc11b221e843d186e1004a1c3c3ab88070e3a05cc00391030216228c45380c517591b665388a750bce107c88e43fb887a0ebc1fd82f704ce2adc30c87f11f0a11cc88191b901860c2c83a840c88e70ccc51b43fb8d1e1b6418243378ce613ac82d8333087a136c7e883fb05ee2adc30c87f10ff6405c386833708e61d062008b0e88e729d453b85e720d611cc88f4337875e3d7406d833687f719cc275843d09b61a3c18280bd066e095c2008baf17d60f3e1e7912e84af19cc2758a6304ae29da19bc4db25c20db419b88cb20090b663dc8b0e84af056c26b81111fda0b6412b83fa8cab16744d844a38b3a27dc0c284db0d96300c2758673094629ec8fd843d12aa10049f28bf689470ccc0c242d9929242020c2c4a30f9e167436582d9030a253485d8b84830b0b644d881850f6625620c2c1550ce60cac3f88f850ea6405c0c292f7156d0616141822f05ee001c49f876516ed001e33981550626307c7a890f90d6e0b342398655030a1d042d080070e950b6616c8b0a8c632fa43188bab038a1d3459042d989a616f44d881550e9e0bdc55b80ad25ee0f0416c867317f51d3e08f92b30d2e1fc43fd870d20d61ee43a78bfa8f9f128c2ce89f70e3716743658be50e361ecc4aa471b980619cc0aa817b25ee2adc17b8bb10f9e1d340e28bf689471a64251859d0d961c6c47b87b3833a054238dcba50dbe25644a68839129d128e34c859d0d96128c38d8a368eeb29cc33984eb02ee1c863dc8a768e371a3c37882f7156e16fc58b82f70bbe066c3d946f18f722c2c95986df09ae16f434b87f10e361bc45da471b8dbe135c0ad871b17e62fec22187748e3713ac0bb871a894725f44f789fb0dbe16f43f3867313e2203c25187f08b3b0574365859d0e42004c36589c08e431c848fd8013104e237a415c5e711d1209e1998135802625e44d58827105604d2390c94b0e4224ca211c01312f6274c21189da8e430ccc8fd883d05ee1b4e00989a511be1b4c4bc85bf0622047c9b2849b0e4120f68fd865780260c8c4d788df12f223240b0825f271e41d42f185e7066e26da2cec6cb0cae0572018d001006216723b2c19d20f11b5e00985e51381195e4a586571286257419586d38ffa1dac00986d712f1195e00989c1129617964ae86df002620e44db459d80260cac94189d10c522882018c5bd200200c41a144a189de0ebc3cf850b0b4a257c369442382c2179c9c743438f0640049654135862204d2195c5bd0fcd04d62ce849b0269057e009830e82bb1b344a041438622047c009883f107a4a1c7f0832b08c6195432b849b093e12840ae815f0ec21d8c3b284231f0a4dd47aa87830e164d7450c85e30bca050c0618049004e3d849dd90df140a0d0c508495f88ee43aa4aec0131369252e00989bc8e33047c42044018222135c0aa81730e261c643cc87fd237610024a4c7130e321e64200494782aa19cc97b8b84928b004c4bc49438026270249dc93b19d9250600989be927b0c444bc493b941634b2499c013135924be00988de9257103c2548506924f004c4c6491f802626ca44ec89d123d24966dd82311b691fce3f98cee92470a4478348cf9816305460e841718491b8e46786e30226) (ReplayFast.packedGroup 6 0x4f5c03a80bf00421fb4361811b076e16dc26085df00d6130c47780c3229e4cdc27f87ab1f0a060c51b433983020c140f382d30cda0a9a0f3c2230106196c0c083050d0e0ce4337829f00ea079a19cc1810b2e15e455b8b8d15e22e0c26485bf24d906060c08329858e202a14dd12905360c74092866719410aee8418223800e088c58842638992098a111c46704460ca457b82ad863222fa111cb15122e119c19482bb058e0c1421184930cee132433384f3088a191c1f384fd0f5a1c4480089b1233a1a5c27480ab0d5a117c9f28419208e0d5c19c854b09520ab42c581591ef214bc7d8811b044602a406191010fba29ea156c54b09e63ea42cc8d4d054e15ac15683fe85770b1c18284670cce0ca427981310e0e44a414d846905760f344ab42bb89e6199c0988469122e124c33b84c902620c7433382bb09fa10243d687af106626544f989f720021fac38582890d2e40a44f785b9017a11c44f6843b07e623f441d845a88e30184214857d20bd11a622281a688cf001c5888935171a26c424992cf0f5a11a45bb846705ee2adc65493e5161511a620493e515e2124c1448b8488cf402c3d6871120022ddc17b8ab719520474088908f23ca2bc2211c9b10813124c80587ad0e220d2c204412f8a960ce422284f30d8a15a46a68f790732056486d812f18b2032c7b54419835e06a4153440987820a245fb440180321fb21f3c64707e50f364fc881b17f10f061a5811c84e309c44d843578c72446a194c00706522c421a5c15b10a50cde00c904e86532c5448b849304b62adc194861d259e0cae3d690010d2616fc34c432984b60c1455b865b1f6e124c96787ad0f6240043eb832b0d3243c426485bf06521a5c2f1916b0616322451b432b89264b3c3d887d70f5a1c443d587890cb63edc937868709e60c6c0b3904d279a178c195866f0af2164c19489f717ba2fdc45b885322ea127c5f7432b9f6e19bc2bc858d065227dc45b8ca908322f92194c5bf0c0e10a4584427182b6402c3d687110c5a2c3a12bc00711e907164d282f7135d060617b8af682e7434c805416f82aa10220aed0190e79050e22e9300826b28640098bf0825b29f40098988822b20d4233410d8afa237207fc155023e0432062c80f13ed00c601783e6800f1a6436686cb0062001c4a0894512860ccc2f24031822a26c427b8337000e00c417b86cb156e16fc3478a3703361b7c19985df030100c601886cb0d1e001c06286f10e9503163478305000e136c199843d14fe1ee412b40318062245a012c013135d001e3658007004a03fc09680ff000e009400980c5138104b63668013139e289c15f8142818b05ec09a4025800e004c01880ff02ba009409680c482bb05740034025800e004c0188025025b0bdc4e0817b0da5009600380131382001c012843d09b6141c070817b0062195c009817b0846274c9dd81610bc64e3a07fc007002600c446f40c580261fdc19687630e3240044f5832b13cd001e36681731362001c36582f7156e00c4012805f018a2c540aa80ff12b22fa408f83c1021a2fea07fc64302aa05ec33980ff25ee2532062c0c516290436247862d02220d2a062c43d09b6210c17b84ef09ae03140968958818b10f426d84ed0ce61ee43a08916800f26c436583030062009402f8007180a25645da811f0e120712003c031060a08bc1818283018a04344ab894d127e0cac3f88f850ea6405c003410d8f7e04340bd863108d20caa062c305060600c405e80c5021a255a062c43d09b613b40bd8031004a135c06292b308d210043e386970c3a16e41f687b9171247cc1f940318d9a05bc18183cd004a020c03d80850d9625048fd80130dae0ca4138897712fe00c44c043298026284c4d18a07006316f4212857d00624afa138c843033a47ec00984ef0ce60c44238843706ae141c25384a909860ca419587f1202e1adc87c85e30ca624ac20589ad1052453c24282710d690ca600989c713322c8415e8629065241fc7ec44718ce6004c2388839065627244cd87fd057a422a238c013138e28244cc85e7057a1482231c01313550f360b7817387f626c20b7c16f002605cc36689be82df05cc9dc86d902de1d620b9c173075b1b2c0ecc943162d05be365812902dd05ce3dc819d02e60bdc7f49083033a47ec012808501061a3c02f81d90b8648541d6850709864d943f887fb202e1dfc87c899113ae27744ec8463084a230a1d6c0f900490766358868f00262adc4a3873282e706749e7828321063fa43478305004a47ec0ce807b0d62210c0b980f90a0e0764417878a83b3276441c89da82e71a3c182822f23f6004c52c81730fe20cac5c2417380263e143a99017000e2dda0b7c3230cbe188414d8ca0821729dc0098984820329c4009897e804b16744d886cd0049011e05d83ec804b1b2c085819b0a061414387859d09ee09a401282f7156e011c58a859d0c861efc27b826902de29ec53f8a730ce603fc0568101079a0cfc212841b14e24aec53a416f8b3a190c27b826902aa1c6c07f8be9015a0f049728bfb08e2123c08883ad0fb2106c5f0833f25762fca07fc7bf26ca1fec38b817302221ee407f4047962a13dc13482f7156e135c0238a7b14fe186433987f10ff6405c38b879d0e4229ec2778111092a05cc0b7833f02a602ac25083eb07da29d425a84730bce)) (q (ReplayFast.packedGroup 6 0xa2c1f341e19b9a373c1428dc681af035c6ef41dd856207740f045e593aa0af44c8424f849e0c222efd1c9201a09f42b045c790c62c222e2c24903fe48fa0d9c02903da06ca2dbc293052e37ea2cec2070ebd163624183a307b60e92140c019050218f22c0c00b1ce515fe32d865f064114fe4378013105114ee45782988a57144c332450d89564742282c6951355140e6958ecb03ee3a22034c84b00d113fe0b8871c89d319cc62a413d822604f212cc2591af20a620e2c1c52129139e094884489af132420d84cb923a285a264cbe300262832250c421084e2c7a24fc4e10c9108860d68220893702d41d987d48933249c54c448b825e23e206bc0d71b9d120600588c4889b0a7422644758926124447241718b121c440b8932d092911ce0aa91352371108e20d84230bce1f443034471896e12c42b5867c88d327440978b7280f301e494a44678e0e4b1475a901886970d2c9ed445b825e09a222cc40d081e0dcc7e741738cbe05ca229d2ff25211136381845e8813109c44391e924c10f9e70a82871c2d0f5e36a8f6c877f216c805410980d6238a06bc2931b8d035616681e28103025c32282a88043049427a90190cbe0c5c08480d701aa0ae4010808108d10e5e0098b84869719ac1cb434980423eb402e42cf89f210a42be93068567190415442a7832e1ce2097d083025d029e05384c085031974865421b8b3e171c10d417388d20ae2097c62b0c4618940098173025e1a5212fc4e3012611dc1594183886a1e920b9c28115ed04be0c1812f002641a40b98af68407152c1a4417382e61b1c312864100d6004c58b8013161e19e480587ad0b121c440ad84cb09ce004c2218171092a1b84055833f077e452c585412f8d12189437a815b20161eb480087ab0ea605cc03584cb002619dc97990d90d2e02ac30e84090b720f5c823845f0952209432d8203035e097c7a882cf0616085412c81b9025e19ba101d00b0f5a400486c861d054905ce0b98183a02a18aa0b9c25d00262adc3158625054e189427b80130d9e080c0b98c011762060c5fb4173869605ca101c70707ce191c10182a882e7004c5fc8173175d0d2e80587ad20021c4400981110696423c8f28bb2854f004c1538af68847106c3e14419889a1b8a1ffc00725010f360f6850c87831ffc46743bd80d609a2099c13326390ede03583bc867341a4319432b80d641ca194c06b20550c4603593c2861f01ac8bd42a580d60a92154c06b05510a8e03582a2861301ac18442ff80d60bfa181c06b060500160358004860b01ac9e242fd80d61202107c479041d0be6035882285ef01ac61f42a180d60a82176c1f5120d0b5e34582ec859b197423a42cb84c2114a0c5c4c7031509d629582748577216416842718496227a0f3c1f50b01061624e87ed0cdd01ae003806b11f1023618881e680d70234363806a811b01ac046801305f20c3c196845d0ed240ec986408d93620614046806b20d20bf455b827117ca2fdc7fe8ca684e301ac17e8ab704e2056c834808d059642b43638be905762fea165ca7b14e6042c15dc4271631023615d806b0da21b1c5c7806b20d20eec08e809d0f56190422184e302b609c426584e70cf21e8404683a91fd242ec1f991f31a510aee03582fd156e245c153d00b1eca0a9a0c2c18500d509c68418270854f329c22e83c084e301ac17c8af7122e117413841c58622071214fcb8b0026277a14dc98b002629fa14ccab7002626920c1c48b0305098e53c8013130d088e00388f883cf0cb40e2c7610fea3e1480b849b093249320cac6f5137d060e088939d259d01ae035817f800e1b3a046ca59215a2752035c08d04ae01aa096c0fb11fa0652046c12d00d602341828459126502360358013011a26fc17b8013128a1f8c4d7412d80d6004c4df806b025a0c1434382c70cb624cc18c92c506ae2af415685c50d32004c0bf81818926237a0bfc5e300264b3c3d887d7003207148ba9355136d05f600988e0825b01ac009808d137e0bdc00989af125e004c24992cf0f563e1481a8978811b04b414d808c825b01ac09683050eee24ca0b0c84d11cd04b6035808d02621c1c32d84f304b611a400988df131a26e49878890811b24cc035c2230da201aa03ac14d01ea052a035c007162201d417b806b04b901d644a88970cb6088c03582bb000e01d4337861d0c721914323829f171a222c18f888f011a45d4912857f01ea03ec8a08d191e220e9499b408d89e61b1425b8671209e4aa4131857706de122c9154075857604b4182822300d619b45c6888f0ad208bc1418075037e23540be884500ee166c08d81230042023451b8af7099219dc0b0817f0e3a3e143aa90010f560b3416590290d2e0274308853a80eb223c03a8a3715ee19dc0b082a7108a097c08d891882fb070414c86610a5d04b618282bb063e223c22d866d171a091c03ad2e316ee19dc03a816105961d5c81d8fe50a7d01d653d897d14e205f421487ad23b501ae0038b1104460ca403581ab035222e445a88a509920bdc55b85bf0106084c2bc859724da22b2035c0190446020c32d8181156e0aec0f3830b00d619bc361861d0c8e45249eb91410236039407d8411074a4cdc03a832b24c101d64fc812d17f2055483d406b83020c140f382d505ae0c2c11180830d0e49e415d84f30b2e0ce414f81bd24de) (ReplayFast.packedGroup 6 0x179c08684e51559043600981bd0c422d8205ac2f900e21a640c6804323ee00fc2d18273016a1e7c4fa89fb13e227b48c083fd06d61eac0618789202e47644ea9019100902d6199857905f201c4021803f0b4647dc0c68699053e09cc0d4801100de11d405a813d0c820cb43d587b70f12405c3b5810d24b60a044cb8a0713fe0b0c236832f13ae0c1c4f242818afa266c4d1836b0bce43a423691d9018644544c9410d821a239209ec4970b4609cc14088f111d223ac2f3813c892f27142be898e8503115414040b5808600fc2d1869904e617ac0de8497139623ac05a8140892f09cc8c087b70ed604f422885e708d323a40a089c888a311a40a088f0827b46043d7870b0f5a16243d5878909c6182c2dc83f111fe0ea4357861d233e114409e92fd11c904f61dc838111d204f44e4447585f201c402191f70d320ccc0c68a1b140615f44cf85eb037a23b435a89cd057e37da199c2f900e2010c01f85a323ee063434c829f04e600440d482f909c61a648fb85a30c1e18342dc80f111fe1abc30e864100de0ccc2f389c911d2404450a433388d223c48088a20853f09cc3e89017066627d45118a1708da4e8c4f480c320320a7a199c7db20761f443c491811442285450085e709f2125c1dc432d84e606f4841828111d64604476428184e6037c1398a171406267c07884e484e709cc50b841f140509ce214842113fd063617c8071008647dc01f85a300760044007800d09c606a421d93a10b0e1df40238583074e16e42a983a90af2162c2cb862d039218d41ab8273101a0632139c12f053d063634c818d065a1d9c3b487d72076182430780f1013a108450a40f19446179c50b407185f201c421d828104e6190407886e3010e4142078c43b04e619040d480f1110a154c0e542738e5e09cc0e342818876138c0d484f50bae02f427d849b0fca12d41d8867d0502091c36a42f986661b3a038c7990352138c03885d7017a03c447f82470d5e096c947418d8d321e7c4f189f513f627c4262925e81bf11d428040b588ea4d62038c79909c606a403880f10e26037c1d980b507e1037e06f84e30cfa0be41f883ed097a03a433e80fb03190be617f8167278d037e27180de81e3138c035864101bf1abc7b3850d11fe037c07880b5026719f40c640718f3206a42a985cb0d421a7438781cb0d160be403884bd07661e84090807d019e04cc0c2879c8f4306a438785530396172c345826f08011e7e4f9812f17e91e76190869480e3138c27a8071098205940b1812085f3112420040718b96138c27a80cf00e20a9409982f9098206149a342f982ce1f7c1908cb082670be41bb81328f333e9426f855927ba1cbc12d81cc8f2f0ec43458f7c8f1f02d43c5c16526ad1dde48590e28b0713d42c180bb8352048405d87768efb12ec255803f0eef010c1f542ed8a6e0e0417646178c2e177a3bac47b044d1866194821f0cc908be11786188ecb08bc46c449f845e3e8214cc49f053113ee27d82988443088414c47158e2a0a6205bc0b70531114e22982988ec708bc6114761845e22823acc22f12350ce611783388b8708bc2e14757845e24a21dbc3b705310cf619e82988d271a4c14c45bb845e16ea0a2c22f02891d5611788748ea708bc40e4751845e231a138c2710531089e11782268b0f161c14c474f845e207a3a6d2ab05311d2e117903e8e8308bc921450b845e142a39ec22f27fd1ce61178fca8e6708bc75e472f845e4352391d14b05311c861178fee8e3708bc83b4595845e1652115c22f04551c6611793848e2f08bc8bf4713845e46b2387c22f25251c3611787ba8a3708bc28d4709845e3a5a383c22f221d1c0e1178f888deb08bc86646f1845e3eca371c22f1f251b861178f728db308bc67946d7845e2b222e7c5cf053117362e682988497092c14c41bf837e0a620e7c22f039d091e123829884a7094c14c42fb85f60a62124c24905310936126829884a3094414c4245848a0a6211ec23d0531090e12182988483090414c423f847e0a620dcc1b90531072611781c8839708bc0e541c7845e071a12ec22f04b908961178224818308bc06045d58baa0a622e9c5d3053106ee0dd82988383070414c45db845e176a184c22f06110bfe11782fe84b7096c14c40b381660a6205cc0b90531087e10f82988dab22a414c45d78bae0a62369ca1d00262fda368c5890e1902f605e82988d8b4cf4090440188021ade345866e8d6b1cbc4e641b5a04e06d2359c5b10a5d11c632f86650571006600c84708443006411040218032008205bc019016d0d2600c834888a70064229418580320612356c01910e11a5600c8872862b006418a406f803201ba349c0190f69083e00c820e8177006405d468b8032414a03ec01900f91a2600c914e8cfb006486d467980321d4217cc01905f1199600c8fb08cc70064890465780323e62329c0191ee1163e00c858e8c93006433e4645803240ba31ec0190c7918e600c906e8c6700647ba463180321f82316c0191e9514be00c852e8c5335143018d46829f11ec0a7462587e203cc1f4461f81da187a023c019008d188e354824e8c430a0c13446199f120962308c8831d51181e48482bd058224d21f3ca7300262602158c37b0b310a2e99b8bdb17da107c5fe42858cb645aa06bc0d7050a0a4433142859cb60a5c70b41e183c2))) (q (q (ReplayFast.packedGroup 6 0x74c01f8445012e3e94224844b08f211ec0358247021a0c4424e827d00020ae411a81ff18b6312438d844f18c1074e01f8445012e3e94224844b08f211ec0e9829d1f2a09f466b80db03fe33aa100c751049100fe01f8cc704020a04040420199ae00fe01f82871f3600040ff8397096a129c22280971f4a0fc4100849718a5080604b820101ea49da24bc445012e3e9405f8497199621ac96f4497888a025c7d28013017e332c435886c872f02041238ceb046a125a143c4b5094e111404b8fa5007e0fc41438305199611e423d82b718a60f241cb89d8850f12d42538445012e3e9401f83f1050e091c629803f096a129c22280971f4a0fc4143824710d6129c05f84b5088a025c7d283f119960f2427cc8e700262532143c0bf08f211ec15b8445012e3e9427c806b01021c841438cbf18a230f46368cc307920e04089895a850f111404b8fa50a5a15c408982870bde32e22b8c445012e3e946388c75186e0f241c08b908a5b111404b8fa518b6312408985ee89f302fc23c847b056e21ac22280971f4a238449c85ef015a316a01fc249007e111404b8fa50a5a074c39e84f88a5b13e4086c0ef021913e641b8445012e3e9423c847b10ce332c6698557227a171405f8c4110d60adc1c08936857711dc23c84f884a7335c11a8c5283a301ac3978246812f025c22282d1096a129c0e8806b0e5e094c311826483a3074433682ba89ff156439942bb88ee13fc1d280970ab21ccc04b82bb09ff025c222843b05a10aee22282d1096a11dc25382bb04920fba0e8c09703a2111423b82bb19ad074604b847903a23edc37141d18b72025c23c824903a219ba27dc0131421025e04b84fb08ee0e84035847489f7025c03580f5190513e62bb924689cb21ac23744c5897212dc224844b05e20bcc18b827c893b0b4c1304497989231841478c4e812f11dc04b83a307421c84123847581f6320a04bc03b0416073423c809688df254400988ea88db37bc1188de488d3041c152440f905623c21dec007077a26ea1b9c40d081e0dcc2fa44558a321412228c6050c063d021fecf0b046a36321fccb3d0b822c8a00ecf49003a19f21dccc8b18ce113c64843a99cb238c40f88d0e86eb07f4785436b924a356a19dc69d0b75089638b82e50e2e1c647e482248667118c4e1432f82aa13fc8dc421d85860872196c4c723a901f6810812b00f90b5e29682d6860f12441ba43018a7e1ada17cc31b0bbd0bb614f89b0836f00ac1764037806e06da13cc1ad04f106be0d786150a5d083e23f820e85eb200c34c42df940a004c5ef42dd8002335c1198c9885af191424e429f802624f44e042918bae0fb2146c12f13290a2e32b82f2850332ec1438c7684f315a4359427384ce0a820bfc1750d8e116a073c2df01cd037e139825b01be0bec0bf42758c66088417a42738d4a0c0a0dfc013037d097e098892084af0dec04541c58caa44fc6ef41bf811a25e20decd1519f60a5c69f419180d60b740838278831b06346f38ebb052a3a6a0c6c18d1c1e0a4c6fc418d85220a5c78c41439e8a3acc1468f00828312dc9b182f4823b0204931811c825b0a2c0098272821b0934035800b109e14542ca824d0102002c0f082db0e81031676f8f1b046a364a046c08d018a0b1c3638302811b004c4e0808d04ad0316062825681b74da415b40c5818a036c363894081b7004c04689c0818b1a3c0628933004a001c06d86cf01bf197c0948319258a0ae42b9885481b724cc42b80c5800e23d44978081018a11549ad40c592821b1c040892f057e071408f8493002601ac0a190a4816b004c47840a78926325a040c06b0a09017618d86bf014d011e03786c3025a017404080b5028201c40238f4d037e037c00481910d821af409780db0db21b5c13f8301018e09d421880c481b744a44d640b5825a036c18440818e0e1c2438b9113021a11ec19d92670611017603786c1025a06a4035805d0b621c2419d829d0cde02042b4867880bb01bc361812d035206440c681bf037a32c412f85a500e202d42fb85710ae60174138c0e51e99097e0d4806f0d8606fc0de81910cfa1b0406f812f008e18c418089ac837f0974096418d835200ec07a8cb080bb19f402e8120825b01bc05e823d049606340df86c30352064433e8047025a32c20c8c0cb0f1d0636037825b049602f439a827107da03ec07486c3032105d60ba89d482831b1c037413da7ca3e92086d01922263d34242827d0126031a06dc6a900de1b0c05a80c709c601ac00f84f505fe1cbc0b380db1e9a4064889827d08f61584073c2d7044d036e38385df01b6039a06fc06f01be1b2447c40df80de1b0c06f810d00e2011e07280cf035232c48e4804301d2011a086c06f0352043402188f904961c52086c6c31962066c47c40df80de1b0c23788f8818b06a402180470aa6127c12540b5875e10c48e5806f09c619ec12f81650b0501c62a9849e80df0be4366818d05f201c402191f7007e168c00884e3035201bc05a806b0d52116c1f683f1082a0ea434c80c501be285c50180f111da27341b582bf07f24c643c840df88b6037c3db876b08d2043447281411389043622d87ab0f6e1e243b583b90bce1142062c79f13ea27c44f680c523d6460205ac1a900e20044037818d05f2010c01f85a30d3202d4009812f0516254c5ff8bdb17da) (ReplayFast.packedGroup 6 0x3ec0728879116602fc208829f077a4c942e34093802e0c2412d407780d2005c336810104b60bfc16980a327ae0aaa034c66d020201d200bc017020219b4335806906061aac34f86c700ee1a6417f808100d6001c22e817904c2022c04984f508b60d2c2b5814d0b3243147bc91a5031a161c2508161143603c40898dfd057e07ca049c1010cda01a4045806b010205e4130830308ba1a6417f8017000e0aac0a5814d23e603ac1a580f7108a0a4427887ff0319022e040817900d6248412f8129055501de040806b0ad235340bc82610116024c0a7892104be01da049c08102f201ac29282cb04f613d403b408b80d602040bc826103223f3403b85f304be431203bc4e7055501a603480070dee1b3a034c66b0cda040404080690a4e45aa034c6c70cd619b40808017000e1b0c03b808b091635340b3806b061215a40ac814109e607942b0824f0102179408e824d22b61d6c0348271239101a60b3837b0bc6093c035853f0102001c13e80c7076a0db4069809303061a540b081b3037a0d54089813b15e2286c5908069143d056611082db0cc104760b384f3010201ac11f85610282079408e80e501a6185a08ec75b239e03ec14340778d86005c6a685690cda04042bc815d0d8e0c24126853f0102001c0ad866104ee031c21a879b0556063403b8699010a04840c1815906a2070c046811d1621070e131842707cd047621389ef023a29ca0d9c1bd1bd6378c0d98dfa82b71b0c2f186c7049e0c2429f80070a5e056c2d78275095a099434c81bf11f22c542048b0a82bb1964155415b80d609f408288450555053e2f984f1080e130204ec08102b6053c53b809d1eca42720a7c08124c631aa080c24700d61c82045c6c708ce0c0a03ac1790101005e2a68549002e022c0358517010201d4091827d02f1022e00b808b0a921962045c0070116053c18c8100829f0c0c00b808b194a1b1c19141018d9e164c37b408b8a2e15342a4808a802f15242a685170202005c045c08100d6149c13d8178802f0574080830b00d60ae427a85490a9a145c28a85130102001c18b865f02620c741818f8d08b60aec355869f0b2616440bc827f04c2005c0088107091213040458379080606f40e1818d02c2053c0308a0313da407c500414f800e267c0a7901f13390576080806b057213d42a4854d0a2e14542898081000e164c30383170cbe04c418e859106063e3422d86ab0d3e05e413f8261002e041c24484c106f2100c0e1818d02c20afc1608994820301ac15c8517010205742c986070202197c0988fc1056a3d34889827e82bb0ae42a485470a9a145c04082d502f20bfc03582db02ba03743ae42d580d60ae42a4854d0a2e0204003823f02f20b540ae82fb0d9e039417c42d58a92153428b808100d605e413d827f0cbe4a6c7e08f4c8577152c2a4845e857315242a682ab8102001c0cf80d6851b19cc2de8422850f33f476e8ec51d3636fc1e68f1485031a1c36740bf8c760a0411b80be850335fc6d382331b15094e0528f808457020474f86a50b6e3c82073c2d505b6039a100ceef0462368a0fec05b00b24f2495441f393ee27bc20d89f083a7190c00985c2826b04d420f82de83a31a0411541c98d361a320d2cf071b1a3c3478581a51d85071e0fa8e1083431b8c1f6414f851a2ab2080d0870c0d03160f981fd1a2502fe74882351afd02563ae80c5012a02fc49d83051b1a08d476c40bf812a02fc3ae802b070204040a78235099a3afc3bc8ed903fe1bbc0358081039237b42898cf71b72012440c810f00c9053e6c081ff1b1a01ac0e48849038d040604a86db017f1d7405f82351db6074476c40bf8eba363c6c281d107f902563ae8d951e160c140e8893b1e260e0404a8f2119d607a40ff87871d91025678581d11e2614dc03580950392071c6fd8513001a24b43b787bd0eda078c7644095870207a40ff8ec90aca16141c087c50dda240a029c505000b226c77a4001800203bc0008005088a025c7d284b508ee129c02983e90a0e3c9c1e08c8c80a703cc000c097088a3e940028001096a129c1f88b2100a603ec07c814f08de4a8464583c91895014e0298c5b18be0f0c62e4005800a211c0008445017e139201fc20d04b9000601f8001000b01ac12584790e420014337403f807e025400085530b8a092c25c847908f6040436c82b701de4f1c18f888f190d040604a8445012e3e9407783b8812b00041258445012e3e9425a84a708ea0faca038866807f320c07780010496154c01f86e1088a025c7d284b5094e03ec1f5403f8002092c01f800f028a000422280971f4a12e425b82f310ce1a84485403f8002092c2a984b9096e11dc23c870f039608340ff857703420bcc001c29d0cdd000601f8445012e3e941408001053a219a000c281088a025c7d280010402219a000c44b089200fc13e8281088a025c7d2847908f6219c00182530e3600040ff86f50571000e0e98445012e3e9414084b5094e0fc425c88670c3a12dc01f890b0aae11243668287199614f4130844b04fa1b1c34c866d0d1e0b1c0d4823d00020bc4262859f05560aec2f181010b9213243e487cb0e761dcc7d18003012a02446be8c4701d23172080c09706220d040098101140e1f045014311888a025c7d2831113da3fdc5ed43118682332a143c46316b62d742678b608503)) (q (ReplayFast.packedGroup 6 0x464c42b580023aba159c0011d4d096600082588557000468b42a78002357a147c0011ba10a1e0008efc84fb000477d42778002334213ac001199d09c60008f2284d30004701425f80023102127c001197909360008c84848f0004621423f80020bc211ac00105dd08ce0008d408457000479f422380023c22110c0011da1086e0008d9a8413000467741f9800235aa0f9c0011d5107b60008db683cf000471541e580023c1a0e2c0011b85070e0008db4837f00046ad41bd80020bca0d9c00105d5064e0008ee6832300046dd418d80023b020c1c0011ddd06060008db082ff16fc01641798002365a0bac2b3021905ce0008f32825b04b434c4161833e05620afc3af26bd043634c86cd0002043412c86a108a904360008505021a1a6c28c410d8002057c08680f310fe1b1c2718405022e22220afc50500021a8428c415d800239820adc0011059056600088f282af000468d414f800214620a1c15f2445014e000805282833c5c78e86051e3d04ee0008e188263000472841298002320a02cc377091201642bb41178c0a00b208ac0011d520004491410d80020432089c00106160bac447410d8bae02f412c40c9a3e64f9469c40b18002360c11a8ec0813b04e4026d20f0e6e1bb47ce402f87ee2172016c001028200bc79d81291b8a044c6a48049022a03ec79a81311b3e0e0c9cd86e70df2023c0648001022635240948dc50262367c0a0802f1e76045407d8f3507064e6c37787a7005a3ab429c825907ea0fdc7a08c590aba1612017c001005a3ab40268d49005e07dc785402f800202740948131005a01346a4854b1e6214c46cf8ead005e371409d805b86fe0f148fe939a809b00040168ead025237140988d9f011e03e41048f351daa01347a088bb00b5013600081291b8a082476a804d01f23cd404e854b04223cc40988d9f005a3ab4017852b07ea0f1404780c90df61bcc12e80b0813b0004098802d04b206b466b8cd90b3a3b5404e81e904b604347a085b110f615a413c87090c720b5c336878d24b22b32086c001025237140988d9f011e045a04ec001021a00040948dc519b2335c2ce8ed5005a3ab40988d9f011e07b404e8f41022f016c09d409d800200b47568cd919ae167476a81ed0262367c0948dc51a9a0dec9cd866d0dd23d0c92c8727158100b6000802d1c0d016e02686fe805b00040a0814f03fe050c01680f9243a346c47d402d8002053c0ff8f9b02863cec77581311b3e00b40a081291b8a023c66c8d49022a03ec12e8f35013a0e0c7a0939b24361ba402c805b0de61dc4058940d0776045c798414f800204ec0ab825b029d055e0008ed50226352412e820d03ce3cea0a7c49902830004086800102823cec0f481431daa07c478541438002335c66c875e828300041ba413b921a3cd2098c0010e4904a6000890e823b004c4fe41179f520b4420e8f7c821b04346a4411580023992089c001021b03d473241018f5223f47bb40f1800211f42788cd127c60f02073c0011932332c6328cdb11ae328a06fc0011cc5036e0008d0681ab00043bd40c58002055a05fc3b10c4901d603a8d1f017e1e0468a40bf83f61c7a051c67d24c902762b385a080df01bc0cf4093833e22c2048c51f0a2e192436a408d807e092a045c54f011316ac2ed40818bf218bc03bc4a300260bd2035c26b0241013e353875880430b4485f8fa4802f0aa4003c455000301dc12d80010102008424c82bd0582245a000c077048e08fc1268623002e000407d80f91ad2395c71b8e171a0a07ec0278e588003000403b823f049a01ac01080170112001c181819f058e35a472b8e371caa14cc0488605078e086a044c623000e067c72c407780020c2203acd1f03f20312035c075000e0004367830306120c6c80c8f4d0cb6005c035823f27b2158203ac077000e0004367865b06060c2482680d3018e01d203bc00700021b3c18180e520cd01d6181806b031208fc17c402180020c2400b80750c5626c40468979135a0004181865f00d614fc09280db0042406402b853501a9008618b865f024a13d422281730042022203ac0df07e5000603a89b100ee022c09280130002093412382fb0d521a9400b8081032e1a6411186c7100a0fcc19082a70326064407480d3028623f4250408b800e23e4000808b247a004c04082bf057a096c46e408b80261a9400b806b01160fcc0ba408b8026000412686a90d561a940c0801306621da481d84fd0a02131c20a90471642431c50a84210da501de0df86a5002e0fcc4ea80758d8e004c00082fb0d4a020403a800105f6004c03b4075822e421403a40778d4a005c1f9806b04d2116c08a846514b101d6035800713e62ebc5fa845b0139002e20c89b88003002c354801700d60bfc03b800101de02540728197203205fa000c07709ea0bfc34f86ab0d4a01d400080e680eb0b6c03a4077800e002c07a819f0d4a005c7e1866e80170bfc045800b000231e2005c00b05b61a7c35586a50102039c63f8c69051e324a005c00b00ed022e03b82330d520bfc04586a503620714040408b85b6234203bc6a90d4a39647408081052a376a034c1ed1a79005e336810100d6005c034807701261aa4363808b05f60b6c05181250262116c0ba822b021a1d72051c08b05a60b6c17d8105090a165c03582ab025209f4108815101de) (ReplayFast.packedGroup 6 0x101c1c8822f08161282058c6e30086156410691e7012b0bac33f830080c71b34023c023005a1a642df85c1063a009c02380630206096401684070c0a18041e6809d0a9615a41178c59001e1e6c39840638dc608340264047804600b434c85bf0b820c7427784db0f5210f41f788fd096a1c5c12c84650dc6083409a81571f5e4382013c023005a1a642aa802704b2025404e85b104ba011c30a81af04f215cc10940478046009c12c802d0d32011c2df85c1063a025404e822f014a1c240818062812b17fc33683cc804f008c01686990b7e1704023831d0e5e1b8c106829d004e02c404a815681631c0c05287090e5e018c04ac43b0279018e3f287610d8608d2013c6e303d21cbc14e820d03fe010c011802d0d3216fc2e08047063a025423a83c9016204e4013804b00c64f9437386ef22aa11043d3843b04fa158c14340478aaa1a6401180d903521cbc371804303fe083414e864d23ce45546a9843b25c209940ab841d09364edc38b80470d5a044c1cb40d98d361b1c06c410381f6031206cc0230d321b3412c802d0d460f0c1e684090bfe12641099373013b0b2c11b82b480531d9412c4023804600a435386a1208d01e60ac83b480e306a407e80210d1204b2026cfc50d9d00a6011940506b20f6c2a8849f00e20d9c014845b05aa072c10684050d3100a60119405069a0c4c1ac83e107b615442da876300e20d9c03c8683009a009c01482ba80f301e49f281ce80f30ed41c1846280e3008c2a89177069a0f4c1ed80890d4e4804222875909de13cc3ac8459025a09da011c3670aa201c47d2836506be003c01183db07c20f4c0a2804d86260ed40ba845b0706142c24f8463092e11bc395846703d201e404e804d027211b4153409d831a08c41ba4079857602741a5407186ce154403883db07324c8c168802300f203ec09d4079a80a45dc22d846306f614e40fd8079054e03a41b586a10092080414b81b480f3118c22d940506f611b411880790d42060a03cc23103f64eac39686ed273603a40c8407187ca01c412e83670aa20f8418b851900f23d8c06c815b09e6020206cc317035a16ac04482290e1a146c350909308fe3eda038c071096612e42a883e507c20c5c06c85cb044e05d206cc3670aa201c434c8089093e0ed4237860308c6027e2cb825c80f31a6490080e502ea3dfc24f933b09ca0972038c55107ca0d441e983670352072c0e7820d0b1a12dc03880892676040c04f8fb700f214443bb80d8820707fc0d480fd02063dac0c381630691040e106858d03fe06a41bd82330a22040c0b4810708d205841be817884670dec0ff820d02d63edc1d2848502c20c7c0bcc88f046605e41828811061112de106858d0d423eda18bc4b709620c5a0adc51902b6355a28dc4770892163c1d243e586ce154437094050bba45dc16885a9076a45a434c86cd09ad0d9e2a883e506ce50143a9851b0d4e1924079875703ee13bc07843a387460c4a26bc4a109ad1536324833a89f719b40e8433b89c60baa18ec4fb0c85074e36681d2862f12fc19d4303863a0c0c1c0824685df097c1778381062d150e21e86cd2809074627181d105d50f1e06d80df07020bd20dbc2ff036e0c82112c225078d0df618f84a50d59095660d86ce83ef1a6407780ed01b6126412a802d01e6057430280df106e07da12ac25503ef04ec0fb8130856f057417a837d01bd058636c82b6825704ac362408b81da038c07c80f504b60584062815d0e2e04b422c865b0d8e022a010c5e1004114de1d283128a6b092c1f6453386da0c4a298c415084a0c32296ca750026260a0c2c6450309149e4ae8b0a87d303b412c410982120fa2292c26d0515071e74681fb038d1466397809705fa355a0d5c1ab255219940d34097888a025c7d24517810a0c4a280c479074f0e9c18944fda17e0c4a274c3af061b45a41894025804a2bda053c30d014d139e30c90128627247c58442dda25e0c4c274409b8132026c04b82dc82b303ec0ac44e5876a11bc09686030b2e118a045c08b1d8e0222262c1230299047699384270852047224ecc5904b1125e28a93ae8917150c6ab4091835201c42fc88b30dca18b2000c001012111e6000889c8103000404040938002024a0d2c001034911d600088d286d700041b5446f800218ba236c00108d9119e00086dc88cb00044884201800208020f7c00103dd118e000891485bb000416e445f8002224a228c00108a1116e00087f288ab00044444453800221fa145c0010515113e000890088470004391441980021b52117c001045d10260008898880f00044404405800218a2201c00119290ff600086108533000414c42c580020b121f4c00108a50f9e0008cac879b000462243c980022a8a1e3c0010e9d0f0e00084048593000416443c18002502a004c00100110ef60008f5a8777000497f43b980024922002c00100090ed60008d86872f00047714379800238121bac0011b050d2e0008e848663000464d43218002367218ec00119a90c5e0008cd28623000466e430980023c92182c0011d990c0e0008ccc85ff00046cc42fb80023c1217cc0011dc90bd60008e5e85e7000479742f180023b3a177c00119950bae00086ae85bf00046e042db8002336a16bc0011e6d0b560008d4a85a7000479e42cb80023682160c0011ccd0aee0008de48573)))) (q (q (q (ReplayFast.packedGroup 6 0x1a2042c1fd03c501f6019849c80f310e4189407185a218fc16880430ab2479c823406d822a09a2003c03d000e155422e8d52800f001c04290852215001e01e806d007211746a98555000d00e601c806d007a011c038836322160a64340825b007a0d8c28a8877045a0fa2038c06d007a01c46a9864b055101c601c8d3906a60cac33f8070807300e402385d30b9a34e4038406d9a72011c2ac82d100da1734038c63f060101b601e855923ce0b4469c863f0129016634e87e480970f746a9404780da01640258047011e1192023c06d00b2011a036c06d108e008a036c04b00da012c02c807880cb11ec09f4059809601b4032876500b2008c2d5920104ba06b407c80f50416021c0418507011613d43ba807c80b30974025802301f2082c203404b8096027c1898699084a149a025c4150096126c02c80710e06026403383cd08a21a6204cc4150096126c03881d1013e019404c83ed017e213a038c059082a012c04f831302ea01c410580a501de120404f8099016102960ba831300ca11e43f2809905d501c60ba86e30c3e140202cc4150096126c27d8175041a20dc0d0404b8d9a01642e8809f082a0194052812d09e202ac038815f269e12e43418861009502ae900808d02e901662e88065062e0162052c0650ba20c5a02cc6a100b102667d2864d0e5d01c63f483af26c1016602c80710045024620f803e80e3027c20a80ed00e21b34096407189e2122c2d1405980ca12e42598059108e1d640ba4059813201640a2817480b3026425e809f082a019402c80ef234211a405d875520b604b202cc5cb013212f425984b90ba2027404f841500ca193c7d2872f00861b8c0ff8469017601c499480e5025a244c3648091089a186c02c852e813312cc25c8065013e105404c80a50bd20ce40ba409f84ba021c011409d835206b40ba409b93e210844fa40658952138c26e8065082a1a6426b809b24e60db407193e304b9026e189811d084a1322032c06501f2008a032c6a700ca02ac203802304160972032c06700c9023e077858080cf03b4011406580ce1a6427084e30b822c8427084e30d4e1a8c03287cd05a20312036c0ef01e60572033c0670d4e03ec6d340678d4e35ca032c0fb0435018e0318324809f0c6455e804e80c7099c191405b822213448dc84730e3a02ac368404f8cce4b1413383290b6207740c282ac809310cc189402f8a5e18cc292402b8ada15a420840298026236a013c63305ed008e0118027005620dc014402b804e00bc42f802b009203bc06a40498a8e012a017c027005e03bc160402f805e009c07780da805f009c011802f01de0bd401380dd01de06040ae837f07ee0c4c7af803f8e8e26da017c0f3004d00ae0118027005303cc28040278046009c0148851005600fc031805b0566070c02780670a020ed42a3804b08de0f141bf808f00920fdc01786fd0df61c043b986eb0de61e4c1a3834500ca02bc215854100d9019e014804f00ce00fa027c02900b60ae4198802b0b72085411c87450fa6027420a86990a86183c2bc809b009e501204ec02b0b5600a402d82b90662008c280804f0e95016e12e805b0056008c04e850101f649142a1809b280a1a9c0948758813b016c01581450e2e1c3404e85ab00c600a4011874b0e72081c35387650b46193c43e80fb0d42027c1269092813f039c12782930621026e2d5802307be10ec189830305de1d6411286ce80b7027401f802700c600a41b5823100460be42a2885100b60ed4033c0fb0781018e0159201007e00a407283c080971b840ba849e807f00fc013802305fe140410d837f013e0c4a015c027004600a4428802d0056012c2808407091a0dfc3bc86ef00c6026c22f8049013a019a04dcfc104ba0dd40f4850880c700b424687790dde0dfc11b806308be3f0412e834b03d2240a031c53d013a016a025c029020500fe07d81f880570bfc11b82b2805300a4011806300561404227820d093100ae20a81b1007e16e4031823b0e8a1f4c013802906ea012c01182ff005603a40df808d064206dc1c081f500ce1b9c3de92170c15018e01380290046026c28080fb00c6079c40880de80c7008c03185008137023401fc0270052008c01f802d0a02018c04d82ff05e22044179409b81d2026c26687790dde03040e281ed03ea240a060c4cd0ef21bbc9cd809d83d2097204dc3210db60dd2031c0fb078d011e07d80d4805307fc12e40278052116c23a8023004e02342804029805216ac03180470e95018e01480230a02091c12f81450e1a150c02394050d9e0f7c8884047848e097c0274029841200b40118029004e1402014c237007e0aaa013c0fb01b5008e0118699004e010407980ef0052178401080470a9620c41ea846a8053009c07780f300461a64014883702ae217c06a4029804e07dc0798041004600b434c85c10b7e00a418e80470a9619b42cb904906c9011e016815710be114c30284548053009c0fb80dd01e61a64011802d008e00a43518063093605d4381866d02ad018e0208023018243bc078809a808f12ec33d867f0eca0dcc0ba845309420fe2014c0410d320cec17580c109c2479c41883610a2614540ab879b0bed009e0118027008e018c0588699005a1b1c014833b05d60fe425484e101b20f342ff809d045e003c41091e681b320c40ea8fd3001e) (ReplayFast.packedGroup 6 0x9240b440b5802626c203dc4e3027a05d4056812f00f502b6000817509c604f401d92ad0e6a0fc424c83af0d3215f4363866d00ee17e4169409582ea18fc0a28c7b0cfe156439a820d060100ee023825a800305d409e80470a7e00ec0008145025e19fc04a81bb08010256271813d02ea01ee4348047039a1cd412485ac80771a6c08a813d0a7e1b1c01d863d0bf24de201dc66d02ea02ac03d804300760e8a03dc0ab0cda19a4363811502ea4a3c0ff85f90aed016e02d80ec80cb14fc08286651821016e02d84e3027a14fc03284bd020e3e54608816b05d20b8c0868869251e195c0ed847080cb016c03286810cfe19ec0c0406580b601ec31f80130666016c1e885550d9a04d40088043007a3e54608810d2176024c170926701d2019203dc4e3027a011c03d84b5017a0fc203dc05b0cda1b1c3f4804701f6096c2fc80770932037473d405b8a7e00040ad827f020a04f40a284b104f60984023805b0cbe122405a80c5015605a40c182490ab5016e27190470a7e00040ad827f0022011c02d813500f5016e00d804700b6156403dc0bd02d1016e0a2867f02b608b4086404f86f208aa009c01307f6013a01cc485028e14da009c01301722c2c34c84d5009e02b4045809509b202e402d807b033a05f40e086370bce1a440ca864d24ae0cfc01c80d10b720ef405d40d188360eac1e58f830f060da43e993350a6d025604a804f00f606740be80130d961b340ca8a37122e2c3c58b938d24260c2c0a18267076e061a056c0b900b6013c03d819d02fa0344011805f01d603dc05680ff09b23f1c670855f10c902b60568417043503460f680d101bb15f434c40d180f6016c0f6804f033a004c48b80b91616105c0eb82d88173013c365804f00b602e434c841f087a0fd42fc807705ad02e6027869900b601ec0ce817d038202e405dc025002628dc48b83cf162d02e60e080b9009e136c04a80bd087a016c1fa807b033a05f400980bb067e03bc0788a37122e01dc58b8b0f092a2b943ca86b90616061a05dc11d18fa0fac1d380ab097a0ec405d83b90cf102e607a807a812b01ec07a802280b7013c03d819d0026245c0d881c102fa013c0098a37007e2c3c21b84d10222016c061816e80b7013c0cc804f0222004c0be8a37162e34c4339802515ca025418581851616136c1d7805a812b099c19483e708b101ee027807b087a004c585804f00f6022c21b804f0d96074a03dc17d009e004c2f081fb146e2c2c58784ed01a2065403d8699038a02e40d0807f0a2e01cc2558917271a025418581090049034602784dd03421a6405cc42502b901ee009804f0bc22c3c221817d146e055427681fb161614fc2f686cb0d9a2c5c34c81950ce61e1401f80b901fa030c06680d100f6245c0b8871d220502e6009817d146e055402785e1161e110c0fd85ed0d9a1b2c34c8b17161606543398785007e16f428384a9038a02e406e840d1256096c1288533115604b446240ff802629cc27c80ff164107ee460804e83a700fc34c804f00262c5c3828198838b013c0e981c483831b2c02741b18f72013a0bec17d0c550666366819482fb4054012804f0d9a0654365817d0026066c48b8b1709d61a640cc843d036106660098b1709d6065402785e1118206620d8cb0b0f7202545874199961e0254585417d8332013a03dd3cf024201ec0a840198c82011c0a282a90cfe070400c8300825f12a425d82ea811f049c0d8404f8026023c027891715ca03d47f4408f8026013c0478916821f11740ca408f802642ec572404f91f2043c24c8013025e28dc400850520161eb4388849326622c3c34c808f009e0094009828907ae2c2a087c8f9026e04bc0cf900b0f5a1c44249812f002628dc8b79331021e2c3c282804f004a05f40988b1502723db406d861d04160aa20fcc0ab0a6d07de2a98089048907d61ed886483e30ac42b6856921d507b612d849883d702bc482853683cf241412b41dd859206cc01241d18a66039c08e41cf884e1a620d7c0bf035d072e15f83fe825315440b040078252001c29b41c980c2205c214857d0f5e1fac385838b0439071e1d78190838b056401641c38a66039c20841bf852a0bea0afc047017a057a095c0cb025506de0658120836b155409a41b1815e12220d7c0ab025106860458506832314cc206409d813a198a0c6c05f038d061e1dd84e6830b13b41974183827a15320c0c613039100760d6801c82fb011c19e4179808e1d32027c12f009d012e020804a8003011c0004089808e02220bbc047052105a6023842282c3011c24f415f827a1f520adc0470a7505660239404828b011c20c413f808e1d8a09ec0470bad04ee1bd835e826b0dec1b2412d86f60d82094c39f062504761d0831282330d541894115885a0c4a089c3990625040e1cd831281e30d3418940ef86a20c4a076c43b0625039e21a831280ff01fc18940d987260c4a06ac391062503161c78312810f021c18940c1869e0c4a05fc58b062502ee2c88312816b0e5418940b1873a0c4a039c073062502be1b8831281570dbc18940a58a7e14ba04fc17d126900a601488f6813302d44ac405d89e6017204ac67702ed00de3948036811f41a40ca404f80262b94313845d02aa13dc3678013032a013c28283bf0232245a045c43f062501a628180691a4207c4750406983d6)) (q (ReplayFast.packedGroup 6 0xd6c1ac825b0d3212642be8431003614140a7800100b6184c88c80c7193a0b9412a401b855219b406f4005803200f400686990006096c24c857d000a075409d851303c63a32002c01500060064917801108ba0d7400286cf088a096c27882850be20ac4014400585c2001428286470545006600881ad0036005400180190242007406780a2803b000c00a80110032007402c8504803b001404982831fd2304406b4019803a006413581050a0a052c049401983c2141400c82a2803b007417090e28023006c00a8003009e0044225822d0bf614542d98865026a0f649f2845d0a0a03e4367805104aa058c02e40518292024a027c04f007a003400d800300a1016e000865080a3096c24c822d0a2a14741588050809f000c02786990afa07b200dc003001e006c01086990166096412d821f093215f4027c0590a0a013c2a590dd0cda412409a405980320aa2027c283009e3e540024057831a036a028c1e300e900a634c825b01f212642be80851d1900862a881f4802b1b3400a86988033191c0da4015832a105419f843d04b612642be85270b7a0d0c95f40038006096c39a4013833e0572001c00300e2065429386990b7a092c016400380060064028802503720bf404b80eb0026126436686cb032a005401082c300524fcc04c40218d32015c1ff824b022d005648b8a37162e008400a40578d9602f403c84fd09b6088c05f824b01ca167408081a480430b74299842e802b245c51b84a305ba2c5a009c43d03360082001c019008615640d48003033e004c09a8015019e032c09080592091005600c800300de196c00c8003033e02f400a83b302ca08f40544015800602f400a824b01f623f200ac0430032000c0cf81a90cfa010c04b81b905fa004c2ac813509be000c05e824b01f61a6403186851572055a009c0ed0032000c0cf806f017a06e417e80430352196c34c8013049608f447e93570d2a19f4361806302ad004e02182fd012e06a406780cb0312048402c8056800702f400c805103720bf40218559012e06a4125823d002a004c02d806100c6069c001837d03b90186252865d0d16196c0ee83b10d9e05b404e405b85fa010c2ac805b07661a640ae815f0d9e196c031802d0c0a037a009c699004a010c0d4811b017219941d980610152038c07480cd02ba004c147813101b6210409c802880c3010c2ac88fd00b7026c0764015847a02f402181a9002a19f40b280cb26ad00560dc8051017a092c02d81a9008600542ac806b00b20484067813301360182035c2fd0cde018e04b820280b7121c02d80e911fa15fc0c7405b8352010c2bf8652802b00540954059853a438a02bc66f01aa122200cc01901d6145a01cc38708c20e3200cd1fb00c603ac0d480190c2613140a8814d024e02dc07687e5007202fc349401980c612fc25d80eb00ae06a400c8487024e048c05b85590352016c02c81130cdd016e367866f017e0cda00cc0970032016c06a804c803306a400c4063849203ac02b8043012e457c17e81a9098a04841d984c100c303b404f40578ab2010c26f813507c612b402b8517047a4d5c07290790171015e2ac804309be04d428b83d905fa025c0d484c50242023c057866b0a6d014602b807b03720bf402180970352126402880ed07b20f4421e80f90982059c32b915f033e015606d80610129014605e807b03720bf402185590352092c11e805111fa08fc0de805501fa099c03184db09be04d4057806b033e0c6c037406b812e49d2031c8fd037a099c13681a90086015417e8559012e0c541bb927511fa03f4031806f03360bda031c009088d015e07480bd013e01ec02181a900ae01ac11e823f051609ac0db806280d7033c11e82f680af014403d81b90156015c11e82fd012e355c24c8699047e039403540ab861e0bf404b807b1aae06e424c80510d3208f411f80e503be01ae1d4815d0c02100a028c0e300f602f407c80ab008615640d480510e920156145935700d5014617e8097008615640d4807300a2015409a84df0f2e1302055c0bd013f092c47e407b83720bf40218559012e06a42558671097e1a1c31980eb01e202ac05e80ed0fca07dc07b84fd23f6126410780bf091214dc0f5811b00be03849ab8f7b0242199413581b306160344572807b0586027a03dc521013201ec247832681a31a6406884a305860c9c626848f00f503de340828081d71564021809ba7ca04d2009c0130135002e009800a81a3004c20740c580260bb205dc013100902e600989ac815b004c4ee40958026237a03dc013144101b600989b880cb004c4bc405b8d761b3a01dc00100761a64029825a8077004c34c805b07da1cd4199849900760194027857d015614dc07a80d680cb00ec32e84990002016c1f687350a3e144c29f91190ca2137c1ac80f107de12bc1d981ab00ea24140f3812101ea4f3a01dc0130ada1974199805b07da1cd428f8513000200ec1f784af0766053c32883591efa0194002403b8a3e144c00084df0075016e34c8001017a014e0bf8194807719440a740018076004c24c833300021b34363869909c604f4029817700b2431c39a83c30bf201b404d82bd00ee0502029c001027a014c95687350a1a0512029c04704820432000c047000208f402d80528003138c09e804702ea000404a80ad025e21a403d81bb026a) (ReplayFast.packedGroup 6 0xa7c02c8003012a09c402280b8804f009c0118579006a10dc01f806b0759009e16b802304ea1a3c01885ab032615e42cd803509de0094269803300a6009c125859d042e1f4c0f982210e86400403d8697066a151433a81a2806b008c01280330d1e00b402a804d0af2151c02780350b3616ac2d4805700a6009c0c981e50cda092c10b87d307fa07cc39f803700f5015e01181cf005e01bc596405591f2008c02685790066105403f404d80461a3c026861d00ae1fec81d80788013008c019802d0d1e00240cd86df00aa010c2fe807705810156365800991f21a3c27b86cf0046015400440638a2e44e2004c009004600cc031802c80d301a4011407f804e01fc3ed403d8046131c1d5803c80ff40ec034401f8d62007c9f740498092141c254819080fb00040ae407b80660d0a03cc06911f1018e031824280cf13bc033936707e501d62a885b5006a0c32023c047004a0652000c001245d01ce0e48698800f00040034071800201c2037c5310d31006e00d869880d70a3434c4069865a1a62033c0010ae9018e000815880c31e1434c405d859e1a6202dd36b0d3101663f7869880af4a0c34c4055911a1a62029c2190d3101461c28698809f00049e9404b902e1a62021c001254501060009296807b497c34c4035800247e2019c5bd0d3100c600085d8805f106c34c4029884a1a62013c60f0d310096000869902b205fa011c0010a4d00860138024803f0b1c05d40098012009200ec2f7004900669328024802b42dc0124013a0320092007c23f00490036133802480070b1c19140018002000c07c80288007126400080ed01f203ec0a880548003007c000869900060034007808d0a8e004c214841f09961b2c00a80890101004e34c800d027a06540078547011a15e42dc8001003e183c3ed903b23b6004c47c8015801e00342a3800104b60ac42b78499003e000c00c808d09b61b2c283807701ea01a2009c0890769003e05a80030d320004048800d00061a64000801f001e07a412d813f004600cc07182050106082c16b817303ca086c16f8221012a07cc2bd82bf0061003e34c84990afa05ca006c001000600340078699093215f40488172801f1a6412d804700a50036006825b0422008a006c01f07da152c0068001056215bc00f825d00820b1424c40038002007c001800f042207c42a3854b07d9003e0018001003e004c1f6854b001d004e00180010a8e003e01481f08007000c2808003000203d415b4003875e000400f800f01c600f4206848300061a140da866e8007000434c800f0006096c24c857d075e038c9a7840d06d2178c02f833f002a16e430487db0efe0e2424888f88007000c071934f007a000400f801302521a12009c1b5002d000e27f8002801f003c00e855100260ebc8e5802102c2096c24c921b00ad008600f80fd09e243ac2428477004200a6011825a804312642878056803b007c00780fd019a1a640008685003a04d40218157003e431c26180150d3200042f1822f04b6126416788f8803b007c07e85130a2a156412c86f104b6126467b8056801f0394007855900464d3c1d791cb0039003e00f80210d0a03949a783af2396000409a800f008608bc00e402181ca4d3c1d791cb0aa2008200ac3af2396007c26d87a907d6154400a88c101ca4d3c010c1610006007612d8499243601d200ac0f50a0d004e01180028003005407a80e309fa071c000852300fe145c07180f50d324edc3298013003723e4210803e80030054071807f00e6007c00e804104b6126400d817707da31f40d781950b72173c2ea8243000202d432d8c1b061614fc0108505057a4a2c30e8016804314bc017864506ae09bc18f878b0241000600a80f509fa000200dc01501ea13f403f801f003a096c05880f101b2000402086c70036090c010865b09e648dc91c8035059a122415782a0804307bc24c4015804213a400a80290d9601da014c021003e0074020825b00510106001853480531264014803b8cda005a014c53703f2356405781e2802b00541d3801d0006096c24c800109e6196c29b848508ee069c03a401b82ae1a62000c6cf02be000409e8641025d005600e825b003e006c00180c101de00543f280290d9e479c1e14029803a008400f825b0036000c0608499002a13cc014806905b61d7a014c4990d3200b4162860104ea1d7a00ac13d0b9e126464e80150ebe0b1200dc3ed0036092c24c811d090a120c23e81a70589008600e801f004200641d3800303f201f200cc52b018e15a413c803300320fb2010c01d04b612640e38eb503a2000c162401d803a097200fc0670179007604380228037129c25a83ea8033000c12c4015889202fc052400d8a9603240588d3900760ac2002c005011600340028103022603ec001825b00ae1262006c00d0023000c00b400d84b603ec00280ed0206000c2aa80111aa6012c006800f002a054435081e303be096428e822d201a024c3208504802b078c0ef851d0a3e4a8c328825904e608b2008c00501da096c24c81130206000c222811908ae117400892a318720212008c445093230e407986cf04b2191c334801f04a606aa002c0fb00060014008802101e60962008c699000a000c0068041007a09642a883db0276096c22e8499254615f40f182b11d19001600880150006006400283d907a2))) (q (q (ReplayFast.packedGroup 4 0x1c00280e7005200b4013861d007212640bc81bf0a0900e600380e7004e012c3d787eb082a037401c805f217602e201bc6c7000500d603980b48067029c05a400380060652011c307004500c60c58022805f0144011402d899e008a015d285016900a68a88022804f0d040114025898e008a010c2c3016900760148022802f073c0114011857e02d2007c003021d001e011804704b61264003802901ba05cc0018007008e096c0ca8011001e14542a38549025e1b1c1b940118046001c01480e502b9001e001804704b6065429980070022038c0e880710075004600181950a66001c0e186c71155003e01582b080130664001c023006a00940018415005200bc004803f009214cc071853703a219b40084009804600cc0168023000600a401784150d1e03d401f807503a1000e0118033005a1a3c02180030b4a003c2fa40038006154c2a780168007008c0018153095a00d426980090d96141c0ec84370ce600fc03b8c8f00c1002601180b50012019401a84d30066067404a800f053e076485a871d20024d92007c6cb0069000e01180b5004e1a3c01885ab0a52010c01a800900ca000c0ce80950396016428286cb0041000e004868f0b56169c02080350d96000c007801d05ce0c94033866f09b20282001c023016a00d400480650d96) (ReplayFast.packedGroup 3 0x1c00d4015804200aa007c137000302540138009001e01940cb812500320054069803b003617e403b80011ce9003e01c800f11f2011c0018197003a001c011800523ee3fa4056401d803a065c03e400f80720074007807d008e000c007803904c6001c002802323ee042a011c003000e012c3d787eb004a00b430e91490932037402e805b0046178c2dc8369025e03a4209400f8072098c007810b005e14b407d80068073000c01486c7007600e4131403b832e018a01cc29b007a14b2014c0e7000d009e004802711f200dc03487ab02f6076406280770d71009e0048095008e000c003800523ee23e403680470006)) (q (ReplayFast.packedGroup 2 0x1264023825a8007000c47c80690f56405c01b8077003e0762001c003002623e401b80d300ee0062001c047000600140f68001023e0052002c2630002000c00b803300c9000e007819f0006011c003815d000a47dc0068001001e1414008800b1b9d00360018641001a0a9200cc013007e030c0184007882a) (ReplayFast.packedGroup 0 0x480b9000223e40018029006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26785 : (runProg 6 (evenMask 217) (s26785,get4 s26785 0) p26785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  intro h16 h23 h27 h30 h64 h72 h74 h78 h87 h88 h92 h96 h108 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,(R Z5159 u78 78),Z1018,Z1018⟩,⟨Z2022,(R (R Z5784 u96 96) u120 120),Z2022,Z2022⟩,⟨Z2843,(R (R Z7257 u30 30) u74 74),Z2843,Z2843⟩⟩,⟨⟨Z181,(R (R (R Z4405 u23 23) u87 87) u120 120),Z181,Z181⟩,⟨Z1306,Z5291,Z1306,Z1306⟩,⟨(R u107 Z2237 107),(R (R Z6257 u16 16) u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3141 109),(R Z7393 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4933 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1567 u96 96),(R (R Z5537 u23 23) u87 87),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6765 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3390,Z7706,Z3390,Z3390⟩⟩,⟨⟨(R Z748 u16 16),(R Z5065 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1853,(R Z5662 u27 27),Z1853,Z1853⟩,⟨(R Z2650 u60 60),(R Z6949 u92 92),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4116,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R Z5182 u78 78),Z1077,Z1077⟩,⟨Z2057,(R Z5834 u120 120),Z2057,Z2057⟩,⟨Z2953,(R Z7304 u16 16),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z232 65),(R Z4512 u27 27),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z5352 u27 27),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u45 Z2311 45),Z6350,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3195 128),(R Z7450 u92 92),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4974 u23 23) u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1620 u87 87) u96 96),(R (R Z5560 u23 23) u87 87),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2513 113),Z6790,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3465,(R Z7764 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5084 u78 78) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1885 u108 108),(R Z5696 u27 27),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u49 Z2694 49),(R Z7006 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4184 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1124 88),(R (R Z5230 u23 23) u87 87),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z2096 u120 120),(R Z5994 u30 30),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u124 Z2985 124),(R Z7328 u16 16),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z298 u78 78),Z4616,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1427,(R (R Z5426 u23 23) u87 87),Z1427,Z1427⟩,⟨(R u109 Z2328 109),(R Z6545 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3242 128),(R Z7492 u30 30),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z588 u16 16),Z5004,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1742,(R (R Z5580 u23 23) u87 87),Z1742,Z1742⟩,⟨(R u49 Z2530 49),(R Z6848 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3524,(R Z7791 u30 30),Z3524,Z3524⟩⟩,⟨⟨Z927,(R (R (R Z5114 u23 23) u78 78) u87 87),Z927,Z927⟩,⟨Z1953,Z5736,Z1953,Z1953⟩,⟨Z2750,(R Z7139 u30 30),Z2750,Z2750⟩,Z3794⟩⟩,⟨⟨⟨Z161,Z4248,Z161,Z161⟩,⟨(R Z1275 u27 27),(R Z5257 u27 27),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u43 Z2212 43),Z6094,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3037 107),(R (R Z7364 u16 16) u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u72 Z384 72),(R (R Z4909 u27 27) u78 78),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1503,(R (R Z5520 u23 23) u87 87),Z1503,Z1503⟩,⟨(R u109 Z2361 109),Z6620,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3327,(R Z7593 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u45 Z634 45),Z5034,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1779,(R Z5612 u96 96),Z1779,Z1779⟩,⟨(R u49 Z2577 49),(R Z6917 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3614⟩,⟨⟨(R Z984 u87 87),(R (R Z5137 u27 27) u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1986,(R Z5760 u96 96),Z1986,Z1986⟩,⟨(R Z2786 u120 120),(R Z7191 u74 74),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3886,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1025,(R Z5165 u78 78),Z1025,Z1025⟩,⟨Z2038,Z5791,Z2038,Z2038⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7263 u30 30) u74 74),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z187,(R (R Z4416 u23 23) u87 87),Z187,Z187⟩,⟨Z1311,Z5302,Z1311,Z1311⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z6264 u16 16),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u109 Z3150 109),Z7408,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4940 u27 27),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R (R Z5542 u23 23) u87 87) u96 96),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u49 Z2490 49),(R Z6772 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3433,(R (R Z7736 u30 30) u92 92),Z3433,Z3433⟩⟩,⟨⟨Z755,(R Z5071 u78 78),Z755,Z755⟩,⟨Z1861,(R (R Z5666 u27 27) u96 96),Z1861,Z1861⟩,⟨(R Z2654 u60 60),Z6963,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1091 u87 87),(R (R Z5194 u23 23) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2066,Z5852,Z2066,Z2066⟩,⟨Z2965,(R (R Z7310 u16 16) u92 92),Z2965,Z2965⟩⟩,⟨⟨Z244,Z4536,Z244,Z244⟩,⟨(R (R Z1359 u74 74) u92 92),Z5368,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2315 109),(R Z6414 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3199 128),(R Z7455 u30 30),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u107 Z548 107),Z4982,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R Z5565 u23 23) u87 87),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2517 113),Z6801,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,(R Z7773 u30 30),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5098 u78 78) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1890,(R Z5707 u27 27),Z1890,Z1890⟩,⟨(R u113 Z2713 113),(R (R Z7037 u16 16) u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4200 u23 23) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1133 88),Z5236,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6034 u74 74),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2989,(R Z7346 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4648,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1477,Z5435,Z1477,Z1477⟩,⟨(R u45 Z2332 45),(R Z6572 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3293 128),(R Z7527 u92 92),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5010,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1755,(R Z5587 u27 27),Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R Z6852 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3555⟩,⟨⟨Z931,(R Z5120 u78 78),Z931,Z931⟩,⟨Z1962,(R Z5743 u120 120),Z1962,Z1962⟩,⟨Z2759,(R (R Z7174 u16 16) u74 74),Z2759,Z2759⟩,Z3810⟩⟩,⟨⟨⟨Z165,(R (R (R Z4374 u23 23) u27 27) u87 87),Z165,Z165⟩,⟨Z1284,Z5262,Z1284,Z1284⟩,⟨(R u43 Z2217 43),(R (R Z6172 u16 16) u74 74),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7368 u16 16) u30 30),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4914 u78 78),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1509,(R (R (R Z5524 u23 23) u27 27) u87 87),Z1509,Z1509⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6694,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3352,(R Z7600 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R u109 Z663 109),Z5046,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1784,(R Z5639 u120 120),Z1784,Z1784⟩,⟨(R u113 Z2602 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3618⟩,⟨⟨Z989,(R Z5143 u78 78),Z989,Z989⟩,⟨Z1990,(R Z5767 u96 96),Z1990,Z1990⟩,⟨Z2801,(R Z7200 u74 74),Z2801,Z2801⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4068 u23 23) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1034 88),(R Z5170 u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2047,(R Z5798 u120 120),Z2047,Z2047⟩,⟨(R u49 Z2902 49),(R Z7293 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4464,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1321,(R Z5309 u120 120),Z1321,Z1321⟩,⟨(R u43 Z2247 43),(R Z6286 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3179 u64 64),Z7417,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z472,(R (R Z4966 u23 23) u87 87),Z472,Z472⟩,⟨Z1582,(R (R (R Z5546 u23 23) u87 87) u96 96),Z1582,Z1582⟩,⟨(R u49 Z2505 49),(R Z6777 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3452,(R Z7742 u92 92),Z3452,Z3452⟩⟩,⟨⟨Z774,(R (R Z5076 u27 27) u78 78),Z774,Z774⟩,⟨Z1866,(R Z5672 u27 27),Z1866,Z1866⟩,⟨(R u124 Z2668 124),(R Z6995 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4144 u27 27) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1101,(R (R Z5222 u23 23) u87 87),Z1101,Z1101⟩,⟨(R u72 Z2079 72),(R Z5859 u120 120),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2971,(R Z7316 u16 16),Z2971,Z2971⟩⟩,⟨⟨(R Z270 u8 8),(R Z4560 u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1407 u92 92),Z5406,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2320 109),Z6430,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,(R Z7459 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u107 Z557 107),Z4989,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R Z5570 u23 23) u87 87),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2522,Z6812,Z2522,Z2522⟩,⟨Z3498,(R Z7778 u30 30),Z3498,Z3498⟩⟩,⟨⟨Z883,(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),Z883,Z883⟩,⟨(R u109 Z1924 109),(R (R Z5713 u96 96) u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2720 113),(R (R Z7059 u16 16) u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4220,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1137 88),Z5241,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2176,(R Z6062 u92 92),Z2176,Z2176⟩,⟨Z2997,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u72 Z333 72),Z4704,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1492,(R (R (R Z5511 u23 23) u87 87) u96 96),Z1492,Z1492⟩,⟨(R u45 Z2336 45),(R Z6580 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3317,(R Z7533 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),(R Z5015 u96 96),(R (R (R Z617 u74 74) u92 92) u108 108),(R (R (R Z617 u74 74) u92 92) u108 108)⟩,⟨Z1770,(R Z5596 u27 27),Z1770,Z1770⟩,⟨(R u113 Z2554 113),Z6863,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3581⟩,⟨⟨Z936,(R Z5126 u78 78),Z936,Z936⟩,⟨Z1970,(R Z5749 u120 120),Z1970,Z1970⟩,⟨Z2777,(R (R (R Z7179 u16 16) u30 30) u74 74),Z2777,Z2777⟩,Z3826⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R (R Z4384 u23 23) u87 87) u96 96),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1292,(R Z5268 u96 96),Z1292,Z1292⟩,⟨(R u43 Z2223 43),(R Z6206 u74 74),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3105,(R Z7381 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u72 Z394 72),(R Z4920 u78 78),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1516,(R (R (R (R Z5528 u23 23) u27 27) u87 87) u120 120),Z1516,Z1516⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6724,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3372,Z7608,Z3372,Z3372⟩⟩,⟨⟨(R Z693 u16 16),(R Z5052 u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1819 107),Z5645,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2613 113),(R Z6927 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3633⟩,⟨⟨Z997,(R (R Z5150 u78 78) u96 96),Z997,Z997⟩,⟨Z1994,(R Z5772 u96 96),Z1994,Z1994⟩,⟨Z2830,(R (R Z7238 u74 74) u92 92),Z2830,Z2830⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4092,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1065 u23 23),(R Z5176 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2051,Z5818,Z2051,Z2051⟩,⟨(R u113 Z2937 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4484 u27 27),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1338,(R (R (R Z5330 u23 23) u87 87) u96 96),Z1338,Z1338⟩,⟨(R u45 Z2300 45),(R Z6314 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7444 u30 30) u92 92),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z483,(R (R Z4970 u23 23) u87 87),Z483,Z483⟩,⟨Z1611,(R (R Z5551 u23 23) u87 87),Z1611,Z1611⟩,⟨(R u113 Z2509 113),Z6785,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3458,(R Z7757 u92 92),Z3458,Z3458⟩⟩,⟨⟨Z810,(R Z5080 u78 78),Z810,Z810⟩,⟨Z1875,(R Z5685 u27 27),Z1875,Z1875⟩,⟨(R Z2677 u120 120),(R Z7002 u30 30),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4172 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1117 u24 24) u30 30),(R (R Z5226 u23 23) u87 87),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2086,Z5972,Z2086,Z2086⟩,⟨(R u124 Z2976 124),(R (R Z7323 u16 16) u30 30),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4582 u96 96),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1411 u92 92),(R (R Z5422 u23 23) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2324 109),Z6506,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3236 u64 64),Z7475,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z579,(R Z4994 u27 27),Z579,Z579⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5575 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6843 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3506,(R Z7785 u30 30),Z3506,Z3506⟩⟩,⟨⟨Z920,(R (R (R Z5109 u23 23) u78 78) u87 87),Z920,Z920⟩,⟨Z1939,Z5723,Z1939,Z1939⟩,⟨Z2734,(R Z7097 u92 92),Z2734,Z2734⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4232,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1146,(R (R Z5248 u27 27) u96 96),Z1146,Z1146⟩,⟨(R Z2202 u108 108),Z6072,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7358 u16 16) u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z352 u87 87),Z4732,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1496,(R (R Z5515 u23 23) u87 87),Z1496,Z1496⟩,⟨(R u109 Z2356 109),(R Z6588 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3322,(R (R Z7588 u30 30) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u45 Z627 45),(R Z5020 u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1775,Z5606,Z1775,Z1775⟩,⟨(R u113 Z2558 113),Z6875,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3596⟩,⟨⟨(R Z960 u27 27),(R (R Z5130 u27 27) u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1980,(R Z5755 u96 96),Z1980,Z1980⟩,⟨(R Z2781 u120 120),(R (R Z7183 u16 16) u74 74),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3830⟩⟩,⟨⟨⟨Z177,(R (R Z4400 u23 23) u87 87),Z177,Z177⟩,⟨Z1301,(R Z5272 u96 96),Z1301,Z1301⟩,⟨(R u107 Z2233 107),(R Z6234 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3121 45),(R Z7388 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4928,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1552,(R (R Z5533 u23 23) u87 87),Z1552,Z1552⟩,⟨(R Z2456 u64 64),(R (R Z6748 u16 16) u74 74),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3382,(R Z7697 u30 30),Z3382,Z3382⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z5059 u23 23) u78 78) u87 87),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1833,(R Z5655 u27 27),Z1833,Z1833⟩,⟨Z2628,(R Z6937 u30 30),Z2628,Z2628⟩,Z3641⟩,⟨⟨Z1004,(R (R Z5155 u78 78) u96 96),Z1004,Z1004⟩,⟨Z2017,(R Z5777 u96 96),Z2017,Z2017⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z7251 u74 74) u92 92),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1019,(R Z5160 u78 78),Z1019,Z1019⟩,⟨Z2023,(R (R Z5785 u96 96) u120 120),Z2023,Z2023⟩,⟨Z2846,(R (R Z7259 u30 30) u74 74),Z2846,Z2846⟩⟩,⟨⟨(R u72 Z184 72),(R (R (R Z4407 u23 23) u87 87) u120 120),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1307,Z5298,Z1307,Z1307⟩,⟨(R u107 Z2238 107),(R (R Z6258 u16 16) u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3143 109),(R Z7401 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u65 Z443 65),Z4935,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1568 u78 78) u96 96),(R (R (R Z5538 u23 23) u87 87) u120 120),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u128 Z2477 128),(R Z6766 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3412,(R (R Z7733 u30 30) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R Z749 u16 16),(R Z5066 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1856,(R (R Z5663 u27 27) u96 96),Z1856,Z1856⟩,⟨Z2651,(R Z6950 u30 30),Z2651,Z2651⟩,Z3672⟩⟩,⟨⟨⟨Z35,Z4120,Z35,Z35⟩,⟨Z1078,(R Z5186 u78 78),Z1078,Z1078⟩,⟨Z2060,(R Z5839 u120 120),Z2060,Z2060⟩,⟨Z2956,(R Z7305 u16 16),Z2956,Z2956⟩⟩,⟨⟨(R u65 Z233 65),(R Z4513 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1355 u92 92),(R (R Z5353 u27 27) u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2312 45),(R Z6366 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3196 128),(R Z7451 u92 92),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4975 u23 23) u87 87) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1622 u87 87) u96 96),(R (R Z5561 u23 23) u87 87),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u113 Z2514 113),(R Z6796 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3467,(R Z7770 u30 30),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5087 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1887 u108 108),(R Z5697 u27 27),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u49 Z2700 49),(R Z7007 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4188 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1125 88),(R (R (R Z5231 u23 23) u87 87) u120 120),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5996 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z2986 124),(R Z7330 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z300,Z4620,Z300,Z300⟩,⟨Z1430,(R (R (R Z5427 u23 23) u87 87) u120 120),Z1430,Z1430⟩,⟨Z2329,(R Z6550 u92 92),Z2329,Z2329⟩,⟨(R u128 Z3246 128),(R (R Z7522 u30 30) u92 92),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R Z590 u16 16),Z5006,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1743,(R (R (R Z5582 u23 23) u87 87) u120 120),Z1743,Z1743⟩,⟨(R u49 Z2531 49),(R Z6849 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3525,(R Z7792 u30 30),Z3525,Z3525⟩⟩,⟨⟨Z928,(R (R Z5117 u78 78) u96 96),Z928,Z928⟩,⟨Z1955,Z5738,Z1955,Z1955⟩,⟨Z2754,(R Z7140 u30 30),Z2754,Z2754⟩,Z3795⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4252,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1278 u27 27),(R Z5258 u96 96),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2213 43),Z6118,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3041 107),(R (R Z7365 u16 16) u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4910 u78 78),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1504,(R (R (R Z5521 u23 23) u27 27) u87 87),Z1504,Z1504⟩,⟨(R u109 Z2363 109),Z6630,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3328,(R Z7597 u30 30),Z3328,Z3328⟩⟩,⟨⟨(R u109 Z657 109),Z5040,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1780,Z5623,Z1780,Z1780⟩,⟨(R u49 Z2578 49),(R Z6918 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3615⟩,⟨⟨(R Z985 u87 87),(R (R Z5138 u78 78) u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1987,(R Z5763 u96 96),Z1987,Z1987⟩,⟨Z2787,(R (R Z7192 u74 74) u92 92),Z2787,Z2787⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3906,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1027 88),(R Z5166 u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2043,(R Z5792 u120 120),Z2043,Z2043⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7279 u74 74),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z191,(R (R Z4420 u23 23) u87 87),Z191,Z191⟩,⟨Z1315,Z5305,Z1315,Z1315⟩,⟨(R u43 Z2243 43),(R Z6266 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3151 109),(R Z7413 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z460,Z4943,Z460,Z460⟩,⟨Z1572,(R (R (R Z5543 u23 23) u87 87) u96 96),Z1572,Z1572⟩,⟨(R u49 Z2493 49),(R Z6773 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3434,(R (R Z7737 u30 30) u92 92),Z3434,Z3434⟩⟩,⟨⟨Z758,(R Z5072 u78 78),Z758,Z758⟩,⟨Z1862,(R (R Z5667 u27 27) u96 96),Z1862,Z1862⟩,⟨(R u124 Z2662 124),Z6965,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4135 u23 23) u78 78) u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1093,Z5202,Z1093,Z1093⟩,⟨(R Z2071 u8 8),(R Z5853 u120 120),(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨Z2966,(R (R Z7311 u16 16) u30 30),Z2966,Z2966⟩⟩,⟨⟨Z247,Z4548,Z247,Z247⟩,⟨Z1397,Z5371,Z1397,Z1397⟩,⟨(R u109 Z2316 109),Z6420,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 Z3200 128),(R Z7456 u30 30),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4983,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5566 u23 23) u87 87),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),Z6803,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3493,(R Z7774 u30 30),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1892 45),(R Z5709 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),(R Z7053 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4204,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1134 88),Z5238,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6038 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2990,(R Z7347 u16 16),Z2990,Z2990⟩⟩,⟨⟨(R u72 Z328 72),Z4676,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1489 u30 30),(R Z5446 u27 27),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2333 45),(R Z6574 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7528 u92 92),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),Z5011,(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,⟨Z1756,(R Z5590 u27 27),Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R Z6853 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3557⟩,⟨⟨Z932,(R Z5121 u78 78),Z932,Z932⟩,⟨Z1964,Z5745,Z1964,Z1964⟩,⟨Z2768,(R (R Z7175 u16 16) u74 74),Z2768,Z2768⟩,Z3813⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (R Z4376 u23 23) u27 27) u87 87),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1286,(R Z5264 u120 120),Z1286,Z1286⟩,⟨(R u43 Z2218 43),(R Z6182 u74 74),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7377 u16 16),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4915 u78 78),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1513,(R (R (R Z5525 u23 23) u27 27) u87 87),Z1513,Z1513⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6715 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3353,(R Z7601 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u109 Z664 109),(R Z5047 u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u43 Z1789 43),Z5641,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3619⟩,⟨⟨Z991,(R Z5147 u78 78),Z991,Z991⟩,⟨Z1991,(R Z5768 u96 96),Z1991,Z1991⟩,⟨Z2804,(R (R Z7205 u74 74) u92 92),Z2804,Z2804⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4081 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1039 u92 92),(R Z5171 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2048,(R Z5803 u120 120),Z2048,Z2048⟩,⟨(R u113 Z2924 113),(R Z7294 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4468,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1322,Z5312,Z1322,Z1322⟩,⟨(R u43 Z2249 43),(R Z6288 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7434 u92 92),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z475,(R (R (R Z4967 u23 23) u27 27) u87 87),Z475,Z475⟩,⟨Z1588,(R (R (R (R Z5547 u23 23) u87 87) u96 96) u120 120),Z1588,Z1588⟩,⟨(R u113 Z2506 113),Z6779,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,(R Z7750 u92 92),Z3454,Z3454⟩⟩,⟨⟨Z775,(R Z5077 u78 78),Z775,Z775⟩,⟨Z1867,(R Z5675 u27 27),Z1867,Z1867⟩,⟨(R u124 Z2669 124),(R Z6996 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4152 u78 78) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1102,(R (R (R Z5223 u23 23) u27 27) u87 87),Z1102,Z1102⟩,⟨Z2080,Z5862,Z2080,Z2080⟩,⟨(R Z2972 u60 60),(R Z7318 u16 16),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4568 u96 96),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1408 u92 92),(R Z5408 u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2321 109),Z6434,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3232 u64 64),Z7462,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4991 u27 27),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1678,(R (R Z5571 u23 23) u87 87),Z1678,Z1678⟩,⟨(R u49 Z2523 49),Z6833,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3500,(R Z7782 u30 30),Z3500,Z3500⟩⟩,⟨⟨Z906,(R (R (R Z5106 u23 23) u78 78) u87 87),Z906,Z906⟩,⟨(R u109 Z1925 109),(R Z5715 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2725 113),(R Z7066 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4224,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,Z5242,Z1138,Z1138⟩,⟨Z2177,(R Z6066 u30 30),Z2177,Z2177⟩,⟨Z2999,(R (R Z7355 u16 16) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z335 72),Z4708,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1493,(R (R Z5512 u23 23) u87 87),Z1493,Z1493⟩,⟨(R u45 Z2337 45),(R Z6582 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3318,(R Z7534 u30 30),Z3318,Z3318⟩⟩,⟨⟨Z618,(R Z5016 u96 96),Z618,Z618⟩,⟨Z1771,Z5602,Z1771,Z1771⟩,⟨(R u113 Z2555 113),Z6869,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3589⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R Z5127 u27 27) u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1975,Z5752,Z1975,Z1975⟩,⟨Z2778,(R (R Z7180 u16 16) u74 74),Z2778,Z2778⟩,Z3827⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4388 u23 23) u87 87),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1293,(R Z5269 u96 96),Z1293,Z1293⟩,⟨(R u43 Z2224 43),(R Z6210 u74 74),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3108 45),(R Z7384 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R Z4923 u23 23) u87 87),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1517,(R (R (R Z5530 u23 23) u27 27) u87 87),Z1517,Z1517⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6725,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3373,Z7619,Z3373,Z3373⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5053 u120 120),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u107 Z1827 107),Z5646,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),(R Z6928 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3635⟩,⟨⟨Z998,(R (R Z5151 u78 78) u96 96),Z998,Z998⟩,⟨Z1995,(R Z5773 u96 96),Z1995,Z1995⟩,⟨(R Z2834 u120 120),(R (R Z7239 u30 30) u74 74),(R Z2834 u120 120),(R Z2834 u120 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4100,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1067,(R Z5178 u78 78),Z1067,Z1067⟩,⟨Z2052,(R Z5819 u120 120),Z2052,Z2052⟩,⟨Z2942,(R Z7300 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z226 65),(R Z4492 u27 27),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1340,(R (R Z5332 u23 23) u87 87),Z1340,Z1340⟩,⟨(R u45 Z2301 45),(R Z6316 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 Z3185 128),(R Z7447 u92 92),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨Z512,(R (R Z4971 u23 23) u87 87),Z512,Z512⟩,⟨Z1614,(R (R Z5554 u23 23) u87 87),Z1614,Z1614⟩,⟨(R u113 Z2510 113),Z6786,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3460,(R Z7759 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u72 Z812 72),(R Z5081 u78 78),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1876,(R Z5688 u27 27),Z1876,Z1876⟩,⟨Z2681,(R Z7003 u30 30),Z2681,Z2681⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4176 u78 78) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1121 u24 24) u30 30),(R (R Z5227 u23 23) u87 87),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R u72 Z2088 72),Z5978,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2979,(R Z7325 u16 16),Z2979,Z2979⟩⟩,⟨⟨(R u72 Z286 72),(R Z4584 u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1412,(R (R Z5423 u23 23) u87 87),Z1412,Z1412⟩,⟨(R u109 Z2325 109),Z6518,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3238 128),Z7477,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨Z580,(R Z4996 u27 27),Z580,Z580⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5576 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6844 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3517,(R Z7787 u30 30),Z3517,Z3517⟩⟩,⟨⟨Z922,(R (R (R Z5110 u23 23) u78 78) u87 87),Z922,Z922⟩,⟨Z1943,Z5730,Z1943,Z1943⟩,⟨Z2746,(R Z7098 u30 30),Z2746,Z2746⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4236,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z5252 u27 27),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R (R Z2203 u74 74) u108 108),Z6074,(R (R Z2203 u74 74) u108 108),(R (R Z2203 u74 74) u108 108)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7360 u16 16) u92 92),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u72 Z381 72),(R Z4904 u78 78),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1497,(R (R Z5516 u23 23) u87 87),Z1497,Z1497⟩,⟨(R u109 Z2357 109),(R Z6590 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3324,(R Z7590 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u45 Z628 45),Z5021,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1776,(R Z5608 u96 96),Z1776,Z1776⟩,⟨Z2574,(R Z6892 u30 30),Z2574,Z2574⟩,Z3606⟩,⟨⟨Z970,(R (R Z5131 u27 27) u78 78),Z970,Z970⟩,⟨Z1981,(R Z5756 u96 96),Z1981,Z1981⟩,⟨(R Z2782 u120 120),(R (R Z7184 u16 16) u74 74),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3831⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z4401 u23 23) u87 87),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1302,(R (R Z5273 u96 96) u120 120),Z1302,Z1302⟩,⟨(R u107 Z2234 107),(R Z6236 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3134 109),(R Z7389 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z4929,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨Z1554,(R (R Z5534 u23 23) u87 87),Z1554,Z1554⟩,⟨(R Z2457 u16 16),(R (R Z6754 u74 74) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3384,(R Z7699 u30 30),Z3384,Z3384⟩⟩,⟨⟨Z724,(R (R Z5061 u27 27) u78 78),Z724,Z724⟩,⟨Z1837,(R Z5656 u27 27),Z1837,Z1837⟩,⟨Z2640,Z6938,Z2640,Z2640⟩,Z3653⟩,⟨⟨Z1005,(R (R Z5156 u78 78) u96 96),Z1005,Z1005⟩,⟨Z2018,(R Z5778 u96 96),Z2018,Z2018⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z7253 u74 74) u92 92),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3884,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1021 88),(R Z5163 u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2032,(R Z5788 u96 96),Z2032,Z2032⟩,⟨Z2852,(R (R Z7260 u30 30) u74 74),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z185 72),(R (R (R Z4408 u23 23) u87 87) u120 120),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1309,(R Z5299 u120 120),Z1309,Z1309⟩,⟨(R u107 Z2239 107),(R (R Z6260 u16 16) u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3145 109),(R Z7402 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u65 Z446 65),Z4936,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1569 u78 78) u96 96),(R (R Z5540 u23 23) u87 87),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u128 Z2481 128),(R (R Z6769 u16 16) u92 92),(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3417,(R (R Z7734 u30 30) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z750,(R Z5067 u78 78),Z750,Z750⟩,⟨Z1858,(R (R Z5664 u27 27) u96 96),Z1858,Z1858⟩,⟨(R Z2652 u60 60),(R Z6961 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4124 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1089 u87 87),(R (R Z5188 u78 78) u120 120),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2061,(R Z5843 u120 120),Z2061,Z2061⟩,⟨Z2963,(R Z7307 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z237 65),(R Z4514 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z5357 u27 27),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u109 Z2313 109),Z6406,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3197 128),(R Z7453 u30 30),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4977 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R (R Z5562 u23 23) u87 87) u120 120),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2515 113),(R Z6797 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3488,(R Z7771 u30 30),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1888 u108 108),(R (R Z5698 u27 27) u120 120),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u113 Z2708 113),Z7012,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3739⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4192,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1128,(R (R Z5233 u23 23) u87 87),Z1128,Z1128⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6012,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2987 124),(R (R Z7343 u16 16) u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z318,Z4632,Z318,Z318⟩,⟨(R (R Z1437 u27 27) u60 60),(R (R Z5429 u23 23) u87 87),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u45 Z2330 45),(R Z6552 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3263,(R Z7525 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R Z591 u16 16),Z5007,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1753,(R (R (R Z5583 u23 23) u87 87) u120 120),Z1753,Z1753⟩,⟨(R u49 Z2532 49),(R Z6850 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3528,Z7806,Z3528,Z3528⟩⟩,⟨⟨Z929,(R Z5118 u78 78),Z929,Z929⟩,⟨Z1956,Z5741,Z1956,Z1956⟩,⟨Z2755,(R Z7141 u30 30),Z2755,Z2755⟩,Z3799⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4372 u23 23) u87 87),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1279,Z5259,Z1279,Z1279⟩,⟨(R u43 Z2214 43),(R Z6134 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3042 107),(R (R Z7366 u16 16) u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),(R Z4912 u78 78),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1506,(R (R (R (R Z5522 u23 23) u27 27) u87 87) u96 96),Z1506,Z1506⟩,⟨(R Z2381 u78 78),Z6638,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3337,(R Z7598 u30 30),Z3337,Z3337⟩⟩,⟨⟨(R u109 Z659 109),(R Z5043 u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1781,Z5630,Z1781,Z1781⟩,⟨(R u49 Z2579 49),(R Z6919 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3616⟩,⟨⟨Z986,(R Z5139 u78 78),Z986,Z986⟩,⟨Z1988,(R (R Z5764 u96 96) u120 120),Z1988,Z1988⟩,⟨Z2789,(R (R Z7193 u30 30) u74 74),Z2789,Z2789⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4052 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1028 88),(R Z5167 u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2044,Z5796,Z2044,Z2044⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7280 u74 74),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z194,(R Z4424 u27 27),Z194,Z194⟩,⟨Z1316,Z5306,Z1316,Z1316⟩,⟨(R u43 Z2244 43),(R Z6270 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3153,(R Z7414 u30 30),Z3153,Z3153⟩⟩,⟨⟨Z466,Z4946,Z466,Z466⟩,⟨Z1575,(R (R (R Z5544 u23 23) u87 87) u96 96),Z1575,Z1575⟩,⟨(R u49 Z2495 49),(R Z6774 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3437,(R (R Z7738 u30 30) u92 92),Z3437,Z3437⟩⟩,⟨⟨Z772,(R (R (R Z5074 u23 23) u78 78) u87 87),Z772,Z772⟩,⟨Z1863,(R (R Z5670 u27 27) u96 96),Z1863,Z1863⟩,⟨(R u124 Z2663 124),(R (R Z6992 u30 30) u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1094 u87 87),(R (R Z5208 u23 23) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2076,Z5855,Z2076,Z2076⟩,⟨(R Z2968 u60 60),(R Z7313 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z267,(R Z4554 u96 96),Z267,Z267⟩,⟨Z1398,(R Z5377 u96 96),Z1398,Z1398⟩,⟨(R u109 Z2317 109),Z6422,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3202,(R Z7457 u30 30),Z3202,Z3202⟩⟩,⟨⟨(R u107 Z554 107),Z4985,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R Z5567 u23 23) u87 87),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6808 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3495,(R Z7776 u30 30),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z5103 u23 23) u27 27) u78 78) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1904 45),(R Z5710 u96 96),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2718 113),(R Z7054 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4206 u27 27),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1135 88),Z5239,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2155,Z6050,Z2155,Z2155⟩,⟨Z2991,(R Z7348 u16 16),Z2991,Z2991⟩⟩,⟨⟨(R u72 Z330 72),(R Z4680 u120 120),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1490 u30 30),(R (R (R Z5509 u23 23) u27 27) u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2334 45),(R Z6576 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7531 u30 30),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),(R Z5013 u96 96),(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,⟨Z1768,(R Z5592 u27 27),Z1768,Z1768⟩,⟨(R u113 Z2552 113),Z6857,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3560⟩,⟨⟨Z933,(R Z5122 u78 78),Z933,Z933⟩,⟨Z1967,Z5746,Z1967,Z1967⟩,⟨Z2769,(R (R Z7177 u16 16) u74 74),Z2769,Z2769⟩,Z3823⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4380 u23 23) u87 87),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1287,Z5266,Z1287,Z1287⟩,⟨(R u43 Z2221 43),(R (R Z6194 u74 74) u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7378 u16 16),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z4916 u78 78),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1514,(R (R (R Z5526 u23 23) u27 27) u87 87),Z1514,Z1514⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6721 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3357,(R Z7602 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R Z665 u78 78),Z5049,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u107 Z1815 107),Z5642,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R Z6925 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3620⟩,⟨⟨Z992,(R (R Z5148 u78 78) u96 96),Z992,Z992⟩,⟨Z1992,(R Z5769 u96 96),Z1992,Z1992⟩,⟨(R Z2810 u23 23),(R (R Z7217 u74 74) u92 92),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4083 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,(R Z5172 u78 78),Z1042,Z1042⟩,⟨Z2049,(R Z5807 u120 120),Z2049,Z2049⟩,⟨(R u113 Z2928 113),(R Z7296 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4474 u27 27) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1323,(R (R (R Z5328 u23 23) u27 27) u87 87),Z1323,Z1323⟩,⟨(R u43 Z2251 43),Z6298,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7435 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z477,(R (R Z4968 u23 23) u87 87),Z477,Z477⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R (R Z5549 u23 23) u87 87) u96 96),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u113 Z2507 113),(R Z6783 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3455,(R Z7755 u92 92),Z3455,Z3455⟩⟩,⟨⟨Z776,(R (R Z5078 u78 78) u96 96),Z776,Z776⟩,⟨Z1869,(R Z5678 u27 27),Z1869,Z1869⟩,⟨Z2670,(R Z6997 u92 92),Z2670,Z2670⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4166 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,(R (R Z5224 u23 23) u87 87),Z1105,Z1105⟩,⟨(R u72 Z2082 72),(R Z5871 u120 120),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u124 Z2973 124),(R Z7321 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4574 u96 96) u120 120),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1409 u92 92),(R (R (R Z5419 u23 23) u27 27) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2322 109),Z6438,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3234 u64 64),Z7463,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z559,(R (R Z4992 u27 27) u96 96),Z559,Z559⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5572 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6839 u30 30) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3501,(R Z7783 u30 30),Z3501,Z3501⟩⟩,⟨⟨Z907,(R (R (R Z5107 u23 23) u78 78) u87 87),Z907,Z907⟩,⟨(R u109 Z1931 109),(R Z5716 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R Z7073 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4229,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,(R Z5243 u120 120),Z1140,Z1140⟩,⟨Z2178,(R Z6068 u30 30),Z2178,Z2178⟩,⟨(R u43 Z3011 43),(R (R Z7356 u16 16) u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z341,(R Z4716 u120 120),Z341,Z341⟩,⟨Z1494,(R (R Z5513 u23 23) u87 87),Z1494,Z1494⟩,⟨(R u45 Z2338 45),(R Z6584 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3320,(R Z7535 u30 30),Z3320,Z3320⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z5017 u96 96) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1772,Z5603,Z1772,Z1772⟩,⟨(R u113 Z2556 113),Z6870,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3591⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R (R Z5128 u27 27) u78 78) u96 96),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1976,(R Z5753 u96 96),Z1976,Z1976⟩,⟨Z2779,(R (R Z7181 u16 16) u74 74),Z2779,Z2779⟩,Z3828⟩⟩,⟨⟨⟨Z175,(R (R Z4392 u23 23) u87 87),Z175,Z175⟩,⟨Z1296,(R Z5270 u96 96),Z1296,Z1296⟩,⟨(R u43 Z2225 43),(R Z6214 u74 74),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3111 45),(R Z7385 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z4926,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1518,(R (R (R Z5531 u23 23) u27 27) u87 87),Z1518,Z1518⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3375,(R (R Z7688 u30 30) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5056,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u107 Z1828 107),(R Z5648 u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R Z6930 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3637⟩,⟨⟨Z999,(R (R Z5152 u78 78) u96 96),Z999,Z999⟩,⟨Z1996,(R Z5774 u96 96),Z1996,Z1996⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7246 u74 74),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4104,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1068 u23 23),(R (R Z5179 u78 78) u120 120),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2054,(R Z5828 u120 120),Z2054,Z2054⟩,⟨Z2946,(R Z7301 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z227 65),(R Z4496 u27 27),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1342,(R (R Z5338 u23 23) u87 87),Z1342,Z1342⟩,⟨(R u45 Z2309 45),Z6320,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 Z3186 128),(R Z7448 u92 92),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4972 u23 23) u87 87),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1617,(R (R Z5558 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u113 Z2511 113),Z6787,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,(R Z7760 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u72 Z821 72),(R Z5082 u78 78),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1879,(R Z5691 u27 27),Z1879,Z1879⟩,⟨(R u49 Z2682 49),(R Z7004 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4181 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1122 88),(R (R Z5228 u23 23) u87 87),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u72 Z2090 72),(R Z5990 u92 92),(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨(R u124 Z2983 124),(R Z7326 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4586 u96 96),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1424,(R (R Z5424 u23 23) u87 87),Z1424,Z1424⟩,⟨(R u109 Z2326 109),(R (R Z6534 u30 30) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3239 128),Z7480,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R Z586 u16 16),(R Z5000 u27 27),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5577 u23 23) u87 87) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6845 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3519,(R Z7788 u30 30),Z3519,Z3519⟩⟩,⟨⟨Z923,(R (R (R (R Z5111 u23 23) u78 78) u87 87) u120 120),Z923,Z923⟩,⟨Z1949,Z5731,Z1949,Z1949⟩,⟨Z2748,(R (R Z7128 u30 30) u92 92),Z2748,Z2748⟩,Z3774⟩⟩,⟨⟨⟨Z139,(R Z4240 u120 120),Z139,Z139⟩,⟨(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120),(R Z5253 u27 27),(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120)⟩,⟨(R (R Z2204 u74 74) u108 108),Z6078,(R (R Z2204 u74 74) u108 108),(R (R Z2204 u74 74) u108 108)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7362 u16 16) u30 30),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4905 u78 78),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1498,(R (R (R Z5517 u23 23) u87 87) u120 120),Z1498,Z1498⟩,⟨(R u109 Z2358 109),(R Z6594 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3325,(R Z7591 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u45 Z631 45),Z5031,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1777,(R Z5609 u96 96),Z1777,Z1777⟩,⟨Z2575,(R (R Z6901 u16 16) u74 74),Z2575,Z2575⟩,Z3609⟩,⟨⟨Z971,(R (R Z5132 u27 27) u78 78),Z971,Z971⟩,⟨Z1982,(R (R Z5757 u96 96) u120 120),Z1982,Z1982⟩,⟨(R Z2783 u120 120),(R (R Z7185 u16 16) u74 74),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3832⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4403 u23 23) u87 87),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1304,(R Z5275 u96 96),Z1304,Z1304⟩,⟨(R u107 Z2235 107),(R Z6242 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3137 109),(R Z7390 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u72 Z401 72),Z4930,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1563,(R (R Z5535 u23 23) u87 87),Z1563,Z1563⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6758 u74 74),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3385,(R Z7700 u30 30),Z3385,Z3385⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5063 u78 78) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1849,(R Z5658 u27 27),Z1849,Z1849⟩,⟨Z2647,Z6939,Z2647,Z2647⟩,Z3654⟩,⟨⟨Z1009,(R Z5157 u78 78),Z1009,Z1009⟩,⟨Z2020,(R (R Z5779 u96 96) u120 120),Z2020,Z2020⟩,⟨(R Z2839 u87 87),(R (R Z7254 u74 74) u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3885,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1022 88),(R Z5164 u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2034,Z5789,Z2034,Z2034⟩,⟨(R Z2861 u64 64),(R (R Z7261 u30 30) u74 74),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z4414 u23 23) u87 87),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1310,Z5301,Z1310,Z1310⟩,⟨(R u107 Z2240 107),(R Z6262 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3147 109),Z7406,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u65 Z449 65),Z4939,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1570 u78 78),(R (R Z5541 u23 23) u87 87),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R Z2483 u108 108),(R (R Z6770 u16 16) u30 30),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3418,(R (R Z7735 u30 30) u92 92),Z3418,Z3418⟩⟩,⟨⟨Z751,(R Z5068 u78 78),Z751,Z751⟩,⟨Z1860,(R (R Z5665 u27 27) u96 96),Z1860,Z1860⟩,⟨(R Z2653 u60 60),(R Z6962 u30 30),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4133 u23 23) u78 78) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1090 u87 87),(R Z5192 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2063,(R Z5849 u120 120),Z2063,Z2063⟩,⟨Z2964,(R Z7309 u16 16),Z2964,Z2964⟩⟩,⟨⟨(R u65 Z239 65),(R Z4515 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z5358 u27 27),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 Z2314 109),(R Z6410 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 Z3198 128),(R Z7454 u30 30),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4978 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R Z5564 u23 23) u87 87),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2516 113),Z6800,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3489,(R Z7772 u30 30),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5094 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1889 u108 108),(R Z5700 u27 27),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u113 Z2712 113),Z7023,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3741⟩⟩,⟨⟨⟨Z88,(R (R Z4198 u23 23) u87 87),Z88,Z88⟩,⟨(R u88 Z1132 88),(R (R Z5234 u23 23) u87 87),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6030,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z2988 124),(R (R Z7344 u16 16) u30 30),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4644,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1466,(R (R Z5430 u23 23) u87 87),Z1466,Z1466⟩,⟨(R u45 Z2331 45),(R Z6554 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7526 u92 92),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z596,(R Z5008 u120 120),Z596,Z596⟩,⟨Z1754,(R (R Z5586 u23 23) u87 87),Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R Z6851 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3553,Z7819,Z3553,Z3553⟩⟩,⟨⟨Z930,(R Z5119 u78 78),Z930,Z930⟩,⟨Z1959,Z5742,Z1959,Z1959⟩,⟨Z2757,(R (R Z7173 u16 16) u74 74),Z2757,Z2757⟩,Z3800⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z4373 u23 23) u27 27) u87 87),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1281,Z5260,Z1281,Z1281⟩,⟨(R u43 Z2216 43),(R (R Z6170 u16 16) u74 74),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3044 107),(R (R Z7367 u16 16) u30 30),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u72 Z388 72),(R Z4913 u78 78),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1507,(R (R (R Z5523 u23 23) u27 27) u87 87),Z1507,Z1507⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6658,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3351,(R Z7599 u30 30),Z3351,Z3351⟩⟩,⟨⟨(R u109 Z660 109),Z5045,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1782,Z5636,Z1782,Z1782⟩,⟨(R u49 Z2588 49),(R Z6921 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3617⟩,⟨⟨(R Z988 u87 87),(R Z5140 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1989,(R Z5766 u96 96),Z1989,Z1989⟩,⟨Z2795,(R Z7196 u74 74),Z2795,Z2795⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4056,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1031,(R (R Z5168 u78 78) u120 120),Z1031,Z1031⟩,⟨Z2046,Z5797,Z2046,Z2046⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7281 u74 74),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z4452,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1317,(R Z5308 u120 120),Z1317,Z1317⟩,⟨(R u43 Z2246 43),(R Z6281 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3158,Z7415,Z3158,Z3158⟩⟩,⟨⟨Z471,(R (R Z4952 u23 23) u87 87),Z471,Z471⟩,⟨Z1576,(R (R (R Z5545 u23 23) u87 87) u96 96),Z1576,Z1576⟩,⟨(R u49 Z2496 49),(R Z6775 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3451,(R (R Z7739 u30 30) u92 92),Z3451,Z3451⟩⟩,⟨⟨Z773,(R Z5075 u78 78),Z773,Z773⟩,⟨Z1864,(R (R Z5671 u27 27) u96 96),Z1864,Z1864⟩,⟨Z2664,(R Z6994 u92 92),Z2664,Z2664⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4142 u27 27) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z5221,Z1095,Z1095⟩,⟨Z2077,(R Z5858 u120 120),Z2077,Z2077⟩,⟨(R Z2970 u60 60),(R Z7315 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4556 u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1400,(R (R Z5378 u96 96) u120 120),Z1400,Z1400⟩,⟨(R u109 Z2319 109),Z6426,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,(R Z7458 u30 30),Z3209,Z3209⟩⟩,⟨⟨(R u107 Z556 107),(R Z4987 u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z5568 u23 23) u87 87) u120 120),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6809 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3496,(R Z7777 u30 30),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1918 109),(R Z5711 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2719 113),(R Z7055 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4208 u27 27),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1136 88),Z5240,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2175,Z6058,Z2175,Z2175⟩,⟨Z2992,(R Z7351 u16 16),Z2992,Z2992⟩⟩,⟨⟨(R u72 Z331 72),Z4692,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1491 u30 30),(R (R Z5510 u23 23) u87 87),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2335 45),(R Z6578 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R (R Z3314 u96 96) u120 120) 128),(R Z7532 u30 30),(R u128 (R (R Z3314 u96 96) u120 120) 128),(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z5014 u96 96),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1769,(R Z5593 u27 27),Z1769,Z1769⟩,⟨(R u113 Z2553 113),Z6858,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3561⟩,⟨⟨Z934,(R Z5125 u78 78),Z934,Z934⟩,⟨Z1968,(R Z5748 u120 120),Z1968,Z1968⟩,⟨Z2770,(R (R (R Z7178 u16 16) u74 74) u92 92),Z2770,Z2770⟩,Z3825⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R (R Z4382 u23 23) u87 87) u96 96),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1290,Z5267,Z1290,Z1290⟩,⟨(R u43 Z2222 43),(R (R Z6198 u30 30) u74 74),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z7379 u16 16),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(R (R Z4917 u78 78) u120 120),(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1515,(R (R (R Z5527 u23 23) u27 27) u87 87),Z1515,Z1515⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6722 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3359,(R Z7603 u30 30),Z3359,Z3359⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5050,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u107 Z1818 107),(R Z5643 u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),(R Z6926 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3632⟩,⟨⟨Z993,(R (R Z5149 u78 78) u96 96),Z993,Z993⟩,⟨Z1993,(R (R Z5770 u96 96) u120 120),Z1993,Z1993⟩,⟨Z2827,(R (R Z7218 u30 30) u74 74),Z2827,Z2827⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4084 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1064 u23 23),(R Z5173 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2050,Z5816,Z2050,Z2050⟩,⟨(R u113 Z2934 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4476 u27 27) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,(R (R Z5329 u23 23) u87 87),Z1327,Z1327⟩,⟨(R u45 Z2299 45),(R Z6312 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7442,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z478,(R (R (R Z4969 u23 23) u87 87) u96 96),Z478,Z478⟩,⟨Z1610,(R (R (R Z5550 u23 23) u87 87) u96 96),Z1610,Z1610⟩,⟨(R u113 Z2508 113),(R Z6784 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3456,(R Z7756 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u72 Z808 72),(R Z5079 u78 78),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1873,(R Z5682 u27 27),Z1873,Z1873⟩,⟨(R u124 Z2674 124),(R Z7001 u30 30),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4168 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R (R (R Z5225 u23 23) u87 87) u96 96),Z1114,Z1114⟩,⟨(R u72 Z2084 72),(R Z5962 u74 74),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u124 Z2975 124),(R (R Z7322 u16 16) u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z283,(R (R Z4576 u96 96) u120 120),Z283,Z283⟩,⟨(R Z1410 u92 92),(R (R (R Z5421 u23 23) u87 87) u96 96),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2323 109),Z6442,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3235 u64 64),Z7464,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z565,(R Z4993 u27 27),Z565,Z565⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5573 u23 23) u87 87) u120 120),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6842 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3505,(R Z7784 u30 30),Z3505,Z3505⟩⟩,⟨⟨Z908,(R (R (R Z5108 u23 23) u78 78) u87 87),Z908,Z908⟩,⟨(R u109 Z1936 109),Z5720,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2731,(R Z7086 u30 30),Z2731,Z2731⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4231,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1141,(R Z5247 u27 27),Z1141,Z1141⟩,⟨Z2198,Z6070,Z2198,Z2198⟩,⟨(R u43 Z3016 43),(R (R Z7357 u16 16) u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z344,(R Z4720 u120 120),Z344,Z344⟩,⟨Z1495,(R (R Z5514 u23 23) u87 87),Z1495,Z1495⟩,⟨(R u45 Z2339 45),(R Z6586 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3321,Z7558,Z3321,Z3321⟩⟩,⟨⟨(R u45 Z625 45),(R Z5019 u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1774,(R Z5604 u120 120),Z1774,Z1774⟩,⟨(R u113 Z2557 113),Z6872,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3595⟩,⟨⟨(R Z959 u23 23),(R (R Z5129 u27 27) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1979,(R Z5754 u96 96),Z1979,Z1979⟩,⟨Z2780,(R (R Z7182 u16 16) u74 74),Z2780,Z2780⟩,Z3829⟩⟩,⟨⟨⟨Z176,(R (R Z4396 u23 23) u87 87),Z176,Z176⟩,⟨Z1299,(R Z5271 u96 96),Z1299,Z1299⟩,⟨(R u107 Z2232 107),(R Z6218 u74 74),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3115 45),(R Z7386 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u72 Z397 72),(R Z4927 u96 96),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1550,(R (R (R Z5532 u23 23) u87 87) u96 96),Z1550,Z1550⟩,⟨Z2435,Z6742,Z2435,Z2435⟩,⟨Z3378,(R Z7695 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R Z696 u30 30),(R Z5057 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u107 Z1830 107),(R (R Z5653 u27 27) u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2626,(R Z6936 u92 92),Z2626,Z2626⟩,Z3639⟩,⟨⟨Z1003,(R (R (R Z5153 u78 78) u96 96) u120 120),Z1003,Z1003⟩,⟨Z2006,(R (R Z5775 u96 96) u120 120),Z2006,Z2006⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R (R Z7248 u30 30) u74 74) u92 92),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4108 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z5181 u78 78),Z1076,Z1076⟩,⟨Z2055,Z5830,Z2055,Z2055⟩,⟨Z2952,(R Z7302 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z231 65),(R Z4508 u27 27),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1351,(R (R Z5339 u23 23) u87 87),Z1351,Z1351⟩,⟨(R u45 Z2310 45),Z6332,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3188 128),(R Z7449 u92 92),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4973 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R Z5559 u23 23) u87 87),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2512 113),Z6788,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3464,(R Z7763 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z5083 u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R Z1884 u108 108),(R Z5693 u27 27),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u49 Z2688 49),(R Z7005 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4183 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1123 88),(R (R Z5229 u23 23) u87 87),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u72 Z2093 72),(R Z5992 u92 92),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u124 Z2984 124),(R Z7327 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z292,(R Z4588 u96 96),Z292,Z292⟩,⟨Z1425,(R (R Z5425 u23 23) u87 87),Z1425,Z1425⟩,⟨(R u109 Z2327 109),(R Z6542 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 Z3241 128),(R Z7491 u92 92),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R Z587 u16 16),(R Z5002 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1731,(R (R Z5579 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u49 Z2529 49),(R Z6846 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3521,(R Z7789 u30 30),Z3521,Z3521⟩⟩,⟨⟨Z926,(R (R (R Z5113 u23 23) u78 78) u87 87),Z926,Z926⟩,⟨Z1950,(R Z5734 u120 120),Z1950,Z1950⟩,⟨Z2749,(R Z7131 u92 92),Z2749,Z2749⟩,Z3793⟩⟩,⟨⟨⟨Z141,Z4246,Z141,Z141⟩,⟨Z1254,(R Z5256 u27 27),Z1254,Z1254⟩,⟨(R (R Z2205 u74 74) u108 108),Z6086,(R (R Z2205 u74 74) u108 108),(R (R Z2205 u74 74) u108 108)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7363 u16 16) u30 30),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u72 Z383 72),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1500,(R (R Z5519 u23 23) u87 87),Z1500,Z1500⟩,⟨(R u109 Z2360 109),Z6616,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3326,(R Z7592 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u45 Z633 45),(R Z5032 u120 120),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1778,(R Z5611 u96 96),Z1778,Z1778⟩,⟨(R u49 Z2576 49),(R (R Z6908 u30 30) u74 74),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3613⟩,⟨⟨(R Z983 u87 87),(R (R Z5133 u27 27) u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1983,(R Z5759 u96 96),Z1983,Z1983⟩,⟨(R Z2784 u120 120),(R (R Z7186 u16 16) u74 74),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3842⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4404 u23 23) u87 87),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1305,(R Z5276 u96 96),Z1305,Z1305⟩,⟨(R u107 Z2236 107),(R Z6252 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3139 109),(R Z7392 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u1 Z408 1),Z4931,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R Z5536 u23 23) u87 87),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6764 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3388,(R Z7703 u30 30),Z3388,Z3388⟩⟩,⟨⟨(R Z747 u16 16),(R Z5064 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1850,(R Z5661 u27 27),Z1850,Z1850⟩,⟨(R Z2649 u60 60),Z6940,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3658⟩,⟨⟨(R u88 Z1016 88),(R Z5158 u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2021,(R Z5782 u96 96),Z2021,Z2021⟩,⟨Z2841,(R (R Z7255 u74 74) u92 92),Z2841,Z2841⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26785 ok26785)
