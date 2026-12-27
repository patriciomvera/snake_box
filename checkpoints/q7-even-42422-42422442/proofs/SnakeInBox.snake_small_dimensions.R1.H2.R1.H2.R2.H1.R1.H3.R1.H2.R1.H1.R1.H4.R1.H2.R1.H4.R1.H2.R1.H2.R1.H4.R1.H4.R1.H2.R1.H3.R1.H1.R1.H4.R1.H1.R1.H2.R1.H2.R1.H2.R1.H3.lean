import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s23286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116558433779736) (lf 57349) (lf 57349)) (node (lf 1080969475564863656) (lf 13825409102) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 5973286937) (lf 882802293115224072) (lf 5973286937) (lf 5973286937)) (lf 9445881521099733975230)) (node (node (lf 1417355) (lf 7822194193255813709854) (lf 1417355) (lf 1417355)) (node (lf 94905178124558541550665754) (lf 8855364999165921312826) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 6789167521225479897124) (lf 7852564549) (lf 7852564549)) (lf 3375425)) (node (node (lf 1581209) (lf 139649252048936) (lf 1581209) (lf 1581209)) (node (lf 1613893) (lf 1008919574282502222) (lf 1613893) (lf 1613893)) (node (lf 68726792478765) (lf 7010591503803715354666) (lf 68726792478765) (lf 68726792478765)) (lf 3383707)) (node (node (lf 128105521160329) (lf 9371846803936382615596) (lf 128105521160329) (lf 128105521160329)) (node (lf 1071978770998050958) (lf 140751649718314) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 1062957271447273532) (lf 16577880243) (lf 16577880243)) (lf 954873085252239432))) (node (node (node (lf 1409359877) (lf 9371783742546483036184) (lf 1409359877) (lf 1409359877)) (node (lf 34638441930791) (lf 17046683768) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728715) (lf 8707908112678497615880) (lf 1728715) (lf 1728715)) (lf 3326211)) (node (node (lf 927828394254614662) (lf 139648580960286) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35738356244511) (lf 8265060184905422045248) (lf 35738356244511) (lf 35738356244511)) (node (lf 7449927719) (lf 7010591500505180471332) (lf 7449927719) (lf 7449927719)) (lf 3359063)) (node (node (lf 10773348921001831055364) (lf 8265042157312772997160) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412670172895966150788) (lf 131949717815408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1080994218402152620) (lf 101166881407032) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 89620801880094)) (node (node (lf 8633913990596238000266) (lf 102266795671606) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 925769) (lf 116011630624828) (lf 925769) (lf 925769)) (node (lf 8523817079) (lf 1153051260133146692) (lf 8523817079) (lf 8523817079)) (lf 116561319755860))) (node (node (node (lf 4765048839) (lf 918817894920978456) (lf 4765048839) (lf 4765048839)) (node (lf 7010591510958326464662) (lf 8855355989767643299894) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826975) (lf 1098975075632054286) (lf 1826975) (lf 1826975)) (lf 3359007)) (node (node (lf 10268893331) (lf 864777997927317534) (lf 10268893331) (lf 10268893331)) (node (lf 17114341567) (lf 1144019866925072448) (lf 17114341567) (lf 17114341567)) (node (lf 108807456308923179341512744) (lf 1153051257985663012) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342691)) (node (node (lf 11342766215) (lf 92367299215400) (lf 11342766215) (lf 11342766215)) (node (lf 7047028745) (lf 1004393987374891044) (lf 7047028745) (lf 7047028745)) (node (lf 17114734831) (lf 1044942877501489220) (lf 17114734831) (lf 17114734831)) (lf 13087801408)) (node (node (lf 1062946280693907620) (lf 123157785346106) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 134154915848402) (lf 1062977069569114216) (lf 134154915848402) (lf 134154915848402)) (lf 113643491687329514818043960) (lf 7600770210677578252312))) (node (node (node (lf 79791760605869319544422404) (lf 1080947481775046680) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 66524279021593) (lf 864793391090106426) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990887) (lf 17181310996) (lf 1990887) (lf 1990887)) (lf 3195179)) (node (node (lf 119309428007049) (lf 1008893186271871006) (lf 119309428007049) (lf 119309428007049)) (node (lf 175926223028280) (lf 109959485259848) (lf 175926223028280) (lf 175926223028280)) (node (lf 7449976939) (lf 1044926379994873894) (lf 7449976939) (lf 7449976939)) (lf 3391859)) (node (node (lf 57727112224777) (lf 8264961094718503436332) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 950363986120392742) (lf 13893214411) (lf 13893214411)) (node (lf 141303419363505) (lf 1153055656971763762) (lf 141303419363505) (lf 141303419363505)) (lf 900819985864507427)) (node (node (lf 12819161231) (lf 116561655005256) (lf 12819161231) (lf 12819161231)) (node (lf 1827015) (lf 7231862342004387381256) (lf 1827015) (lf 1827015)) (lf 14020088513050675347548) (lf 9371702677753190219800)))) (node (node (node (node (lf 1106053) (lf 10201563160) (lf 1106053) (lf 1106053)) (node (lf 11289920815357025861650) (lf 131955623329876) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14564368537) (lf 828737102253850632) (lf 14564368537) (lf 14564368537)) (lf 141304358904033)) (node (node (lf 1679533) (lf 9371720695450234617886) (lf 1679533) (lf 1679533)) (node (lf 104466155454634) (lf 8265096210403906191418) (lf 104466155454634) (lf 104466155454634)) (node (lf 16443580645) (lf 1153014974101405732) (lf 16443580645) (lf 16443580645)) (lf 3522881)) (node (node (lf 303139) (lf 7084387486198430908456) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 113258020143182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68726792429613) (lf 1044928579018129450) (lf 68726792429613) (lf 68726792429613)) (lf 878296495538143256)) (node (node (lf 8560118005452542083208) (lf 927836089292013612) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 647245) (lf 14966718524) (lf 647245) (lf 647245)) (node (lf 68727597867123) (lf 1062977062656868412) (lf 68727597867123) (lf 68727597867123)) (lf 1144024267454660680))) (node (node (node (lf 4630683653) (lf 8265006119719660945432) (lf 4630683653) (lf 4630683653)) (node (lf 65425170161703) (lf 7527109351664846848054) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321749) (lf 1153051256106614792) (lf 6510321749) (lf 6510321749)) (lf 3293449)) (node (node (lf 115460667523219) (lf 819742001653530654) (lf 115460667523219) (lf 115460667523219)) (node (lf 69823350956063) (lf 7822347334334842257472) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638257863) (lf 1153022670682914852) (lf 15638257863) (lf 15638257863)) (lf 3359067)) (node (node (lf 774711505958748292) (lf 8265060171711282511912) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893181639) (lf 1062965519663857672) (lf 13893181639) (lf 13893181639)) (node (lf 1080994217999302828) (lf 1071957878195994680) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1080971124227833896)) (node (node (lf 59927477723179) (lf 113261912113206) (lf 59927477723179) (lf 59927477723179)) (node (lf 942163) (lf 129749620613180) (lf 942163) (lf 942163)) (node (lf 17114783987) (lf 1153052362329145452) (lf 17114783987) (lf 17114783987)) (lf 123158389555296))) (node (node (node (lf 13355786375) (lf 927825094175735832) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651826838) (lf 927841587118587958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752589668568) (lf 882783596854083598) (lf 140752589668568) (lf 140752589668568)) (lf 3522847)) (node (node (lf 12282159251) (lf 7822320294045380313118) (lf 12282159251) (lf 12282159251)) (node (lf 12819325087) (lf 8855355999663247949896) (lf 12819325087) (lf 12819325087)) (node (lf 128108608430249) (lf 765703200144965670) (lf 128108608430249) (lf 128108608430249)) (lf 3309929)) (node (node (lf 15503646887) (lf 105564659515436) (lf 15503646887) (lf 15503646887)) (node (lf 128107668906181) (lf 1004403882979688484) (lf 128107668906181) (lf 128107668906181)) (node (lf 17114718415) (lf 1071984266475061352) (lf 17114718415) (lf 17114718415)) (lf 13825761358)) (node (node (lf 16040468651) (lf 139650460008506) (lf 16040468651) (lf 16040468651)) (node (lf 679959) (lf 1099008066416705644) (lf 679959) (lf 679959)) (lf 8523849851) (lf 711652312329994264))) (node (node (node (lf 756688309476966532) (lf 7084306415907579953182) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106115288604825) (lf 8265042167208377647162) (lf 106115288604825) (lf 106115288604825)) (node (lf 1925315) (lf 17180360724) (lf 1925315) (lf 1925315)) (lf 3457325)) (node (node (lf 3959676955) (lf 86869741076510) (lf 3959676955) (lf 3959676955)) (node (lf 12953575601) (lf 8855365009061525962828) (lf 12953575601) (lf 12953575601)) (node (lf 16040960235) (lf 828759099868381226) (lf 16040960235) (lf 16040960235)) (lf 3424633)) (node (node (lf 128104447402149) (lf 7379535393577343860780) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634004080183119200394) (lf 140752454991910) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 141303419314353) (lf 1062950674377441336) (lf 141303419314353) (lf 141303419314353)) (lf 900827140340645946)) (node (node (lf 1071961176731369614) (lf 13422788680) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1630359) (lf 792724803009429512) (lf 1630359) (lf 1630359)) (lf 14020088509751603462204) (lf 7379472332187444281368)))) (node (node (node (node (lf 1597573) (lf 7600878297068635340824) (lf 1597573) (lf 1597573)) (node (lf 133603213598867) (lf 131956428636256) (lf 133603213598867) (lf 133603213598867)) (node (lf 1008925627771322520) (lf 9002839845076273135624) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 141304291786944)) (node (node (lf 2080497671) (lf 109961766567966) (lf 2080497671) (lf 2080497671)) (node (lf 1126004372998078634) (lf 1008908579434659898) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906676933) (lf 882802294994272292) (lf 15906676933) (lf 15906676933)) (lf 3227973)) (node (node (lf 1351843) (lf 7379562412976084877352) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 1080980467123880020) (lf 112713432342661) (lf 112713432342661)) (node (lf 132507057873101) (lf 8707718980185845383210) (lf 132507057873101) (lf 132507057873101)) (lf 1144021517937393688)) (node (node (lf 10994736881380184383522) (lf 8855392013067104190508) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 925775) (lf 127558315540584) (lf 925775) (lf 925775)) (node (lf 134706416615636) (lf 1071986461069115452) (lf 134706416615636) (lf 134706416615636)) (lf 112163273244748))) (node (node (node (lf 13221568645) (lf 7822320290746845429784) (lf 13221568645) (lf 13221568645)) (node (lf 105015777091763) (lf 7600923349557583544374) (lf 105015777091763) (lf 105015777091763)) (node (lf 8389369941) (lf 8707601871202370748430) (lf 8389369941) (lf 8389369941)) (lf 3195157)) (node (node (lf 1243039678253408274) (lf 8264979101420431556638) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 69823216672799) (lf 954868682172563520) (lf 69823216672799) (lf 69823216672799)) (node (lf 15503777959) (lf 1071946878650122276) (lf 15503777959) (lf 15503777959)) (lf 3408225)) (node (node (lf 1026915284114751620) (lf 8265069178910537269288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893165191) (lf 116008006680590) (lf 13893165191) (lf 13893165191)) (node (lf 13503521126143666995278) (lf 107763951239228) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 1144008874291871788)) (node (node (lf 11879686315) (lf 12214796342) (lf 11879686315) (lf 11879686315)) (node (lf 1728659) (lf 17181597756) (lf 1728659) (lf 1728659)) (lf 16577781943) (lf 139651063988348))) (node (node (node (lf 11208417415) (lf 8855392002071987912728) (lf 11208417415) (lf 11208417415)) (node (lf 35737953558553) (lf 1008906380411404342) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 8707908115977032499214) (lf 942183) (lf 942183)) (lf 3309861)) (node (node (lf 1253401) (lf 7600977379558972555294) (lf 1253401) (lf 1253401)) (node (lf 17114325175) (lf 927851482454802504) (lf 17114325175) (lf 17114325175)) (node (lf 132506789159081) (lf 1044931881714122790) (lf 132506789159081) (lf 132506789159081)) (lf 3244397)) (node (node (lf 31338833174565) (lf 123156845821996) (lf 31338833174565) (lf 31338833174565)) (node (lf 972888033719779464) (lf 1062965521542905892) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584211053) (lf 1099008063262589036) (lf 7584211053) (lf 7584211053)) (lf 15033720928)) (node (node (lf 12819243151) (lf 116561118134336) (lf 12819243151) (lf 12819243151)) (node (lf 1777875) (lf 140753864646772) (lf 1777875) (lf 1777875)) (lf 8523833403) (lf 6862945483724127797272))) (node (node (node (lf 900812294652502148) (lf 8264898036627138740254) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 101717040758936) (lf 9371846811632964010042) (lf 101717040758936) (lf 101717040758936)) (node (lf 8929278100447367282850) (lf 140753461166100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359031)) (node (node (lf 10551960982613777399830) (lf 105564391079976) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17248559289) (lf 1008918474770874444) (lf 17248559289) (lf 17248559289)) (node (lf 16846282987) (lf 1044931881982558250) (lf 16846282987) (lf 16846282987)) (lf 3187075)) (node (node (lf 101716705222821) (lf 8264979109117012951084) (lf 101716705222821) (lf 101716705222821)) (node (lf 13758980293) (lf 950360687853895722) (lf 13758980293) (lf 13758980293)) (node (lf 1153054011731804336) (lf 1153025970560024632) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 918841539252813888)) (node (node (lf 12953460909) (lf 123158993305676) (lf 12953460909) (lf 12953460909)) (node (lf 6510288981) (lf 1153012773199069192) (lf 6510288981) (lf 6510288981)) (lf 14093884496544365527102) (lf 8855211858086892765208)))) (node (node (node (node (lf 1204363) (lf 7379535382582227583000) (lf 1204363) (lf 1204363)) (node (lf 8929061901273685835922) (lf 16107110512) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1007643) (lf 1044909887320457224) (lf 1007643) (lf 1007643)) (lf 141303352131776)) (node (node (lf 13892706443) (lf 123155906297886) (lf 13892706443) (lf 13892706443)) (node (lf 68723839311917) (lf 7527172407557188288576) (lf 68723839311917) (lf 68723839311917)) (node (lf 15369543845) (lf 1098975077108449316) (lf 15369543845) (lf 15369543845)) (lf 3342663)) (node (node (lf 24741763391493) (lf 864783495485456424) (lf 24741763391493) (lf 24741763391493)) (node (lf 8412670172896167502018) (lf 1080987064193646688) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132507057823917) (lf 1153049059365027882) (lf 132507057823917) (lf 132507057823917)) (lf 10940039198)) (node (node (lf 15772000427) (lf 1008900882853265452) (lf 15772000427) (lf 15772000427)) (node (lf 794701) (lf 140751649783858) (lf 794701) (lf 794701)) (node (lf 134706416615636) (lf 140753863868476) (lf 134706416615636) (lf 134706416615636)) (lf 113262784872526))) (node (node (node (lf 1006706695) (lf 9371846792941266337816) (lf 1006706695) (lf 1006706695)) (node (lf 101717107859607) (lf 900819989085880374) (lf 101717107859607) (lf 101717107859607)) (node (lf 778271) (lf 8707628892800135020558) (lf 778271) (lf 778271)) (lf 3408153)) (node (node (lf 2080579607) (lf 7379562407478526738462) (lf 2080579607) (lf 2080579607)) (node (lf 140200686117051) (lf 1080969471739166784) (lf 140200686117051) (lf 140200686117051)) (node (lf 66528037642281) (lf 8707908128071660404772) (lf 66528037642281) (lf 66528037642281)) (lf 3539297)) (node (node (lf 10847144904496058220550) (lf 9371873823335123632168) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047028807) (lf 116009885581332) (lf 7047028807) (lf 7047028807)) (node (lf 140203907735783) (lf 134152230699068) (lf 140203907735783) (lf 140203907735783)) (lf 13087719478)) (node (node (lf 11879686309) (lf 109963645616186) (lf 11879686309) (lf 11879686309)) (node (lf 102762974726248130400632852) (lf 1044957721847988286) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 66527500640313) (lf 6715326495137909162008))) (node (node (node (lf 2751668233) (lf 1008889887468552216) (lf 2751668233) (lf 2751668233)) (node (lf 66524279136281) (lf 7527136375461634375738) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 90163980304404) (lf 1990885) (lf 1990885)) (lf 3227943)) (node (node (lf 10330573028832560988168) (lf 927828392710619166) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1581121) (lf 8855446071655795523656) (lf 1581121) (lf 1581121)) (node (lf 1049465172316979368) (lf 8560118003799113007142) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3211631)) (node (node (lf 57728185999399) (lf 139649520484396) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044953874296242312) (lf 140752454975524) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 141303419363565) (lf 828760191998033970) (lf 141303419363565) (lf 141303419363565)) (lf 1597560)) (node (node (lf 11476983951) (lf 12885917760) (lf 11476983951) (lf 11476983951)) (node (lf 1777815) (lf 6272631650169745866760) (lf 1777815) (lf 1777815)) (lf 16846315707) (lf 7600815246673852039192))) (node (node (node (lf 1400971) (lf 6715389548831227346974) (lf 1400971) (lf 1400971)) (node (lf 34638710399027) (lf 918836586618650682) (lf 34638710399027) (lf 34638710399027)) (node (lf 7047258181) (lf 747687702123823140) (lf 7047258181) (lf 7047258181)) (lf 3506491)) (node (node (lf 999903581552427150) (lf 123156577386536) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 581699) (lf 112158508515404) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 140749300908074) (lf 15772246187) (lf 15772246187)) (lf 3416479)) (node (node (lf 128104447385737) (lf 7822320301741961707564) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695823) (lf 1044951123436044330) (lf 1695823) (lf 1695823)) (node (lf 111830139851395719213236274) (lf 1153055657374416952) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 107215269593152)) (node (node (lf 16174817457) (lf 139651667968076) (lf 16174817457) (lf 16174817457)) (node (lf 6510288969) (lf 8560054936911655288840) (lf 6510288969) (lf 6510288969)) (lf 141304358985967) (lf 105563317338136))))) (node (node (node (node (node (lf 90119) (lf 123155503644696) (lf 90119) (lf 90119)) (node (lf 1466419) (lf 13825441870) (lf 1466419) (lf 1466419)) (node (lf 8120901657) (lf 1044931879700856840) (lf 8120901657) (lf 8120901657)) (lf 9445881521099197104318)) (node (node (lf 1679499) (lf 8264916051025648255006) (lf 1679499) (lf 1679499)) (node (lf 138001528610995) (lf 927843785873408058) (lf 138001528610995) (lf 138001528610995)) (node (lf 7852564517) (lf 765702100633337892) (lf 7852564517) (lf 7852564517)) (lf 3408193)) (node (node (lf 1843353) (lf 7084369471799921393704) (lf 1843353) (lf 1843353)) (node (lf 46734412161093) (lf 1008919574550937678) (lf 46734412161093) (lf 46734412161093)) (node (lf 68727060930637) (lf 8707691958588081111082) (lf 68727060930637) (lf 68727060930637)) (lf 3408255)) (node (node (lf 6789194545579406164104) (lf 8265060173910305767468) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1071978770998018190) (lf 140752455024682) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 1071964470836232252) (lf 16846315699) (lf 16846315699)) (lf 1080973874818842696))) (node (node (node (lf 2483101701) (lf 7379562404179991855128) (lf 2483101701) (lf 2483101701)) (node (lf 31339772698647) (lf 17046683772) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056403) (lf 8781695088973470040072) (lf 2056403) (lf 2056403)) (lf 3350935)) (node (node (lf 122889) (lf 6863008537417445982238) (lf 122889) (lf 122889)) (node (lf 69823350956091) (lf 8855355995265201438784) (lf 69823350956091) (lf 69823350956091)) (node (lf 6912794663) (lf 8560118002699601379364) (lf 6912794663) (lf 6912794663)) (lf 3408215)) (node (node (lf 10773348923200854310916) (lf 900812292504485928) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 139646433460344) (lf 1630279) (lf 1630279)) (node (lf 8855504637150434525356) (lf 855785096081817656) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 107212987924510)) (node (node (lf 1417261) (lf 105565330604086) (lf 1417261) (lf 1417261)) (node (lf 925793) (lf 127557509644348) (lf 925793) (lf 925793)) (node (lf 8121147495) (lf 1153055658179723332) (lf 8121147495) (lf 8121147495)) (lf 1144030866671910996))) (node (node (node (lf 9597689991) (lf 918817895189413912) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651925158) (lf 918834387595395126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 828740400788733966) (lf 1843297) (lf 1843297)) (lf 3408159)) (node (node (lf 10268893319) (lf 864777998195752990) (lf 10268893319) (lf 10268893319)) (node (lf 12819325111) (lf 1144019866925105216) (lf 12819325111) (lf 12819325111)) (node (lf 108807751456828358694338600) (lf 1153052357497307172) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178857)) (node (node (lf 15503532199) (lf 1144006672785539112) (lf 15503532199) (lf 15503532199)) (node (lf 128106595147973) (lf 950352990869733412) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194319) (lf 1062957276011003972) (lf 16175194319) (lf 16175194319)) (lf 13423108168)) (node (node (lf 11879669927) (lf 131953878499386) (lf 11879669927) (lf 11879669927)) (node (lf 134154714497220) (lf 1062977070374420584) (lf 134154714497220) (lf 134154714497220)) (lf 13872496543862660726840) (lf 7822131139562495524888))) (node (node (node (lf 110512261111943) (lf 83571206193176) (lf 110512261111943) (lf 110512261111943)) (node (lf 106115288719529) (lf 864793391358541882) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892547) (lf 101159096746004) (lf 1892547) (lf 1892547)) (lf 3244331)) (node (node (lf 972878684850667656) (lf 9371954882630858309662) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 175926223011896) (lf 1144024264971583560) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315742795) (lf 1062940778772791334) (lf 7315742795) (lf 7315742795)) (lf 3252619)) (node (node (lf 57728185999369) (lf 8855256905078282829868) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772262603) (lf 1044957720237375526) (lf 15772262603) (lf 15772262603)) (node (lf 141303419347177) (lf 855785088431390776) (lf 141303419347177) (lf 141303419347177)) (lf 1008913531129298998)) (node (node (lf 855780697633505422) (lf 123158724870216) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 2023647) (lf 8560027915313891016712) (lf 2023647) (lf 2023647)) (lf 14020088513050675347516) (lf 94568200896536)))) (node (node (node (node (lf 1138821) (lf 139648178307096) (lf 1138821) (lf 1138821)) (node (lf 102816619585683) (lf 14228062292) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101272265) (lf 7010591485112017682440) (lf 15101272265) (lf 15101272265)) (lf 141304358904001)) (node (node (lf 112161729888388) (lf 100066161770526) (lf 112161729888388) (lf 112161729888388)) (node (lf 137451705688242) (lf 954865383906115642) (lf 137451705688242) (lf 137451705688242)) (node (lf 15638241477) (lf 828759099465728036) (lf 15638241477) (lf 15638241477)) (lf 3547567)) (node (node (lf 319523) (lf 7822257249148155150376) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 1144027563506466894) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68726792233005) (lf 1062942977796046890) (lf 68726792233005) (lf 68726792233005)) (lf 10939990040)) (node (node (lf 8560118009301034123400) (lf 927836089560449068) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6510207049) (lf 122608298623038) (lf 6510207049) (lf 6510207049)) (node (lf 68727329415253) (lf 1071984262045827132) (lf 68727329415253) (lf 68727329415253)) (lf 1144024269602144328))) (node (node (node (lf 4630814725) (lf 864774699392434200) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730989123407855638) (lf 7822257256844736544822) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321741) (lf 1153055654153191432) (lf 6510321741) (lf 6510321741)) (lf 3326217)) (node (node (lf 46730922074131) (lf 9371765731446508404766) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638576148511) (lf 927847084408291392) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638257831) (lf 882795691481989156) (lf 15638257831) (lf 15638257831)) (lf 3391835)) (node (node (lf 1026915284316102818) (lf 8855355982071061905448) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15503794375) (lf 140752454746120) (lf 15503794375) (lf 15503794375)) (node (lf 1957999) (lf 1098979475960266808) (lf 1957999) (lf 1957999)) (lf 1008900880973791267)) (node (node (lf 59927477723173) (lf 116560447045686) (lf 59927477723173) (lf 59927477723173)) (node (lf 1745107) (lf 129757338239036) (lf 1745107) (lf 1745107)) (node (lf 16577880247) (lf 1153055660864077932) (lf 16577880247) (lf 16577880247)) (lf 1144037463741677664))) (node (node (node (lf 10134610055) (lf 927825094444171288) (lf 10134610055) (lf 10134610055)) (node (lf 9076653868811560468630) (lf 8265096208204882935862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 1062927584633257998) (lf 843877) (lf 843877)) (lf 3178789)) (node (node (lf 10671546503) (lf 900806794946347038) (lf 10671546503) (lf 10671546503)) (node (lf 17114325179) (lf 918844283200045128) (lf 17114325179) (lf 17114325179)) (node (lf 132506789388489) (lf 828759099599945766) (lf 132506789388489) (lf 132506789388489)) (lf 3342697)) (node (node (lf 127005875298439) (lf 112161729380396) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595131529) (lf 116009483075620) (lf 128106595131529) (lf 128106595131529)) (node (lf 9372026984762366017742) (lf 1099005864239333480) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 13826023502)) (node (node (lf 12819243175) (lf 109964048269376) (lf 12819243175) (lf 12819243175)) (node (lf 778263) (lf 140753327775852) (lf 778263) (lf 778263)) (lf 8389615731) (lf 9371657641756916432920))) (node (node (node (lf 900803497552822404) (lf 7379454321087469649950) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 864792845495894168) (lf 8855337977568157040698) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1925283) (lf 140750239547412) (lf 1925283) (lf 1925283)) (lf 3162419)) (node (node (lf 1302559) (lf 94569274638376) (lf 1302559) (lf 1302559)) (node (lf 17248559295) (lf 927853681478058060) (lf 17248559295) (lf 17248559295)) (node (lf 16846266603) (lf 96768432242730) (lf 16846266603) (lf 16846266603)) (lf 3449251)) (node (node (lf 101716705222823) (lf 7527109346167288709164) (lf 101716705222823) (lf 101716705222823)) (node (lf 1679437) (lf 116010289283114) (lf 1679437) (lf 1679437)) (node (lf 1153054011731837160) (lf 1071957873766400056) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 918841538850160698)) (node (node (lf 1071961176731336846) (lf 139651399532616) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 2023575) (lf 747672308961034248) (lf 2023575) (lf 2023575)) (lf 2089087) (lf 7527046284777389129752)))) (node (node (node (node (lf 1138823) (lf 8264961083723387158552) (lf 1138823) (lf 1138823)) (node (lf 1089973376620322978) (lf 15033368672) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1007709) (lf 1153022668803866632) (lf 1007709) (lf 1007709)) (lf 141304291655872)) (node (node (lf 5301854223) (lf 112160789856286) (lf 5301854223) (lf 5301854223)) (node (lf 35738222026797) (lf 9371954898024021098554) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906676901) (lf 1044931881579905060) (lf 15906676901) (lf 15906676901)) (lf 3293509)) (node (node (lf 1368227) (lf 7527136365566029725736) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 116556555026516) (lf 125908377215173) (lf 125908377215173)) (node (lf 132507057873069) (lf 1153025969620500522) (lf 132507057873069) (lf 132507057873069)) (lf 774706000279396382)) (node (node (lf 10994736873683535806474) (lf 954857687324721196) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7583932489) (lf 129756533489772) (lf 7583932489) (lf 7583932489)) (node (lf 16443654372) (lf 1099008059235991612) (lf 16443654372) (lf 16443654372)) (lf 112163273277516))) (node (node (node (lf 1351813) (lf 8265042148516679974936) (lf 1351813) (lf 1351813)) (node (lf 101717107957927) (lf 864791192066850870) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369933) (lf 8781388847497343172622) (lf 8389369933) (lf 8389369933)) (lf 3293461)) (node (node (lf 1243039678052057092) (lf 8855274911780210950174) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11732417495893935570974) (lf 954868682440998976) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 9076870068535266164902) (lf 140748494700580) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440993)) (node (node (lf 1368103) (lf 8855364989270316662824) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 950363984509779982) (lf 1646665) (lf 1646665)) (node (lf 140203907735787) (lf 127555160834108) (lf 140203907735787) (lf 140203907735787)) (lf 12214255651)) (node (node (lf 11611234469) (lf 12214829110) (lf 11611234469) (lf 11611234469)) (node (lf 1744981) (lf 17180647484) (lf 1744981) (lf 1744981)) (lf 1144050111280365750) (lf 6198817661073102192664))) (node (node (node (lf 13356032135) (lf 954846691940007960) (lf 13356032135) (lf 13356032135)) (node (lf 66524816023607) (lf 9371954895824997842998) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 8781713106670514438158) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326245)) (node (node (lf 31337759301653) (lf 8265060166213724373022) (lf 31337759301653) (lf 31337759301653)) (node (lf 140200551833759) (lf 9371873840927309676616) (lf 140200551833759) (lf 140200551833759)) (node (lf 1080992019110461640) (lf 1062946280223637542) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309933)) (node (node (lf 22542605918217) (lf 131952938975276) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 1071972720797663268) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211049) (lf 140753327489132) (lf 7584211049) (lf 7584211049)) (lf 15033983072)) (node (node (lf 16040583345) (lf 123158187999296) (lf 16040583345) (lf 16040583345)) (node (lf 1827033) (lf 140753864745076) (lf 1827033) (lf 1827033)) (lf 17114816755) (lf 7084306412609045069848))) (node (node (node (lf 1138699) (lf 756691607138664478) (lf 1138699) (lf 1138699)) (node (lf 864792845495894168) (lf 7600977394952135344186) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1876069) (lf 140753863868436) (lf 1876069) (lf 1876069)) (lf 3424567)) (node (node (lf 10551960982613777399822) (lf 112161460944936) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17248559281) (lf 1008918475039309900) (lf 17248559281) (lf 17248559281)) (node (lf 16040943819) (lf 1062946280492073002) (lf 16040943819) (lf 16040943819)) (lf 3219847)) (node (node (lf 97318121808009) (lf 8855274919476792344620) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906480331) (lf 116009885728810) (lf 15906480331) (lf 15906480331)) (node (lf 1153054011597586608) (lf 1153049060304551992) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 954870336271843392)) (node (node (lf 16174686381) (lf 131955086458956) (lf 16174686381) (lf 16174686381)) (node (lf 5973385289) (lf 792727002032717832) (lf 5973385289) (lf 5973385289)) (lf 14093884494345342271550) (lf 9371720692151699734552)))) (node (node (node (node (lf 1335435) (lf 7527109335172172431384) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 16107143280) (lf 1499191) (lf 1499191)) (node (lf 104576584825608356753915930) (lf 1062924286098374664) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162371)) (node (node (lf 10671480967) (lf 131951999451166) (lf 10671480967) (lf 10671480967)) (node (lf 1423172670715281452) (lf 900825486644019264) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 7449944167) (lf 140749300858916) (lf 7449944167) (lf 7449944167)) (lf 3342667)) (node (node (lf 10773096719422698307588) (lf 9371810772940340330536) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7822338331541218279556) (lf 123153624793184) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507057627309) (lf 8781713122063677227050) (lf 132507057627309) (lf 132507057627309)) (lf 10603749406)) (node (node (lf 129205167038635) (lf 1080958476622889004) (lf 129205167038635) (lf 129205167038635)) (node (lf 925773) (lf 116010825252920) (lf 925773) (lf 925773)) (node (lf 16443539668) (lf 1153029269497610302) (lf 16443539668) (lf 16443539668)) (lf 1008922877850550356))) (node (node (node (lf 2617319431) (lf 7600977376260437671960) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669479) (lf 900819989354315830) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843423) (lf 828759097989333006) (lf 1843423) (lf 1843423)) (lf 3424537)) (node (node (lf 3691192343) (lf 7527136360068471586846) (lf 3691192343) (lf 3691192343)) (node (lf 12953575607) (lf 1080969472007602240) (lf 12953575607) (lf 12953575607)) (node (lf 62129453998121) (lf 8781695104366632828964) (lf 62129453998121) (lf 62129453998121)) (lf 3162467)) (node (node (lf 88859811120682653817520134) (lf 1008898683561574440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028805) (lf 14161412116) (lf 7047028805) (lf 7047028805)) (node (lf 132507192058063) (lf 17181311036) (lf 132507192058063) (lf 132507192058063)) (lf 12483584058)) (node (node (lf 130304007577765) (lf 112162668904506) (lf 130304007577765) (lf 130304007577765)) (node (lf 134704738771141) (lf 140751649882174) (lf 134704738771141) (lf 134704738771141)) (lf 13872496543863466164312) (lf 7084261376612771282968))) (node (node (node (lf 4899151881) (lf 1008889887736987672) (lf 4899151881) (lf 4899151881)) (node (lf 35737953443865) (lf 7600923351756606799930) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876163) (lf 93462515236884) (lf 1876163) (lf 1876163)) (lf 3309863)) (node (node (lf 12416393367) (lf 927828392979054622) (lf 12416393367) (lf 12416393367)) (node (lf 35738356260921) (lf 1008916276016054344) (lf 35738356260921) (lf 35738356260921)) (node (lf 1080992019110232232) (lf 8707691956389057855526) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3244399)) (node (node (lf 57727112241161) (lf 7379517379178834346028) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 950352991003951142) (lf 1663051) (lf 1663051)) (node (lf 132507192107185) (lf 1062947375842558002) (lf 132507192107185) (lf 132507192107185)) (lf 1335420)) (node (node (lf 16040419495) (lf 139650862661696) (lf 16040419495) (lf 16040419495)) (node (lf 1728711) (lf 792723703497785352) (lf 1728711) (lf 1728711)) (lf 16846250171) (lf 7822176175558769311768))) (node (node (node (lf 1663115) (lf 6862963501421172195358) (lf 1663115) (lf 1663115)) (node (lf 34638710399019) (lf 918836586887086138) (lf 34638710399019) (lf 34638710399019)) (node (lf 7047258149) (lf 8560036937906308562980) (lf 7047258149) (lf 7047258149)) (lf 3244349)) (node (node (lf 1302681) (lf 131952670539816) (lf 1302681) (lf 1302681)) (node (lf 1614019) (lf 954876378753957966) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 8707664936990316838954) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473789)) (node (node (lf 101716705222793) (lf 8265042159511796252716) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449731087) (lf 1062965521945559082) (lf 7449731087) (lf 7449731087)) (node (lf 16577896691) (lf 1062953972912341052) (lf 16577896691) (lf 16577896691)) (lf 107215269625920)) (node (node (lf 132503030833321) (lf 116562057658446) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120967257) (lf 8707628889501600137224) (lf 8120967257) (lf 8120967257)) (lf 141304358985919) (lf 109961363914776))))) (node (node (node (node (node (lf 155655) (lf 131951596797976) (lf 155655) (lf 155655)) (node (lf 11289668611578869858322) (lf 139651802185806) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 15101272277) (lf 1062946278210371592) (lf 15101272277) (lf 15101272277)) (lf 9445881518900173848766)) (node (node (lf 1417349) (lf 774706005379743774) (lf 1417349) (lf 1417349)) (node (lf 138001528610987) (lf 927843786141843514) (lf 138001528610987) (lf 138001528610987)) (node (lf 6778560549) (lf 8560054952304818077732) (lf 6778560549) (lf 6778560549)) (lf 3440961)) (node (node (lf 1843393) (lf 8264961092519480180776) (lf 1843393) (lf 1843393)) (node (lf 46734412128261) (lf 1080977168320561230) (lf 46734412128261) (lf 46734412128261)) (node (lf 68727060930605) (lf 1153022671085568042) (lf 68727060930605) (lf 68727060930605)) (lf 3441023)) (node (node (lf 8560118009301034123428) (lf 918828890305691692) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8781650092016033906830) (lf 116010826203192) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 1098986069003108412) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 109964249989192))) (node (node (node (lf 4630585349) (lf 7527136356769936703512) (lf 4630585349) (lf 4630585349)) (node (lf 34638307680295) (lf 7084387493895012302902) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056395) (lf 1153049057083326472) (lf 2056395) (lf 2056395)) (lf 3547567)) (node (node (lf 3422724115) (lf 7084369466302363254814) (lf 3422724115) (lf 3422724115)) (node (lf 35738356211743) (lf 918839885153534016) (lf 35738356211743) (lf 35738356211743)) (node (lf 16040927463) (lf 8707691955289546227748) (lf 16040927463) (lf 16040927463)) (lf 3424599)) (node (node (lf 95119098552453) (lf 900812292772921384) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302198343) (lf 950352988990685192) (lf 5302198343) (lf 5302198343)) (node (lf 1080994218401956012) (lf 1044936280431722552) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 900827139132686376)) (node (node (lf 33538124898341) (lf 109963377180726) (lf 33538124898341) (lf 33538124898341)) (node (lf 12396716473472877428808) (lf 129749620514876) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 8121147447) (lf 1153051262549065832) (lf 8121147447) (lf 8121147447)) (lf 1080987068958376032))) (node (node (node (lf 10134560903) (lf 7822347312344609701912) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651925142) (lf 8855364996966898057270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457348696) (lf 7010591488410552565774) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3440927)) (node (node (lf 12282175639) (lf 9371810767442782191646) (lf 12282175639) (lf 12282175639)) (node (lf 105015911309471) (lf 7600977402648716738632) (lf 105015911309471) (lf 105015911309471)) (node (lf 132506789404873) (lf 1153055656032239652) (lf 132506789404873) (lf 132506789404873)) (lf 3211625)) (node (node (lf 127005875314855) (lf 100067101294636) (lf 127005875314855) (lf 127005875314855)) (node (lf 110514274869385) (lf 116010289233956) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718443) (lf 140750643134532) (lf 17114718443) (lf 17114718443)) (lf 13423370312)) (node (node (lf 12819243179) (lf 12483231802) (lf 12819243179) (lf 12819243179)) (node (lf 974937) (lf 1099005866588143720) (lf 974937) (lf 974937)) (lf 13872496542763149099064) (lf 8264852997332330070040))) (node (node (node (lf 110512261111941) (lf 1143997876692516888) (lf 110512261111941) (lf 110512261111941)) (node (lf 106115288719513) (lf 9371810782835944980538) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892515) (lf 107756703416340) (lf 1892515) (lf 1892515)) (lf 3326251)) (node (node (lf 2080595987) (lf 1080950780309930014) (lf 2080595987) (lf 2080595987)) (node (lf 106115691389105) (lf 1144024264971616328) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315742763) (lf 140748628918310) (lf 7315742763) (lf 7315742763)) (lf 3375481)) (node (node (lf 97318121824421) (lf 819749698234925100) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772278987) (lf 1062965521677123622) (lf 15772278987) (lf 15772278987)) (node (lf 132507057856689) (lf 882806686598266936) (lf 132507057856689) (lf 132507057856689)) (lf 100066497888310)) (node (node (lf 1071961176731369638) (lf 131954818023496) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1826967) (lf 8707601867903835865096) (lf 1826967) (lf 1826967)) (lf 14020088513050675216444) (lf 6715389545532692463640)))) (node (node (node (node (lf 1204357) (lf 7084369463003828371480) (lf 1204357) (lf 1204357)) (node (lf 133603213631667) (lf 14228095060) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101272217) (lf 8560117987306438590472) (lf 15101272217) (lf 15101272217)) (lf 141303419248833)) (node (node (lf 1171471) (lf 102265185058846) (lf 1171471) (lf 1171471)) (node (lf 137451705688234) (lf 8855446063959214129210) (lf 137451705688234) (lf 137451705688234)) (node (lf 15638241445) (lf 96768029589540) (lf 15638241445) (lf 15638241445)) (lf 3178821)) (node (node (lf 352291) (lf 8264979106917989695528) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 1144027563506499662) (lf 117111747322053) (lf 117111747322053)) (node (lf 110016824881924623630630988) (lf 1071950177185005610) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 918841536568459288)) (node (node (lf 8560118009301034107016) (lf 9371873825534146887724) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 647241) (lf 116011631509572) (lf 647241) (lf 647241)) (node (lf 68727597867109) (lf 1099005860212703292) (lf 68727597867109) (lf 68727597867109)) (lf 1008918479804039244))) (node (node (node (lf 1122437) (lf 9371810764144247308312) (lf 1122437) (lf 1122437)) (node (lf 93696104703966975552176150) (lf 8264979114614571089974) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8389402717) (lf 6272631653468280750094) (lf 8389402717) (lf 8389402717)) (lf 3293455)) (node (node (lf 46730922074117) (lf 7084387480700872769566) (lf 46730922074117) (lf 46730922074117)) (node (lf 69823216705591) (lf 927847084676726848) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040911047) (lf 1044925280483246116) (lf 16040911047) (lf 16040911047)) (lf 3318163)) (node (node (lf 8412490009117514285188) (lf 918826691014000680) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512007) (lf 950349690858405902) (lf 13490512007) (lf 13490512007)) (node (lf 69826572574799) (lf 140749837828152) (lf 69826572574799) (lf 69826572574799)) (lf 1008900880973979692)) (node (node (lf 1351139265865949226) (lf 123157516910646) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1728707) (lf 134154579509308) (lf 1728707) (lf 1728707)) (lf 17114783975) (lf 131954482544752))) (node (node (node (lf 11208351879) (lf 9371873814539030609944) (lf 11208351879) (lf 11208351879)) (node (lf 1515577) (lf 8855392018564662329398) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 1071934784022216718) (lf 876645) (lf 876645)) (lf 3195173)) (node (node (lf 12282224791) (lf 900806795214782494) (lf 12282224791) (lf 12282224791)) (node (lf 140200551866527) (lf 918844283468480584) (lf 140200551866527) (lf 140200551866527)) (node (lf 132506789388457) (lf 96768163807270) (lf 132506789388457) (lf 132506789388457)) (lf 3178861)) (node (node (lf 8486322021408760414342) (lf 113261241024556) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668906121) (lf 950363985986175012) (lf 128107668906121) (lf 128107668906121)) (node (lf 1974385) (lf 140753059053672) (lf 1974385) (lf 1974385)) (lf 14228676692)) (node (node (lf 11879637135) (lf 112163071557696) (lf 11879637135) (lf 11879637135)) (node (lf 974871) (lf 140753327874156) (lf 974871) (lf 974871)) (lf 8389615723) (lf 92369177608216))) (node (node (node (lf 900812293645844612) (lf 7527028273677414498334) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105565532897448) (lf 900822188109135930) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990851) (lf 140753058463764) (lf 1990851) (lf 1990851)) (lf 3195187)) (node (node (lf 34636696838159) (lf 100066832859176) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953526449) (lf 9371873843126332932172) (lf 12953526449) (lf 12953526449)) (node (lf 15906726091) (lf 855780697632653354) (lf 15906726091) (lf 15906726091)) (lf 3506553)) (node (node (lf 97318121824393) (lf 7600896322462261133356) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551710789) (lf 122607359049770) (lf 59928551710789) (lf 59928551710789)) (node (lf 1085498367919587504) (lf 1098979471933276216) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1080971125435793466)) (node (node (lf 1071961176328683662) (lf 113263388508236) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 9076798002143725928598) (lf 8560036922513145774088) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 14093884496544902529118) (lf 7822194189957278826520)))) (node (node (node (node (lf 1204359) (lf 819738703118647320) (lf 1204359) (lf 1204359)) (node (lf 1089971177395601554) (lf 15033401440) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 761883) (lf 855758700152324104) (lf 761883) (lf 761883)) (lf 1157564758318907584)) (node (node (lf 9961593097067773902854) (lf 113260301500446) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 68723839311931) (lf 9372026955618059157562) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547845) (lf 1062946280089419812) (lf 16443547845) (lf 16443547845)) (lf 3342661)) (node (node (lf 1400995) (lf 7600923341861002149928) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 1144030862041382996) (lf 117111478853765) (lf 117111478853765)) (node (lf 130307900154029) (lf 8560172049193664806954) (lf 130307900154029) (lf 130307900154029)) (lf 774706001822973982)) (node (node (lf 10994736881380117200906) (lf 8855446056262632734764) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 630857) (lf 129757338796140) (lf 630857) (lf 630857)) (node (lf 16443654356) (lf 140753326932028) (lf 16443654356) (lf 16443654356)) (lf 1144026468625399884))) (node (node (node (lf 1613957) (lf 8855337958876459368472) (lf 1613957) (lf 1613957)) (node (lf 135802102669491) (lf 9371810780636921724982) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 747675607495917582) (lf 794719) (lf 794719)) (lf 3326229)) (node (node (lf 1243039678253408260) (lf 837756400431480862) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 106115691405495) (lf 1008911877701107776) (lf 106115691405495) (lf 106115691405495)) (node (lf 1908841) (lf 8560172045895129923620) (lf 1908841) (lf 1908841)) (lf 3490145)) (node (node (lf 10846928731713944436742) (lf 927833890268758056) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 4899528773) (lf 1062965520066510862) (lf 4899528773) (lf 4899528773)) (node (lf 132507192090831) (lf 129754184122428) (lf 132507192090831) (lf 132507192090831)) (lf 12215148598)) (node (node (lf 130303739125925) (lf 139650191573046) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135043605) (lf 17181696060) (lf 64327135043605) (lf 64327135043605)) (lf 66528440295481) (lf 6346391613663047041048))) (node (node (node (lf 7305658333200028598407) (lf 9371900836136794882072) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339772715033) (lf 100063880609846) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892581) (lf 1153051256509267982) (lf 1892581) (lf 1892581)) (lf 3162407)) (node (node (lf 31337759285257) (lf 918821193724297246) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325151) (lf 954873080219074632) (lf 17114325151) (lf 17114325151)) (node (lf 1080992019110461608) (lf 140749300875302) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3342701)) (node (node (lf 57727112241189) (lf 11543707692) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 1098994318561935396) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584194665) (lf 140753461706862) (lf 7584194665) (lf 7584194665)) (lf 16107724912)) (node (node (lf 16040468623) (lf 131954281152576) (lf 16040468623) (lf 16040468623)) (node (lf 1777863) (lf 639585917903945736) (lf 1777863) (lf 1777863)) (lf 17114816747) (lf 7379454317788934766616))) (node (node (node (lf 2885804043) (lf 9371702681051725103134) (lf 2885804043) (lf 2885804043)) (node (lf 105565532782744) (lf 8265060181606887161914) (lf 105565532782744) (lf 105565532782744)) (node (lf 7315726437) (lf 792724804888477732) (lf 7315726437) (lf 7315726437)) (lf 3506487)) (node (node (lf 10551960982613777367054) (lf 113260972589096) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1153027620231119024) (lf 9371954907919625748556) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040943787) (lf 1071953479746830378) (lf 16040943787) (lf 16040943787)) (lf 3375485)) (node (node (lf 128104984289445) (lf 9371783753541599313964) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906480325) (lf 950363986388828202) (lf 15906480325) (lf 15906480325)) (node (lf 1990771) (lf 9003074058645175894072) (lf 1990771) (lf 1990771)) (lf 1008913531800387648)) (node (node (lf 12953460905) (lf 13691191372) (lf 12953460905) (lf 12953460905)) (node (lf 8120901717) (lf 765686707470549000) (lf 8120901717) (lf 8120901717)) (lf 115457101795695841518534718) (lf 100065759117336)))) (node (node (node (node (lf 1597579) (lf 8264979098121896673304) (lf 1597579) (lf 1597579)) (node (lf 34638441930803) (lf 139654083887216) (lf 34638441930803) (lf 34638441930803)) (node (lf 1827019) (lf 1071931485487333384) (lf 1827019) (lf 1827019)) (lf 3252619)) (node (node (lf 13892706439) (lf 10604183582) (lf 13892706439) (lf 13892706439)) (node (lf 1564735) (lf 900825486912454720) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 801730897652367396) (lf 7047274567) (lf 7047274567)) (lf 3211601)) (node (node (lf 10773348923201055662114) (lf 7527172394363048755240) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8412634141899923931268) (lf 1144037459111116896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497500845) (lf 1153051258388316202) (lf 130307497500845) (lf 130307497500845)) (lf 13087522846)) (node (node (lf 12550758539) (lf 1080958476891324460) (lf 12550758539) (lf 12550758539)) (node (lf 7584096329) (lf 1044957721445335096) (lf 7584096329) (lf 7584096329)) (node (lf 2023543) (lf 1153051259730493502) (lf 2023543) (lf 2023543)) (lf 1080980471888609364))) (node (node (node (lf 4764803079) (lf 8265060162915189489688) (lf 4764803079) (lf 4764803079)) (node (lf 105015642841255) (lf 7600977392753112088630) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827023) (lf 96766553194510) (lf 1827023) (lf 1827023)) (lf 3490073)) (node (node (lf 2080563219) (lf 7600923336363444011038) (lf 2080563219) (lf 2080563219)) (node (lf 140200686117047) (lf 9372026958916594040896) (lf 140200686117047) (lf 140200686117047)) (node (lf 66527500509225) (lf 1153049058962374692) (lf 66527500509225) (lf 66527500509225)) (lf 3195235)) (node (node (lf 10847144912192639614982) (lf 1008898683830009896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4899512329) (lf 14160461844) (lf 4899512329) (lf 4899512329)) (node (lf 16175194343) (lf 1062953977476120638) (lf 16175194343) (lf 16175194343)) (lf 13087752250)) (node (node (lf 15906250925) (lf 113262180548666) (lf 15906250925) (lf 15906250925)) (node (lf 1098997070630109380) (lf 1062965523690389572) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 13872496543863466164280) (lf 7379409281792660979736))) (node (node (node (lf 4899282953) (lf 9371954879332323426328) (lf 4899282953) (lf 4899282953)) (node (lf 66524816023593) (lf 8265006138411358617658) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876131) (lf 11811651604) (lf 1876131) (lf 1876131)) (lf 3326247)) (node (node (lf 101715094462601) (lf 9371873817837565493278) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441187619047702584) (lf 1080973869785677896) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1080992018976014504) (lf 1153022670817132582) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3342703)) (node (node (lf 31338833158153) (lf 7600878308063751618604) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302214667) (lf 1004403883113906214) (lf 5302214667) (lf 5302214667)) (node (lf 141303419363561) (lf 8707718984583891894322) (lf 141303419363561) (lf 141303419363561)) (lf 1597564)) (node (node (lf 12819193999) (lf 112163608428616) (lf 12819193999) (lf 12819193999)) (node (lf 2023635) (lf 6789140484234552836104) (lf 2023635) (lf 2023635)) (lf 1144052310303654074) (lf 8264898033328603856920))) (node (node (node (lf 11476787339) (lf 7379472335485979164702) (lf 11476787339) (lf 11476787339)) (node (lf 33539064487979) (lf 9371864826031473524794) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 1153012775078117412) (lf 7315693637) (lf 7315693637)) (lf 3326271)) (node (node (lf 1581215) (lf 11275272232) (lf 1581215) (lf 1581215)) (node (lf 1630403) (lf 954876379022393422) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 1153019372550635562) (lf 1941613) (lf 1941613)) (lf 3506557)) (node (node (lf 128105521225897) (lf 900814491527741484) (lf 128105521225897) (lf 128105521225897)) (node (lf 1071978770998051014) (lf 1071972721200316458) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846332147) (lf 140750239547452) (lf 16846332147) (lf 16846332147)) (lf 1144021520621748288)) (node (node (lf 132504104607917) (lf 123159127523406) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510288921) (lf 828759097586679816) (lf 6510288921) (lf 6510288921)) (lf 140204578889919) (lf 112160387203096))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10201530392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11289920813158002606098) (lf 123159530176596) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14564368585) (lf 140749300629512) (lf 14564368585) (lf 14564368585)) (lf 9408965512754617893054)) (node (node (lf 1679493) (lf 774706005648179230) (lf 1679493) (lf 1679493)) (node (lf 138001260109995) (lf 9371873833230728282170) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906709733) (lf 8781415881189735350308) (lf 15906709733) (lf 15906709733)) (lf 3506497)) (node (node (lf 123158188507288) (lf 819747499211669544) (lf 123158188507288) (lf 123158188507288)) (node (lf 97926681079912863791333380) (lf 1080977168588996686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129722466349) (lf 882798990016872490) (lf 62129722466349) (lf 62129722466349)) (lf 3506559)) (node (node (lf 8560081976655523119240) (lf 8265069181109560524844) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6510207053) (lf 14161412156) (lf 6510207053) (lf 6510207053)) (node (lf 2007157) (lf 140750642249788) (lf 2007157) (lf 2007157)) (lf 109964250021960))) (node (node (node (lf 2483200005) (lf 7600923333064909127704) (lf 2483200005) (lf 2483200005)) (node (lf 34638307581975) (lf 7379535399074901999670) (lf 34638307581975) (lf 34638307581975)) (node (lf 137453853360330) (lf 8781713103371979554824) (lf 137453853360330) (lf 137453853360330)) (lf 3178761)) (node (node (lf 12013723795) (lf 8264961087021922041886) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956087) (lf 9371864829330008408128) (lf 69823350956087) (lf 69823350956087)) (node (lf 16577798375) (lf 9002839860469435924516) (lf 16577798375) (lf 16577798375)) (lf 3490135)) (node (node (lf 125905692598437) (lf 9371846801737359360040) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 116007604027400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1067481769849749676) (lf 1062950678941237304) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1008913530189774888)) (node (node (lf 59926403964965) (lf 112162400469046) (lf 59926403964965) (lf 59926403964965)) (node (lf 696403) (lf 129756532932668) (lf 696403) (lf 696403)) (node (lf 8523800631) (lf 1153055660595642472) (lf 8523800631) (lf 8523800631)) (lf 123158389522528))) (node (node (node (lf 11208302727) (lf 8855364980474223640600) (lf 11208302727) (lf 11208302727)) (node (lf 9076626847213796245654) (lf 927841586850152502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17248821465) (lf 9002839848374808018958) (lf 17248821465) (lf 17248821465)) (lf 3490079)) (node (node (lf 10671546515) (lf 7527172388865490616350) (lf 10671546515) (lf 10671546515)) (node (lf 140200551866551) (lf 8265060189303468556360) (lf 140200551866551) (lf 140200551866551)) (node (lf 132506789404841) (lf 792727004045983782) (lf 132506789404841) (lf 132506789404841)) (lf 3228009)) (node (node (lf 12282290311) (lf 102266124582956) (lf 12282290311) (lf 12282290311)) (node (lf 128106595147913) (lf 122607359000612) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114718439) (lf 1062977067220303976) (lf 17114718439) (lf 17114718439)) (lf 13691805772)) (node (node (lf 11879669903) (lf 12483264570) (lf 11879669903) (lf 11879669903)) (node (lf 729111) (lf 1099008065611399276) (lf 729111) (lf 729111)) (lf 2056315) (lf 711652312061558808))) (node (node (node (lf 110512261243017) (lf 92369580261406) (lf 110512261243017) (lf 110512261243017)) (node (lf 101717107875993) (lf 7527172404258653405242) (lf 101717107875993) (lf 101717107875993)) (node (lf 1990891) (lf 129749620326420) (lf 1990891) (lf 1990891)) (lf 3391789)) (node (node (lf 2080595979) (lf 9372026940224896368670) (lf 2080595979) (lf 2080595979)) (node (lf 12953575609) (lf 8265069198701746569292) (lf 12953575609) (lf 12953575609)) (node (lf 7449960491) (lf 1153051258119880742) (lf 7449960491) (lf 7449960491)) (lf 3408249)) (node (node (lf 92919941079177) (lf 9371765739143089799212) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893197963) (lf 1098994318696153126) (lf 13893197963) (lf 13893197963)) (node (lf 141303419347121) (lf 1044936275599523896) (lf 141303419347121) (lf 141303419347121)) (lf 107214598537270)) (node (node (lf 1071953479747289230) (lf 13422755912) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 2023623) (lf 1153011673687425032) (lf 2023623) (lf 2023623)) (lf 14020088513050138345532) (lf 6862963498122637312024)))) (node (node (node (node (lf 1335429) (lf 7527091320773662916632) (lf 1335429) (lf 1335429)) (node (lf 133602945163411) (lf 139652204838996) (lf 133602945163411) (lf 133602945163411)) (node (lf 14564270233) (lf 8707691939896383438856) (lf 14564270233) (lf 14564270233)) (lf 141304291786976)) (node (node (lf 2080497675) (lf 105563719991326) (lf 2080497675) (lf 2080497675)) (node (lf 137451504287914) (lf 1008908579166224442) (lf 137451504287914) (lf 137451504287914)) (node (lf 16443613413) (lf 855780697230000164) (lf 16443613413) (lf 16443613413)) (lf 3195205)) (node (node (lf 417827) (lf 9371783751342576058408) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 1008922872817385556) (lf 125907840344261) (lf 125907840344261)) (node (lf 110016382146554406048989228) (lf 140748897353770) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 107212585271320)) (node (node (lf 1400875) (lf 8265096202707324796972) (lf 1400875) (lf 1400875)) (node (lf 794703) (lf 127557510234216) (lf 794703) (lf 794703)) (node (lf 68727597867093) (lf 140753058463804) (lf 68727597867093) (lf 68727597867093)) (lf 1080976073842098252))) (node (node (node (lf 11074084997) (lf 7527172385566955733016) (lf 11074084997) (lf 11074084997)) (node (lf 93696104730989123407757334) (lf 9371783759039157452854) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820749) (lf 738668408241160206) (lf 6241820749) (lf 6241820749)) (lf 3178773)) (node (node (lf 1243006692703223812) (lf 7379535385880762466334) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 69823216705567) (lf 9371873836529263165504) (lf 69823216705567) (lf 69823216705567)) (node (lf 16577781927) (lf 1062939679261163556) (lf 16577781927) (lf 16577781927)) (lf 3375457)) (node (node (lf 1026913085091496068) (lf 918826691282436136) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15503843527) (lf 950352989393338382) (lf 15503843527) (lf 15503843527)) (node (lf 69826438324303) (lf 104465416306748) (lf 69826438324303) (lf 69826438324303)) (lf 1144008871808172067)) (node (node (lf 97318390292645) (lf 131953610063926) (lf 97318390292645) (lf 97318390292645)) (node (lf 1990867) (lf 17180549180) (lf 1990867) (lf 1990867)) (lf 17114783927) (lf 131954482577520))) (node (node (node (lf 13355835527) (lf 8265096191712208519192) (lf 13355835527) (lf 13355835527)) (node (lf 35737953558569) (lf 1008906380142968886) (lf 35737953558569) (lf 35737953558569)) (node (lf 876647) (lf 140747018305550) (lf 876647) (lf 876647)) (lf 3227941)) (node (node (lf 12282159239) (lf 9371846796239801221150) (lf 12282159239) (lf 12282159239)) (node (lf 12819292319) (lf 8855365006862502707272) (lf 12819292319) (lf 12819292319)) (node (lf 128108474212521) (lf 882802295128490022) (lf 128108474212521) (lf 128108474212521)) (lf 3195245)) (node (node (lf 1384489) (lf 116559775957036) (lf 1384489) (lf 1384489)) (node (lf 1044953874296258756) (lf 1044957720103157796) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129856946281) (lf 1071986465498316908) (lf 62129856946281) (lf 62129856946281)) (lf 15033172003)) (node (node (lf 16040468647) (lf 113262583201856) (lf 16040468647) (lf 16040468647)) (node (lf 103367511432038938879508502) (lf 140753462091886) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8389615675) (lf 6715371531134182948888))) (node (node (node (lf 900812294652502150) (lf 7600815249972386922526) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 105565532897432) (lf 900822188377571386) (lf 105565532897432) (lf 105565532897432)) (node (lf 1597603) (lf 140753326931988) (lf 1597603) (lf 1597603)) (lf 3309875)) (node (node (lf 10551960965571011592206) (lf 102265856147496) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197695665) (lf 8855446073854818779212) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906726059) (lf 882802295396925482) (lf 15906726059) (lf 15906726059)) (lf 3539321)) (node (node (lf 128104984289447) (lf 7822257251347178405932) (lf 128104984289447) (lf 128104984289447)) (node (lf 7315497029) (lf 950357389318963242) (lf 7315497029) (lf 7315497029)) (node (lf 1153054011731837104) (lf 140749836877880) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 900827140743299136)) (node (node (lf 11879686313) (lf 116561923440716) (lf 11879686313) (lf 11879686313)) (node (lf 1777753) (lf 8707610875103090622472) (lf 1777753) (lf 1777753)) (lf 14093884496544902398014) (lf 8264916047727113371672)))) (node (node (node (node (lf 1597575) (lf 7084387477402337886232) (lf 1597575) (lf 1597575)) (node (lf 1089973376418857106) (lf 139653010145376) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 679963) (lf 882780298319200264) (lf 679963) (lf 679963)) (lf 1157564758318907584)) (node (node (lf 10671480971) (lf 116558836432926) (lf 10671480971) (lf 10671480971)) (node (lf 68723570860077) (lf 1144016568390221882) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443547813) (lf 1071953479344177188) (lf 16443547813) (lf 16443547813)) (lf 3211591)) (node (node (lf 1466531) (lf 8265006128515753967656) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 1080987063925211232) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507057823949) (lf 8707908131370195288106) (lf 132507057823949) (lf 132507057823949)) (lf 10603487262)) (node (node (lf 12550774955) (lf 1008900882584829996) (lf 12550774955) (lf 12550774955)) (node (lf 7584096333) (lf 134154580000884) (lf 7584096333) (lf 7584096333)) (node (lf 134706416615636) (lf 140753461166140) (lf 134706416615636) (lf 134706416615636)) (lf 113260637388878))) (node (node (node (lf 13221798021) (lf 900803496411463704) (lf 13221798021) (lf 13221798021)) (node (lf 135802505339063) (lf 7822320307239519846454) (lf 135802505339063) (lf 135802505339063)) (node (lf 1040479) (lf 765690006005432334) (lf 1040479) (lf 1040479)) (lf 3375385)) (node (node (lf 1237015) (lf 9371783745845017919518) (lf 1237015) (lf 1237015)) (node (lf 12953575611) (lf 9371954901322555981888) (lf 12953575611) (lf 12953575611)) (node (lf 66528037642313) (lf 1153029267752779812) (lf 66528037642313) (lf 66528037642313)) (lf 3514795)) (node (node (lf 10847144912192706764834) (lf 927833890537193512) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729259987013) (lf 140752454795278) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194347) (lf 130853695766588) (lf 16175194347) (lf 16175194347)) (lf 12214362166)) (node (node (lf 15906218155) (lf 105565599039546) (lf 15906218155) (lf 15906218155)) (node (lf 102762974726248130400632900) (lf 1044951124778221630) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 66528306077753) (lf 86871619387416))) (node (node (node (lf 1122313) (lf 8855446045267516456984) (lf 1122313) (lf 1122313)) (node (lf 66524279136297) (lf 7379562422871689527354) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925349) (lf 1153055654555844622) (lf 1925349) (lf 1925349)) (lf 3211559)) (node (node (lf 10330573028832560988180) (lf 7822347315643144585246) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9371810785588751548574) (lf 954873080487510088) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 8855486620552901755048) (lf 828753594928267302) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162479)) (node (node (lf 31338833174537) (lf 11543740460) (lf 31338833174537) (lf 31338833174537)) (node (lf 1044953874296258696) (lf 140751649669156) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507192107241) (lf 140753864360052) (lf 132507192107241) (lf 132507192107241)) (lf 1335416)) (node (node (lf 12819194023) (lf 12885884992) (lf 12819194023) (lf 12819194023)) (node (lf 2023641) (lf 6125057697579801018376) (lf 2023641) (lf 2023641)) (lf 17114816699) (lf 7527028270378879615000))) (node (node (node (lf 1171595) (lf 94568603549726) (lf 1171595) (lf 1171595)) (node (lf 1531963) (lf 8855355991966666555450) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 6789149506826970382372) (lf 7852597349) (lf 7852597349)) (lf 3391803)) (node (node (lf 12819095695) (lf 116559507521576) (lf 12819095695) (lf 12819095695)) (node (lf 565315) (lf 1080976069077368908) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 1098975077511102506) (lf 16846250155) (lf 16846250155)) (lf 3391869)) (node (node (lf 128105521160357) (lf 7527172396562072010796) (lf 128105521160357) (lf 128105521160357)) (node (lf 129756131049668) (lf 950367284923760682) (lf 129756131049668) (lf 129756131049668)) (node (lf 7852679219) (lf 1153051259327840312) (lf 7852679219) (lf 7852679219)) (lf 1080971125838446656)) (node (node (lf 16174686377) (lf 13691224140) (lf 16174686377) (lf 16174686377)) (node (lf 5973385241) (lf 7231889363602151653384) (lf 5973385241) (lf 5973385241)) (lf 141304358985975) (lf 102264782405656)))) (node (node (node (node (lf 7158066364012550996100) (lf 837753101628162072) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339772796967) (lf 1015928) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056415) (lf 140746615652360) (lf 2056415) (lf 2056415)) (lf 3318163)) (node (node (lf 13892837519) (lf 10604216350) (lf 13892837519) (lf 13892837519)) (node (lf 35738356244535) (lf 7600977398250670227520) (lf 35738356244535) (lf 35738356244535)) (node (lf 7047274535) (lf 828752495416639524) (lf 7047274535) (lf 7047274535)) (lf 3391829)) (node (node (lf 88255274378863047984037892) (lf 7822320299542938452008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 1144037459111149664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1080994218402152652) (lf 1153055656434892842) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 1008913529518686238)) (node (node (lf 15772115115) (lf 9372026947921477763116) (lf 15772115115) (lf 15772115115)) (node (lf 794697) (lf 1062965522885083192) (lf 794697) (lf 794697)) (node (lf 8121147507) (lf 1153055657777070142) (lf 8121147507) (lf 8121147507)) (lf 116559172272212))) (node (node (node (lf 2617368583) (lf 8855355973274968883224) (lf 2617368583) (lf 2617368583)) (node (lf 100617327796375) (lf 8265060179407863906358) (lf 100617327796375) (lf 100617327796375)) (node (lf 2089183) (lf 1062946278613024782) (lf 2089183) (lf 2089183)) (lf 3522841)) (node (node (lf 3691241495) (lf 8855301933377975222302) (lf 3691241495) (lf 3691241495)) (node (lf 12953575583) (lf 105561438748736) (lf 12953575583) (lf 12953575583)) (node (lf 108807751488355205487820840) (lf 8781713118765142343716) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309923)) (node (node (lf 12282306727) (lf 1080956277868068904) (lf 12282306727) (lf 12282306727)) (node (lf 57729259970569) (lf 129756532932628) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203907735759) (lf 140750240481342) (lf 140203907735759) (lf 140203907735759)) (lf 12886237248)) (node (node (lf 15906218149) (lf 116560715481146) (lf 15906218149) (lf 15906218149)) (node (lf 118761551708356) (lf 1099000917779185732) (lf 118761551708356) (lf 118761551708356)) (lf 13872496543863466033208) (lf 7526983234382605828120))) (node (node (node (lf 40134926082057) (lf 1080947481506611224) (lf 40134926082057) (lf 40134926082057)) (node (lf 66524816023577) (lf 8855301948771138011194) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925351) (lf 129754184122388) (lf 1925351) (lf 1925351)) (lf 3162411)) (node (node (lf 12416393353) (lf 1008893186003435550) (lf 12416393353) (lf 12416393353)) (node (lf 175926223028284) (lf 1080973870054113352) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925227) (lf 882796790993616934) (lf 1925227) (lf 1925227)) (lf 3482023)) (node (node (lf 57728185999397) (lf 7822239236948668891180) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 116009617293350) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192074417) (lf 1153025970157371442) (lf 132507192074417) (lf 132507192074417)) (lf 17046986878)) (node (node (lf 16040419471) (lf 113263120072776) (lf 16040419471) (lf 16040419471)) (node (lf 1728663) (lf 738665109706276872) (lf 1728663) (lf 1728663)) (lf 68727329366077) (lf 756688308335345688))) (node (node (node (lf 13624500363) (lf 7527046288075924013086) (lf 13624500363) (lf 13624500363)) (node (lf 34638576115755) (lf 8265069188806141919290) (lf 34638576115755) (lf 34638576115755)) (node (lf 7315693605) (lf 792727003911766052) (lf 7315693605) (lf 7315693605)) (lf 3350935)) (node (node (lf 1843359) (lf 11275305000) (lf 1843359) (lf 1843359)) (node (lf 1663171) (lf 8855446074954330406990) (lf 1663171) (lf 1663171)) (node (lf 68726792478797) (lf 828755793951522858) (lf 68726792478797) (lf 68726792478797)) (lf 3359103)) (node (node (lf 128104984289417) (lf 900814491796176940) (lf 128104984289417) (lf 128104984289417)) (node (lf 999912930287337614) (lf 1098994318964588586) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662515) (lf 1044942872669356092) (lf 16443662515) (lf 16443662515)) (lf 918844288233209928)) (node (node (lf 132504104607913) (lf 131955220676686) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120901705) (lf 96766150541320) (lf 8120901705) (lf 8120901705)) (lf 9445881521099734106334) (lf 113259898847256))))))
set_option maxRecDepth 524288 in
private def p23286 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e416e8e7d1d253c0674a86829dff0b1c6e88efa9dfb0abc6e2c4371b893b9677285be9d3f10dc74f4efb8882033407c4e738b5e10fc7394ef986c2109a739c2c71ce6175c3038ef78a82186276bc435085a172476b4ef58c821bfc07884190bdd3bce73885be84871be4373424184820fac1214dc59b8a03c2778c3a70b1e0ee2777c29505b93bb61638e729dd716841518e9e9dd303c473e82e09dcf39ec16f4ee59bc21b9a742c43507f610b47424e138756384a33bc6f90ced3b8e016808a8ce31c043384ee18dce16fa31ec4350dca1bb438086b70c8218f407a8edf8146036276ecea90dc91a8638086a1079d3afe2d485ad08e11a2e152868b1d7d3b6e20c8ea49d37161c2df4e8f8876102c224468b8c820a5474d46898d161a2235ac6b5052a3a3a76cc05b01b13b5e2f78eab08893b5625b85031b113a8e1ac8ea29da70ebc2134ea385860a2c146820d1d453b462e48ea49d9f14ac0f44eb58d021a1c38086b70c821ad475a80f09d433a8405c86b901e2192634586489d9b08ac339c6eb0ce518ee375863a9d97140c6d54e8985ba174407486810e023a2273fce7f01e13a3e74782dc9d931be437b85e69d8f1a0434387010d6e190435a80f1082a111274ec2a71d3a3a9a73dce7b0dfd3b1629f837c9d8717542e984708c8f191c74782de9d8310fc2eb82cd0c0d0f061d583c0877b0c341de4ebf817e3a4a75ec4870a413aee1d583bc9d731adc35a4eb781723a4a038c43f05aa1504302406f80de00240384eb5878e1112759c5450a8e11c2758c5cf052a179229cc5330a7211c2757c4371d5d3a2621b8e889d5f111435787011d13190437f8e889d1b0fdc1d38e8c9d1f1adc343469f9d1e1a7a756c5c91b663a94755c6af1d531c0437f4ea7886e169c15385ee9d4b10dc2d382b10bdd3a8e0cf84709d430ff42224e9f8bde3a7637f8e9b8e021a0416e4e91855210e42168e791d221bdc1e286f90d62111274cc32906ad3a5e6ef85e49d2b1be437b4e9388720a8407480f09d2310dc2e48e790bde1bdc747c6f90e053a361dc80d71d171a7c37c86389d1303c41e685ee9d0f0b2c3004e858bca11146efcddf0ded3a0e35b86469d031ad435b86ec9cff0b7473ec6411cf71c043404e798b92179208fc02b023d39de20383be9ceb0c341df44b184be100c06c44af896212bc1f64e738bae16bc3004053822612c40294e718dda39be35b863c9cdb121c26a4e6b89121352734c1a30a41399e23085929ccb119c2c9412182120482725c4ef00f2392a09bc221094204da730c4eb1cb519862b28487095605bc26a465589ce398a08ec03f0212195409c844b089e04747308e628cab042432a86570de21bcc3258661023a113473144dd87aa0f5c26e4e6380ea064a09bc10902a204da730c65f0c95397e08b858304291a4e35686929cbb38bc32541238212048a72dc373084d396624785929caf0cac1ab4e5586e2109a729c1b103413946196801e9c9f0bdc1da83089c9b042408e4e4b836e0682371c40707d9014e029814c8d8f1b8c3634e4989d21482723c2b7051138762468e1c9c8b198c30e8e048c37186c0034e4389261482720c6e30da138fe0d18e1c86430bec1ba83209c7b0bdc24083b5061519ae378866a8c7f0364312c6250c7d04be088848d025d38ee2498e39822204ba71bc04f07d938d617d83209c67125c095c111025538c624b86d5822200cc09746238c461b52717c6f10ca919660888037093204ba30ec61d0cb11b0622986230d81064627281909c5b147c715c4eb09da109a0a5c471003e052c238801f0b62033c12441318222125c2bf8131001a0852714c57f0b25389e32b86f30cc138960b28e23837204a608880330251081605282049c4304440984e1d8222387270fc111092e387601981309c370bec01b84990639386617d803709320c7a319c10b026d187e30f86329c2f0444246812a8cbf1bc432f466d8cae1bcc3364e1587b20922709c4070781384637186909c1f00cc0b88e0d822204a2705c111006e1264096464f8dc6193a704c47f004e048a703c4f900fe0682294c65f0de21b32292c52508ae14a2702c10d007e04e2701c7010c812b3e24584d2958b380c5628ac907122b3a562c39b07222b123e7c25d04a6097c3e74e0387420e541c68ae89c03201c02d89e69bff00ec24f81389bfb01fc2134dfb8afe37e624485909bef16842e18df585c21ba4375868489bb10ec22385ff084a0df226dc4dd08aa136a6f9c43b075610141f64ddb8876376a6f8c43d1bb137be1a4834307d937b669285551a4d37ae278854a9bd30a3c1acc5db0bb211c21a9c35907aa0d4a6f3c111093204c2278c4f309e2109a6f2c40f01c5378e3588de18df21a7a6efc6f90d6117f621f83ed0bfa109a1e5c3cd079617ba6eec43d0652376e1b0837e9bb30ca41c14dd7865210ec1bf4dd58bae180a6e9c36106ed374621f85af0bae181c0ef828c9b9f175c2c182169b9b2fa45fe81591805372e06c8dc98c821c0431b4dc7887203a42e880f31b8b17bc32386b70e0d1a7634786f30d39370e24d84e70a61370606380f89b7f049c26781849b7b019c1aa4dbb8eb21d5c2384db9880609642df4db7854a36ba6dac5530aa236226d9c43507e210a42224db1900e275c12889b09b5f02fc078407b80f6109a6d6c109023d) (ReplayFast.packedGroup 6 0x7fc26885710a7e25b44c4895d0c7b0aac12c863d0df1259602c8f3304c209544b24fd58c16267615c899b8a8237524b1c99d12c6266c7e9c6f91fa33a046d94fcf83f23f3615b82f49f9714fc1be4fc992d20e7c4b84fc78a7e18127d8c949020a3ec27e2c2c10a9218127e1c3eb01f13cd615580e90d5e380c79a4fc18cea19cc74187051b5d3efe09f88ea9f7b03a415785d11d5d3eee2d085be9f7307d409f81849f6f062c7dac06300ca007a7d9c4c9099e11c27d8c3a312a13ebe2a481ea8d4b1a9434983069f5b175c1454fa980b23ea413086ed1f5739bc06c4fa984c212e42e24fa781fa22127d2c0fd10f1222607e88889f47067c1464fa1812603ba7cfc1f505e93dce0748f729cc30d8c73083769f3b0aec17a4f9b9f361fb41fe898e9f370fdc1f887ee9297140c4a54f998246351634a865298c335141da8c609bff02fc6ff46998d321bb27cbc4d106ad192632486ee9f2b3ae42224f938afa164a7c8c5d70c0d3e3e194837c9f1b125418f409b81f2025e04b809b003d3e2e0468f8986c23b1a7c3c2c70c0d3e160a080549f0708342c24f8187aa0fa40714e638b4e398a1afc35f000d3dfe24c8e349efb0aac0748f349ef7011c0c24f7987ce0e127bbc30d0de13dd604986bc9ee70abc78e4f71806a0c727b7c3610a860df27b6c07701153dae06685af05a609120a2c1450b6212ca7b4c03100d53a6e74d83c09bff03a46ff4f67808601aa7b2c5d70c013d8e2e485ec9ec30f342df4f5f883210da7aec19d05193d6e03d808a9eb318dc76dce031d5236be76d8dae9eaf10142244f5588e23d4e1b2853506f93d462e485a10bd93a967528edd1b713d3e1d3835706a60c8c18086971bc20eda7a6c3610a920e02770c2b11dc23a927a5cebf0bfd3d26016808b002601aa7a3c5a1086d3d162c383c09e1f09647874f4386520dfa7a0c0bb04b2036279fc5a11dad3cf635186c49e77123c29046df86c6109a067c0cf0dbd3b863838e8301e93b1e2a183809bc710a42c78db31bc60eda75ac6af1c0603ba755ceab0889031e063801e9cff1684731c5c9086d394e24a831c8b370d841be45958b3611642ca4e0987ee163c21883b91d1a37841e68ee09bff17441558dc49bcf11ec6d64dd1818e02a26e3c13f03d51c0609f82488c5f04fc0c5461b8c3618ba37cc58f1b711bce09f82408de30ca41a746eb80620efa374c0cf0dc301241f646df8192007a36ec4351d8d1b5e21a8eb48d9f03a473f46cb8066379a35fc2c31ba11af61578dc6823f121408f46bb822a394a35bc10b1cc5081608782048323056c6ff410d821a06422f7c1091c1103ce21c80f2826b042c09a4207821e081a104c10f041104e60858138827b042c09e4193821a064a0cac10d03290c1e17b830686130bdc184430b85ee0c2a1dcc3a707710ede1d383b6886f10dc2f740ef887203ba07ac43901e917c621b85f08bdb10dc2f645f5886e17d208dc10902351a6635b86988d471bcc351468f8de61a3a318c6f30c611936379864c8d5b1bcc36746698dbe19a21e7c6eb079d1a6e37586e88af31be42bc467f8df21a6a333c6f90ccd106e380841a86bf19fc1af46218cfe1882355c67f0db91aa633f86ca8d2b19fc34a462d8d5a18b2314c6ad0c51114e37884528c371bc430d46a78de21b5a2bcc6e10af1114e35d84528d4b1afc22946a38d7a114a20dc6a908351a6e355841a879f1a941e746998d4e0f3a34bc6a3079d0d7e34d835e864f1a5c19346218d320c9a003c621000d3ce62d08efd8ba203a477e4f37893e04ee085813a9e6b02fc078c43901e10ef620383bc8be710dc2f94db98b4a36e26dbc4391b6d39de1d58e769c7b00a471e4655821a19526eac43f1ba9373e08b8dce86330bec18c431f85f60c7a2c2c3af0b0902a61d880a8825b0444096414d822605321e1c3ab07850efe1d583be86d30bfc1b4431b85f60c6a18ec2fb06390dfe21e837e834304540d04381887a0e021bec43d06f90e0e21e8382870b10f41c24607887e181a2ffc43f0bfd180e21f8602842f045c10b4219822e086210ac1170429084e08b82128c0310fc3004605887e181277dc2c51df5392e08a8e4a9c0f04547034dc188823702779c5a11de503e622080f89e670ff46d9863f8c7e1ae2798cedd0b7d3cbe01680689e5b12242c88f2b88c21352794c0bb045d3c9e21e832907d93a1e21f8e869e4b015c1808350868f0d1c1f64e41876a2e5a348ce410d21112621d84489e4710fc2eb8e86888b10d42224f2184ae16942df4f1f8486179273fc0b91cfd39c6201826100be12f406c8e710b853c7621c80b901e13c6e31d80d89cf739ec1704641878e190278cc68105bd3c5e1358d6e9bb3150c6ec4eeb886e174477546ff8e0210dc37f85ee9e0b10fc2a08f049e2b3a042e14f138ba210dc15685a70bdd3abe75783c7078a3712788c3b107d93c3e2d285c29e0b0b543014dd98882027c6ec44bb8976300a774c4391dd1190621c82e10d021a1438086eb0c821ba407883cd0b853bd615485a104ba10e405c8f051de93a8621c8ea09e1b016406c4daf88720ac46d74eed887e3bb2785c16317cd3b161948ec49e1318ec34243bd87560ef273ac3ab1ce93c1e34482e29b9b33440b18dcc9e0b1c04781c68105c139fe2e785a11df91bde21c8e7e8487090c37b4e7d8542)) (q (ReplayFast.packedGroup 6 0x15042b840e7820a0afc073839f13d1039e1dc8105057e3ddc17880cb04d220240738a1b01ca288c3ad875d07f639d46d784450d5e380c7be89c70572180a073c3fb073a27a42038e751b5e111411686b281cb02fc2d283fb056225c4059c35d088900e60108f1d01ea105c07380e500720f3c05982f90c35032e1788f77020a0afc1dc826904c6053c3fa8fdd134a032c73a89a68197269420380eb01961cdc39983fb049a10ac4d984450d5e1acc754869b0c76036402b82e70a7226d42d085c90b7e170c2f6858d0b1212d424d839709823a643618453135114e621583fb088a1acc34d86b11d2a269420387350e723d144d085d71baa18042ce85a90b7e161c75d83130a720e5c4d74f458e6a1ce42e78603135e140c7a285e09fbb041415f826904c61fd407580cb1eee0fec7ee86b3088a10b44d94fdd84d2098c3fa8105057e0fec126863b1db136be216842b13ed25b61fd84071cea08b438286b31b5e111421589f8845b1a6c4b6410f8216043c116494b9fba14144a54fdd93ee3f6e28389569eef041415f83b907320e8c1cf838f13ea28644f38a0109a2101c7bb4fd98a92375272cc40301ad25b67a28db88a8b15fc72c42bf84d2200c13189ad0176284c20183b9049a0afc4e080fd11323df4322863b01b2016c4f184071d0d0afe4b682f1057e07d413189ad0a8a285c1588d3e8a8b0ee417882bf0a893a6e7ec85929d0f16942018f7d0c8a1a6c74d45458ea61d446ea85d71d0e15141eb8ebf07823f6624a83be9faf17242df8edd0bd9180e2a086050c060f5c2d683bf0782125476142bf84c626b450985a5057e0b0415b8899142e37fc4e04fd586ce007a7e8c3831f930fa407c4e75880e39d27d8c0a9003d3e9e01a83be92fb00cc4be43b9820a0ee45038a13142a165417682f10b1e355a756c5cf0bc925b607e88988773098c1dc89b11416287c4b68a211d5a3e9a4b6c43f07720e8c1cf8399071e28644f389f512da28027d3c0fd11393e6e29f85708a5f03f444f43b987460ee227fc3fd08890ee61dc84fe88a714bc22944ff941228342168f9b07fa11143578ea91c06098c4d582e705e203f444b8ed11efa283c4cd89be87733e6c1fe8263049a053c2148db30d621acc6f08e950d363e9c2c786f90b7e0edc1dc85c50e661cdc2cf85a3015a0cec23c84c10d861b14229868f0b9a0c1c27f85e09f4f36cc359869b0d5e3aa470183a71f360ff421a8263049a26cc50d85a501763c3c3508fa707ae03f444f8f7d1b5e271c51185d70572182c3004fa7864612d47d3833913d13e9e1ab80571e653e960908f9f89821aa43294f9b820a09a4131824d100e200c40087f51012213c2d2858f1fa216fa7cbc42506ed3d0672e81389e7b077c07c4d459a8a0c1a79ac6290d913cc60cb82889e1b102c7cb4ee5884a180a065c0bb0172222a063c0cb018d3b360168f669b93163c6e44e8d8d36170a745c5030b9e179a73cc40300b63d02721c3031b933b941db4d9b9d160eda587c2c10c0926660d081df0baa181a4cbc50b0bcd264e2c78a06932306940d38d34931f125c710484f87f6213a4c5c4130889213e1fa8403109d261e21783b8895312a425383ec930b261442983fb08060ffc419498587e20fdc1f9883290a7214c1fe8b0e92ff069467c497d892606fc710497b941e0ac44d549798b9225de798843692e310542098dc492cb065c1464963832e0a3a4b0c093189d066e0cd847092bf16944da495b9362163c4d94889876a366a443c5a71d9a1c12441c3151ced22061c187ef87aa1122048c091069d1fb62c785be8fcf098c7cf47b59b923df2397ce950c8518be0fa862e8e5b01f400f472b856a0bd238ac09f07091c4e2778e42800f252408280068cf7150c2b8463d8b5e00f22e0c5c91d49138e2a0860286bf0984786435d9db61aba14dc0471e5d034e1cc839f12ed02ae10a8019001a022a048c0311c69023e17f8426800f3e6c7d880070fc625444a480fd086a023c44088870e261c547d38889074e10a42c78de30b4217246d98e851dae1abc35886b31d52378474a869b0bda0ee42f085bf0b7611f4270826101a6126c14d86a110f60cdc13c84c10af23cf2047c94f12ae10a41d380b9086a36cc35786b10d66378474a869b12aa163c6f183b9015a02ac14d808f1e720242047c2f71c061cbc0478974853709dc4ac80918b4239e435085bf0b760a6c1308479093a0cdc26086c70cf5001e4a48fb1000e25242d782bd06ba254a047c0e90b9e03bc20d85e1011e024c04884e306da0d7a1aec60b007b1504302400781fa001c3f687ef0fe21ed43f2860b1b661abc7018f7d133a1f9a003c0fd000e220c44088871f4e3f4c7d240079f3610e405c8007007a263c4cc896112f6265c1d3843104b2169402d858f01b218dc31c8e6f0d42378437683b7066e170201ec0071f3600f41cf8978807b258c7ea803d073e25fa01ec0b91f920e7c4be863d12b5001e05c8439087e3e6c199895f0e561cb44ca898f133225844cb83a7086209642d2858f1d1a02b40558fd512e203a42e78f7d0c8619146f0867f0d3618ec1e783b706b6170406c803d1d8a11e424e8059130e13041ae86a9000d257e4b2899312be26442168fd512de3cd42224965887e258c7ea896507320e3c4c2898b12db0d8476249658c1602e41c7896511d6) (q (ReplayFast.packedGroup 6 0x420628984709c2b0f5c70a4f7b9ef601aa299c43f0c160ae42eb8dd51bfa109c299853f06d141fe14b89968c7b0af4305863ca0fb0ae47b2507b880e08b233fc16d008e01b21b6ce951bc210cc1fa858f076e0db433f5079892e164a83bc399142141d6144823303c941ce2a48607084a0e02836c42709e241b26fec43f0bae37f4146507183e20bd2837c50b0bc541b62a48368a0d7163c5045069852e35ea1b6c36d0bc1419e01a8fd6a0cb02e41af50639f26164c106828aa0c304fc0fa8fae9c37386c1e14fb788120f02317c2630c5d3bf607289ae8b873f5c019802d0319067620180d90b86015c25a818a829704540cf819d029528be08a81f5027e067c0ce8fb31f6d17a61eb83d90bd122de05c8efc91570a941508a2e9147228c45588b6a0bf0a5473e505d9e02178a82dcf0105bd3a662058e989bef0aa437f83c71bed190607482a10c82414a828ce031d52414282cc2a504be37d46dc50578172097c37f505585521bdc20c8e9ea0a703a41508ee88dff168415482e11dd21a0420c86fea0a30aa4827cf4708323c72826c2a31cf619e2825c2950526255a824ce031d5203cc20c8f469abb100c12f85c28487090c2f04d5b898e13347614d118a820b440f54cf3992a26446794cfb8596175c4b24c3993b2163c4e84c31989630c40d28c3884fb33ec6888d5d04fa35ea67dcd5b1a1609e467d4d5b84fe09ec6ad504785fa0eb41f65045839e072c30350439ca60f02820c1c50386092281fcc3b06f634a281ec0c1015140ee6988c910356350a81cc0c300a93e161968f84a06f0aa4151888c91570a84455503586ae0d44819c48b1c6940ae204902aa063010c016806ca05f0b2c7918ef71f2119fe1d3842f0cfd16f62de83c50b8940b62a18f8e8e030b442d780c504ce1c02815d011078212547d3831c9faf06740cb808a9e1f150c6f84ecf811a3b3a455c29f054622aa770c5a11fad3a2e2198e8a933301f44cc435f88060d7a6f1c0bf1dc122b615388ac90a7213c429462187e2378a2bcc4031e1d0ea61d4857885f30be4310432785f20c9a80cc5c91d4d0a6e0b6829a8e671294399442b805e10aa762c43f1d89047e084811e9d5f10141df46798ba20a8c7a346778b920aa47574281850219e433b8e830e064062814c64701e53f561c1838106623f52749c1ff0dc7182c17a441b87561b8a1e4ce030872173c74980e90792106a80dc2fb08da116c80d5027852a3a2a812c74d0b1e1d72811c2b91f5940863818e950bc1407e17d82ff06ed40762028ebaa037164c75d4dbb88b611b423484631b7504b60b9812c9f3b07c47ce501981d2405e1579015886e404e1e680f09b7b103c17d82fd09a236f2805c5af2015404620483bea01f0bfc17e8fca88a7114c6018c9302a63342806c1751c2d402e06283eca013033412450078a420a5c2828d0aa00b1dc418187728d7701e435d4e5984be39622f4c13f058609222f1c5e3082617a2743c2591d0d3ffe20984191d412db618f8376968f2e245a381a516d92f36009808a972b2e245a381ab17290c8601a8491064114de29e853708e1091e09f824697072e0c0d28bb4973b2f345da81ab16b12d8e08b8115051d064627d84708217042c0c84b5d9cba04825a7c41f1ffe0a2a5a4c04700d12d065a48b41169e05445b14b4182b2057c5a04b4996ba2e740aa8b48979315640f44bbf88e61214241847f177e2f2401a8320a00703a478e5001891a05e4017812c9fff07141474615887e10ec2b386149ffb15941004ffb883e25927fcc0470086079a7fbc0850102007a7facfe511893fce1578a249fe3198c250803f0c3a04f2294c5290ca93fbe270850e9fdb0dec6e14dff8b4e37fa7f5ce5d1eed3fa62168fbc91470aa415382a31145258e20f843f0882258c16b491b855e246a456c2b1055a22b27f3c03b1df53f961558a649fc700ec09d4fe1887a110403b8c8e9fbf139c0c94fdd893613027bbc03f1df53d162bc8696921f0aa44874efb894204e228ac51508e139b603b80a09a2704e466cc4c119471aa432e4c8f8086028263dc15f193130360118dac97db027c77d453b8a760cbc1be4be986c2145c18b837692e30d2c2458031063d25b6018848b06960c7239cc739194631ec0ab8be28e731ce40a8815d17d91ce6606815319b1114e229816102aa2fa2229c45317b51cde6998c93034a33c2399c5571cd9186e6768c8f034a34ba301cc8f1a7a06ac69745b384fa344a2c6c1010a7116261dc82708a73032c138445382b631d221ac3fb09723c54222442b82e6383220bc49302550f3e25385b2873b0e641d1883e872f0fec22242bf88b611b42c940cb820a0afc06583b901fa0d761cf88911cea09a61cc8892821f044c088818681cf00dc1df40cb820a0afc1dc824d1eee0fec06580bf01ce10b40878269088a1abc3598e030c760364072896d00b627aa134c10f020a0afc7bb80cb04d20394405410f86ba09a40878805020a0afc073842d1eee032c2d283fb07720934222839d0d661fec34d85bf0b0e0ef41cb87fc821f0bc41dc83b3020a0afc21a8f7707f6032c2d280bf049a039c21684450d6618ec06c86af1c0619c40878e5900720a741ae8f7d045a0f5c20386010bae270c1ce89b886bb041415f80e7085a3ddc06582f1049a07fc2d283fb088a1acc34d85c3096a) (ReplayFast.packedGroup 6 0x366e6cd82990a1641726cdc2e30532288a258c0650172394c6cd8a2320a227a431b805b0961366e05c84030866415c8648a0f13d60c0c02d8d9a9ca70dac7294e6f853241ba732d0c91445019686980650aee3bda4c3c25913450196032832321a51a6605c84030b7e1bb473780d900ae40d401a835086471534205861108910196869836d0646098412c8699081602e4201843906d6274447887410e7e276c4ea89a3085e13442d08c391e9e018c03282c3216a3f5c09f81f70416261a34cc36b1cca268a191d0d321aa274405c8439085e0e9c20584031872276c2d08f250b7e0c8c34c50d5a1a6423c1b650b5858642d2847c36b0b27220c7578e1306263e4c2c9857f1fae0a3a732c40b2036220c1d5843b1d5e384c1898e651f26164c5b1807b084e15ec84750d3872a272a729c4051f4e394a82ac5a120a90246194840b01223a62792c4030b7e1b9c3768de11cde0edc79280d88c7305f413a436d86da18e485f89c6a0ff097c05c907ea17f097c05c9052a0ff1694152820920fb1a141704faf8b5e0b443034f1d8b5e0b4401e4ec984be100c2d082a9217d39ce04080ce8c730db412f905f0c7239cc764825f20be10cc05c8403137226fc02d83030b1e366e6cd84b09dbf182401e4ec98aee0e6c4e1463986da3b241cd86389d930db47648e7384be417c82b89c88c8707dc2a1856c8c73097c82f89c289bb182429f84dd08910db61b689d88b8b16bc21d8f270652033c2248367084e17e41be45778c123a3a1b6c577017210e47398edf18721714130825911e226dc4e889a301d2173c1b686431e3a03bc14e808d012604fc0f78faf139d171605c8403087226dc4e880e90b9e0db432186e70c7203bc2e280d9012612d402b805b139e3a644e54edf9ce63b2477b4e59811a375a2bbc9d91292100c1b5850b156e39cc2bb8edf0b2a30e46c98e591b3115de4a4824d04c2096447889b7134615dc37a8e0320060a740648ef78736275276fc9491d923b7c1cd8a5e9dbf02e407485770dea1bf47018e6f1dbe03ba764c6091ead39ce05c89b71e72276a72cc6090a492ade14b89b694cb17242e78a6494a7169412985be8af3094c05f86f68aef10cc83f420984be1a6c31d86730af236e472c84b1045608bc2bb80a5041119b615482a514a50826104866d02151d3e82e82dc8bcb163c2f246018d06106476440d78c023bdc30340399006035c83e909704de434c4d68039212e274c1528a1519f60b2c4a882991ac500e63a7909713a6285c01c8a1481af200c869909713a61d3c50a80391ce6285a01cc25f0172100c21c85a10552172421b8ab70e0a1c1c37286371d0616fc25880d70b1e00e2827c2c303d52ade7018ea9209d2a4e2c38e1294bb2adc52e82a915252ade15082af156d434e84b90d2819316bc2a0813f0c0e174c0644e6788aa399a847d08f06d1434e4e98a1510062704868c25f20bd433e257814ca19b116c23184d4a197116c23184d2a193163c507446588ba119426a50978202425a095c1730255431e21c80e90b9e0db2862c1b90855430e02e87da9eff00dc7bf50c19f820ac411550bf8b7e1b947018ea91ebe3c72729c4050782394c75750bd8172271c79c8a22a17713bc0d04a2d945a0abc1558a52945b2a4c1588a2ca17336e43248f7ca16f01ac02181eaa16b3f5c14450afa15e124421385db0a3d42ce20180b91f5142c62eb828ca15f1244276851ea15b15247c850ab865a018c1aa4e6588ae3992854c04300d140862e49020a14f115c23385908257125c0dc812a8c5f18bc401507da0fa200a852c5af027e032612082490192085a851c147049142860d88d70a13f125484ec0351c69425e08290969f4302e47d0509b8b5e1812810d0211cfd42660de852487a70f4c213509781d60e6c2995095887e381c03c84270baa0682848c57f20f141f612c89ac860b182c1825077892638820a5c14b099a131c751414b827e052c84881849ae301e4045414b8bd204fc75d8241030a083424c814b0a6e0792317c26111f114ce1cc88990c5e0e6483b85331ae1386e7098e1a8a67200c50a836b212a182c83e83dd0a65425610d90950a723f3a84ac259017e16941b58a1705623b442e487051d4a19cc2c389930456080c1e182eb20ce0a22182c53f06091ed63da893c8c8b191431d835ea1170b046be508786620e123dac7b506bd35c64018a15138235c436782c1142d35c610d8539055609646b8860b0d9e285a317c3990c5e2262842c42b196518be1cc8803073241dc3178a149f37168445b462f8c5e26b27a5c43d0652106a6bcca170d9e2702317c62f1af13a6e0cb81e49af30e544f146319d360f02317c62f13821b3c31e8a168c5f421450b86311326168405c84030c5e16fc3768e6f06be35e413188f89af3264c2ca8d7905e6281c15a84030b1e1d4c47c8ee1027e14ac12081e5041a421a317c2b5049a09843a9875111f207fc268813f0c5e09040318065041a082c5178987803e01dc0f146319c2639dc189908a894701f40f54327813a007a182cec51f3610941b284cb1e9501061d38987076e1a8405283050082128c0578631064d424e0e0808aa123125c8314f7b9ef60632847c0cf1e4d42362c789bea1170ad48315089811a3c3a843c20b145d42163058eeca107163c4d546e3857a1b8a83fc5cf20fd)))) (q (q (ReplayFast.packedGroup 6 0x2e453580e914ee20d408083fb088603ac5448ea10d5e1acc14e82ab1c0618ec077835f011a0e8c299892b20c22902535c835088604045354a77906a040422180eb074614cc1c78ae894d703ac1d1853314ed211e7d785d3214920d61d18101071e0e7c41a8a8114d61524880483587f603a442383610a9244041c0883515be023405c8eb51511211e1fd8b07108e43fc544510186c23e3a4ccc99903c943fe07486af1c0602e4077809313fd1f9e15d87e6a1fb10f429d8ed2a1f73d844e54be98a92426a2c9cbe90b2543e61b0853b087a0ca47a98ed30a2e0c3c6e94ed388e20d6476950f78b5e0af43024fc78b5e0af47e350f5811a3b1a587cfcb07ce14fc5874fcb86c23f2a762c3611d892bde075853315ed43ce10580a8a1e310947d750ef865e0fb27aecf5d003d43b609f8182a1d7141c4e64fe586da3f9451a50e98ff20984478504f827e413a873c25304be204a7c3c5af1f0d28ae3808a2aa1cb1b5c16f50438316060c2668e209f2b1aac32e490f8542243a1dfd043077d24a601c89288d331a6416e46f79f2a1a1a34cc6f70d321a12871c25d04be1f32837c3fb20dd438605f82a501e941be34086871d523ae483750df822e044c12550dd807227c2455c2a91155436e15082a914e120be01c882ea1b3161c37450d7822e045414450d5809a0532247c491091e3aea869c2ab1d4142d622f85208ddb1bb475c8faca15b03ac29989f2a12f11ac2904dcb8172372c0774ea1885a3a82847ca591e722a9a844c043003d1fb61fa87ec9c4f389c0ca506f93163d1a774c2a5017e3ba2688c13f1a2119be218858f1d6108161fd8a890d721a24058c253054a0b82052c205014a19bc30f80b1015e00a4310506b88b6007a06bc5af05a2035a82ec317078541661fd8a890d721a24150829505bd41462eb8a7ea0570a6416f4ff3811a03ca784c4850245191e78482e281e3191c0784fd7827e16bc16882489f5b0fec5444f61861a40427a7c3db084d3c1e2188eb08cdb28346d986af1c0619b41658fac9dbf097c73e4db78b4a02fc6db44fb88e214441b1819f09f536de11586751d723a0c6db46e594a61b943768e031d7236de6db841508893a362ca8e43884a3e4c18b848f06ed2a26216844494ff15047d74a4b82fa136a4cbcf070ddd0f1e1e38f608d330f34746468b84a626aa338c25304be1fd2336c9c71efa256a2c0c3fb088a1ae434489c711fe0a8412e82e0885f16bc16390ac86db0ac47f94041860619c201cc041020600e21adc07b06d1010601c866d0b02265c01c80d106d60d6c020902b140d010615282530b4a0fd42178e4300810d6e4d6803906b60db4828899686b73f5c2c0899706b63b7a2c0c99714fe3d3c2c0467187ea10bc1db4581932e29fc2c089ad142a1a2c4e04041817e169421c83f5085e16fc37286e71c0619c46f080f5045e08ac04980408b0300e4336858106da175c53f843f132e33ec34c80bf054a169416582e10d0219c411582031f591a661b586988b030fd453f89970b0226b234cc699149529fe01c836d132e414453f866d007129fe4cb8a7f06b70d6c1e3905294ff41647eb836d0b5e00e420780c515120eac793838914fd41664cb8fd707ea27041adc2a106b5414612e90209faf0db416385af1fae3e42810c70111f13f5e7eb836c8b8b17142134fd787120e6c7bac5410a922bfa76fc39514d10db61ca836d13c51bfe82689c08cdb161c7db8df483d70b0c09f81f703d50d6e82983cd06b50db601c840f06da161c1e08df486db285c4cb836d0cda28544d68433204217241c485031bc627f48448a1086db00e42078edf0b0e0f0450b89970072285437f836d140d3b7e4cb80391bca3b7c37fc3c7142e379447c825d0dfd3d3e12989ac9e4b097412989049def06cc6b84edf942e23e42d082a904ba0d6a72cc5af058e3e42320c4b904ba190218cc4910631394e062826701c537d6503858f142936161818d849bcb031403382671bc9265e84b89d2847f10cc14c89968073425c11f80388e9f16847ba47038b5e0b4476f423f847e0194404423f847e01941cd88048b031694152835b9bea16fa11fc5810aee0d6c11f80651002202c1fa836c8b8b175c6fe828d079313e41b4435b86b601941c487fe86b7160454985811eae102c80d8883075608fc032835b0c2217141e485031009171620582530e1617143fa43c988660f243fb87030e9e0a6467d87e28e070a7415287f50b5e42b21e4c0e905423ac437a8e030e060f222c9c359084d0d6e032823f086616041ad836b0b261fda1adceb10dea40b41ad83c88e070d6c72c80f28b0301941ca87fa86db163c219836d09621c0c6f0836f076d12c61548e7e86db0aa4810423f8ff201961cd8065047e16042bb836d0876175c1b58cfb09621a661d588831eb512c612f84b112a61a6450d4581847e0db477b8cfb0bae0dac1658d9b1f5a394c05585810c0d3bde77686090bae16bc163860706d6394e2a48ac49b3718244cdc2cb13351ba620283c0896341ac50d432388160ca41a8423f89620c8c032825f01721bfc032836d0962423c11f46998532142c82e82e2847f097c1b58e65144641646cd8959143a26d4042808103e6065c205843b01d60b0c85a8965022e082c21184251ca240b481a86990b3a0fb4374823f0142078a728c2fd1ca1) (q (ReplayFast.packedGroup 6 0x11146d9841508262b5c1c7843715fa1c1c1b0866d1e851a2e15483fb0b423b5c3578ea9209217cc046852b1b720dec501438b88720e2c1cf8f61074627921c5c6e5014a10e47b0901105f61a2c35e838b0e8e1d3621e86348e8f2a1c82c8b0c8dcb10e405782c3202220d47db46bd95ca1e2482c8a710b260e3c569468b873e0fec2d082a91dae3d844f4466d9d063fca052c14b07f602945448db308722acc1cf9011061a2a7231acfb720220c5c7c98634814b0e7c0a589d9029602bc21c90fb18721654052843f0cda052c0448949156e3a145d685c70b9e109c1b0838f14b519b62d786bc814b052c21c90fb187202945328e85156e02244a440a58886052c309842d015e1ac474a843921f630e42ca80d1043619b42e385e10b8e3a1413b808918e6252405281a91ac20a1c68f466d829610e487d85951872110c3098bd117a6109c1b0838f139d10e60a5844301d6041a057c4390bd20e8c057814b13a917a612983fb017e179e15286dd05c114ce2e7842d1512377c2f34439815e2a021d3d08313650cde1b08f4f070902f616d8d3a815f052c1fd844301d6041c05789d91366094c07282a50dca36dc2c3820314463edc33640af8e8e08143a380af20b22682057c3fb15121abc75487470962110c0a580af0b3a0cda057c74701d6110c0a58107074e0fec54486af1d5212c4359869b0a9a0dac21c8533210616fc345825d0bd202f40574533810e022420490111f6e14cc18b863106ea10fc710857f12ce2d3c5ca474782961d1c2d289a28e8f052c2a6836b08721d1c05f893f13a239d41cf89ca8e8f052c4d146bd888640ba31ac3ab1caa4042312c29905c502be1fd8a890d661a6c3588de1085a3bc4310858f005216ec05784790c6a1a542f6c33b060d17a61fd8a890d661a6c3588de10d5e163c4e44533875640447db83710b0e109c2e385d71d0a0a644b343a78296110c07580d1020d0cde81789b48297110c0758101074e1534299814b066e04043fe45898292079219bc14b0b120e9c08083370b420fec3fb82af0d7a0e3c76b808d1f12212a19bc101074e16240a58337056a17a440485a107f62a242e486af1d5217b4295810103f20fec54486b30d361ac474a842d1002163c2f085bb09fa12d42b645e9a1ae17a43878593071e212a2f4c5a107f6435c54485c90d5e3aa42f6852b0ece0e3c3ff433781ca1fd20a5c58902020e9c3a680b91e72110c075854d0a6626ec22180eb0a9a14cc05c8439029627dc2d0833713dd052e05c875d0b420fec0a5826106be39c431d86250d661bbc54485bf15262b320a5c8f304c61d1c47985e91f4e052a3aec0e5134d1d362c480e50b42110c08080eb074e153429983fb15ee1d343ae87651512172476b86af053a3aa486b85ed0a561d9c4d5c38f13511d9e2c982fd0b351d9607287650ece164c1c78a4891eb13441a7475d817203942d0854d087226cc19b89aa8e9b04041d3858915ee02e41fd875d15121acc31d835f0e9a23d415fc2fb057e0f0a47ac087056a435c2c988f50297098c15a81f9029523d61c788f48297435c09f814b041609023a6c5890b421d742e483fb15121abc75485ed0a5602e4359863b06be10e41d3854d088604040758533066e2bdc15a874d11ee07e4131813f04820794106820b145e0e7c4f0475d82020e9c2c48af7056a435c583875d0b2634161c78a02960f162408083a715ee28340448083010e07e415a80b91b661d6c3ae86b30c760d7c47f8263027e0904821820b003e0e3c0218b0714052bde05c8f390b42110c075854d0a6610e457b83371a0a39d41cf89b89b730d841c04d0581723ce44df4af78bd642f219bc3fb15121acc34d86b11bc21abc2c785bb0b7e098419b4593875610f41b0853b0b2524fe1fd8a890d661a6c3588de10d5e163c57b45898b12040449f880a933b10f477c493f874e0404305893f133a0fec4048a890d5e380c3fb8f7d0fe92bde79089c9866e16ea37ccd6f1aee06a468245898b12272437c8a2293931624221810101d60e9c2a6853313f2162451183a70202272405c83fb15121acc31d835f1202021c04481f904c604fc57b904300d60e3c0218a05160f150c82749c987f62a243578e03017227241c780e9140a3e2c0774af7871e281456fc361205929de21e83610a76374c28b85111da5162649f83a70c16040416081f9007a0f5c2d482f50c621622507c0cb1d2524fe31e83a782020e8c40283a3074e24fc77e8a1c927f02e422183a3074e0fec49f8a890c1e1acc31d835f0fce23ea49fc10107460e9c50780b90b42110c3078af70fce24fc02c82611ce23ccc56f8e751621283e1d183a714391be61fd8a890d661a6c4da86f9073e283c83d89ea949b384c4dc4835892a418a24ec37306f90c9e04c8326874f040441a83a310090cde21683fb074e3bc431086a1005211e424e8337148b13041838a418d1e1b1241ac8350202110c1d190ac906b0fec5208a890d661a6c41a85d7087e29dc5838ea11b720e8c52683ab084e0d841c78a449d432c1c2c383a314120e7c1de89e4960f29dc1fd8a4115121acc34d86f915030e8c4d74a77906a175c15c828d16c63bb47c382f1071e16bc043808303b61524124874b019d29061d18a1a886b098421a4835820220d41ce88350202110c52083a315ed29ae1f383829483) (ReplayFast.packedGroup 6 0x16448f4b23a18620c2590c48b063d2c561b7833d060d2c4e2438e688473068c291405187b208e402846d5891642720a6c48d0da90146029814d00a20fb257ec34b15f92c467f581208bdf069c2f7400b8026002c03642e58026002c0344237846e0604172826c961f15447f74b0da152010c07d80a0961703841a6806e960f120c0138120960b11ec090419382a20482001c1390006064a31ac2510c692bf624584d895f7100476c4af7819a027c07c4ae581d203c2571c5a721812b7660f833f1b0d2b5e00e801101152b561668f651baa0fac79e4ad387ea0fec503495f8b42257a566c11120d638e2560c5531a9927761cc839f13b92ade23a849f068215542604ab388f2042c558c30715271a3c32b4a8b82f6037c0344a87890a2a0632681208947128c0d04a7189ee0682532c967173129562c78ec89417100c12f85be93c300bc097467185b219c46d8422f8b4e08ba4c2c53904dd22ae24384d8908f1abc75486790d66168405d82a704111d7619f83068e8f0a9c77390188c6b0a7c77740f381d20a8407944bb814a12ec3ae8101073e36cc31a44bb897604043578747014a211c2a49101073e2a6a423c3f9014a29843cf8ac089771abc7018747007a0fe4052844301d6041c3ae88ab1efa0b044f0881510be16bc2a48fc522020bcc1788837108e1f7c03784db00ba12ea455c03d07f2029440f48a391460abc1508aae9147296c1548a868e8f02943a34799885a0a54872403d81a200f23cbc0631f091d9e45588a28cef16ac7c145d588063ea2271c42d0ced10e62199026807b0ff405c875d01d6110c083876701d2282c01e8e751bba278404680ef1c061abc21c403d814a2614052875d14aa03ac2218107071e1e643cb82c109c615040fc803d0baa15bc28b8ebe94ab1d740758443020e0294305898494171d740758443020e029452a89e1141529561c7839f15a128be016806a945702944e246059ef218124f0c60b161d26161d1838f16091e7e0748ea91c06174480b4767814a0fe44e2475d814a261451587ff0ece1abc27f875c8ecf02941fc838f0ece380c4f0879f1bb9278605289e0945702944c28e7514170e7c1d18adc8f3f02343cf89c493c3380c1cf8a2a930b0fe405289e106c2282c81687ff0886261422286af1c0628bc4e24a2b95c620dc7b98a6c941727845158a0a945f43d43cfc0e901e603bc157879e9457390c1e083d51edd282e1d5899c93c30fe4052838f0ecd1e7e05c88648ecf2a0c5858fe916111b7605f87668c6b2ac47b08a9a8be715242f843f98dba029431a810107f217ca3a6c3a3164117ce22186190bae0e3c500899d07ba3c8a1fcc6dd014a0fe42eb85d3071e2c221fcc5f30dba175c0528a7f0bae174c1c7874d148e0fe415286b90d1240ac67d89888ba714fc2e9474d8bae0eac4ce8a008be7029431a81010dba175c2f9838f15551b7631a80a50202288450f838f13ae1b741548a0b07e20f2c815808912a91b767db874d0b0e022436e8e908d7b029450f43f99b662a243d0879f15f60fe435e46dd853225322f9c5430ba517c61658f908833380c75485f10be6106480943cb85521a0434386dd1d523ae44c583ca923f016c48f49d193a20bb41788c9a93a332a41798c8a9393263c82e8e20930f2c8c0598a5492df016c491496787620ebc10a493f85b2041a485ceb9151120d631b80d8901737740ea91008c6b18d4052844301d6041c15c85d709c61d923ffc42d08522c4a383c0590e0d138e30584e28f1302944eb40b387fa02e415885a701663ffc20a8dc48ecf169c6e246358c6a02943b2c3a31431179e50f88070bce26c221cca8908711d761d1885e8e0f095406c463581d6110c08380a50e0e0ad486b81f90c6a1d1e1c78a008e0f03ac2218107014a07e415b90d70c6a288450f89b114021724372c0931bc51af687c859315a919b605c80f48c6b150c2e984250b3614ec17e83590a2e0ddc245856c8bcf10b41fe80b28ba710f41b08f4f0b3516064c387f8840b097c3fe40d784be202a057c4cb015d03160198ef6814b03ac221814b020e029406280d7040a174c38085af205e36bc2c045d387f626cc05f82530bcd081606b80c50886416410285af205e12c61cc89ba840b08141cc89a681af031406b838b873227da06bc3fb15121abc75484b1073227e2062c399139902be2628470814b02940629059015e03ac221814b020e0e2c2d782d101ae174c31a86190c0a15246824635a0b218d46d98589141918d682c82a101d21abc70180f3011a1af468240c5815e0e2c0a580c50886186477683a31385031607584430296041c057838b018a02922c4c4090c61031622180d7084a108c06285af05a2437c2a08f1d205e10fc0758089010618d484a866d0dca0c041bb85670b1207a400b900f01411b9631089c68b13150478e82d10a2e159c2c4466d8cda2a2a047c3ad011d19b61fd8a890d721a244b7866d205516262c48ec28d7b14fc6dc466d84360fec1508a8b14562a2448586b904ba1a24312808912dd0cde21e8336887336cc21bc3a316210e2e1cf83fb0716029421b866d1cca10e2336ca891b662c5221cc0af014a10e41c584430296184c21b86b30d36165406289eb081e37945e883fb0cda1674793868b871e2812336c5bf04ba240221bc39f07f616841548ed70d16))) (q (ReplayFast.packedGroup 6 0x160138b3880032dd4110815107560014335864b00023cdc09d8b790896064c015802316ee25c4592400182a20eac000803b03262c14592848516f225c45bb400596ea08840a8863316ea08840a8845104922dbc1038005026909261ee824d07be04cc124896698af0bcc5c043ad805a0eb41d880772111311e6068b5103522d0a606c1ab034a2dea5e9cb3d01aa2c9a1e9c3d107a52c562508f7716173e5429847818936008c0b083410f012b8e12d88fc95930e7c1d18ac8958f0eac21349f387360e8c56348f591323b5c509485793e60e544f247a38ffa1edc01c88068083163c02043eb8aca42621e5c2a9079501461f5805081934144064475388621e8a389c02b0ea511f623e8b148617121418541b5836a1c4a419c10311e9155e27485568a6b0d9429a47b183022c2a240c4811c9d105e0dc900c879306fc20b407f80fe0f22064c2d101911eae16190748f470fd46e4479b817e2b8a3ccd0e321d10db6154836c861700ac185479581d21e623c5c149049119de2ec86768f033e7c08d477581aa01823a9c4851a8a047a3a5c47f1b591ca66308d568e3f1c7c6e68ccb0e3f1c7c5fe815b1a491c7e0ac815718051c7638f871d19160564649471f98ea332c0af8cd08e3b05547e247119826054c654439d873a215c1cd883c8e1b0e641ca88328e1311fc60645f788b23caa279c2d50a92027c2798ea10bee2f4a0a5c7290f51023e047871d1b7604140a58752811f1c7c38e80eb1b761d2c236801d08b6005c7f987090ef61dd40478fe90bae16443b9858f0142024c62b8611020623d41c6876e8e133fcc3a98ff30e3a36ec01c81030e3a1c7c04785d71b763fa4386871d01d636ec3a5801d002e02843c0878b0e223444384478b84be11b422d859105f6004417e801701260e3482b87a30f16311c2058351151631023c0c7b120ae1c3a386d02501121e54764870c8e3b3fcc3a980ff0e391d562d280bb0d411d163aa87808e7b057c5ed471f8e7a1c7c6dd47298b1e1e6a38fc71f014a1d1238fc71f0ea51c9639284b7097a1ca2392c78309721c923d1c7a30b1e1ec23b1c79d0b1e1eba3aac58f0f0d1c7e082871e8e8b1c7407e871e8e830224290471f8e3e1d2c1c887548e3f1d2c1c7871e8e4f110c083471f8e8a401438f8dbb0e8a1d041d682fd081e040c6de8de50e4e1eac12e904c8e3f36ec3a287411fe640140818dbd0ec63c9407d8e850e3d401647a87529fe70e3c3a548f585f6004417e8017081623d47f94fff8e3e00e43c647458e960e343a2499985a216bc0fb89989fe701a41a84dcb880609846e54feb8b1e1dca7f4c405203523d617d82fd081623d27d0c0e91f413f8e16090709e0f175c047c43b011d1b9e3f6858f0dce3a5478349e182f2278254ac2a11529146628c90809df338ac75e41af835e04b2104c2090d09100602d840104a23be406c4e5181723b6c1288fc086230d5c1a983111ca13f2607f88769f8b05446924f5d96c63d727e0c63715f508be05f8fc1045d3c0e1538edb04a23c0a78cc79f1e313e467c88fe69f530a547754fa784be255272ece5d02153e4672e8c0c81cf039c4c7475d804a1d727c5cdaf17d5267e1fe870781761c1a4c6c99f0b2626326e5c05901d2372a7c3d04b128d155e24385570a41148e274855b0a453e162458f709947127c0ac8ca29f07035401080608d87126c2608f210d85395601a8e551eb538a62448e289c3b068c70e4f658d4e14c2559c15b156533660168077206207545869101011518ae71786c90c563f8c261825900c12ace24f833f004a11f4559810b0a0e3362727c0291c9d3d7e0d186ca9e9f068c0944f47834610aa06ec04501ba01a2070c17b005a044c023829b01ba03848678233047640f4823801e9a27055424f803f1a25328e01f8ca29e87068c70f4f3f9e7e0e241cc89fc9e7f27c41c789ec9c2700d418e8e131c693cf606a8800950f2a1c3624f35893e328a096c02f02593c9e2618f3500c13c86717810a841316941044efd818e0fb2688c2a91a213b96154879f052a3c625cbc0e9052a03c24bcc3f50b1e16844bc4605970e177c5cb44f39dca18121b4c4f306d13be631d907c9de3125c71482889ddf045c08982408ebb11e43ae4ed98bae0b3414640038942139c001444f9c5e197c702844f0d6d328e09c8ca3097d3b5e05280389d6b121c28f4ea185aa027c30384251f920e12688c5c905323b9c7a34999827e34442a089989d3b0a5450f4e93913e3a4614a888c9d0b02fc8294217875e085a738c9d7139a399601c888e9c8b36d444f4e43a04a1d626f7d0050edd379621f900a86b70d6c2134ddf88aa42d26eed0a71e7530e661c89d69ba7287c14a89c49b6b163c44b4d8b887e17e483644a7894e37bc26d4ceb9b6a362c2aa8d90932332344c88cea9b8b35bc659815119c936de6cc85b71b1d36be0ae815718f114d629a8f8e8613008423b833f076a0c2452084c29ac3008c7f18e5d1b59242e48586fc8503174407482af05012b961fd8f3e8dbf1b7c23846f78ba2358236bc0b915c918d621683fd0dee18d21e5c68107961b5c75483c51ebd2bde1678af69ac3094474e4c739b2a32cc0d38d0e97a73f0c3034bd184be3baa21cd05b08712e6628b84708d4b0bdc3524b4f856e0682591ce450d6d06461d683af0842108c0c8491f9646) (q (ReplayFast.packedGroup 6 0x31fc7a54dbb928e251472c80930a922532104c0bb04be082416e4dad81263dd26b0c5b71a650ef62c383bc965f050c48143119f663ed41884997965e0dda2dfc9970b7d066e0cd828c9abb02ec10447e180b601743f047d180b601743e8479585421e52117c2b1045d35660a98d609a4b391444e4d1390a63f52679c2d9120d25fe04f897e88ef11d423b445185b2114255bc5531fd901461ef80508e2b056c55b42fd85fa1c52148c5d7052111f6012847c99df434483f4ccb81021492543c027150d1b0e0ad86c28eab100c3aa4cc788f6344a3dcc25f0f6d1626129825f0f71146e0f9851b0ad914de2bf858889f70d6429b84fa9043208415087ca98ff0f9c2d58f5498c307cc74d4c5786f62c52606c6cb1d5d301e7768d8b1cb12fce2ce8246978f10f42d890ee8e2b116c236871496430bf417f8b2096eb0a840784905920a2dd25e2c2d70ece35f2571c2a715c52e660378c1e8dbf0d6436f448f8756123c716490584a2096c4824b819c5614825bfc1dd1af52df61548f188e2b1f5c17f8715011d12b62568dea89af122c26b451d8c12112228ac51d0a292dee2d782d320112de676082cd1f850a46166829096eb2dd44094b779d2e2a225bac24f0fb92dce2a4808f1d652dc66ac8cd7044a358a5b7cd211a5e08846664b6b854a02fc0784b5b89720d7c1e68d5c968710941454b398556422a597c51117312c967408a5296430e140474b0586c215247bc85f0886b0d7c1e68434833b169412c819c95c73a9c1288e7a85bf096c02c82df1d3e1a141e683c51e35189e31387d49517141c4974a2d822a045c7234a2582aa335a4c8cc1f196605846c7497f8592150c7e8492b8f3236c2483c799100e2b8c4eb47db8fb6054c4834919834a33ba483cbff034a2fca481c7d703c9228e64d8c0702ba34b242acd3b12fe326a429c2fd05fe0df404748519322214464a81a918fd21464c881ab19e50ab651688a711620ab4471484f80f20682422cd2119d2069464547db999a069466347d78a86023c29b47cf841e092a3bac0b31201039e0738eba8cd712a426c45ad81aa1eca2a3c5470b5a17c2328c05b10d50ef61de84da8c8f0a2472f828c8c670e8c1cc892a8c4f1f5c18187da8c3f34940ae8c928a5b10c42e4825f0b42163c78f87ec88a311443e7825b049e205225fc0cd059e026a241c64701b111de2a78fee88a311443e987cf0fbd1146228890304b22462228c2510f9e241a1f7c3ef0c62112e429884f07e20fdc42c4309893e2c8a124c113022a0792122c48f0a3d084e7eb8212843f098c7dc421d81d2434a10cc48b09123aea10bc4050c61081e1d882168327086c1394191967e2f1c1da8bbc82ef177c5e24135830a1c74475413194821302010c3df07a2038a000c00116d500160bb812e800300045a181b900022d0c09a8e33000a2c940008b43026a2ce4010814f02ca05c40ba8b5b16e22de401d849f03222ddc19f87750c4e38bc09d821b043e04c45b7419180021b2c5a1413596fe00045a181351c1e2dc209ac005164a2ce4010800116860eac1ef83d1049a03540718135029e05940ba8b5b16f200ec24f84770b6e0c245bb8e1906663c9a09ac005164a03540008b430222108c21083ab07b60f747058b77076a1f6c0ab816316b62de424681cd0956073c822819116fa0e1442a88510a5a2112002c001168610ac00081b91685000659c8193165e009c0028b7916d600045ad8155093e00fc7a08206800304d40008b7101be0a6a0c9cb6b00022dc409a80df008605ec79740b588f6055424f84c0800b04d400281a300022dc41d5818112e22ddc0158485167208745bf83b502461944349861f09020ccc03780d1016904d65928135032506462b2855f032104d65928b6b039a2d6c0a98023040e192c7178134840f00140d182071b59064e0518b2e826b07540e68b7d1fce2d6a002cb6b04322e04002814f026a2c940b0844a800b00145c0821916d600045b8845116f2064c100817b02d62c941248b5a83272e045b58567048a064a228c17d097d112e25f8b78826b11445c08219026a120c5b5800116e205ec016820119b215845978b7d089600145888b5a88a311440a78b8104322dac25fc569040111465bc815502c22d6c592802d089700045b8804715162daa0c9c1350326255a177c153162108665b5800105da2dc209ac21916d604d45bf821907563772124ce5d1609086610c8245981a2dca10ec3af075637e210ccb7f16d600045b88b8105de2dec23f83af0756165c244849516f208645bb802b16f22dac0008b7111d636b40bd816b0c962c947908b5a843300045b8814f02c209d406f8b2483270eac4aa858f129d00065b58c5716e600045ad81cb16ea0b6c211828d07be073407c8b2f07b610840e7838516fa0f7482283af0762064c10c813f043a21a445e88c502be14b45bc8b810ad222fa10ec0931145064e5ba82db049a0f741ef8b6f048a09e410e8a24826b159c5c040018756064c000813503a22daa09acb6b02a204d41248b7700562cbc5888b7d03a60002124c6530d5219443148151075600d41248b7912e22c845928333004600ec3ba8b3884930eac1908b7b006a127c2aa84c1097e0ccc2db8f8d16fd04d609a82078756064a000c3ab0002064e242847f16ee0c845bd40018002195c32681358326) (ReplayFast.packedGroup 6 0x3bc46c38eaf1b3205ac48f45c58a9a32cc4c8847f034e3e14287836f1b0d141e0a9815b1966105c6c7445191d6114468781a71966385c7058d8f15ba2494285891c88a315340e181c7039233946278d9709c2315a100c1f31a7504360868105040234ea086cd3b032e09dc0de8d0f0346365408686630c9e06e465985ef18d1035e28382ab0412041406b845103de34ea228c9490a4a2a8c6ca40d781ae34ea0b5c3b518d1035e07f814f020609dc5d88bb503de14946ca86f71afa05ac2e280d708a117162eb85c482d735f40f785251b2a03fc0818fd90f76035e0b580d71add05ae09f8ce5043605f40b8817b02d6363c6598c1f1566069c6c390671a1d035e3dc82a901ae28823dcc7b911391eee08184508def07440e981cb038a313c6cb8ce51a1e139c7bb80751c4d10060b9817508011b763e387bc88a30b6413786711add0aae15588f501f603f436e850708a118de3658d8688a333cc13a8d6e855723d4104845117da0aaa0b5c17b02e205f40b58c1f1966363c672847b093e3562228c20911ea18dc15582c9013e065c6e08646855f0ed448f4209841203fc10482af08a21bdc1678d7d01f603f436e8a170546270236ecd3b03ee07cc36e46f784120abc37b8d3a8e9f068c04546f783e607dc0fc80fb0dba241478b46dd922e20a402c8c1f05ca3b8a328c02d215111461578f1d04120abc2a080fb05aa3c14279808f01fa274c22881f70492356c2b8458983460802200cadd1b1d0abe10480ff0556082407e84f313a603ec57b82af08022a3c52786f7163910068738820855f207442c885d21ce3baa155c2ab15de0e2457f42ab87361f22104c40105560abc10485890ca23a3c36e874f0f761f4c407c39513e91f4e565838915a11eee3e9839511ce1eec53c47d39d1e29b486d87bb81d21eea3a7c0b90072097c82a89f88dbb3a3c08186dd01d20a843dd87c70e9e0e54420474f807227e43a7883a8f8f20bc41b47bb8a8611241ea8383011a40a236bc82300ba1f4a328ce8f0206209405c883f154a0e5454d45899d1e040c3288588864b0c943de805d0f6519460818e8f0f6e194402d8c1f0a0e01ba328c8cf11962f4445745898f761624283c1f71a7508261048703055d0c9602c8650841308245e2887f1055082615784dd1d1e040c19285070dae1b741048a6d071a2a0a104c03914520a9410446dd903e00e440d46d78dae3b7c73e825114860e2452346d78dae21241c488408daf0a8407480390af2203a2c4c06f1b92307a283c50700722a641c68a9e8a0f2a6c1c68aaa864b13740818bb3175e3a3c19285070b1235bc12f825111511626081826e8a0f2ecc5d781031d1e137419287c70b122082228c4511e2d0c963dd88c1114a22f419288b8855f0abc44c88170a0e2df421c4539925224ea21ccaf500722c72157c899102e03a478e850705420abc2bc8a12855f28fc01c8a4e855704141558899102e03a408086d7163a0abc2e886dd08710aae0828401020214e441688170c7a0aac59c8a4e855700e4155453982021f1446f863d114e096429c8d6e90ff0b5c7f28d7c90c303a45ba483f8072423a415c8c505ae22944568d7c904b209401c882a905b218441e482184de35ba406c1cf19c91b5e76b8af514ea3e6c41e44399afa0aec5274401887204042004439880210e408188988873208420081030dae00e458b8ab516362a3c15084388daf2a8453a880d01d235f45b586d6904310040818a5d1afa18dc0d18ddd1a75100620081050c6e07c469d46378a4a18dc6ca481794ea00e454742ab855628fa3e4c39115cd0aae15582591b791b5e1688a3e8a0f2a8401c8ab48803141c08387c90802226c1cd88928803100436b82a113851b5e4e18d7d100a39f412886d688030e6c20046d785a226ba200c80d0802210c36b8a7a901b0a7415082a51452426c69d854903aa258453944019afa203440d80b91d1e0b44533840114512036074880d16d60b44407480d81722e5a3e4c7c9117e0e6c45d47c9820e273401c8ab90f920a747478ac514c20aac5f48a328f932afc6be8a611d161bd470190031efa0b444064507957623d469d85071b2a14940d181ef1bba35f4747806f183e017e02f87c9102e0a8c43a80591041205e3e888ae8f9337243dd405f8f92243c86d82a900be20823e4cdc9105a0abc40b45079d1e141c3e48d7d038a377468781a3107e069c1008cb31e9205c46348c1f01aa35ba3e4c8b314be2a5455e45078f922a8c283850511a91f267478ddd1afa21fc0f787c890ff255c28188e710fd1f260378c1f14b2231c28188cd00b61f22463c8c700b61efa52cc8e70a06298c51148e794b22a9c1508a7c916722fc47382a31165297e15482af14bd23564fc8a7b16fa2352531c2af0552298a6eec2d7038a074c0e881cb0436343c6cb8c4f19ca3fc432a4a5985520abc52c4abb820a23d24cac039124518de31b8b191fb62bca47ac8f513e1260e41e87c510c300e442c46378c6e265428189828f171164233852089ef13dc2ee4755805a3dea31bc5050a162bba192ce79064a1d5431b45b18b621e2a41fcabb10c2142c41f4abb8a0a141c4214aa3a1d62aec2858aa29b7b37741738dbc8a6f102429b83c09bbb35bc1758d629b9b18342244dc980b601644884dbd85e235f20cdc359033508b6116870498ff))))) (q (q (q (ReplayFast.packedGroup 6 0x2d40058319183e0dac1ba84170792361c6c7816502e2100423c80250eba33946b7868d0d261a5401d849f0c5502d60288d3b00e632cc05a814f039e33940aa87331b1d034e01680dc816b01cc0288d3b0016034c68781cf19ca32cc0de81d5189e155c6c7849f01c22a4c702407380a234ec0058d9500e6363c05a8cb3006606e422880b519660dac06b8c1f039e339424f81b902e6382c6c3812b1b32073c67281c91a1e33646278e050cae1a3c08640d7816a32cc0dc836b039e339438a86c50d1e1d7431b40b5839e33940aa81cf19ca127c0e48d0f034e1394591819480e7014469d8073016a3392069cd3b0392014205ac4a50abe365420b8cb30392343c27281a701a6053c0a98c1f03aa313c35b866301ae02d46c340d78056035a069c4171966072468781a7094a157c0ea8c4f089e192c384811f183e361c0bf80b58696135a039c051039e34ea028cd3b0016365c03980510632307c05a8d8f01a633940ad849b183e0dac1ba8d8715ba154c23c81310eb9034e69d807300a205941e440b59a7601cc02881bb201901460398d97001632cc0698d8f00a233941ba80e11b0e1a4c2a9833b0d9202d2070c47b06d60dd46c3802b0bd901466cb80d31b1e32cc23d80731a76002c1b581fb1a1e0dd46c3802b06760c1c34686a700a1034e65980d300e6365c69d800b06d6198467280e106ea361c08c8c1f02fe3ff466c82e903d90466242802b02a600ec19e8ab11df5042e49983a31261038669d80730aca034c2778ebc81af193c78440d380e606f469d40739b2e34ec0058d9500e6068c06980d71a1e069c84240d7834610ac6ca84e11966070c67280d71b1e153c0aa80e081af32cc0168bb1176a070c67284a1038e313c01f81c51afa11fc270836b175e2ecc0bf80d7023237143d880dd095215441bd85310db61b6430e8e110d5a04f42868227045208940858afd1b0d042e08482f706160c1c35183f30b160cd42e58f4481af13842a880e081a701cc0d18d971b2a34ec005836b183e035c01984171b1e11d42a7810b08a2034a085c4171b1e382c0b28ce506821b0a06bcc1f1966035c0858ce481c3071c070410b9b2e054c6ca8073034e343c011847f02162c44627410b838e34ea06bcd9500e632cc0d381fb1a1d034e60f80d31b0d01ce6cb8d9509c234ec005836b0246363c24d854f08ee1b34368865f0d4e384406b810b183e05cc01781af1a1e19547ef8531189e01cc1bc8b0c835f06bc24b84991b3204346c3410b81ae365c005836b08ee1b4470886cd1c5e1d746c382ab02163392155cd3b02ca08060dc8e0a81af365c005836b08ee1b3432f8e2f1a7632cc06b8d0f0caa313c0e68ce502aa000a06bc00b06d611dc368864f196607ec672815501ad048e09184171a75048e6ca8d971a76002c0918c1f02fe32cc23f836b0402343c1558c4f0caa19943118b0e855711fc81883330696361c587802b0d220c1a100ccb308fe13841b581c70386313c67284a10aa22c3c1bd8f650d99048e659847f1b2e34ec1558d0f0402008c23f81cd02450aae23f81fb040333940a98f9083f7070c69d410d9c7a31a206bc74b004e31a2069cadd0eba290411d4051956e0aaa005c0d700a2034c69d800b063232ca005cd3b037a034c016808b021a363c03b90a11a1e002c2ad9098801711ec6278d970aa60dec2738dc30db61b1c005814f02be0b9406f8d6e8017126c58a84c119ca0ccc0b6800a821b159466540d39a7606f406983c9082e124c0a781651b1e148c6cb85531b2e33940198ef70116343c03b84e701c3315c62740d39966034c6c7847b1322307c69d81bd17622ed40708353006a12447ad84eb0a4d03861a084430a0e05ac4f9855b1b0e365c24d84c10d8a1a3c1cc875c81a70fac69d405181ae014469d90c5005a42846878d9517622ed465981a701a604346c7855502be05546b78ce5039e15ac070808112a50436659814f005a428468781a708fe25b46c3802b06de043419983070d261b4c100410d92da361c1b7802d2142343c2728507206215342af8c4f0a1e14a46cb40d39b2a00b48508d0f034e106c069810d11d607cc319410d805a428468781a708fe0434362864d1c99034e6c78d95005a428468784e501a6141c0fd856b2062073c1848c4e8a0f0e64564441b92da361c1b7839f0e25014602880331a7606e420d8451829e383220dcc1f1b2a105c6c781b9006642840458d0f00ee1394627841b1c4a33945598636883723ac0b2830986123392028c0d71a7636546598051183e069c68781c70146313a11dc54f1fb901466598c1f17622ed42288d87006a141c0a7899102a605747c2848b06920d0c6728d6f206a12ac028841b0476135486781f31799141e01a847f183e1c24329862304030e641d190a10402143a228ccb308fe307c19e836f08fa1c4c34981530da6339458781cf1b2d0c6624981bb0259048e62786550cc6193c09142ab839a313a104c1a320ed08062728d0e832b0754627416b89223dc2086c33302fe05b46c78ce50aaa02d206bc2ab0412035c0868d3b1b36040c747806f183e07e40b585651eae03fc6c783190682361c0ca83c913210656313892310d6249c82b891082d708040818e8f00de307c13b8d9508a2141c67281cd0396073c0e18c4f1b2e343c03a84e1032a199431185c51c16) (q (ReplayFast.packedGroup 6 0xe1c458422b81fa041411582650e9a2c6a132c22b0b1a098c47e822b0b1a09941268807142610b4509870911390ef6470803915e50e1e01c8a74845704141c3858d07de08ac44c8263045602e401c89f111f2284425c86fd077a1752115c0a504550fbe2c6826504c60e1c3e6880509721bf42fb84db080e18c21c3c58d04c60994126838710120fbc6fa88e1163242cc49e43ef913e02e421b8f3300b223fa1c3c0f50b1a0994131824d070e0fbc2088df5113202e447c85d514211046115842d09fe18fc358808900b223dc86388f287df098c132824d07de099440143ef900a1f3440084b90b1e16f46d94387938e112c3fb888d01720e1c6fa8a8d0baa24321c3c42d15121acc31d8434846b02ec3da8a9084570e8c44d41f18b66357a0a6cf730172191207ac10501fa0e1c06582b7032e07c414480f504ca08cc044839d010a05341f78e311c35053615b8197051203d411a81f10466078c065808112ca108c7fd8a2d0416022404286b7013a043413290a9070e0e7420883ef0cb205341a940f5856e065c144820312ca171c67d81f1070e09340808899032e14e405c89ad142e0ac42d3822b0cea19cc74187050bea03d229cc8130f3621721cec53910e10e1e07e82b7032e2594211828903e23fec51680cb0b1a09941058233046a078c03b8089010a1adc04e810d070e1c8c0cb81e30ca20fbc32c814d1c62386c1a98410870f0adc0f881970512163411981e3019628b44b284230416022404286b7013a0e741fe87ab0a5633ec2b98a890d5e3aa43878f51125a0e1c49a470f90ea02944a146b7832e078c03b8ffb003e1c84566845b1c5a07022b9c2b703e2065c144858d0466078c0658265010a01dc10587ab0d5a33ec17883ef029a38ec5668e39013a11542b9854a87df065c38a81c0873b065c0f882b70b1a021404482890466078c03b820b04ca28b41ce88430e1e0e1c00f809d10950e760cb81f1056e163404482890466078c03b87ab0a56099467d8733032e078c4b285d907de0e74544809d0d5e3aa47a886b68e671f2c05288648e47250405288728e43065c74d81e30a8602821cec1971d36078c050854307391c560cb8e9b03c61ccc85484528b7b3a042de42438b42172412145f59d9e17d2121c58f04861fb2389c0bf0562221c768470980b218fa37ec2f105da353237bc39910811bb64c388628dcf1bb47dd46e1811220f236ccd2b18f6352a31fc3fd017218fc27f46d38b0e1a62368c4e90a951b363cf8edb13411056446888b082a2282364ca031d8a27a2182c7210e460e7c1c788cd060a236a363c1fd0dc51b163078f9c8d87182c7f146b790920e1c42046718972095c6b942c5858a435a2d2cdd9139d11d61eb85a90c6106760ce813308e910d64e289c3086a23ba2c0cdb71add067605d819c88eb09642d2446f8ce2160211dc4750475059e8288998805f059c01740d382f6034a0b5c37502d50bf623782fc812f027c04780968d5b176c7d143cb85520f2a20aceab1e25104e3eb856c87971a041e58e031d52105420990148d4f317c6a183b51aa11a662168b76897b10b44858eac84bb097425e86988d47097c312468d8d1a2a7234ad0d10ff51a4e775888c8d2327a41c68a028d1f07dc13a436d8ece0db2346c38d15591a0e0248dda8c6f1014375863700d519864fc88a10072288231bc045009237ca1e6c40304be19bc37386fd079a3eaa319cd45024118ae2a490f106f916062c08db0878b02e445b80590f3e0f1441a462790d2246c48446238562268a1b6c36d1fea28d22f7cac314c6230a1b6c36d0bdd18060468b048bdf22b445245a58b4a3ca22f6c2a50af103c6282902b01e2105430045e59e020b8a2e6c58f13dd172e16c861088630a8c21845a381722182189c31318fd15662ac88528b3f08fc780902a8a13024c54144319dce19e21e3cedd14150ede01c89f6815b097c31286850c761a6c3418e951bc2100c2c784311c121fb42cd83c70bc639bc1db80ad0b46167c2e68afb0a121a922e2c5870dd243222cdc4310bc9120e201825f0172120a2c5c52d1191017602c805d106d15ae4b787de8aaf1f84493452981023ec2291c45508be149a23bc48708ed143e03c8ee288ef3afc23b42ab85563332286c57b20f113c66998d2102c62ffa272cc8d17fe058469944d7812630f2114c22917fd12961868ace892f284c12c880288ef356c2ff445183a235ea227c0450dc103763d880dd09510aae1558c8c88572f4c5cd441b99fe35a40d38c9e88030e844f94335866a3e2c66b4335866a054c6d78c9e866b2f7c0a88c0886170c2c19a8d6702a232b21f9ccb1034e34321f5c3eb1afe0d0460b43eb86760cf460c431d863a36221e4cbdf1836069c5fa4335861605640aa8c9e86130c24671431d995a069c6844319985e069c61b430b99c231e40af8cd6861331e40d38cc8860f0cfc66342f789e20d6a155c15317fd08a60518c3c844f110477e4225818e03e20fdc38f126906ee3aa818c805f00bc5a441af8112385a0cac7ef0b3504c601980891c190436050810d1c6d04ae1ee84230bfd048e1ee8426823f3d5c7bf410d80960282070c0f7020d035e5d68ba1076a2cf205ac333063901ce2508b0b1fcd014608a835914e1002e69d805100e602d418c81bb183e40346c7800b02b62032005cd3b00e6) (ReplayFast.packedGroup 6 0x116c2c887a70f52052c17e81350f4a18640de80891b56141400341bd8a7e04d43d3814b08da116c2c886191aae11a40de852085fb10d417e878d0f4e052c3d4853f08da116c2c884690f4a147c30c8eca8a8f1d8c3d6453f81ea11a422d81350a42407c25245078b6e3542252c0f515ad10d67ff87a6880306ac64d42c799f6001a15ecd6319420694680420d85321d1a0c5cd3b19f206a46a94135811e03be2a1885281b30fec5928fac800f001c2838400800f12940038958807b220c73a8f6c800f03bc06c8135058e3bfc0c582d9000e0eac6fe8c07007a21da003c0d1000d062e07780d91dfe0344393813481df251c06c818b129214fc09a83fd12ae2a243578e03041a02e47d080e9086a03bc04685af057a41cc4c44435814a04d20c5c947031604d41fe89571f4e0f2e35a8a888317062c15089468317062c43b853f026a03641fe895715120a5435c868907960b8a0c5c0d9094a25d443d818b0797093412d8fbf16f5062e0c586b90d123e1c171418b826a0ff42a340d9826a110c1e580d1020e14fc2b98ed915aa0b5486b86ad09e6023c1e58949128a094405d813507fa0344221895715121acc35c863b0d12036402b8619205e150475f8b7903b210d426681f704de062a2b9c3cb1292251409a89570c6a251a2a3ca8912ad0f2e16c813507fa03441e580fd000e21e44ab888515120e7c359907b10f90f2e1e581348a7f12944ac45398066387c4e48e1a894b1294200450781f61f8a252c0fd12ae25244aa813515ca0a9c4a28af7071e2532225c3fd15c6211c4c54439858616c4751443591d6096c09a899f00b20b8406c829d016e03e404f838f12b9100609a8877079702944aa420d81fa21da09ac951041a255409a8959079625444ab840114aa3f221e5c3cb12a104d64a881030fc625444ab89550802163c07f81350872086c21a82770bae0b1c72c828d10ee16540ef81c91b76310221ac95112ae25542008435129203fc22590d1128d112e12f887b052a1794337443992a2255c4aa8435129203fc43b8cef128910de701866c886b04144a84411852a168a200c135129d0da686c8ec8826b04d47e4422d845a406209ac135041b04144a441358822100416c84050886406c01c81350e6227e473a8981071a0e844c64135820610ec1d585d70596109c146828b041a0eac1658dfd0a8e366c606826f042e16a42bf85f1203a07240ed81350be612941b4420d8596175c145820d042d1046208844300721014200896b12ea14744b983a11cea25a2208c9570206110c01c8401052a03a486882a10af21fcc3f587e50e061fc473a83a10fd1100682b83cb82061f8a1dfcc73077e33040d48c88877f06940d58d1c870f2b046aa435d86ba351c2a88d4886bb15542a98d4e860b28841e5889c856b06a461640e78d96039a134c1c9038e2c82132c5c90d3108d651085e7113907f674789e483c7141c0f140f5820a09a407e80f51139078e2008ad9072a2bba0ddc085077d05360428e7281eb03d41348a1281eb09a450f8265085a09a407a8387144103d618281fd06ba0344134814d01fa03d415a82351dde065c798820d03c604fc63089031b7e157409381ba83c71d64798820b1dde23f40f181471fed0c16182826584d205341328764877b0e644fa435d84d20404403426981fa02242088089014a03f41344305829a03d4362426581ea1b1a12cc0fd11190536082814c843b33745f8815d18f9053607e814d14260874080814d086a09641fe85391511096604486f6843b0534509814d143e05344d88101029a33ec40389c5043a22720a6c0fd060a05344538039011228fa0a6c30511320d7405d825904ca0c1421b814d077a2c7c73a8edb1f822b6a0a6c35d060a09946bc825902990d7618281010f8a00e43704305886e02941ae4265860a26b4182889901ea1b0c0808437060a200c67d82651d0e284420383a113c509961328a8d1cea0e845344305860a02944454305886e10e4052844b074623940fe830488970fec1cf8a890d6641ec4484439820202943db414d856e3cc410180890e26053221bc43901fa040422584371426040422580fd087210dc6fa8a15135a200c44c85c1142d10de21b87ff088a14e63578ea9143e22744d88ed1144113fe8808f66887333ec07e810101ea13fc361843889ff284c6fa89c1135a200c85c889888731d9421bc0a5113e1edc44b8fd3111502ce51189b30166227a21ac6ed11d10f1613082570fe90e1e7de89c484c718343f342118aaa34ca0cdc359003e0a2c108819a833b398c382869b0c7619cc0ce423581ea1caa115c15117cd078e0cb8c6103c615742a18077191e1c7a0fdccbd1ae60574612414d8872238a07ac0fd019603d40a688fe81eb05342c6826310ce041407a814d0b1a098c11581fb046a02241ce41fb84c6182c87b8105011214fc1ce8867014a07ea11ac42d11de3ef4480414d870e0404082814d11d2218c58d803d07322be20a6c2f1070e08ac2a680f5113e0414080814f014a2a4442d814d1b9608d458f8dad21ee29421c3c10502020e1c1268437011210d444e84ff163a0f144c144ff885a3ef43848732886b0414080843504d2226221ac0a5086910de11582f10202053c78e8270886b260c0a684388823437444c43ef9eb21c1a1c3c10501ea02242588265951e))) (q (ReplayFast.packedGroup 6 0x1a042c085000d06c60d880068333066400344b78a26001a0f9c1f3000d12960d185248947068c29341a183460682093c127000d0ba6174885488ef128c0f2447194a61924870446d853234ea234c29310c10b7e16182df08c70b0c851445d8206186222dc001170e06945a2425791f223f4052886684ab095c12a885e889701742b544399ad216dc6c44435835233b220cc4191a8d07f60fe8435035234e46b08d20886b33dc67485b719e110660d48cf087c7226450b82b113590676158819c8023004421c414d802205320cdc01103350c9e00883268627004418943cb802214a21c9c01108ed01460088050844f00441134225802208921acc0110dbd0c8e0088996862300441884303802213ea17fc0110a290bf600884be8137004404d42fb80221462063c011018d0b7e0088f5c815f004405742d3802229da168c01121f10b160088ed2857f004487e42a38022164a148c0111ab5033e00880ce84ff0044751427d80223afa134c0111d85092e0088358845700446f4421d802211c200fc011003d07f66a385071a4d07ee22e909682bb06ac0ae8c0f02a22fba0aec15d02a6336a0f7c1ef1972069468b41ef835606a464241c18382057c51241c198f2056464f41bd83f606f40af8161182506f67858ca8832f34cc64981ab1a8d04a607a812882f3065c003414b87ba0f8c72d4135971a390459d40ef843a1c440ab822a8123025c0488389071e2bba04bc39107360e8c573409195fe0e64574408b9ba2025a007c00f0e7e024409a873b01de1d7c045871901d2138c3ad408b826a1cec077875f0546024407d870b07fa022c1e5875a811703ec04540ef826a1cec048814b01de1c620a5c14b012103be07780fb0e6a1c2c31a875a826b024409a8719029702943ab41358eb6024408a8117052203ec3af870b0b920ff454486af1d523a9c162873481130224003409181221d42077c5af0226045c16980cd049502460488135020603bc385875b0e761d5c86880ff0e3104d62eb8b628123003c048873e81df003c39f40918ea21d7c07f87190eae415c081870a811f07bc003408b8eae097c385401b83822144003400f8036003c07a800708d60454088845d0a420ba4428401b945a1cec00780f5000e11ac08a811108ba045c00d808b04f609fc64e81a70a4209f2045ca2d0e76003c02080f5000e11ac22e875b0a421414834401b945a1cec0078041011e1d6a007c0f5001e006c04581050ea20e3c1cf874915be1d0a047c0f5000e11ac08a845d200d0106020814b11350206040800680830104508808f02062012047c135143a024450c85a1011d024604880ef13a9023e09a8a1d012227540478041142222dc4e182c3135e39440fe41358082284409a810513a904d60a5889b0082284408181351009052e02080ff142104d604782cb05a2270c4d7825120be286a077c08f008228440818805143603bc50e8a1921a20b2c4e140ef8bd6172a047c0411422023c21d8103100a03bc50e82a9143640ac003814b138605e45dd8d7d026a367c2ef8d9d01121ba463590af1112282209ac0411422040c40280ef026a28720bcc0ef0b95052e2e482a9052a0a046ff905f05be080c4d7824d0de623ea09ac5871d922862077c0ef143601045088103100a023c0a581351385052e8688a18826b175c4b2902b000d03be50d80411422040c402808f0542270c67d8a190d46001a047c0411422023c14e809113aa03bc50e80ff11360a9415089af138633ec72c90b1000e286c2a486bf03920a6426b89fe81df010450882a901fe226a048c041020a2842047c041142203fc44d86811c06023c402866d012627fc04690031386024450e85f30a9229aa048c04114221a0470180ff1136023c402866d012627fc04684190a5637c46dc8856811f01040818a10808328640478a1d0082226c07789d50122201422589af15ee04d2047c08f09e604d61c789fe81df010407e889a812303ec047c89b0083029450c401d802204543964011857e004200bc29709790046721814b003a040c00880171d1e01ac22d8463026a134c020846d0b220bec6d38c2b1b46366419f87850f0e1c9414c800703de355a00ec01d0ab2007422d846902f2147a00ed01f026a023c00e90ca811f010416c81350c22052c80f846d08b61644047809101de06f43c187850f0e140c3a28f071b260a543b441bd8296407c09a804105b218440778f07037a0e4c3d741bd80820bec0de829504d2140c76a8d8106061e82134c46d08b6164417d879d0a8e36120dec3930ed903be22d814b011e0244020846d0b221e4c13487910f1e1dfc25b8d8d052a3c1c3b54041808214fc3bd40418a7e01047f587788083023c077804102f212943b8417988d2116c3a0901e80830dac020801d094a06f200ec45b08d2147c0a5808f05f6004417f801d0646375c048885303aa077c8668179212506f63b783930eed01060a5808f09ba214c29581bd05fa18343bc87730efa1dbc7a8869f00810bf60de836b08da116c2c882fb08d2368c1b78dab0a4e03d46f741bd9066052e09a81bd0a7e11b422d859105f611a428f86190296151c3c78da306de36aa134c5cd0f21052e1d1814a837b04d4234845b0e82390c29f861908da116c2c88dab0022116c04480071aae09a468f81a71c4233120a5c53f08da) (q (ReplayFast.packedGroup 6 0xdfc0448377097e0c3c1d783dd066603fc28e81050a9a06ec20981c90966071418180650bde07045968b5316960dec1498a84838307045988b5f198e2e8a0e0c293035622d45428093166906ee2108377061e0ebc73a8089024a104a0c9c3210ac60d3c1ed81a282ef04940818dcd022a10ec0bb856d02ba0f6c1d7834f061e1f5a0bbc1af0b2a241c690829902ee30e464c415d80f204542b684f50b9614f40d18371061e0b12092c0ff010e040c6e684490a3a045421d81c7039207dc0e181c50ad2159c0928275120e05740c9852703470d4c1a78f2f07ce113a0c9c0790a4217647cb8287061e08042c8819303430a640bb8c39194d064e6b68d6316e234944ad897a82ef0a640d58c391ae905760e28079022a033c82085b107ce0d3c187815b80a2149a092c1f7066615341ee83db075e12cc1a7830f04020c0c2c88065024a056c0ae8155198e189c14c8b3082bb2d945b385df16bd056e21184210d3205dc5d1412596aa2d442ef8b4a80cb0f6c1ee83df0c922ccc5a68cc716c1017602e81f70206150c09e88810c1a0e041b384f9084a0e0c19783e707aa36e4787811500ca09bc6e381eb04620684263858503761652032c13d1e1e150c1c183310702040c517805d03ee03fc440860d06ce13e419783e707d236e426e8065097a413c2378bfd014630ea032c1f7022a05e42638065018a43b41b682d708de056a032c06521da091c092820f003d01961b682d708de302a02ec05d0a8604f4440860d1b72040c07f806482b330240518c4280cb1f3447e88f300ca219a0a2c8ef0f9a23f447f88f121a2219a02ec543027a03fc08188810c1a0e0c1ed83e907aa36e478784dd0876110c0a7814503e6056425a866b0cea086413a805d0cc1056e0518c4480bb053c483806f1a562ff46928c391bee01720acc1f302f20b420a2c13d1e1e040c2a1814f00de2204306838109f20e0c197833107b60fa41ea8db90876045425e814509b209fc25190cf04e603140ac41458a8604f41c084bd0206053c440860d07060f9c1f48db908b205140e28b4304ea410405541598e7207040ac815d02b6058c63b415982ba1ce45ee815917ad05162a1813d070212f47878103029e01bc440860d07060cc41ed83e907aa36e421d85a7028a114c0eb90cf168608cc483861f17f905162a185a70206053c0378379087615347c285630cea08640a28157980a11345ed4145829e247c353844320760e9434e847c827b040c2a181c7028a068c04f81d9013a01f426e8115027a15b433d84ef0a8e1834266818708a63a640ab84a30922064c136839507d60a64497426d924e21ac49190570fa9064e48883951225055e1b08517057d04f609e8543028a09b41808543038e051427f83790326055c602844d83562ffa0c9cd370356353a0abc153004615347f380730cae1134540413d8a86071c0d1814509fe09b408183790a9a2f6c64b803b0942326c3068563192a138429880730db6053c0ab861d1916064c09e44ff820600b427f850e860313bc2b18487032a128a136c1450346071c0ec826d19a231d466681ab19a6158c66a426d8a86071c0a281a3013e076404e807d0886045425a856d0a8e13340c384531d320c04136833b132a21aa266c4ef020613347b484912202128a266c11505a6143a180c4b5030e114c74c826d06020cec169891c84db05ac6674145828a09b40d181c703b203d4081826f0306061426880851ecd05161368199038e150c08a8145098e16ac04e81dd03b204542a181c7033209b40a284c7010a01f408a801d019e1f3a0a2c32f0289131e17d821d099a15b20a2c4c7028909b60bc8199038e027c0ee809d0a8609b472581030ada03d426e81151e5e0214003801d0796083c057890704ea2ff413a805f1c021e64691426d81ea05e426e809f06da071c0ee826c85a3392c2b6426d81ea09b4081892b1a45068e0d981c70a8601f416881d903ba068c2908f5307b6267406245a78926169a168c115018a0a8c1688e1905a50e961b7833d07491a7e03b804d003d1a665e18bc1084d1a0e5c78b91084d19d6244866a8ce728bc02186828c932edc5dc83ec8c8b09a4303461f8c3e0584645463f8736010231ac27d0be117d61508e888be741444e045e7871e0e7c36445a5873e272c1c785a48bab02a400f43f187e20ff4400426587f609922e6c5871f6e349220ac5eb07f602cc2168fad082a1b3435745cb89ea06822e0c4931cd110d669784351a7916f6105801e8b6735442aa8d4a8b4f12342b645a39ebe0dda23bc4790676126c52240b3816620220d1c1a308ed164e0d1884e8a73068c72441fb834607ea01ec1a3007905360d18538800f053400341bb8376001a073c1a301cd066e0cd80068b1b3cc400340f581ea001a291c1a30a4515e60d18f6c8ae7068c6ef43cb8796001a287c1a30a1d15ae0d1878a80a3068c028451b8a36001a17fc2ff000d15660d18b808a8f068c85d453f83463be217dc2fb000d04b60d1812c8a53068c66c4527834639520b3c1a302cd14960d18b4e8a43068c53845198346272228ac1a3131d144e0d18f3a8a0f068c8214503834635c227dc1a32001138e0d18e1689af258c00344d38346252a055c1a3015512fe0d18e0a897b068c70341bf837e001a092c125000d06ce0d98006837306e400341b7836e) (ReplayFast.packedGroup 6 0x17602f805d01fe227a02ec05f00ba3a3c0238443076e2b841ca8af880bf011c02e8e8f00be203c4f3405f8206011c221805f0072415c3fe405f81fe040c02f87b701fe049412f8692824b03fc748405f80ba040c07f8e8f024a07cc16c81790f6e097c0078127053a0a9c146888b1a5a176402f8274824f03fc02381030f6e224c12f84030b92110c09e90d902b1049614c8d3b03ee0c945cc405d82620514092818f00ba17240bc823f0532142c37d866903590176092805d01fe04c4221889f00720e2458441258206110c0988125007203fc44f84430262049401c80ff0f6e049c0928443026200e407f8897024a051407f8443026200e4202822d11160b0c14685d9088e18c2093c131086604942d08443007203fc3db825f0ea60dbc12141258206049415482d9028a04c40ae82c3051a435c50f85c70bb2167c0f9805f04ea33cc691405f83e604fc02f890305f6049c00d415d824a26c4781880682b300e42d08e4512ed051607f8103026205644e2815d0262040c0a281591d3a287c140820305b217d4483824d001e1e7c37a85d1047e201c45b800717e505760988103024a056622180390f6e110c01c825f02b23ea444f4159888600e444641458262040c2f582d905ae0db4221846f04de358c74980391ba504f62d083c71cfd04c608180ff008e224c023813113de0aa44fa820512f227da098c04713ea03fc02388930206011c1b487fc824b03fc44e404781fe011a087c001170e06a45c9405f88c211540fb8b2e808f017c2a1819502060d847638adf0ce60d8429d843b1ede150c1f483db024a159c2b1816b008e021c213810f06460c9c2c180a8824b36e40238089027a07dc321810d9c3a214202fc05f024a040c0a2810d02b205dc0ae8089053204c40c9838d0b16233a0c9c8dd0a5a235a098c1310f810576081804709a205dc0ac810d00be04940a287b91a4a057420188a11f763b84377852b0d12189428d415d8f961f0c1fa815c82ef39d4086810302ee1eda0aec15d1f7505de0928145021a056412f90d90806017c0ae8fbb119e0e3446e415d8dde1a24312808882b30434082888e821b040c023815d024a05140868149020a022436789b7001e020c2e48159010e165461c8ea5139e0e344e589a308160b0c06786770d5a43cc188415d824a040c0a2810d029204143fc4159887606820a4cd11011104360418125028a052402f8103008e07dc21d808905322e1c69d844702b230f40508c8f021a013c2ce8f0d02ba20e41c6884c82bb097c20185c50b7d056604980a3090621320a4c05f020a276a0a2c89d00be28840818105008e04944eb81f7028a17240ac814901262b8c523415990921b9440a41498b92378c4d8414581120aa414c8ee51a5e0b0c28482a920563b943408437103d04c61c687bc824b227c082805f13b2288c0818a1f20ae2022084c29913ad01c62e7825f0bca166a02fc51d081a18247ab8577008e01c4043805f08ae0c7a038c6090a3a103402383d10876398402fc00f0a8207dc2b783930ae1014602a801e808f04c40828275020a022407f805100e2011c205806f080a017c09281c702110496483815d05320562084c40b080a017c223846d02b9017e483859500de30e40c98c1080a3011c2028105011203fc02f8275001e01c41ea8f6f081601bc1ec83d707a2020c043810900a2191c00f8907108a072c0e8805480a310ec0548595120e0494348816b1cb601441418299057a223c31189da82130b0c77784630b7a0a2202fc089008e102c202808700be042422383be8213164c25e845716d9017e04181050112011c20583d51ede05dc038806f07a20dac21d851102d60dcc2a3805f17be305c5fa8109005612145ff85650ab60fac60c8c1d084e126c27385dd0aea1a9202fc0830112151c023840b02d604141ea8f6f02ee01c4037805f028a068c2728c8d0c3622ac3ed814905ad068e698833d0345051608280470816064c04483d51ede05dc038806f0ace15944c8855703460c943e8805b1dca10c44314071808e0f547b7840b00de0f5c08286091b363c740388273120e05146b788a302ee07ca0d7c33b06822fdc0d28be0834709b4488404781123d3c044843b008e06861d58eaf062e1ba47c985268327372436b41258836049464081ab1a0504960d281a91949011e023806f011203fc28e8105024a145c0c98595120e05740d08c091ada247c2c78e008327041413a4125808e022404380ff08921474082831f04ea04920bbc1770d1a0a4c542838d14dd05de14c829714b60e3452b41258b2a241c0ae8051053206844788c390ace158c36c405180de35946048d6d055e318a023c08901fe112428e8105087639d40c9804700a204940d184bf04ea05dc483815d034316540d04177920e106a0aec9d9113e23fc4048a1f1dea288a092c105011210ec2248e750326011c028815d01fe147409281c082bb10ec0d184bf02ba006a028c0470876112473a81930112020c07f851d020a15a426584c5035e006c0288115084e12f413f827302ee07064ec889f1012287c82b8a22808f10ec2248e75032602242108377097e011c2b48065968a2e1c0d58b92808f020c04383b1011210ec2248e75032610841bb84bf0376045400f83db06ae42a402380648377311c0008ba7034e2d2a032c42107b6)))) (q (q (ReplayFast.packedGroup 6 0x14845ca8065084d02ce03880f51e9e0adc0668017015e024c06c807103f209c4059871d0266014c0ec81db0706039c44c89ad142e125c11740e7802e08d405283c5207e2252059c071015e005c07a84b50ac6180c1f18235032602cc4af8fad078a3c52066c071002e033206cc8f911da219c3ba87cc819b09c47e740af81fa01c200bc07101fa01c4082801700e2003c0578a15142602f440180b90c7a285c47a8f391382033415189fd071a39d44f140cd900602e4038863d142e3ce44e08403001e264c0418087019e43cc00f8147019a23e43178ef320c9033603881f901ea032c28380631d9a278c7c480cc817b040403840af802e01c4006863d097602941de4017802e22640828070802f01c400b886702021edc44e819304c2227c54486b30c7602bc1af401780e202f444c801702021eda05ec26300e1005e0688071019607fc07a8017112e0aec3f3813f017a38547af821f21da157426886eb216d02f607a82bb027e1bcc70a80e71d7638a410f401780e2032c0ff86e3114222742d083fd0e2e1c6c10d80f5001a0ecc2148db30d5e1ac43598ea91d2a1a6c15d86f3113e349410186211cfe17247b180170b760ea415985e1093611e433e85010d8102be05c80b700e203f400780bd112e0e3c44a839f015e224205ec0b9071e10a41d9807101fa22741fe8895017a22841cb86b30d3634947dd40bd8c163f1a049c07103f2182c160898505e901c60068071139a011c4e980930b4a223a049c00d00e22734023878913a501c6006839913ae399400680ff13a501760678f11003d00e64be818a801b017401c800d00e222745108305143e0aa4815818e80e3024c0388039001a017405288a1113e173457282db04c9024e038805d0072003404983fb014a228444f85cd0dcd024e44e8a21060a0aa417040718072110c16c810700bb01c416c80390886003407d805d19e6184c16781f7017a34fa02ec07115ee00e4006868b00720e64038809300ba00e406c86af1d5203cc33c808913e903ce04489ba812700e41cc80d90d721a2404940d9873e36cc1c789ed13f639d44ef4093807218946824071807201c44d58071001a26d404982a9111600e46ec839f1349024e03889b1001a26d401c8ae5136501c6038800d0072024c06c82a701e641bc18240f3841a0a9c1708253143d036651085e91141024e16c800d007203ec237819301260e7c4f58dd90d15024e15382e10d021a1c7548eb913163a9a038c09300e200e40068399071e02244fc89f513da03946ec8892812700e41cc8089134d01c601c808913b90176167800f0b1a082c04282fc8073003401c8a17142a284c02e8899029223d202ec00d0072285416c861300ba27f450980fb1006097c1c489f101120a646b7868f1a75017601c807101f601744014071801a00e45098a17113223d40448d111429017600680391426285c12f86ff0072003450b805d12fe226202ed057142500e6006804700ba03fc330402f91420294510400d8072024c16c8107005e3bfc01782cd1db200e40068a15012626144d68541058e2de40ec8299038e2dba017c00d0072284c049880304be285401780d900e2278c1c684f313f901c600680390126200c4e08e75142a0a545098071140d036600680390126200c509825f142a00bc4f884f3071227f2049c039001a03ec44c8a1311ea285406c89e31ec23b145038df515a627f40498471135a17cc337872f01e5036601c800d01f623d450a8a1311320ffc06c89c1052a03a415085ed135a097481040d9801a00e42eb85d3019b0e344fe4039801a040c02380ff0f46040c26e860901fe15dc3488039112222743dc805b1b36223474983cd1ade307c44b89850b5e18da01cc4dd0aee00e4500838d13cd00e602384dd0c1215dc348800d21a200e44cd89ba805f200c44c905f138100360b580fb001a00bc4c240c985320a4c4e3402f82d63bfc0ae816b001a0b6407d800f005e0a5413a81930a6613f42a08a7f02ce07cc148856c805f05ac279838f137900360b580fb030205740c98a890d721a2400687f7138a097c0d082e2801b065414e816b01b2033407c8f6b16f6057407d819315121ac474a842d001e0a542e785331d621b4c27e80c914fe16c40e681d919e6373c134801b001a12647a7812f005e02246318e1b1aca13c41da88f681b306540ae816b030213cc06c829f135503664e280d9134106860c0815d052a0a6404484b081b303641cf8587149a42320cac15d02d603ec0c98a890d721a240c08195052a1fdc4e2825f05c106560ae816b01f6064c54486b90d120b7416c816b01f611bc064890683270ff41fd8806830305ac07d815d08860b640c08475205d06060b5842d08860b641f88445205e1ae43448ed905b216bc237862502f105ae221816a82ef116c4be810e82d705dc052816b071e060405289c5136202fc234818f81120ef20c0c2d9140240bc1f38fcb077905ae2d782d9205e05ac0bb80a50f2a27120bbc89d02d605dc2a090510be2222c1eb85a901b218c46da417782d63eb43588e95085a223475885cd127d05ae35e889e82bb179c1c540af8a6a0eac2038f4b178e16ac18980af0de105662a98476828b03d426b413d80563c22098c1130d3d049e29280f4824b045c2bf821c81e30a6407840dd810a0f2a02fc18101b9) (q (ReplayFast.packedGroup 6 0x3405b8223092a00444d7421f80ae312c0518c1a827b04f46c0421583fe083e1798d94841b0d2c0ed8d9483fb035463341f9875e116c08a84ef0439078e5ab81a51761067e66181ab1b51065e6378c710a9e31b20a4c39b0271049e0828103088619840fc82e10d0205243cf812682932274826888c824f1fdc82b89c481b306c40e381c901b20034176858881b304e40be817b02e2023c67580d9024e05240518c5081b3083c0d5855301b2028c613414983560852093cc210aa2308a085c3911401029e4db829713b100a600d80330a2a38740fe40198422155420c4017802e151400b82f300520062050c10b0722010202cc32507f2248200cc0f505e601945ca80f3040a0a1c293819f020203f408282f1002e143c0ab80a1091204942558183014e39dc00c80590e1a0832053cdfb002d028600b810501ea0bcc0328b9501e6081414385270a1e055c08080fd05e215fc0cb85c30292006473b82f301ea055c07e810505e2165c24481970292095a00cc44b073a0294192401781e602840af80f5002e0a1c0418520802f049c07a80a102be041417980190762029c2a38017133a43cc07e81e3087e087a093c0f50142057c1788083010e392c0a5800d022e049a10fc13917160e8c1f1420b9c960a1c72d4117822e082c06782de81cb03946a840a185e2028210dc5d70a41039664c81ab1a710286179801b01ea01945ca80a1050e03f40828527078604e410d8505043e143c4ce83a301c9087e1e1810101ea055c3538c5f1e7a349a10dc139141a285444f83f909a61a9a050c2f3003601e407a8065172a028210cc17b03fd08562a88cba841f15542a98cbe841b260c42080a50f7d082613e860683b715a45254139801a0102014c57f0a8a02247a1800f06d6006c5ca8065040a0a1c2938e6706b211cc2448197001a40ec020833b06ba15540ef81db18be30fc64a8cd30052055401f849f156204e2103c56d06ba01020a4c1490c3d081603c80a1897a0282100cd530aa235520ffc00d0b1107e673890370cc107de1939087003d07ce625836f189107be1938d1283d70b2c858405380a6064c0d481ab190d078e7158e5b06b5024e1e48093035606945fd41cb983e06ac61441c180460bba0d1cbb116ae06ac5e541a1822a067c31a419d832a06740d58c2918aa339c6d283071b4106766ca8d8f1b0e33945598c1e832b32f465b8c7d17ce2acc660419387e6014a0c8c581031e06a468c418f8df236ac2db8da4825b13d4274801a81af0ec4213402183723d1c0c780210372105c0198111025a035c0d48001038601e40e3805081af105c4be80d7031e0eac0738e19177a2e7c5e08b29167e0cfc06a8830825b035c0c783ab01ce38645d08b2708562e8c19f883081af25f406b818f08460ebc1d883dd07be081c10a803305bd035e08884230066035c862828f0516070c03c81d100a1035e0968001037200cc1d580e71c32035c28a819081af06e40d480d6825b06e40198111038601e435d81c708ae04b402840d7837200cc1d580e71c32145406b418f82e2388a0c6c3ab0641062e1d58f7f1ebe02220bbc3ab0642043a073c0e71ebe0eac07380891efd05a60b484e2826b020400f40e787b60f44073841703723d1c1aa40e787b60f441a880e707a227840bb811112fa00cc1d88081003e42ac718813507562e4c3028a0c82ef03140bb40e782220ec41e8808900663d3c71f848d2156039a0c0c2f3001505ae5ab8b59084d032e065812882cf2f8c0d28bf882c700b407a810105ca1d3a0afc0f502bb003425241598412168a0a4c1630e7904ce2a9813281e703d417980f3001a04140a4873708b62d1c02084a51cb6154c30785f9026733d40998d368293116c5a3853e8267069464b412f8506396a093c56b042903ce179801a81cf020c00f40e5872227f206ccc53035630ca066c0911be2078a05ec331013a0dfa057c4ef1cd102ae227806881431484213405187be0f6c1d8805080ef30c418c81ab00ed024e5ec81a917c901de15a8c3080e300ac0af815880a7346c6c881a5197d00e60f7831c805f1414545400d80e20414006401789de049a006c07101ea024c03b8039015e005c0498053005e191c00c8015001e01c407a8289051a17640558077001a0dd416980a11791014e038809300a625f4006c077012601c407a801b1e9e033417580bd00e2024c01782890c16005c07a800d051a176405540398072215203bc1f900e1014e07a82eb05d100be017809300e203d402981f905d62152029c97d01b100be06c897d01ca02bc00b807101ce00bc0578093002e01c40fc81e900ee079402680a101ea036402990d5093a148a073c017015e15042a182ad071e22544d482b114090396038809301ea07e430d40d981b2024c057801700e203d40fc801b086a3d3c017ca0f055a0404017841504690366049807103f2006c17580cd80e2024c01c80f4816723e443388ed1202039447e4093817a02bc06680710166032c0fc80f50126143c0c684d113ba23d2049c0710166005c04981f9001b02bc00b800d111622643db889d113e0e7c7e988911cea225a066c0710166005c04981f9015e03d4062814d001a222c44c87b7113a227c7e98896801b01c40658017001a12ec4d68803142e284c0ce8a14816701c407a81f900f23d3c05984bd0a8e) (ReplayFast.packedGroup 6 0x3fc4f1838f15ee277a03dc9e7014201ec081889100fa415c3fd40a181fe01ea04ac297000501f600b89ca80f701644f14075810a04d2038c0170c32002a037c0f1058d01ae1ef8065038e1e5a030c07b00f2039c0dd405b853202b2022c01713a500fe00b826a805f341c0308cde805310fc09585ff1c5609f200bc06b005e005c082802920460034307402f805e01ac037402f80d603d402283bf020a00a47e7806b020a00a47e681c901fa070c0fa81c70272095c077816300b60cdc08580f5008a04140148fcd03ea00bc26d807500e2029401f40759cea39dc18a8502807f3cb46fa803f1b5501c608280fd113201661d18138805f01ac022810500523f3407a81c703ea070c0e4810101fa0164281850f006a03bc0ca819d073a23f401781cb032e02942d68d76808b057c03580f5020a00a4007800d0ae6011402d80b6808b057c07a8b1300b60112037c0f505da01c40af800d05da03d403780719a7610046a9406f820a00a417380f505da1ab407e851306ea0f0c394807480b700a42eb805b01fa17642ed841f0846021c03580f505ea04040fa805904ae136c58983bf050e070c12080ef079e0d34055405b805201ac07a828505d1016601482b7005201142eb805b083e108c07e806b01ea0bd40808257037a14a414d806f101639d403882870482016411a8a1280e30efc0f685731bd5016602082410ce212e42ca83a71b4d011601480fd00d6032c06282b7005201ac065807d0106021c17a828d0516080c06981c3008a052c08b8a6501662d041054045805201ac06582f5051a072407a81c7066e070c080807d173a068c293804506a63cbc024834f1c2a04041b5806b014203d4185819f00b227446608551012901660d58da51aee01c46d04045820200a403580f500de03bc0ca804500b2072a069c02900d63f3c065c2eb002e0a2a062c1f501ea061417a81d710a902de1b1846708ae00c42778b9d03460d62018c0010062109a02dcfcf0051016602d8058812b09544d7407d8572375485881c905e901ae0358128808716040c786f9008616dc0c8406b80d60adc03e406b81ea01ac0fa82f5029a0ee2035c06b00fb04140144075940e0fe444b406b801a0414307803305e603d4082860b0bae0a3406281b52046424470e8519040e152409c85b307220e8c5818993160100fe01f8138805303d4035807d012a00a403a8d3a8053025403580f5019625f471f84570b2600a4509409580d603d40c0807d938201b614b8a1480d703d4035806d05e601d47af897d1e86053409c850500060a5c35389be80eb0bcc07a80f31c96017a036c06b01ea01b414b800a80db28ac12c406b8d7a14ba02fc01b00ca2e54102404585b21f7425d87b2808706a468f403f8a0a285201dc25b049e2042018cb8302d500060f18000804f10fc0918606800734d410780271836000c6c881d5043d009e0018d91004e36540188ce3007606e40018d910392342c0ea808f189600fc06f8274807f32bc6b48151023900ee0018d910392342c0188ce3174a2ea40ff81d3043207540a7817302fe35ec6b48c4b195e3624110803f00ea11ec24f813b0cb6197431686a900760e441d0809505f2130c07684390b7216d43508d930dea178c02186110a922922021c02d1dde090470a857f0c222dcc7eb8701092a0fa4022834f00d500ee6c4847b19c635a46bd8221000636446638ca3135e0cec21c8eef048236046c984950afe2dcc30840318006073c6c840278ac2365200ec0d500c1000e69a8027000600740b8817302ea05946b48c1b1b12338c01d80311fce196c31480431b020cfc7c18c6680873d7c001401d841e007400140318372000a013c0031a6a053c107801d83fe06e2008c0350af1000e0088caf0a5602dc60d80430006007469a820f02f6017c10c8c671b1233ac013847b0936379c32986a909820ccc19d806d0062360200ecd35029e32bc02f8d8902aa007202fccaf18ce009c1078219174e2eac1068d81090a00b4818805f066636542b48e6b1b263e642404003802232bc6b4800302a234d400ec1cd19c5000e00880b7183635a40218caf174e2eac6338027000601f409e811b160e034c0908d9308e612146c0834b12e200c47b483bb003a0304254815a823700440ec8ce3195e192c717811a827b14ac09e4003995e319c01380b7183614ac001813d99d604e2001c01b041e000c0bf864b03fe034a08dc13716fd000e32f8e2f0022342c00d820f039a05fc67181ff0005034e08d8cae816f00446578057004634d405b813d039a034c6718d69066a046c65780110c9638bc09b8450827b14ac6c48ceb08f61e02069c0b71a6a004465781cd19c6034c0e38d0a81a7054c07a802300c2034431c40b79a6a004405b81c7195e00440e68ce302a6008c685806103fa35a40be821480c33f9c32d862909ce00ec030838d074201ca05bccaf004614ac6c48ceb08f6126c0b083411f49004669a821f183600440d88d0b1896195433286ab156e3624331861d0c9e00b46578d95016e19fc1a5813c816f312c2958ba71756338c0f68f7702a235a406987b103b608dc1a340118a56087c60d820f189632bc5d28ba903fe08640a7816d02fe35a46758ce31b12315c01f847b09be139c79a8cc71a1606b41ff85b50b6e0cec19c81150b26199c34b8d931b02))) (q (ReplayFast.packedGroup 6 0x4d63fb80fb014904c604883ec825b005c00540f180b2270205dc089016902964e280a511190236152825105c21a04701866d011a0e4405d8d5d1e0603c4044839b14f104a6091838281e303c41cd8a85152e3d3453d412787460102090c05b2066035a08dc12306fd00f601e807282330f84256401989fa0062083c57d0bb9039e28781b081cb0ccc18f40e186660c6a02dc35700b503761a7805a81af0d4402d40d5861a016a067c34900b503361a2805a81930d0c02d40a789a2016a051c4c900b5026e267805a8127101c02d4091865a016a042c32b00b501de14c800a80eb153406240738422000a035c5511a5101960608074804b00941cc839c80bf033c093404f89f6039c02d8423171a0cec341403f86a6016c01f833b0682300201fc35300b6300c19e8d40805f1cdc19d812912323242015c00b005600bc19e8cb5034a3452017c167001500ae0d7800a80530a4c005401583320052012c39d10da02944964023881e016a00ed0d703350056235812d002a006c27580111ff201d41d884ed08be119c17d82ff084e10ec7f080cc802b0044042808108d6117c233801b05fe0bec011801d09d613b40968457002a10ec07f8103084e2b1c1ed83b1064201d40fb8025026207940568029026a2b12012c1e7028200fc08d8b84802b0044235845f08ce006c17f82fb025a033400d84ed09d60044042808108d6117c23382ff05f6008c00e812d08ae009407d80150262079405680c50051005600a83b11cda10f4716402581c2040422080c701ae026a011c0230036119c235845f00220bec012843b087a0242012c45f08d6006c27684eb08ae08ac00e8967084d004600d84eb09da117c22b80108047006c22f845701120dd40fc8b471cc1007600d845f08ae13ac276801d0022022200ec01b003a04b423584a5000e008c0f381e9028e08f406e402388d6006c27584ed00460eb47f084268047007400d84a508d613ac276812d004600541d88427088210f4736402387a6021403a81ef009e2b1404890350876123a00ec01b09d613b422f8457096e00460fc8b47084d002e0a580250022002c0e4855f003a024c0ea8064803b121c29c400b804a002c02f8011020a053c0b7801d182e2f7c60e8beb005612140e380a6803b0044082816f0016017c00681c70046000c277848704720dac0518c2f003a3132011c4fd014630bc62681f3003b312408c8c348017017c008801d00e601ac0058c1d1b0612140118105094a053c1b580768017007402f800b005e0322053cb1117a900be02f8c17005612140088105029e05f40b78c0917d62c440908bd50c96074471781371829002e039806b003a017c00880c9001604140a7817d02de12941b58023014e03540178023090a01de19e8632801701cc02f80c9003a0044632810502de017c064806b002212941b5811900162c4c0838b5f1cc101ce00e805f0022000c0498193034e008c6838105029e01cc03b8d09027a08ec5438c5a80ef01dc082814f000611fc0c9816f16220c22039c105029e008c001847f039a01cc184401d803a32c2012c05f0191007602f8cab17be00440648025014630bc0e68105029e05f400e8c9e814f35946b5811919ad01ce5ae8fe680d7017c00885650191017e02f815080c30e84020405f814e3d7c0398371002200d4082805f087603940308427076206ec0358115003d03960398011001a002c1878105001e039426482690165039622380e480e73d7c03940e58166395c1344073806a15e4281805f012601960518076807b000c67581c90aaa00e200ecc591906007463c4011802200f402fc37502b900f60648011090e00f40088b89170e156201ec0110ac634ea008c22902a2000c01e814b00ca2e540ab801b00be077c62e8c8d025634dc0ec84e1055633340398fe70712195c08c864d1a622c1c008830f0a4e03942ec859882a710740ac4151829a016a0a5cf5f029505361d0813882973874064413d9a120cfc683413b829223ca09ac44706a104ae2a88d36825334cc19d8d3081930d4c1f5805a802f032400b4127820604760858443024e0472031c06300b5048e194805a814f003403840a18a0a0282026c40b00b5004e747805a8013044c0048013009a089200bc017014d047600b8e708213005c084411b802e24aa08bc01708b9042e00b846e81c3005c0704107802e1852082c01703fd040600b810681fb005c54f40f5802e2732079c017154103be00b8aa881db005c4e740eb802e2aba074c017104d037e00b891481a7005c45e40cb802e28c2062c0170c3102e600b8aac816f005c4db40b3802e1842058c0170c2d02b600b82d681573d7c00d40a18532000a03ec35300b5019e033805a80f70d84037cf8f00b704e402d83a301fe278a02dc89101d601ec03e805b00de02fc1d189e3020620dc05882530dba1a048298e0307222064870860113bd01be05089a480b7016c1d189e280b701f4050805b00de29b451c80e904a23ba2037c07d014242fc83f8a2680b702e403e807b014209dc055825f00b60b846ae806f1475016e03e80ab00f602842a682a514761d8416382990a0a016c0018a370ad6085a055cae100fa028451c82a5017201bc03d40a1814201ee03d89ea814301f44f489e7014202944f181030d2a02ac1c889de815710bc4dc40a19122) (q (ReplayFast.packedGroup 6 0x82402f84a6800f003400340098012003402083a107360e441d1812901122b9a004c009000a0034020808f07420e6c1c88129020600540f6829d01fe007402382cb05860084012886f0fb224e478188ec804b00ec1708681004a1f044268edb102100960448a3d11a23c0c576402181a6037c07e80e901d6032c06a83ef07ee03ba00ec041072203b41c8801d10de1f642088936803b00743e086411091007612d82e10d021a1470181371d6e236200ac1b10009002600281cd001a01041d0812900820e441cd808913d900160048207007a001400a81b700b20072004c009029e0092004c0090042079401581b7040d00ae0028015007a0084124800903ca06dc01b80250146029c02b804101660802012c089007a1b5401b80cf0c6200342fb4021801200f400280150042110416a82c9004a0eac07d8089006e03dc0f3812900aa13dc1ad40218042009601e8035011238d2010c03d000a00540108089006e25b40498207001a0912010c009004202240158103004900ae044803d006e384c1d58005002a04040158f57007202240bc81dd02520d6c2fd8106804300f40028015030e060c010801b00b200dc04980a70489008600283ab007a005408a817903ba022401b80930252028c064807f043a008402ac02b1c2615f41ad40218756099c01085fd0159002601e80350012001400a81d700b200e600d801d801a147a004c03d011238d41d58037012600140408009022600547098055027e050c0a0821d00ae049400f801d0baa15ec81e83e9023a00e202ac08902750026089803d000a005402e80fb00c60024044821d0956050c01a803700d238d4049805480bb00140408441007a00540f081d7003601640c68037025201741ad40638226020404480351c2608942bf808a80bb022422081130846384c01a8037213e15f40638093095e087202bc27d0c8900f6248848b040d00e61138021020100de01a80ba8047038420280b5092a0f02002c00d000a001e0208089008500160028041010206e40df80891efe126401b80b50126008c32c8111000e018c066803d089201740594007887600140dc81bf01123dfc24c8037016a024c0c58111040e019402d812305ed00160208081037206fc24c8037011202d47bf8023031604440648005011a047c05984751be6001c0858d8b0071010e1cd80768057110402b4023801a040c24c8037004619640c5811101123dfc05a8fb700ce394c0d980810042045c03885370a1a175402181450055019602a805b040e09a4091811880c308ac023405788760402029c041018a0e1a021c04300ad01161d080d6808707c413d827919f900f64c2810b1bd900e60358d268047008c20480e4806704ac0014031858e011a015c0c3026100860618064800304140108001001a02cc01581eb02e604b2015c02b004200c401c8001008202cc0f5803d008e0e442a982970526014c2a480b880630004010810502fe15a405981eb025900ae0008021020a159c05981eb005605fc096402b8002159c2528375004202cc0f58087010615ac0fd8105005601f403180a502f6084c2ea402b8002159c030402782460302000c027004202140008033077e0dcc746803080030414000817302ea05c4021400180020efc1ba83730062107c01585650a7d00ae082802b02f604e41d180451426285414c8580810b00840428033804204140b9817502e200cc28a8043801638fc249804301a102161df800d213100ae015807c80ab021402d40218042072403c800d00aa040c06c80b3130a086c7d740d980aa009e0068013008100860e181050042009c00681c900aa0364020800b038e220406dc391018103660c4812d008202cc0d083a10135009e0068041004e0154009c3a1002503460848a1e804f072402a80e7038a04140bf800d0082111c01380b28183280c14c80ec804f01e410d8607004e0f9c1b883a101b901560828079038a071c08a8055005a0894080814d00cd01560e281c703920154068810101f20fa406040d180aa00342528021020a070c06880d90311034602a8105038e07240be8f81018303041c28f3e818301540e381c9070601fa02ac00d0082041403c81c5038e070c08a805502fa021c11281011f0240e400f80c101c60e840114055838604140108189001601e40e281c7001a072408a808700a2089408080db002e031402a828b0a6e1654068837301b10346213816b16d22cdc5e78b2b177e070202ac00d0016070c00b8041038e045414385d500aa0e840484021838a04140b880790066008400681c702e605d4068874f084a0562068c07900660454112874f008203441b883a100f903461e9842707ca10ec0718100816f09dc09640a587b20fa406e408d808218fc03bc3a313e101661ba801a80af0a24023c135016e015c023800d011a0102023c0471341015e07880ff1119011e4e2812700ee034402387030081011e0528047024e29ec76b88b4808f01644e080470082034402b83a1028e0e445424127801a03fc09389c081a304e42a680b3074204f409a80d100260402052c1490149051e091862a80af04f402b40a5827a26ec02bc057111901de05289c080bb16bc21f805c80af02dc09a8089053201dc02b8483138904f607f83a31381046e1b0811a826f1a6c31d8b5a826b1fdc09a81031381) (ReplayFast.packedGroup 5 0x9c80010736000c003800513ed001e0008139073603d2002c001027200f40504003827200041d1839b0006002400280fb0206234c0798a3f017e2bc412990530061001609c80010006001404b84f30201001609c800100060e8407f804d0016048c2a4800500de04a402c80d706ca00ac006800f000e07740e889e10035003e007827c801b026c3284007800e181a004c13900060e8400480ff0206051c005c13900020e441cd80fd11a220ec57590bf00610026001800102720e840a38096800f109403740038272000402181390742013400b84488003022400081390742000c00382070012001c0558003000e01cc00680190722354c013800a801b001c0018207001301cc0ef811b01b5001e001803906ea0dcc01f80090046003402480bd0742037400583d7000e009402b400d80060dd401f802d001201e401d801f07420024277802306ea00e4001800d01ba002c1eb8007004a077c08d801c801b0dd400180a5076200241f0820b0151002600183750072002442a802f168e116c39b81330016048c02b85f91cb5002e001805900e900260018375007e00b41b9805302a6013c730400381120024082817f016e000a004c0090272000c04480131a760e8c036400982720024044803b00aa0034041800b08b6021c27d816900a1002e09c801500160022006c139002a00240448055007600440064015887610fc00a401187a20f6c0bb83ad008900360048139001700d40444009811204e400180830016010400480328017000c09c800d0036043c27d8391074200a405c801700f617e44ce4003827202241d08391002201540058021000600cc28281df0236280a010c02103be046c060402180f60302005c01107420e4408281c902fe01ec060800a80230044000810c80230004243803b0072008401b837306ea0e840438061009600441e98153008e13ec1ed80d680ab121c02a4059809a037202bc54d0da1001e2a68006808f04bc02340558a9a02ba029c54d0b81012e1468046808309dc2e5403d8a9a129201dc54d03f500e62a68572806f153458940358a9a14fa015c54d1d6900967918046804709dc72540218496011a00ec54d0a95005e2a680b2802b1534058400d8a0a0252004c277002d001e0268052800b022400380350046001c21d8005001200d4006808f009a005408180ff2152007402d8121075639b4245804b094e135200ec0911cd90056002800903a2048c1be81c7084a0a34003804d06ca108404e8035011e040c034805b0916001c004809f013210ec00281d1006a0034047846509aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23286 : (runProg 6 (evenMask 217) (s23286,get4 s23286 0) p23286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h40 h64 h70 h78 h80 h87 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u94 := (R u80 (R u78 (R u70 Z711 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u23 := (R u87 Z1148 87)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4985 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1253 u72 72),(R (R (R Z5635 u26 26) u90 90) u124 124),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u43 Z2251 43),(R Z6822 u24 24),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3260⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z5216,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1489,Z5734,Z1489,Z1489⟩,⟨(R u49 Z2530 49),Z7413,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3614⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R Z5351 u26 26) u90 90),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1731,(R Z5844 u124 124),Z1731,Z1731⟩,⟨Z2743,Z7589,Z2743,Z2743⟩,Z3881⟩,⟨⟨Z1035,Z5480,Z1035,Z1035⟩,⟨(R Z2046 u104 104),(R Z6446 u64 64),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u113 Z2934 113),(R Z7778 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4600⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5011,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1365,(R (R (R Z5651 u26 26) u90 90) u124 124),Z1365,Z1365⟩,⟨(R u109 Z2322 109),Z6874,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3327⟩,⟨⟨(R Z348 u72 72),(R (R Z5246 u26 26) u90 90),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1575,Z5763,Z1575,Z1575⟩,⟨(R u49 Z2588 49),Z7445,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3716⟩,⟨⟨(R Z907 u26 26),Z5385,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1782,(R (R Z5869 u124 124) u126 126),Z1782,Z1782⟩,⟨(R Z2782 u126 126),(R (R Z7643 u24 24) u94 94),(R Z2782 u126 126),(R Z2782 u126 126)⟩,(R Z4246 u126 126)⟩,⟨⟨Z1093,(R (R Z5587 u26 26) u90 90),Z1093,Z1093⟩,⟨(R u40 (R u8 Z2068 8) 40),(R Z6574 u94 94),(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,⟨(R u43 Z3005 43),(R Z7829 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R Z4684 u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5033 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1407,Z5683,Z1407,Z1407⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7116 u24 24),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3460⟩,⟨⟨(R u107 Z542 107),(R Z5274 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1607 87),(R Z5787 u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2651,(R Z7485 u64 64),Z2651,Z2651⟩,Z3774⟩,⟨⟨(R u87 Z968 87),(R (R Z5415 u124 124) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u40 Z1856 40),Z6296,(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨(R u87 Z2822 87),(R Z7668 u24 24),(R u87 Z2822 87),(R u87 Z2822 87)⟩,(R (R Z4432 u26 26) u90 90)⟩,⟨⟨(R Z1143 u94 94),(R (R Z5603 u26 26) u90 90),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R (R Z2204 u74 74) u110 110),Z6674,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,Z3076,Z4930⟩⟩,⟨⟨⟨Z165,(R Z5052 u126 126),Z165,Z165⟩,⟨Z1433,(R Z5714 u124 124),Z1433,Z1433⟩,⟨(R u113 Z2512 113),(R (R (R Z7237 u24 24) u64 64) u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3519⟩,⟨⟨Z611,(R Z5305 u126 126),Z611,Z611⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z5814 u124 124) u126 126),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2682 49),(R Z7534 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3835⟩,⟨⟨Z1005,Z5449,Z1005,Z1005⟩,⟨(R u109 Z1918 109),Z6370,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2875,(R Z7732 u64 64),Z2875,Z2875⟩,Z4477⟩,⟨⟨(R u87 Z1191 87),(R (R Z5619 u26 26) u90 90),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2235 107),Z6786,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3179 u64 64),Z4951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4989 u26 26) u90 90) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1279 u26 26),(R (R Z5639 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2272 107),(R Z6839 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3298⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z5221,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R (R Z1513 u77 77) u94 94),Z5738,(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u113 Z2550 113),(R Z7422 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5363,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,(R (R Z5850 u124 124) u126 126),Z1755,Z1755⟩,⟨Z2752,(R Z7600 u94 94),Z2752,Z2752⟩,Z4064⟩,⟨⟨Z1039,(R Z5491 u124 124),Z1039,Z1039⟩,⟨(R u40 (R u8 Z2053 8) 40),(R (R Z6460 u24 24) u94 94),(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,⟨Z2947,(R Z7787 u94 94),Z2947,Z2947⟩,Z4618⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5016,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1378,Z5655,Z1378,Z1378⟩,⟨(R u45 Z2330 45),(R Z6880 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3357⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z5255 u124 124),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1582,Z5768,Z1582,Z1582⟩,⟨(R u113 Z2604 113),(R Z7452 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3733⟩,⟨⟨(R Z930 u90 90),Z5392,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1815 107),Z6014,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2786 u126 126),(R Z7649 u24 24),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z4300⟩,⟨⟨Z1104,(R (R Z5591 u26 26) u90 90),Z1104,Z1104⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6587 u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3037 107),(R Z7850 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩,(R Z4704 u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5039 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1411,(R Z5691 u126 126),Z1411,Z1411⟩,⟨(R (R Z2482 u104 104) u110 110),(R Z7138 u94 94),(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,Z3467⟩,⟨⟨(R u107 Z554 107),Z5279,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u87 Z1612 87),Z5792,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2664,(R Z7492 u94 94),Z2664,Z2664⟩,Z3799⟩,⟨⟨(R u87 Z980 87),(R (R Z5433 u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1877,Z6312,Z1877,Z1877⟩,⟨(R u87 Z2833 87),(R Z7679 u24 24),(R u87 Z2833 87),(R u87 Z2833 87)⟩,(R (R Z4442 u26 26) u90 90)⟩,⟨⟨(R u87 Z1178 87),(R (R Z5607 u26 26) u90 90),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u43 Z2218 43),Z6696,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u45 Z3108 45),(R Z4935 u126 126)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5198,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1456,Z5720,Z1456,Z1456⟩,⟨(R u113 Z2516 113),(R (R (R Z7264 u64 64) u74 74) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3531⟩,⟨⟨(R u45 Z634 45),(R (R Z5310 u124 124) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u80 Z1659 80),Z5819,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2708 113),(R Z7568 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3860⟩,⟨⟨Z1019,Z5455,Z1019,Z1019⟩,⟨Z1939,(R Z6400 u64 64),Z1939,Z1939⟩,⟨Z2884,(R Z7737 u94 94),Z2884,Z2884⟩,Z4520⟩,⟨⟨(R u87 Z1198 87),(R (R (R Z5623 u26 26) u90 90) u126 126),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2239 107),(R Z6794 u24 24),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3184 u64 64),Z4957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4995,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1299,(R (R Z5643 u26 26) u90 90),Z1299,Z1299⟩,⟨(R Z2294 u124 124),Z6846,(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u8 Z305 8),(R (R Z5238 u26 26) u90 90),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1518 u77 77),(R Z5745 u126 126),(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u113 Z2554 113),(R Z7427 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5373,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,(R Z5858 u126 126),Z1770,Z1770⟩,⟨Z2763,Z7608,Z2763,Z2763⟩,Z4120⟩,⟨⟨(R Z1064 u23 23),Z5495,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u40 (R u8 Z2059 8) 40),(R Z6476 u24 24),(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7791 u94 94),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩,(R Z4640 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5023,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1387,Z5665,Z1387,Z1387⟩,⟨(R u45 Z2335 45),Z7078,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3413⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z5263,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1591,(R Z5776 u124 124),Z1591,Z1591⟩,⟨(R u113 Z2617 113),(R Z7458 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3759⟩,⟨⟨(R Z934 u90 90),Z5398,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1828 107),(R Z6134 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2810 u23 23),(R (R Z7653 u24 24) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z4366⟩,⟨⟨(R u70 Z1124 70),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6598 u64 64) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3045 107),(R Z4732 u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5043,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1419,(R Z5700 u126 126),Z1419,Z1419⟩,⟨(R u49 Z2496 49),Z7163,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3495⟩,⟨⟨Z565,Z5285,Z565,Z565⟩,⟨(R u87 Z1616 87),(R Z5799 u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2673,(R Z7507 u24 24),Z2673,Z2673⟩,Z3813⟩,⟨⟨Z991,(R (R Z5438 u26 26) u90 90),Z991,Z991⟩,⟨(R Z1885 u104 104),Z6334,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u40 Z2843 40),(R Z7683 u24 24),(R u40 Z2843 40),(R u40 Z2843 40)⟩,(R (R Z4450 u26 26) u90 90)⟩,⟨⟨(R u87 Z1182 87),(R (R Z5611 u26 26) u90 90),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u107 Z2226 107),(R Z6710 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u45 Z3121 45),Z4941⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5203,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5724,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u113 Z2521 113),(R (R Z7291 u64 64) u74 74),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3572⟩,⟨⟨(R Z747 u16 16),(R (R Z5342 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1670 80),(R Z5829 u124 124),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u113 Z2718 113),(R Z7573 u24 24),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3866⟩,⟨⟨Z1026,Z5459,Z1026,Z1026⟩,⟨(R u70 Z1976 70),Z6410,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2891 u104 104),(R Z7747 u64 64),(R Z2891 u104 104),(R Z2891 u104 104)⟩,Z4560⟩,⟨⟨(R u87 Z1229 87),(R (R Z5627 u26 26) u90 90),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2243 43),(R Z6805 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3235 u64 64),Z4962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5003,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1306,(R (R (R Z5647 u26 26) u90 90) u124 124),Z1306,Z1306⟩,⟨(R u45 Z2311 45),(R Z6851 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u87 Z342 87),(R (R Z5242 u26 26) u90 90),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1534,Z5753,Z1534,Z1534⟩,⟨(R u113 Z2558 113),(R Z7432 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3651⟩,⟨⟨Z895,(R Z5379 u124 124),Z895,Z895⟩,⟨Z1778,(R Z5864 u126 126),Z1778,Z1778⟩,⟨Z2773,(R Z7626 u64 64),Z2773,Z2773⟩,(R (R Z4202 u26 26) u90 90)⟩,⟨⟨(R u87 Z1072 87),(R Z5501 u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u40 (R u8 Z2064 8) 40),(R Z6530 u64 64),(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7796 u64 64) u94 94),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩,(R Z4664 u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5028,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1394,(R Z5677 u124 124),Z1394,Z1394⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7103,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3433⟩,⟨⟨(R u43 Z519 43),Z5268,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1602,(R Z5783 u124 124),Z1602,Z1602⟩,⟨Z2646,Z7479,Z2646,Z2646⟩,Z3764⟩,⟨⟨(R Z959 u23 23),Z5402,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u40 Z1843 40),(R Z6182 u74 74),(R u40 Z1843 40),(R u40 Z1843 40)⟩,⟨Z2818,(R (R Z7658 u24 24) u94 94),Z2818,Z2818⟩,(R (R Z4424 u26 26) u90 90)⟩,⟨⟨(R u70 Z1133 70),(R (R Z5599 u26 26) u90 90),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2178,Z6612,Z2178,Z2178⟩,Z3072,Z4925⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z5048 u124 124),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1423,Z5709,Z1423,Z1423⟩,⟨(R u113 Z2508 113),(R (R Z7193 u74 74) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3501⟩,⟨⟨(R Z590 u16 16),(R Z5295 u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1625,Z5807,Z1625,Z1625⟩,⟨(R Z2678 u124 124),Z7526,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3820⟩,⟨⟨Z998,(R (R Z5442 u26 26) u90 90),Z998,Z998⟩,⟨(R Z1889 u104 104),(R Z6348 u64 64),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2868,(R Z7688 u94 94),Z2868,Z2868⟩,(R (R (R Z4460 u26 26) u90 90) u124 124)⟩,⟨⟨(R u87 Z1186 87),(R (R (R Z5615 u26 26) u90 90) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u107 Z2230 107),Z6780,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3150 109),Z4945⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z5210,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1467,(R Z5729 u124 124),Z1467,Z1467⟩,⟨(R u49 Z2525 49),(R Z7402 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3595⟩,⟨⟨(R Z776 u77 77),(R (R Z5347 u26 26) u90 90),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5835 u124 124) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2726 113),(R (R Z7577 u24 24) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3875⟩,⟨⟨Z1031,Z5475,Z1031,Z1031⟩,⟨Z1996,Z6430,Z1996,Z1996⟩,⟨Z2916,(R Z7768 u64 64),Z2916,Z2916⟩,(R Z4580 u124 124)⟩,⟨⟨(R u87 Z1236 87),(R (R Z5631 u26 26) u90 90),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2247 43),Z6813,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3239,(R (R Z4981 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4986 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1254,(R (R (R Z5636 u26 26) u90 90) u126 126),Z1254,Z1254⟩,⟨(R u43 Z2252 43),(R Z6824 u24 24),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3261⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z5217,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1505,(R Z5735 u124 124),Z1505,Z1505⟩,⟨(R u49 Z2531 49),(R Z7414 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3615⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z5353,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1742,(R Z5845 u126 126),Z1742,Z1742⟩,⟨Z2748,Z7593,Z2748,Z2748⟩,Z3882⟩,⟨⟨Z1036,Z5483,Z1036,Z1036⟩,⟨(R Z2047 u104 104),(R Z6448 u64 64),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u113 Z2937 113),(R Z7779 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4608⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5012,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1368,(R (R (R Z5652 u26 26) u90 90) u126 126),Z1368,Z1368⟩,⟨(R u109 Z2323 109),Z6875,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3328⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z5247,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1576,Z5764,Z1576,Z1576⟩,⟨(R u49 Z2591 49),Z7448,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3718⟩,⟨⟨(R Z908 u26 26),(R Z5387 u124 124),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1784,(R (R Z5872 u124 124) u126 126),Z1784,Z1784⟩,⟨Z2783,(R Z7644 u24 24),Z2783,Z2783⟩,(R Z4248 u126 126)⟩,⟨⟨Z1095,(R (R Z5588 u26 26) u90 90),Z1095,Z1095⟩,⟨(R u40 (R u8 Z2069 8) 40),(R Z6582 u94 94),(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,⟨(R u43 Z3007 43),(R Z7832 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩,Z4692⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5034 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1408,(R Z5684 u124 124),Z1408,Z1408⟩,⟨Z2435,(R Z7128 u94 94),Z2435,Z2435⟩,Z3462⟩,⟨⟨(R u107 Z547 107),(R Z5275 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1609 87),(R Z5788 u126 126),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨Z2652,(R Z7487 u64 64),Z2652,Z2652⟩,Z3793⟩,⟨⟨(R u87 Z969 87),(R Z5416 u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1866,Z6298,Z1866,Z1866⟩,⟨(R u87 Z2823 87),(R Z7669 u24 24),(R u87 Z2823 87),(R u87 Z2823 87)⟩,(R (R Z4434 u26 26) u90 90)⟩,⟨⟨(R u87 Z1175 87),(R (R Z5604 u26 26) u90 90),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R (R Z2206 u74 74) u110 110),Z6676,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,(R Z3077 u64 64),Z4931⟩⟩,⟨⟨⟨Z177,(R (R Z5054 u124 124) u126 126),Z177,Z177⟩,⟨Z1444,(R Z5715 u126 126),Z1444,Z1444⟩,⟨(R u113 Z2513 113),(R (R Z7248 u74 74) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3521⟩,⟨⟨(R Z615 u74 74),Z5306,(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R Z5815 u124 124),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2687 49),(R Z7535 u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3854⟩,⟨⟨Z1009,Z5450,Z1009,Z1009⟩,⟨(R u109 Z1924 109),Z6384,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2877,(R Z7733 u94 94),Z2877,Z2877⟩,Z4496⟩,⟨⟨(R u87 Z1195 87),(R (R Z5620 u26 26) u90 90),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2236 107),Z6788,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3180 u64 64),(R (R Z4953 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4990 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1292,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1292,Z1292⟩,⟨(R u107 Z2273 107),Z6840,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3299⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R Z5235 u26 26) u90 90),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R (R Z1515 u77 77) u94 94),(R Z5741 u126 126),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u113 Z2551 113),(R Z7424 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5367,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,(R Z5851 u124 124),Z1756,Z1756⟩,⟨Z2754,(R Z7601 u94 94),Z2754,Z2754⟩,(R (R Z4070 u26 26) u90 90)⟩,⟨⟨Z1040,(R Z5492 u126 126),Z1040,Z1040⟩,⟨(R u40 Z2054 40),(R Z6464 u24 24),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2952,(R Z7788 u94 94),Z2952,Z2952⟩,Z4620⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5018 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1383,Z5657,Z1383,Z1383⟩,⟨(R u45 Z2331 45),(R Z6883 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3359⟩,⟨⟨Z463,Z5257,Z463,Z463⟩,⟨Z1584,(R Z5771 u124 124),Z1584,Z1584⟩,⟨(R u113 Z2605 113),(R Z7454 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3735⟩,⟨⟨(R Z931 u90 90),Z5393,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1818 107),(R Z6028 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2787,(R Z7650 u24 24),Z2787,Z2787⟩,Z4349⟩,⟨⟨Z1113,(R (R Z5592 u26 26) u90 90),Z1113,Z1113⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6588 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3041 107),(R Z7851 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩,Z4708⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5040 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1412,Z5693,Z1412,Z1412⟩,⟨(R u49 Z2490 49),(R Z7141 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3488⟩,⟨⟨(R u107 Z556 107),(R Z5282 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1613 87),(R Z5793 u124 124),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2666,(R Z7502 u24 24),Z2666,Z2666⟩,Z3800⟩,⟨⟨Z982,(R (R Z5435 u26 26) u90 90),Z982,Z982⟩,⟨Z1879,(R Z6314 u94 94),Z1879,Z1879⟩,⟨Z2834,(R Z7680 u24 24),Z2834,Z2834⟩,(R (R Z4444 u26 26) u90 90)⟩,⟨⟨(R u87 Z1179 87),(R (R Z5608 u26 26) u90 90),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u43 Z2221 43),(R Z6698 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u45 Z3111 45),Z4936⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5199,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1460 u90 90),Z5721,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u113 Z2517 113),(R (R Z7271 u64 64) u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3553⟩,⟨⟨Z724,(R (R Z5314 u26 26) u90 90),Z724,Z724⟩,⟨(R u80 Z1661 80),(R Z5820 u124 124),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2712 113),(R (R Z7569 u24 24) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3861⟩,⟨⟨Z1020,Z5456,Z1020,Z1020⟩,⟨Z1943,(R Z6402 u24 24),Z1943,Z1943⟩,⟨(R Z2887 u104 104),(R Z7738 u94 94),(R Z2887 u104 104),(R Z2887 u104 104)⟩,Z4524⟩,⟨⟨(R u87 Z1199 87),(R (R Z5624 u26 26) u90 90),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2240 107),(R Z6797 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3211,Z4958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4997,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1302 u90 90),(R (R (R Z5644 u26 26) u90 90) u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 Z2300 45),(R Z6847 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u8 Z309 8),(R (R Z5239 u26 26) u90 90),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1521,Z5746,Z1521,Z1521⟩,⟨(R u113 Z2555 113),(R Z7429 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5374,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1771,(R (R Z5860 u124 124) u126 126),Z1771,Z1771⟩,⟨Z2764,(R Z7611 u64 64),Z2764,Z2764⟩,Z4193⟩,⟨⟨(R Z1065 u23 23),(R Z5497 u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u40 Z2061 40),(R Z6478 u24 24),(R u40 Z2061 40),(R u40 Z2061 40)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7792 u94 94),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,(R Z4644 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z5024,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1388,(R Z5669 u124 124),Z1388,Z1388⟩,⟨(R u45 Z2337 45),Z7079,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3418⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5264,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1593 u23 23),(R Z5777 u126 126),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨Z2626,(R (R Z7460 u64 64) u94 94),Z2626,Z2626⟩,Z3760⟩,⟨⟨Z936,Z5399,Z936,Z936⟩,⟨Z1837,Z6138,Z1837,Z1837⟩,⟨Z2815,(R (R Z7655 u24 24) u94 94),Z2815,Z2815⟩,(R (R Z4421 u26 26) u90 90)⟩,⟨⟨(R u70 Z1127 70),(R (R (R Z5596 u26 26) u90 90) u126 126),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2155,(R (R Z6599 u64 64) u94 94),Z2155,Z2155⟩,(R Z3047 u124 124),Z4921⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5044 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1420,Z5701,Z1420,Z1420⟩,⟨(R u49 Z2505 49),Z7167,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3496⟩,⟨⟨Z568,Z5287,Z568,Z568⟩,⟨Z1617,Z5801,Z1617,Z1617⟩,⟨(R Z2675 u124 124),(R Z7508 u24 24),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3816⟩,⟨⟨Z992,(R (R Z5439 u26 26) u90 90),Z992,Z992⟩,⟨(R Z1886 u104 104),Z6338,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u40 Z2846 40),(R (R Z7684 u24 24) u64 64),(R u40 Z2846 40),(R u40 Z2846 40)⟩,(R (R Z4452 u26 26) u90 90)⟩,⟨⟨(R u87 Z1183 87),(R (R Z5612 u26 26) u90 90),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u107 Z2227 107),(R Z6712 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3143 109),Z4942⟩⟩,⟨⟨⟨Z194,(R Z5206 u126 126),Z194,Z194⟩,⟨(R Z1464 u124 124),Z5725,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2522,(R (R Z7292 u64 64) u74 74),Z2522,Z2522⟩,Z3575⟩,⟨⟨(R Z748 u16 16),(R (R Z5344 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u80 Z1671 80),(R Z5830 u126 126),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2719 113),(R Z7574 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3868⟩,⟨⟨Z1027,Z5460,Z1027,Z1027⟩,⟨(R u70 Z1979 70),(R Z6414 u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2892 u104 104),(R Z7762 u64 64),(R Z2892 u104 104),(R Z2892 u104 104)⟩,Z4568⟩,⟨⟨(R u87 Z1231 87),(R (R Z5628 u26 26) u90 90),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u43 Z2244 43),(R Z6806 u24 24),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3236 u64 64),Z4965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5004,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1360,(R (R (R Z5648 u26 26) u90 90) u126 126),Z1360,Z1360⟩,⟨(R u45 Z2312 45),(R Z6852 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3317⟩,⟨⟨(R u87 Z343 87),(R (R Z5243 u26 26) u90 90),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5758 u124 124),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u49 Z2576 49),(R (R Z7433 u24 24) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3670⟩,⟨⟨(R Z904 u26 26),Z5381,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1779,(R (R Z5866 u124 124) u126 126),Z1779,Z1779⟩,⟨Z2776,Z7627,Z2776,Z2776⟩,(R (R Z4203 u26 26) u90 90)⟩,⟨⟨Z1077,(R Z5503 u124 124),Z1077,Z1077⟩,⟨(R u40 (R u8 Z2065 8) 40),(R Z6534 u94 94),(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7802 u64 64),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,Z4676⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5029,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1395,(R Z5678 u126 126),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7108 u24 24),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3434⟩,⟨⟨(R u43 Z522 43),Z5269,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u87 Z1603 87),(R Z5784 u126 126),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨Z2647,Z7480,Z2647,Z2647⟩,Z3765⟩,⟨⟨Z960,(R Z5409 u124 124),Z960,Z960⟩,⟨(R u40 Z1849 40),(R (R Z6186 u24 24) u74 74),(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨Z2819,(R (R (R Z7659 u24 24) u64 64) u94 94),Z2819,Z2819⟩,(R (R Z4426 u26 26) u90 90)⟩,⟨⟨Z1134,(R (R Z5600 u26 26) u90 90),Z1134,Z1134⟩,⟨Z2195,(R Z6626 u64 64),Z2195,Z2195⟩,(R Z3073 u64 64),Z4927⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5049 u126 126),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1430,Z5710,Z1430,Z1430⟩,⟨(R u113 Z2509 113),(R (R Z7218 u74 74) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3505⟩,⟨⟨(R u80 Z597 80),(R Z5296 u126 126),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1626,(R Z5809 u126 126),Z1626,Z1626⟩,⟨(R Z2679 u124 124),Z7527,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3821⟩,⟨⟨Z999,Z5445,Z999,Z999⟩,⟨Z1890,Z6350,Z1890,Z1890⟩,⟨Z2870,(R Z7701 u94 94),Z2870,Z2870⟩,(R (R (R Z4462 u26 26) u90 90) u126 126)⟩,⟨⟨(R u87 Z1187 87),(R (R Z5616 u26 26) u90 90),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2232 107),(R Z6781 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3151 109),Z4946⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5211,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1468,(R Z5730 u126 126),Z1468,Z1468⟩,⟨(R u49 Z2526 49),Z7406,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3601⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R (R Z5348 u26 26) u90 90),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5840 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2731,Z7584,Z2731,Z2731⟩,Z3877⟩,⟨⟨Z1032,Z5476,Z1032,Z1032⟩,⟨(R u40 Z2006 40),Z6434,(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨(R u113 Z2921 113),(R Z7772 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4584 u126 126)⟩,⟨⟨Z1240,(R (R Z5632 u26 26) u90 90),Z1240,Z1240⟩,⟨(R u43 Z2248 43),Z6814,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3241,(R (R Z4982 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4987 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1275 u26 26),(R (R Z5637 u26 26) u90 90),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2269 107),(R Z6825 u24 24),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3262⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z5219 u124 124),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1507,(R Z5736 u126 126),Z1507,Z1507⟩,⟨(R u49 Z2532 49),Z7418,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3616⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5358,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1749,(R Z5847 u124 124),Z1749,Z1749⟩,⟨Z2749,(R Z7596 u64 64),Z2749,Z2749⟩,Z3883⟩,⟨⟨Z1037,(R Z5486 u126 126),Z1037,Z1037⟩,⟨Z2048,(R Z6454 u24 24),Z2048,Z2048⟩,⟨Z2942,(R Z7780 u94 94),Z2942,Z2942⟩,(R Z4612 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5013,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1371,Z5653,Z1371,Z1371⟩,⟨(R u109 Z2325 109),(R Z6877 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3339⟩,⟨⟨(R u1 Z414 1),Z5248,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1578,(R Z5765 u124 124),Z1578,Z1578⟩,⟨(R u113 Z2602 113),Z7449,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3719⟩,⟨⟨Z921,(R Z5388 u126 126),Z921,Z921⟩,⟨(R u43 Z1789 43),Z5978,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2784 u126 126),(R Z7647 u24 24),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z4280⟩,⟨⟨Z1100,(R (R Z5589 u26 26) u90 90),Z1100,Z1100⟩,⟨(R u40 Z2070 40),(R Z6585 u94 94),(R u40 Z2070 40),(R u40 Z2070 40)⟩,⟨(R u43 Z3009 43),(R Z7845 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩,Z4696⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5036,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1409,Z5689,Z1409,Z1409⟩,⟨(R (R Z2458 u16 16) u64 64),Z7129,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3463⟩,⟨⟨(R u107 Z548 107),Z5276,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1610,Z5789,Z1610,Z1610⟩,⟨Z2660,(R Z7488 u64 64),Z2660,Z2660⟩,Z3794⟩,⟨⟨Z971,(R (R Z5431 u26 26) u90 90),Z971,Z971⟩,⟨Z1867,(R Z6302 u24 24),Z1867,Z1867⟩,⟨(R u87 Z2828 87),(R (R Z7672 u24 24) u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩,(R (R Z4436 u26 26) u90 90)⟩,⟨⟨(R u87 Z1176 87),(R (R (R Z5605 u26 26) u90 90) u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u43 Z2213 43),Z6682,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3078 u64 64),Z4932⟩⟩,⟨⟨⟨Z183,(R Z5055 u124 124),Z183,Z183⟩,⟨Z1445,Z5716,Z1445,Z1445⟩,⟨(R u113 Z2514 113),(R (R Z7258 u74 74) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3525⟩,⟨⟨(R u45 Z631 45),(R Z5308 u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1656,(R Z5816 u126 126),Z1656,Z1656⟩,⟨(R u49 Z2688 49),(R (R Z7538 u64 64) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3858⟩,⟨⟨Z1016,(R Z5451 u124 124),Z1016,Z1016⟩,⟨(R u109 Z1930 109),Z6386,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2879,(R Z7734 u94 94),Z2879,Z2879⟩,(R Z4506 u126 126)⟩,⟨⟨(R u87 Z1196 87),(R (R Z5621 u26 26) u90 90),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2237 107),Z6789,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3181 u64 64),Z4954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4992,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1293,(R (R (R Z5641 u26 26) u90 90) u126 126),Z1293,Z1293⟩,⟨(R u107 Z2275 107),Z6843,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3310⟩,⟨⟨Z300,(R (R Z5236 u26 26) u90 90),Z300,Z300⟩,⟨(R (R Z1516 u77 77) u94 94),Z5743,(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u113 Z2552 113),(R (R Z7425 u24 24) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5368,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1768,(R Z5852 u126 126),Z1768,Z1768⟩,⟨Z2755,(R Z7602 u94 94),Z2755,Z2755⟩,Z4092⟩,⟨⟨Z1041,Z5493,Z1041,Z1041⟩,⟨(R u40 (R u8 Z2056 8) 40),(R Z6466 u24 24),(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,⟨Z2957,(R Z7789 u94 94),Z2957,Z2957⟩,Z4632⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z5020,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1384,Z5658,Z1384,Z1384⟩,⟨(R u45 Z2332 45),Z7069,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3388⟩,⟨⟨Z474,Z5258,Z474,Z474⟩,⟨Z1585,(R Z5772 u126 126),Z1585,Z1585⟩,⟨(R u113 Z2613 113),(R Z7456 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3756⟩,⟨⟨Z932,(R Z5394 u124 124),Z932,Z932⟩,⟨(R u107 Z1819 107),Z6110,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2795,(R (R Z7651 u24 24) u64 64),Z2795,Z2795⟩,Z4351⟩,⟨⟨(R (R Z1119 u6 6) u24 24),(R (R Z5593 u26 26) u90 90),(R (R Z1119 u6 6) u24 24),(R (R Z1119 u6 6) u24 24)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6594 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3042 107),(R Z4712 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5041,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1413,Z5694,Z1413,Z1413⟩,⟨(R u49 Z2491 49),(R Z7142 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3489⟩,⟨⟨(R u107 Z557 107),(R Z5283 u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1614,(R Z5794 u126 126),Z1614,Z1614⟩,⟨Z2667,(R (R Z7503 u24 24) u94 94),Z2667,Z2667⟩,Z3810⟩,⟨⟨Z986,(R (R Z5436 u26 26) u90 90),Z986,Z986⟩,⟨Z1883,Z6318,Z1883,Z1883⟩,⟨Z2840,(R (R Z7681 u24 24) u64 64),Z2840,Z2840⟩,(R (R Z4448 u26 26) u90 90)⟩,⟨⟨(R u87 Z1180 87),(R (R Z5609 u26 26) u90 90),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2224 43),(R Z6700 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u45 Z3113 45),(R (R Z4939 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5200,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5722 u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u113 Z2518 113),(R (R Z7286 u64 64) u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3555⟩,⟨⟨Z741,(R (R Z5340 u26 26) u90 90),Z741,Z741⟩,⟨(R u80 Z1668 80),Z5822,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2713 113),(R Z7570 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3863⟩,⟨⟨Z1021,Z5457,Z1021,Z1021⟩,⟨Z1949,(R Z6404 u24 24),Z1949,Z1949⟩,⟨(R Z2889 u104 104),(R Z7739 u94 94),(R Z2889 u104 104),(R Z2889 u104 104)⟩,Z4540⟩,⟨⟨(R u87 Z1200 87),(R (R Z5625 u26 26) u90 90),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2241 107),Z6801,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3232 u64 64),Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4999 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1304 u90 90),(R (R (R Z5645 u26 26) u90 90) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2301 45),(R Z6848 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3314 u126 126)⟩,⟨⟨(R Z326 u23 23),(R (R Z5240 u26 26) u90 90),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1523,Z5749,Z1523,Z1523⟩,⟨(R u113 Z2556 113),(R Z7430 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5375,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1772,(R Z5862 u126 126),Z1772,Z1772⟩,⟨Z2770,Z7613,Z2770,Z2770⟩,Z4195⟩,⟨⟨(R Z1068 u23 23),Z5499,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u40 (R u8 Z2062 8) 40),(R Z6480 u24 24),(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z7793 u64 64) u94 94),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,Z4648⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z5025,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1390,Z5671,Z1390,Z1390⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7086 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3420⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z5266 u126 126),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1599,(R Z5780 u124 124),Z1599,Z1599⟩,⟨Z2628,Z7469,Z2628,Z2628⟩,Z3762⟩,⟨⟨(R Z957 u23 23),(R Z5400 u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u40 Z1838 40),Z6154,(R u40 Z1838 40),(R u40 Z1838 40)⟩,⟨Z2816,(R (R Z7656 u24 24) u94 94),Z2816,Z2816⟩,(R (R Z4422 u26 26) u90 90)⟩,⟨⟨Z1128,(R (R Z5597 u26 26) u90 90),Z1128,Z1128⟩,⟨Z2175,(R (R Z6600 u64 64) u94 94),Z2175,Z2175⟩,Z3061,Z4922⟩⟩,⟨⟨⟨Z139,Z5046,Z139,Z139⟩,⟨Z1421,(R (R Z5705 u124 124) u126 126),Z1421,Z1421⟩,⟨(R u113 Z2506 113),(R Z7169 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3498⟩,⟨⟨Z579,(R Z5290 u126 126),Z579,Z579⟩,⟨(R u87 Z1618 87),(R Z5804 u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2676 u124 124),(R (R Z7511 u24 24) u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3817⟩,⟨⟨Z993,(R (R (R Z5440 u26 26) u90 90) u124 124),Z993,Z993⟩,⟨Z1887,Z6342,Z1887,Z1887⟩,⟨(R u40 Z2852 40),(R (R Z7686 u24 24) u64 64),(R u40 Z2852 40),(R u40 Z2852 40)⟩,(R (R Z4456 u26 26) u90 90)⟩,⟨⟨(R u87 Z1184 87),(R (R Z5613 u26 26) u90 90),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u107 Z2228 107),(R Z6739 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3145 109),Z4943⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5207,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5727,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u49 Z2523 49),(R Z7399 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3578⟩,⟨⟨(R Z749 u16 16),(R (R Z5345 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1673 u94 94),Z5831,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2720 113),(R Z7575 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3873⟩,⟨⟨Z1028,Z5463,Z1028,Z1028⟩,⟨(R u70 Z1988 70),Z6418,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2893,Z7764,Z2893,Z2893⟩,Z4572⟩,⟨⟨(R u87 Z1232 87),(R (R (R Z5629 u26 26) u90 90) u124 124),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2245 43),(R Z6809 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3237,(R (R Z4979 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5007,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1361,(R (R Z5649 u26 26) u90 90),Z1361,Z1361⟩,⟨(R u109 Z2319 109),(R Z6853 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3322⟩,⟨⟨(R u87 Z345 87),(R (R (R Z5244 u26 26) u90 90) u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1572,(R Z5759 u126 126),Z1572,Z1572⟩,⟨(R u49 Z2578 49),(R Z7435 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3690⟩,⟨⟨(R Z905 u26 26),Z5382,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1780,(R Z5867 u124 124),Z1780,Z1780⟩,⟨Z2779,(R Z7629 u64 64),Z2779,Z2779⟩,(R (R Z4204 u26 26) u90 90)⟩,⟨⟨(R u87 Z1082 87),(R Z5504 u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u40 Z2066 40),Z6552,(R u40 Z2066 40),(R u40 Z2066 40)⟩,⟨Z2999,(R Z7814 u64 64),Z2999,Z2999⟩,Z4680⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5031,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1397,Z5680,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7109 u24 24) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3437⟩,⟨⟨(R u43 Z525 43),Z5270,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1605,Z5785,Z1605,Z1605⟩,⟨Z2648,(R Z7482 u64 64),Z2648,Z2648⟩,Z3767⟩,⟨⟨(R Z962 u23 23),(R Z5410 u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u40 Z1850 40),(R (R Z6198 u74 74) u94 94),(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨(R u87 Z2820 87),(R Z7663 u24 24),(R u87 Z2820 87),(R u87 Z2820 87)⟩,(R (R Z4428 u26 26) u90 90)⟩,⟨⟨(R u70 Z1137 70),(R (R Z5601 u26 26) u90 90),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z2202 u110 110),Z6638,(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R Z3074 u64 64),Z4928⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5050,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1431,Z5712,Z1431,Z1431⟩,⟨(R u113 Z2510 113),(R (R (R Z7229 u24 24) u74 74) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3506⟩,⟨⟨Z599,Z5297,Z599,Z599⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5811 u124 124),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2680 u124 124),(R Z7530 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3825⟩,⟨⟨Z1003,Z5447,Z1003,Z1003⟩,⟨(R u45 Z1905 45),Z6364,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2871,Z7708,Z2871,Z2871⟩,(R (R (R Z4464 u26 26) u90 90) u126 126)⟩,⟨⟨(R u87 Z1188 87),(R (R Z5617 u26 26) u90 90),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2233 107),Z6783,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3153 u126 126),Z4947⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5213,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1471,Z5731,Z1471,Z1471⟩,⟨(R u49 Z2528 49),(R Z7410 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3612⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R (R Z5349 u26 26) u90 90) u124 124),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5841 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2734,(R Z7587 u64 64),Z2734,Z2734⟩,Z3878⟩,⟨⟨Z1033,(R Z5478 u124 124),Z1033,Z1033⟩,⟨(R Z2043 u104 104),Z6438,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u113 Z2924 113),(R (R Z7775 u64 64) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4588⟩,⟨⟨Z1242,(R (R Z5633 u26 26) u90 90),Z1242,Z1242⟩,⟨(R u43 Z2249 43),(R Z6819 u24 24),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3250,(R (R Z4983 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4988 u26 26) u90 90) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1278 u26 26),(R (R Z5638 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2270 107),(R (R Z6828 u24 24) u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3263⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R Z5220 u126 126),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1510,Z5737,Z1510,Z1510⟩,⟨(R u113 Z2549 113),Z7420,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3618⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R Z5360 u124 124),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1754,(R Z5848 u126 126),Z1754,Z1754⟩,⟨Z2750,(R Z7598 u94 94),Z2750,Z2750⟩,Z3885⟩,⟨⟨Z1038,Z5489,Z1038,Z1038⟩,⟨(R u40 Z2051 40),(R (R Z6458 u24 24) u94 94),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2946,(R (R Z7781 u64 64) u94 94),Z2946,Z2946⟩,(R Z4616 u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5014,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1377,Z5654,Z1377,Z1377⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6878,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3351⟩,⟨⟨(R u65 Z446 65),Z5253,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1579,Z5767,Z1579,Z1579⟩,⟨(R u113 Z2603 113),Z7451,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3722⟩,⟨⟨Z922,Z5389,Z922,Z922⟩,⟨Z1807,(R Z5994 u94 94),Z1807,Z1807⟩,⟨(R Z2785 u126 126),(R Z7648 u24 24),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z4296⟩,⟨⟨Z1102,(R (R Z5590 u26 26) u90 90),Z1102,Z1102⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6586 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3018 43),(R Z7848 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩,(R Z4700 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5038,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1410,(R Z5690 u124 124),Z1410,Z1410⟩,⟨(R u80 Z2480 80),Z7135,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3465⟩,⟨⟨(R u107 Z551 107),Z5277,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1611,Z5791,Z1611,Z1611⟩,⟨Z2661,(R Z7489 u24 24),Z2661,Z2661⟩,Z3795⟩,⟨⟨(R u87 Z979 87),(R (R Z5432 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1873,(R Z6304 u24 24),Z1873,Z1873⟩,⟨(R u87 Z2831 87),(R Z7678 u24 24),(R u87 Z2831 87),(R u87 Z2831 87)⟩,(R (R Z4440 u26 26) u90 90)⟩,⟨⟨(R u87 Z1177 87),(R (R (R Z5606 u26 26) u90 90) u126 126),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u43 Z2214 43),Z6694,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3105,(R Z4934 u124 124)⟩⟩,⟨⟨⟨Z187,(R (R Z5195 u26 26) u90 90),Z187,Z187⟩,⟨Z1447,Z5717,Z1447,Z1447⟩,⟨(R u113 Z2515 113),(R (R Z7261 u74 74) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3528⟩,⟨⟨(R u45 Z633 45),Z5309,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u80 Z1657 80),Z5818,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2694 49),(R Z7563 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3859⟩,⟨⟨Z1018,Z5453,Z1018,Z1018⟩,⟨(R u109 Z1931 109),Z6394,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2881,(R Z7736 u94 94),Z2881,Z2881⟩,(R Z4508 u126 126)⟩,⟨⟨(R u87 Z1197 87),(R (R (R Z5622 u26 26) u90 90) u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2238 107),(R Z6792 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3182 u64 64),Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4994,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1296,(R (R Z5642 u26 26) u90 90),Z1296,Z1296⟩,⟨(R u107 Z2277 107),Z6844,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u8 Z302 8),(R (R Z5237 u26 26) u90 90),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R Z1517 u77 77) u94 94),(R Z5744 u124 124),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u113 Z2553 113),(R Z7426 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5372,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1769,(R Z5854 u124 124),Z1769,Z1769⟩,⟨Z2757,(R (R Z7604 u64 64) u94 94),Z2757,Z2757⟩,(R Z4116 u126 126)⟩,⟨⟨Z1042,Z5494,Z1042,Z1042⟩,⟨(R u40 (R u8 Z2058 8) 40),(R Z6474 u24 24),(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,⟨Z2958,(R (R Z7790 u64 64) u94 94),Z2958,Z2958⟩,Z4636⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5021,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1385,Z5662,Z1385,Z1385⟩,⟨(R u45 Z2334 45),(R Z7073 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3412⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z5259,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1588,Z5773,Z1588,Z1588⟩,⟨(R u113 Z2616 113),(R Z7457 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3758⟩,⟨⟨(R Z933 u90 90),(R Z5395 u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1827 107),Z6118,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2801,(R (R Z7652 u24 24) u94 94),Z2801,Z2801⟩,Z4365⟩,⟨⟨Z1122,(R (R Z5594 u26 26) u90 90),Z1122,Z1122⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6597 u64 64) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3044 107),(R Z4716 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5042,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1418,(R Z5699 u124 124),Z1418,Z1418⟩,⟨(R u49 Z2495 49),(R (R Z7144 u64 64) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3491⟩,⟨⟨(R u107 Z558 107),Z5284,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1615 87),Z5798,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2670,(R Z7505 u24 24),Z2670,Z2670⟩,Z3811⟩,⟨⟨Z989,(R (R Z5437 u26 26) u90 90),Z989,Z989⟩,⟨(R Z1884 u104 104),Z6332,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2841,(R Z7682 u24 24),Z2841,Z2841⟩,(R (R Z4449 u26 26) u90 90)⟩,⟨⟨(R u87 Z1181 87),(R (R Z5610 u26 26) u90 90),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2225 43),(R Z6708 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u45 Z3115 45),Z4940⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5201,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5723 u126 126),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u113 Z2520 113),(R (R Z7289 u64 64) u74 74),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3560⟩,⟨⟨(R Z746 u16 16),(R (R Z5341 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1669,Z5828,Z1669,Z1669⟩,⟨(R u113 Z2714 113),(R Z7571 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3864⟩,⟨⟨Z1022,Z5458,Z1022,Z1022⟩,⟨(R u40 Z1955 40),Z6406,(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨(R Z2890 u104 104),(R (R Z7740 u64 64) u94 94),(R Z2890 u104 104),(R Z2890 u104 104)⟩,Z4556⟩,⟨⟨(R u87 Z1228 87),(R (R Z5626 u26 26) u90 90),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2242,Z6802,Z2242,Z2242⟩,(R Z3234 u64 64),Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5002,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1305 u90 90),(R (R Z5646 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 Z2308 45),(R Z6849 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u87 Z340 87),(R (R Z5241 u26 26) u90 90),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1528,(R Z5752 u126 126),Z1528,Z1528⟩,⟨(R u113 Z2557 113),(R Z7431 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5377,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1774,(R Z5863 u124 124),Z1774,Z1774⟩,⟨Z2772,Z7623,Z2772,Z2772⟩,(R (R Z4201 u26 26) u90 90)⟩,⟨⟨(R u87 Z1070 87),(R Z5500 u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u40 Z2063 40),(R Z6486 u24 24),(R u40 Z2063 40),(R u40 Z2063 40)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7795 u64 64) u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩,(R Z4662 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5026 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1393,Z5674,Z1393,Z1393⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7098 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3432⟩,⟨⟨Z512,Z5267,Z512,Z512⟩,⟨(R u87 Z1600 87),Z5782,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2645,(R Z7473 u64 64),Z2645,Z2645⟩,Z3763⟩,⟨⟨(R Z958 u23 23),(R Z5401 u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1840,(R Z6168 u64 64),Z1840,Z1840⟩,⟨(R u87 Z2817 87),(R (R Z7657 u24 24) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩,(R (R Z4423 u26 26) u90 90)⟩,⟨⟨(R u70 Z1131 70),(R (R Z5598 u26 26) u90 90),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2176,Z6610,Z2176,Z2176⟩,Z3067,(R (R Z4924 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,Z5047,Z141,Z141⟩,⟨Z1422,Z5708,Z1422,Z1422⟩,⟨(R u113 Z2507 113),(R Z7172 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3500⟩,⟨⟨(R Z588 u16 16),Z5292,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1621,(R Z5805 u126 126),Z1621,Z1621⟩,⟨Z2677,(R Z7522 u94 94),Z2677,Z2677⟩,Z3818⟩,⟨⟨Z997,(R (R (R Z5441 u26 26) u90 90) u126 126),Z997,Z997⟩,⟨(R Z1888 u104 104),(R Z6346 u64 64),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2867,(R (R Z7687 u24 24) u64 64),Z2867,Z2867⟩,(R (R (R Z4458 u26 26) u90 90) u124 124)⟩,⟨⟨(R u87 Z1185 87),(R (R (R Z5614 u26 26) u90 90) u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u107 Z2229 107),Z6779,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3147 109),Z4944⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z5209 u26 26) u90 90),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1466,Z5728,Z1466,Z1466⟩,⟨(R u49 Z2524 49),Z7401,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3591⟩,⟨⟨(R u80 Z758 80),(R (R Z5346 u26 26) u90 90),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5833 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2725 113),(R Z7576 u24 24),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3874⟩,⟨⟨Z1030,Z5473,Z1030,Z1030⟩,⟨(R (R Z1990 u104 104) u110 110),Z6422,(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,⟨(R u49 Z2902 49),(R Z7765 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4576⟩,⟨⟨(R u87 Z1234 87),(R (R (R Z5630 u26 26) u90 90) u126 126),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2246 43),Z6811,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3238,(R (R Z4980 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5009 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1362,(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),Z1362,Z1362⟩,⟨(R u109 Z2320 109),(R (R Z6855 u64 64) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3326⟩,⟨⟨(R u87 Z346 87),(R (R (R Z5245 u26 26) u90 90) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1573,Z5761,Z1573,Z1573⟩,⟨(R u49 Z2579 49),(R Z7444 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3708⟩,⟨⟨Z906,Z5384,Z906,Z906⟩,⟨Z1781,(R Z5868 u126 126),Z1781,Z1781⟩,⟨(R Z2781 u126 126),(R Z7632 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z4236⟩,⟨⟨(R u87 Z1083 87),Z5505,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u40 (R u8 Z2067 8) 40),Z6554,(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,⟨(R u43 Z3002 43),(R Z7817 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩,(R Z4682 u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5032,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1400,Z5682,Z1400,Z1400⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7114 u24 24),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3439⟩,⟨⟨(R u43 Z531 43),Z5273,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u87 Z1606 87),(R (R Z5786 u124 124) u126 126),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2650,Z7483,Z2650,Z2650⟩,Z3773⟩,⟨⟨(R u87 Z967 87),(R Z5413 u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1853,(R Z6218 u74 74),Z1853,Z1853⟩,⟨Z2821,(R (R Z7666 u24 24) u64 64),Z2821,Z2821⟩,(R (R Z4430 u26 26) u90 90)⟩,⟨⟨(R u70 Z1140 70),(R (R Z5602 u26 26) u90 90),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R (R Z2203 u74 74) u110 110),Z6648,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,(R Z3075 u64 64),Z4929⟩⟩,⟨⟨⟨Z161,(R Z5051 u124 124),Z161,Z161⟩,⟨Z1432,Z5713,Z1432,Z1432⟩,⟨(R u113 Z2511 113),(R (R Z7234 u24 24) u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3517⟩,⟨⟨(R u80 Z608 80),(R Z5304 u124 124),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z5812 u126 126),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨Z2681,(R Z7532 u94 94),Z2681,Z2681⟩,Z3830⟩,⟨⟨Z1004,Z5448,Z1004,Z1004⟩,⟨Z1913,(R Z6366 u94 94),Z1913,Z1913⟩,⟨Z2873,(R Z7711 u64 64),Z2873,Z2873⟩,(R (R Z4466 u26 26) u90 90)⟩,⟨⟨(R u87 Z1190 87),(R (R Z5618 u26 26) u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2234 107),(R Z6784 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3176,(R Z4949 u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5214,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1477,Z5733,Z1477,Z1477⟩,⟨(R u49 Z2529 49),(R Z7411 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3613⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R (R Z5350 u26 26) u90 90) u126 126),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5843,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2742,(R Z7588 u94 94),Z2742,Z2742⟩,Z3880⟩,⟨⟨Z1034,(R Z5479 u126 126),Z1034,Z1034⟩,⟨(R Z2044 u104 104),Z6442,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u113 Z2928 113),(R Z7777 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4592⟩,⟨⟨Z1245,(R (R Z5634 u26 26) u90 90),Z1245,Z1245⟩,⟨(R u43 Z2250 43),(R (R Z6820 u24 24) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3258,(R (R Z4984 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23286 ok23286)
