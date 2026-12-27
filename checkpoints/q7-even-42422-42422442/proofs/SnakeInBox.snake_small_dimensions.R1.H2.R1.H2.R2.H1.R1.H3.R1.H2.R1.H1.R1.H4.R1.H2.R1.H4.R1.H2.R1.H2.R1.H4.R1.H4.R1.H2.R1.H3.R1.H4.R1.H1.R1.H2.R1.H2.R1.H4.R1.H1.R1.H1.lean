import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s30086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620801224734) (lf 57349) (lf 57349)) (node (lf 97318524510351) (lf 1008889885857775640) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560262138234951729288) (lf 837769594302578742) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856946225) (lf 801722101559345172) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1450127) (lf 819750800632234030) (lf 1450127) (lf 1450127)) (node (lf 1499191) (lf 900806791993557022) (lf 1499191) (lf 1499191)) (node (lf 729159) (lf 102262635364410) (lf 729159) (lf 729159)) (node (lf 14093884494345342271550) (lf 1099008062457217060) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1302559) (lf 1008913531800387648) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 954855485617045544) (lf 105015911276715) (lf 105015911276715)) (node (lf 761933) (lf 8265096221399022469198) (lf 761933) (lf 761933)) (node (lf 3424565) (lf 855780690384879664) (lf 3424565) (lf 3424565))) (node (node (lf 57728185999397) (lf 9371657641756916432920) (lf 57728185999397) (lf 57728185999397)) (node (lf 140200551768223) (lf 8053686316) (lf 140200551768223) (lf 140200551768223)) (node (lf 15503777959) (lf 8560027915313891016712) (lf 15503777959) (lf 15503777959)) (node (lf 3228009) (lf 1062977062656868412) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2617368583) (lf 1008913529518686238) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715651726) (lf 1143997876692451352) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465414) (lf 100063074943030) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880243) (lf 6494001601647080685604) (lf 16577880243) (lf 16577880243))) (node (node (lf 5704425491) (lf 95668451344430) (lf 5704425491) (lf 5704425491)) (node (lf 135802102669479) (lf 8265096195010743402526) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728663) (lf 7822347334334842257472) (lf 1728663) (lf 1728663)) (node (lf 141304291655872) (lf 828753594928267302) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 158336117375006) (lf 109962102505544) (lf 158336117375006) (lf 158336117375006)) (node (lf 4362575917) (lf 1144006672785473576) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942040) (lf 1004392885984198664) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309887) (lf 1153049059767681072) (lf 3309887) (lf 3309887))) (node (node (lf 128105521225897) (lf 954846689523761176) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197695665) (lf 139646433427500) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108407095464) (lf 8707691939896383438856) (lf 128108407095464) (lf 128108407095464)) (node (lf 3449251) (lf 1153051259730493502) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205152082650513412) (lf 927848736896958504) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11216124835161333678120) (lf 86866519228446) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 62127843434573) (lf 1144014369366868022) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114783987) (lf 7231916400593078714404) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671546515) (lf 1008913531129298998) (lf 10671546515) (lf 10671546515)) (node (lf 31339772715033) (lf 954855485616783400) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901657) (lf 109958679593032) (lf 8120901657) (lf 8120901657)) (node (lf 3293455) (lf 1098975077510545450) (lf 3293455) (lf 3293455))) (node (node (lf 125355601207458) (lf 113262784806990) (lf 125355601207458) (lf 125355601207458)) (node (lf 34638576148511) (lf 927841584031383596) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925315) (lf 1062972119417978928) (lf 1925315) (lf 1925315)) (node (lf 3391821) (lf 1098982774628925490) (lf 3391821) (lf 3391821))) (node (node (lf 128655344099490) (lf 7379517368183718068248) (lf 128655344099490) (lf 128655344099490)) (node (lf 1026937276696404162) (lf 900815588086579246) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315742797) (lf 8707908112678497615880) (lf 7315742797) (lf 7315742797)) (node (lf 3441023) (lf 1099008067020619880) (lf 3441023) (lf 3441023)))) (node (node (node (lf 43432789794827) (lf 109962102112300) (lf 43432789794827) (lf 43432789794827)) (node (lf 1089973376418857106) (lf 819742001116659742) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 942163) (lf 954865381221695546) (lf 942163) (lf 942163)) (node (lf 17114816747) (lf 855774093315112996) (lf 17114816747) (lf 17114816747))) (node (node (lf 119309428007049) (lf 102265521045562) (lf 119309428007049) (lf 119309428007049)) (node (lf 105565532897448) (lf 837761894768394280) (lf 105565532897448) (lf 105565532897448)) (node (lf 1007643) (lf 1144024264971518024) (lf 1007643) (lf 1007643)) (node (lf 3326245) (lf 8707800044979138199594) (lf 3326245) (lf 3326245))) (node (node (lf 8486322021408760414342) (lf 1144037463741677664) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200686117051) (lf 927847081589604396) (lf 140200686117051) (lf 140200686117051)) (node (lf 15638241445) (lf 1071984262045827155) (lf 15638241445) (lf 15638241445)) (node (lf 3359063) (lf 1153049060304551992) (lf 3359063) (lf 3359063))) (node (node (lf 61026184060971) (lf 864774696439644184) (lf 61026184060971) (lf 61026184060971)) (node (lf 99135754527527676485877768) (lf 9371873826633658515502) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 69826572574767) (lf 1044913185855340558) (lf 69826572574767) (lf 69826572574767)) (lf 900827138058944536)))) (node (node (node (node (lf 1204359) (lf 819744752982736926) (lf 1204359) (lf 1204359)) (node (lf 131404458762415) (lf 7822347312344609701912) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302231115) (lf 8265006136212335362102) (lf 5302231115) (lf 5302231115)) (node (lf 62129722695761) (lf 8707691946493453205524) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14027202703) (lf 864786796906020910) (lf 14027202703) (lf 14027202703)) (node (lf 93696104730989123407855654) (lf 900806794409476126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 974931) (lf 7600959383852160712768) (lf 974931) (lf 974931)) (node (lf 141304358985919) (lf 7010528451209908797478) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 4228112399) (lf 107215269593152) (lf 4228112399) (lf 4228112399)) (node (lf 855786745484361882) (lf 1144006672785178664) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 794719) (lf 113257751642190) (lf 794719) (lf 794719)) (node (lf 3408183) (lf 1062946276330930224) (lf 3408183) (lf 3408183))) (node (node (lf 57728185999369) (lf 756688305382555672) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356260921) (lf 113257214492716) (lf 35738356260921) (lf 35738356260921)) (node (lf 66528037642281) (lf 8560036922513145774088) (lf 66528037642281) (lf 66528037642281)) (node (lf 3285391) (lf 1071986461069115452) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134610055) (lf 107212987891742) (lf 10134610055) (lf 10134610055)) (node (lf 26941189365801) (lf 7379454321087469649950) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912858300615) (lf 8265069186607118663734) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443654356) (lf 1153012775078117412) (lf 16443654356) (lf 16443654356))) (node (node (lf 117108257235091) (lf 837769597188259894) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925158) (lf 1008893185466564638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023575) (lf 8265096213702441074752) (lf 2023575) (lf 2023575)) (node (lf 3252619) (lf 855775192826740774) (lf 3252619) (lf 3252619))) (node (node (lf 352291) (lf 113262784528460) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 900815587817930796) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 1044957718224109576) (lf 876647) (lf 876647)) (node (lf 3440961) (lf 140753864359984) (lf 3440961) (lf 3440961))) (node (node (lf 8560081976655523119240) (lf 1143997876691894296) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1153027620231119024) (lf 7600878309163263246382) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315742763) (lf 1044909887320457224) (lf 7315742763) (lf 7315742763)) (node (lf 3187075) (lf 1098992671441682500) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11342520455) (lf 107213658914856) (lf 11342520455) (lf 11342520455)) (node (lf 12953460911) (lf 86868935147550) (lf 12953460911) (lf 12953460911)) (node (lf 53331750395977) (lf 7822284280641524072506) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144050111280365750) (lf 1098975077107892260) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12282159239) (lf 1144014371850010678) (lf 12282159239) (lf 12282159239)) (node (lf 8120705081) (lf 1144006672784916520) (lf 8120705081) (lf 8120705081)) (node (lf 15101272265) (lf 8265069196502723313736) (lf 15101272265) (lf 15101272265)) (node (lf 3359007) (lf 8707664936990316838954) (lf 3359007) (lf 3359007))) (node (node (lf 88858040197222780681601030) (lf 1008922875703066708) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705567) (lf 100063611633708) (lf 69823216705567) (lf 69823216705567)) (node (lf 1597603) (lf 134152767299640) (lf 1597603) (lf 1597603)) (node (lf 3359055) (lf 855785088431390776) (lf 3359055) (lf 3359055))) (node (node (lf 59926672416811) (lf 819738702581776408) (lf 59926672416811) (lf 59926672416811)) (node (lf 13490512007) (lf 900815590502498350) (lf 13490512007) (lf 13490512007)) (node (lf 62129722466349) (lf 6272631653468280750094) (lf 62129722466349) (lf 62129722466349)) (node (lf 734173610880778264) (lf 1099009166800699500) (lf 734173610880778264) (lf 734173610880778264)))) (node (node (node (lf 9961593105864873598986) (lf 113260637044780) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825623061) (lf 837756397210255390) (lf 3825623061) (lf 3825623061)) (node (lf 1728659) (lf 1144016568389828666) (lf 1728659) (lf 1728659)) (node (lf 1144052310303654074) (lf 1062939679261163556) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 972878684850667656) (lf 1144016570873266234) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105565532782744) (lf 837761897721184296) (lf 105565532782744) (lf 105565532782744)) (node (lf 1810587) (lf 113257214492748) (lf 1810587) (lf 1810587)) (node (lf 3260711) (lf 1099008062859870250) (lf 3260711) (lf 3260711))) (node (node (lf 31338833174565) (lf 139651063988336) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691307167) (lf 105561169854508) (lf 106115691307167) (lf 106115691307167)) (node (lf 16443547845) (lf 134156258009196) (lf 16443547845) (lf 16443547845)) (node (lf 3359067) (lf 140753864425528) (lf 3359067) (lf 3359067))) (node (node (lf 34637904994319) (lf 864774698855563288) (lf 34637904994319) (lf 34637904994319)) (node (lf 128107132035271) (lf 1008901981559586862) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826438094895) (lf 8707908115977032499214) (lf 69826438094895) (lf 69826438094895)) (lf 954870333587488792)))) (node (node (node (node (lf 1597587) (lf 864780749256523806) (lf 1597587) (lf 1597587)) (node (lf 131403384971431) (lf 8265096191712208519192) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 7822320307239519846454) (lf 59928820162629) (lf 59928820162629)) (node (lf 13577312605488510992464) (lf 1062930883168141332) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14027202697) (lf 107214061273134) (lf 14027202697) (lf 14027202697)) (node (lf 105015777091763) (lf 954849988058906654) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038938879508502) (lf 900825486644019264) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445881521099734106334) (lf 7674638259462424887334) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 999903581552459926) (lf 927851485340483656) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1126002723126591642) (lf 8265096200508301541416) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843423) (lf 9371954912317672259668) (lf 1843423) (lf 1843423)) (node (lf 3391803) (lf 1098982774494707760) (lf 3391803) (lf 3391803))) (node (node (lf 101716705222823) (lf 9371702677753190219800) (lf 101716705222823) (lf 101716705222823)) (node (lf 4362592305) (lf 116555749425196) (lf 4362592305) (lf 4362592305)) (node (lf 108807751488355205487591464) (lf 8560054936911655288840) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457393) (lf 17181868092) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13356032135) (lf 107213658357800) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446959) (lf 756691606333358110) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092566125297862) (lf 8265096208204882935862) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 7674611236765148987428) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 900819991971561526) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1144001175227400222) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 1008911877164236864) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 8560226090190170095654) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 123158389325900) (lf 1400995) (lf 1400995)) (node (lf 69823350956091) (lf 1008901980485435436) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990885) (lf 116009483075620) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 1098979476093993010) (lf 3547567) (lf 3547567))) (node (node (lf 32438747504683) (lf 7379481339386699038744) (lf 32438747504683) (lf 32438747504683)) (node (lf 1630403) (lf 819750797746552878) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 7674701293364533772296) (lf 15906726091) (lf 15906726091)) (node (lf 3416479) (lf 140753864523844) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11342651529) (lf 95668450738220) (lf 11342651529) (lf 11342651529)) (node (lf 3959873587) (lf 7379481342685233922078) (lf 3959873587) (lf 3959873587)) (node (lf 12396716465226540220488) (lf 900822185156345914) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13872496543862660726840) (lf 8707664933691781955620) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1677893641) (lf 900822190994817082) (lf 1677893641) (lf 1677893641)) (node (lf 66524816023593) (lf 7379517376979811090472) (lf 66524816023593) (lf 66524816023593)) (node (lf 761939) (lf 8265096218100487585864) (lf 761939) (lf 761939)) (node (lf 3522847) (lf 855777391849996330) (lf 3522847) (lf 3522847))) (node (node (lf 100617059377319) (lf 116559172272212) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216607263) (lf 927843783054671916) (lf 69823216607263) (lf 69823216607263)) (node (lf 7047258181) (lf 129757338239036) (lf 7047258181) (lf 7047258181)) (node (lf 3490127) (lf 140749836877880) (lf 3490127) (lf 3490127))) (node (node (lf 33538393350181) (lf 837753098675372056) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120453701) (lf 954858784151928878) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906717924) (lf 8707601871202370748430) (lf 15906717924) (lf 15906717924)) (lf 878297595049787416))) (node (node (node (lf 13892706439) (lf 123156241842220) (lf 13892706439) (lf 13892706439)) (node (lf 4094107685) (lf 837756400163045406) (lf 4094107685) (lf 4094107685)) (node (lf 12544200349672429731860) (lf 9371873833230728282170) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 208915397312572) (lf 8707718976887310499876) (lf 208915397312572) (lf 208915397312572))) (node (node (lf 1302683) (lf 105558217064483) (lf 1302683) (lf 1302683)) (node (lf 34638710399003) (lf 900812289551695912) (lf 34638710399003) (lf 34638710399003)) (node (lf 2056347) (lf 116555749425228) (lf 2056347) (lf 2056347)) (node (lf 3244331) (lf 7010564485504485965872) (lf 3244331) (lf 3244331))) (node (node (lf 26940786663433) (lf 6715326495137909162008) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015911309471) (lf 1008916274136809516) (lf 105015911309471) (lf 105015911309471)) (node (lf 7449944167) (lf 17181868255) (lf 7449944167) (lf 7449944167)) (node (lf 3375457) (lf 936856480001851452) (lf 3375457) (lf 3375457))) (node (node (lf 25841409253391) (lf 7600959361861928157208) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906181) (lf 1144009971320356910) (lf 128107668906181) (lf 128107668906181)) (node (lf 1144045712696983758) (lf 140753864081422) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 107212585173016)))) (node (node (node (node (lf 2483200005) (lf 107212987531294) (lf 2483200005) (lf 2483200005)) (node (lf 131403384938639) (lf 1008889886931681304) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601153092) (lf 9371846809433940754486) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13651140118578511626290) (lf 8707908119275567382548) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 12013707411) (lf 1008901984982138926) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 1144001175227039774) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023641) (lf 1008911876090331200) (lf 2023641) (lf 2023641)) (node (lf 9408965512754617893054) (lf 801731997163995174) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6509813785) (lf 1008916278633300040) (lf 6509813785) (lf 6509813785)) (node (lf 4362575931) (lf 1008898683024703528) (lf 4362575931) (lf 4362575931)) (node (lf 1843297) (lf 123153356292192) (lf 1843297) (lf 1843297)) (node (lf 3162431) (lf 8781587024572645507120) (lf 3162431) (lf 3162431))) (node (node (lf 128104984289445) (lf 864774695634173976) (lf 128104984289445) (lf 128104984289445)) (node (lf 11806208975238779568176) (lf 123153356161068) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 128108541542600) (lf 1098975075228844040) (lf 128108541542600) (lf 128108541542600)) (node (lf 3252619) (lf 1099005865178759230) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40133852209157) (lf 837761900606865448) (lf 40133852209157) (lf 40133852209157)) (node (lf 62126769446953) (lf 819741997224263710) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092016033906830) (lf 1008906379606097974) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 6567833613938326896676) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893331) (lf 927841589735833654) (lf 10268893331) (lf 10268893331)) (node (lf 3825655833) (lf 864783491727196200) (lf 3825655833) (lf 3825655833)) (node (lf 8120967257) (lf 1144019866925006912) (lf 8120967257) (lf 8120967257)) (node (lf 3326217) (lf 140753864278054) (lf 3326217) (lf 3326217))) (node (node (lf 88255274378863047984037892) (lf 139651063988300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356146207) (lf 837769590141796396) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990887) (lf 1062972118612672548) (lf 1990887) (lf 1990887)) (node (lf 3424585) (lf 1071954575231516722) (lf 3424585) (lf 3424585))) (node (node (lf 90068884532267569981440010) (lf 783709905562746904) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 97926681079912863791333380) (lf 7822257252446690033710) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943787) (lf 8707800026287440527368) (lf 16040943787) (lf 16040943787)) (node (lf 3539325) (lf 1099008065410007120) (lf 3539325) (lf 3539325)))) (node (node (node (lf 900812294652502150) (lf 102265520603180) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 133602945163411) (lf 7379517371482252951582) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101206729) (lf 900822187572265018) (lf 15101206729) (lf 15101206729)) (node (lf 1040507) (lf 8560118002699601379364) (lf 1040507) (lf 1040507))) (node (node (lf 101715094462613) (lf 954865386523361338) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 819747498674798632) (lf 106115288719513) (lf 106115288719513)) (node (lf 680011) (lf 1008916275210747976) (lf 680011) (lf 680011)) (node (lf 3178789) (lf 134151827587114) (lf 3178789) (lf 3178789))) (node (node (lf 127005875298439) (lf 123158389456992) (lf 127005875298439) (lf 127005875298439)) (node (lf 96114251527134608856825886) (lf 102262634922028) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6778560549) (lf 17181696060) (lf 6778560549) (lf 6778560549)) (node (lf 3424597) (lf 1098986073566511160) (lf 3424597) (lf 3424597))) (node (node (lf 1433647) (lf 837753101091291160) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 1144009971320061998) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906717924) (lf 8707628892800135020558) (lf 15906717924) (lf 15906717924)) (lf 878304192119652376))) (node (node (node (lf 96217938911367) (lf 10939727916) (lf 96217938911367) (lf 96217938911367)) (node (lf 1387141674337452068) (lf 7822284265248361283614) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 8117540287063797563540) (lf 9371900854828492554298) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2089087) (lf 8707800041680603316260) (lf 2089087) (lf 2089087))) (node (node (lf 12550660251) (lf 927848738507571264) (lf 12550660251) (lf 12550660251)) (node (lf 94902964506261946789871642) (lf 900812291967615016) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510321741) (lf 1144037459110920268) (lf 6510321741) (lf 6510321741)) (node (lf 3244337) (lf 7010591507102250238000) (lf 3244337) (lf 3244337))) (node (node (lf 31339370061861) (lf 7822131139562495524888) (lf 31339370061861) (lf 31339370061861)) (node (lf 140200551866527) (lf 113254932774956) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638257863) (lf 6125057697579801018376) (lf 15638257863) (lf 15638257863)) (node (lf 3490145) (lf 1044949469739221052) (lf 3490145) (lf 3490145))) (node (node (lf 61027123585063) (lf 900803496411463704) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107668906121) (lf 7600896327959819272246) (lf 128107668906121) (lf 128107668906121)) (node (lf 1144045712428351662) (lf 1098968478964285460) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 107212585238552))))) (node (node (node (node (node (lf 90117) (lf 107212987269150) (lf 90117) (lf 90117)) (node (lf 131403519221931) (lf 83570400526360) (lf 131403519221931) (lf 131403519221931)) (node (lf 8560262142083443769480) (lf 9371783759039157452854) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129856913489) (lf 1098976175545794580) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1712271) (lf 878301994572759086) (lf 1712271) (lf 1712271)) (node (lf 34638441930803) (lf 7600959365160463040542) (lf 34638441930803) (lf 34638441930803)) (node (lf 974937) (lf 1144016568390123578) (lf 974937) (lf 974937)) (node (lf 115457101795695841518534718) (lf 1153051257985663012) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2080595983) (lf 105564055928896) (lf 2080595983) (lf 2080595983)) (node (lf 105015911211163) (lf 1008898681950797864) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 954876378217087054) (lf 15101305045) (lf 15101305045)) (node (lf 3506485) (lf 882802288551755824) (lf 3506485) (lf 3506485))) (node (node (lf 57727112224777) (lf 756688303235072024) (lf 57727112224777) (lf 57727112224777)) (node (lf 7084410014100092207262) (lf 139646433067052) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1908841) (lf 1153011673687425032) (lf 1908841) (lf 1908841)) (node (lf 3309929) (lf 1071984262045827132) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9597689991) (lf 89620801781790) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715618958) (lf 1143997876692516888) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100948774286038799349235726) (lf 100063611813942) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846315699) (lf 6789149506826970382372) (lf 16846315699) (lf 16846315699))) (node (node (lf 5704458261) (lf 107214061633582) (lf 5704458261) (lf 5704458261)) (node (lf 135801968418983) (lf 954849989938020382) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023647) (lf 8265069192104676802624) (lf 2023647) (lf 2023647)) (node (lf 141304291655872) (lf 7010591501604692099110) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 158336117375000) (lf 109964249989192) (lf 158336117375000) (lf 158336117375000)) (node (lf 532541) (lf 1144006672785539112) (lf 532541) (lf 532541)) (node (lf 1153045214564942032) (lf 1004403881100640264) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3350935) (lf 8781713125362212110384) (lf 3350935) (lf 3350935))) (node (node (lf 128105521160329) (lf 1008889885857513496) (lf 128105521160329) (lf 128105521160329)) (node (lf 106115624272048) (lf 6863008546213539004462) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925227) (lf 1153022668803866632) (lf 1925227) (lf 1925227)) (node (lf 3473785) (lf 1153052359242137662) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9740205152083657170950) (lf 954855490918711336) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11216124835161333661736) (lf 927828389891768350) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53331750412361) (lf 1144014369366933558) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783975) (lf 7674638258362913259556) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282159251) (lf 100066497790006) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136297) (lf 1008898681950535720) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272277) (lf 109959216463944) (lf 15101272277) (lf 15101272277)) (node (lf 3408153) (lf 1153018273038991402) (lf 3408153) (lf 3408153))) (node (node (lf 15302172834) (lf 113262784872526) (lf 15302172834) (lf 15302172834)) (node (lf 69823216705591) (lf 954863182198259756) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925283) (lf 134154580000816) (lf 1925283) (lf 1925283)) (node (lf 3440973) (lf 1099008063396741170) (lf 3440973) (lf 3440973))) (node (node (lf 1053944579064422562) (lf 819738700165857304) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 125358554259650) (lf 7600959373956556062766) (lf 125358554259650) (lf 125358554259650)) (node (lf 7584194661) (lf 1153049057083326472) (lf 7584194661) (lf 7584194661)) (node (lf 3473791) (lf 1153051262549065832) (lf 3473791) (lf 3473791)))) (node (node (node (lf 43433863667727) (lf 109964249595948) (lf 43433863667727) (lf 43433863667727)) (node (lf 8929061901273685835922) (lf 819742001653530654) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1745107) (lf 1008908577555447866) (lf 1745107) (lf 1745107)) (node (lf 17114816699) (lf 882795691481989156) (lf 17114816699) (lf 17114816699))) (node (node (lf 828746454143238280) (lf 107214866874426) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105565532897432) (lf 7822257249148155150376) (lf 105565532897432) (lf 105565532897432)) (node (lf 104576584825608356753915930) (lf 1144024264971583560) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162407) (lf 8707908131370195288106) (lf 3162407) (lf 3162407))) (node (node (lf 8486322024707295297670) (lf 10939727984) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691372719) (lf 954868679756480556) (lf 106115691372719) (lf 106115691372719)) (node (lf 16443613413) (lf 134155988697171) (lf 16443613413) (lf 16443613413)) (node (lf 3424599) (lf 8781713129760258621496) (lf 3424599) (lf 3424599))) (node (node (lf 34637904994343) (lf 7600923333064909127704) (lf 34637904994343) (lf 34637904994343)) (node (lf 99135754527527676485861384) (lf 8265096203806836424750) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129856700463) (lf 1062927584633257998) (lf 62129856700463) (lf 62129856700463)) (lf 89620398833688)))) (node (node (node (node (lf 1335431) (lf 878301993499017246) (lf 1335431) (lf 1335431)) (node (lf 131403519221903) (lf 927825093638864920) (lf 131403519221903) (lf 131403519221903)) (node (lf 128656686538946) (lf 864791191529979958) (lf 128656686538946) (lf 128656686538946)) (node (lf 62129722695729) (lf 1098979474080727060) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1450121) (lf 878307492130979886) (lf 1450121) (lf 1450121)) (node (lf 93696104730989123407855638) (lf 900806794946347038) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974919) (lf 7822320312737077985344) (lf 974919) (lf 974919)) (node (lf 141304358953151) (lf 8560054953404329705510) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 86441664369572064459407374) (lf 1144019869408149568) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1126004372998078634) (lf 927833889731887144) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778319) (lf 1144027563506401358) (lf 778319) (lf 778319)) (node (lf 3424567) (lf 134152230240304) (lf 3424567) (lf 3424567))) (node (node (lf 101716168335525) (lf 8264898033328603856920) (lf 101716168335525) (lf 101716168335525)) (node (lf 35738356260913) (lf 113257751363628) (lf 35738356260913) (lf 35738356260913)) (node (lf 62129453998121) (lf 1153012773199069192) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375473) (lf 134156257165372) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11208351879) (lf 1144003926154002462) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622125) (lf 756691603917439006) (lf 35737416622125) (lf 35737416622125)) (node (lf 131405666967755) (lf 927841586313281590) (lf 131405666967755) (lf 131405666967755)) (node (lf 134706416615636) (lf 6789167521225479897124) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14295408787) (lf 878304194132918326) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 1008893186003435550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002143725928598) (lf 954868681635692608) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3293443) (lf 1062940778772791334) (lf 3293443) (lf 3293443))) (node (node (lf 417827) (lf 116559171977292) (lf 417827) (lf 417827)) (node (lf 35738356244535) (lf 95662612267052) (lf 35738356244535) (lf 35738356244535)) (node (lf 106994141370981130044981282) (lf 950356289404665892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473729) (lf 828760191998033970) (lf 3473729) (lf 3473729))) (node (node (lf 8560118009301034123400) (lf 6715398552731947221016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 140750441873584) (lf 7822239238048180518958) (lf 140750441873584) (lf 140750441873584)) (node (lf 7449960491) (lf 1062924286098374664) (lf 7449960491) (lf 7449960491)) (node (lf 3219847) (lf 8707908145663846449220) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13490004103) (lf 92369916461096) (lf 13490004103) (lf 13490004103)) (node (lf 12953460905) (lf 86869472018462) (lf 12953460905) (lf 12953460905)) (node (lf 62127843418185) (lf 8265006138411358617658) (lf 62127843418185) (lf 62127843418185)) (node (lf 1693419988264484952) (lf 1153018272636338212) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6715326495144419672198) (lf 1144021519950659638) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825541145) (lf 7084333443002902364200) (lf 3825541145) (lf 3825541145)) (node (lf 15101272217) (lf 927851481917931592) (lf 15101272217) (lf 15101272217)) (node (lf 3440927) (lf 828755793951522858) (lf 3440927) (lf 3440927))) (node (node (lf 88859811120685952419553314) (lf 1008922877850550356) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 34638307647519) (lf 1144014369366392876) (lf 34638307647519) (lf 34638307647519)) (node (lf 8929278100447367282850) (lf 134154580066360) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408207) (lf 882806686598266936) (lf 3408207) (lf 3408207))) (node (node (lf 33538124898341) (lf 819738703118647320) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893165191) (lf 900815591039369262) (lf 13893165191) (lf 13893165191)) (node (lf 7315693645) (lf 6493992582353198022670) (lf 7315693645) (lf 7315693645)) (node (lf 878288798956634136) (lf 1153052362329145452) (lf 878288798956634136) (lf 878288798956634136)))) (node (node (node (lf 9961593105864873598982) (lf 113262784528428) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4094058533) (lf 7822257243650597011486) (lf 4094058533) (lf 4094058533)) (node (lf 1744981) (lf 7822347331036307374138) (lf 1744981) (lf 1744981)) (node (lf 8255283261) (lf 134151424933924) (lf 8255283261) (lf 8255283261))) (node (node (lf 972878684850651272) (lf 1144021520219095098) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1531963) (lf 7379562412976084877352) (lf 1531963) (lf 1531963)) (node (lf 1728667) (lf 113257751363660) (lf 1728667) (lf 1728667)) (node (lf 3309863) (lf 1153051258388316202) (lf 3309863) (lf 3309863))) (node (node (lf 22542605918217) (lf 139648916504696) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200686117039) (lf 109956263641132) (lf 140200686117039) (lf 140200686117039)) (node (lf 16443547813) (lf 140753326932051) (lf 16443547813) (lf 16443547813)) (node (lf 3391835) (lf 1062953972912341052) (lf 3391835) (lf 3391835))) (node (node (lf 61027123601455) (lf 864774699392434200) (lf 61027123601455) (lf 61027123601455)) (node (lf 128106595147913) (lf 1008901982096457774) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203773485231) (lf 1099005861957533710) (lf 140203773485231) (lf 140203773485231)) (lf 1008913529116033048)))) (node (node (node (node (lf 106663500726406) (lf 878307491057238046) (lf 106663500726406) (lf 106663500726406)) (node (lf 131404458746027) (lf 954846691403137048) (lf 131404458746027) (lf 131404458746027)) (node (lf 100344827939109294114947140) (lf 8265042165009354391606) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312605488510795824) (lf 134150351192084) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 114361021612168) (lf 927848737299611694) (lf 114361021612168) (lf 114361021612168)) (node (lf 101717107957927) (lf 1008893184392658974) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777875) (lf 9371846814931498893376) (lf 1777875) (lf 1777875)) (node (lf 9445881521099733975230) (lf 8560081975002093977638) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999903581552459918) (lf 927851487487967304) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9224227823600260169882) (lf 954855487496159272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 116556286525524) (lf 1827023) (lf 1827023)) (node (lf 3440955) (lf 8707746005082144538672) (lf 3440955) (lf 3440955))) (node (node (lf 101716168335497) (lf 783709901133545496) (lf 101716168335497) (lf 101716168335497)) (node (lf 4362575929) (lf 116556286296108) (lf 4362575929) (lf 4362575929)) (node (lf 108807751488355205353373736) (lf 792708305234821128) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3482023) (lf 1098986073969164350) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7305658333200028598407) (lf 783718705078321192) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416605737) (lf 756691606870229022) (lf 35737416605737) (lf 35737416605737)) (node (lf 8191291231262545068174) (lf 954863184077553718) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147507) (lf 8560054952304818077732) (lf 8121147507) (lf 8121147507))) (node (node (lf 2080579607) (lf 900827140072210486) (lf 2080579607) (lf 2080579607)) (node (lf 1515577) (lf 783718697226567720) (lf 1515577) (lf 1515577)) (node (lf 8120901717) (lf 1008911877701107776) (lf 8120901717) (lf 8120901717)) (node (lf 3178761) (lf 1099005863568146470) (lf 3178761) (lf 3178761))) (node (node (lf 1466531) (lf 13087146060) (lf 1466531) (lf 1466531)) (node (lf 35738356211759) (lf 95665028186156) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876163) (lf 122606552842276) (lf 1876163) (lf 1876163)) (node (lf 3293509) (lf 1153022671622438962) (lf 3293509) (lf 3293509))) (node (node (lf 90067113590792198824411146) (lf 783709903146827800) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663171) (lf 9371765740242601426990) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 1153025967338799112) (lf 15906726059) (lf 15906726059)) (node (lf 3441021) (lf 8707908152260916215888) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13490135177) (lf 107214061027372) (lf 13490135177) (lf 13490135177)) (node (lf 7717969971) (lf 7822203200455068467230) (lf 7717969971) (lf 7717969971)) (node (lf 123709085573321) (lf 7600959380553625829434) (lf 123709085573321) (lf 123709085573321)) (node (lf 13872496543862660726840) (lf 1098976176619536420) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3825410069) (lf 900827140340645946) (lf 3825410069) (lf 3825410069)) (node (lf 66524816023577) (lf 819747496258879528) (lf 66524816023577) (lf 66524816023577)) (node (lf 761931) (lf 954873079682203720) (lf 761931) (lf 761931)) (node (lf 3244321) (lf 936842186350624810) (lf 3244321) (lf 3244321))) (node (node (lf 96218610196615) (lf 116561319755860) (lf 96218610196615) (lf 96218610196615)) (node (lf 96111964126363120197550110) (lf 954865381221548076) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7047258149) (lf 16376291388) (lf 7047258149) (lf 7047258149)) (node (lf 3342673) (lf 8560145035292481929272) (lf 3342673) (lf 3342673))) (node (node (lf 59926672416805) (lf 7600896311467144855576) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259987013) (lf 1008901980485681198) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906717924) (lf 1153011674090078222) (lf 15906717924) (lf 15906717924)) (lf 819744752580083736))) (node (node (node (lf 11745353871) (lf 123158389325868) (lf 11745353871) (lf 11745353871)) (node (lf 4094107669) (lf 7379562407478526738462) (lf 4094107669) (lf 4094107669)) (node (lf 134704738771093) (lf 8265096210403906191418) (lf 134704738771093) (lf 134704738771093)) (node (lf 1711434935858593852) (lf 1153025969217847332) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 1269907) (lf 105564055633984) (lf 1269907) (lf 1269907)) (node (lf 33539064487979) (lf 7600959370658021179432) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956932425629850) (lf 116556286296140) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3309867) (lf 8707664940288851722288) (lf 3309867) (lf 3309867))) (node (node (lf 57727649128487) (lf 6862900447727854010392) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551866551) (lf 109958679560236) (lf 140200551866551) (lf 140200551866551)) (node (lf 7047274535) (lf 6051171642093026263048) (lf 7047274535) (lf 7047274535)) (node (lf 3408225) (lf 1044942872669356092) (lf 3408225) (lf 3408225))) (node (node (lf 61026049810471) (lf 7822320290746845429784) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 1144009971320422446) (lf 128106595131529) (lf 128106595131529)) (node (lf 1144045712696983726) (lf 6567779561946705330196) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 83570937061400)))) (node (node (node (node (lf 4630814725) (lf 927848736225869854) (lf 4630814725) (lf 4630814725)) (node (lf 7010555477762724118670) (lf 1008889887468552216) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249124504285802504260) (lf 927841584031563830) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16577896691) (lf 1099008061383475220) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 1008913530592428078) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 7822347315643144585246) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777815) (lf 105560633081920) (lf 1777815) (lf 1777815)) (node (lf 141304358772929) (lf 7010564480006927826982) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 6510092319) (lf 1008916280780783688) (lf 6510092319) (lf 6510092319)) (node (lf 4094124077) (lf 1008898683561574440) (lf 4094124077) (lf 4094124077)) (node (lf 12986944728738600517712) (lf 1144037459111051360) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211583) (lf 8707908134668730171440) (lf 3211583) (lf 3211583))) (node (node (lf 101716168319113) (lf 900803493190008856) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115691389105) (lf 1144037459110920236) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108541542568) (lf 1153018270757289992) (lf 128108541542568) (lf 128108541542568)) (node (lf 3375481) (lf 1153049060707205182) (lf 3375481) (lf 3375481)))) (node (node (node (lf 40134926082057) (lf 878307491728326696) (lf 40134926082057) (lf 40134926082057)) (node (lf 11215908654132681343016) (lf 837756396002181150) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1712209) (lf 1008906380142968886) (lf 1712209) (lf 1712209)) (node (lf 7986896951) (lf 6789194542823244169252) (lf 7986896951) (lf 7986896951))) (node (node (lf 10671562903) (lf 927848737836482614) (lf 10671562903) (lf 10671562903)) (node (lf 8120639543) (lf 900812289283031080) (lf 8120639543) (lf 8120639543)) (node (lf 6510288921) (lf 927851479636213832) (lf 6510288921) (lf 6510288921)) (node (lf 3162383) (lf 6567833617236861780010) (lf 3162383) (lf 3162383))) (node (node (lf 11275640994) (lf 954876383787122766) (lf 11275640994) (lf 11275640994)) (node (lf 69823350956079) (lf 864791188308672556) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892547) (lf 116010288382000) (lf 1892547) (lf 1892547)) (node (lf 3457353) (lf 134152364458034) (lf 3457353) (lf 3457353))) (node (node (lf 102266259726498) (lf 783709906099617816) (lf 102266259726498) (lf 102266259726498)) (node (lf 125908377215173) (lf 837765196256067630) (lf 125908377215173) (lf 125908377215173)) (node (lf 16846250155) (lf 8781587002582412951560) (lf 16846250155) (lf 16846250155)) (node (lf 3359103) (lf 1153051260938453072) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2885804043) (lf 107214866432044) (lf 2885804043) (lf 2885804043)) (node (lf 837769598262853778) (lf 819741998700740638) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728595) (lf 900822188109135930) (lf 1728595) (lf 1728595)) (node (lf 1007675) (lf 8707691955289546227748) (lf 1007675) (lf 1007675))) (node (node (lf 101715094462601) (lf 954870335869190202) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107875993) (lf 819747499211669544) (lf 101717107875993) (lf 101717107875993)) (node (lf 1007699) (lf 1008916275747618888) (lf 1007699) (lf 1007699)) (node (lf 3195173) (lf 140748897353770) (lf 3195173) (lf 3195173))) (node (node (lf 6715398561535624495238) (lf 123156242038880) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115691405495) (lf 1144016568389681196) (lf 106115691405495) (lf 106115691405495)) (node (lf 15906709733) (lf 1062953972912513086) (lf 15906709733) (lf 15906709733)) (node (lf 3473749) (lf 8707800052675719594040) (lf 3473749) (lf 3473749))) (node (node (lf 26941189349415) (lf 837753101628162072) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874249) (lf 8265069182209072152622) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941732) (lf 792711603769704462) (lf 1941732) (lf 1941732)) (lf 864780748853870616))) (node (node (node (lf 113811198828687) (lf 13087211564) (lf 113811198828687) (lf 113811198828687)) (node (lf 1387141674337452052) (lf 8265006123018195828766) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 9003002018649834406036) (lf 1008908578629353530) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902529118) (lf 8707908128071660404772) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269909) (lf 954868685058244672) (lf 1269909) (lf 1269909)) (node (lf 94905178124558541550665770) (lf 900812292504485928) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794717) (lf 8053981260) (lf 794717) (lf 794717)) (node (lf 3326257) (lf 8560118009296671146032) (lf 3326257) (lf 3326257))) (node (node (lf 26940786647049) (lf 8264852997332330070040) (lf 26940786647049) (lf 26940786647049)) (node (lf 105015642808479) (lf 116553870311468) (lf 105015642808479) (lf 105015642808479)) (node (lf 15638257831) (lf 6493992579054663139336) (lf 15638257831) (lf 15638257831)) (node (lf 3514795) (lf 1062963868517138492) (lf 3514795) (lf 3514795))) (node (node (lf 61026049777679) (lf 9371846792941266337816) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769540) (lf 7822257256844736544822) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9372022478413690945710) (lf 1153011674492731412) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 1144003925751349272))))) (node (node (node (node (node (lf 90119) (lf 783715955963707422) (lf 90119) (lf 90119)) (node (lf 105015240155303) (lf 83570937397272) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560262142083443753096) (lf 7379562420672666271798) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129856913457) (lf 1153019371074240532) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879440521) (lf 837765199141748782) (lf 11879440521) (lf 11879440521)) (node (lf 34638307680295) (lf 7822320294045380313118) (lf 34638307680295) (lf 34638307680295)) (node (lf 729111) (lf 1144016568390189114) (lf 729111) (lf 729111)) (node (lf 141304358985975) (lf 140753864261668) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 4228112411) (lf 107215269527616) (lf 4228112411) (lf 4228112411)) (node (lf 138001528610987) (lf 92366493548584) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843421) (lf 954876378753957966) (lf 1843421) (lf 1843421)) (node (lf 3522869) (lf 936845484885508144) (lf 3522869) (lf 3522869))) (node (node (lf 57728186064937) (lf 6715371531134182948888) (lf 57728186064937) (lf 57728186064937)) (node (lf 9371810785588751548590) (lf 954876376337989676) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 66527500755017) (lf 6494001586253917896712) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342697) (lf 134155988697148) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11208302727) (lf 107212987826206) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 756691601769955358) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 1144014369366573110) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 134706416615636) (lf 7674593222366639472676) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 5704425477) (lf 1144009973803499566) (lf 5704425477) (lf 5704425477)) (node (lf 105015642742935) (lf 954849990474891294) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826967) (lf 927847083871420480) (lf 1826967) (lf 1826967)) (node (lf 17248813248) (lf 8560118003799113007142) (lf 17248813248) (lf 17248813248))) (node (node (lf 303139) (lf 1144024267454660680) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 819750793317302316) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564909264) (lf 950373879711924232) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375425) (lf 1099008063262523440) (lf 3375425) (lf 3375425))) (node (node (lf 6789194545579406164104) (lf 83570400264216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 140750441922744) (lf 7379517380278345973806) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449976939) (lf 882780298319200264) (lf 7449976939) (lf 7449976939)) (node (lf 3506553) (lf 140753864474686) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9740205152083657170948) (lf 1008913530189774888) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 106114751783081) (lf 954849988058644510) (lf 106114751783081) (lf 106114751783081)) (node (lf 62127843434569) (lf 7379562422871689527354) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114783927) (lf 8560081973902582349860) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671546503) (lf 107214598438966) (lf 10671546503) (lf 10671546503)) (node (lf 66524279136281) (lf 92366493286440) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564368585) (lf 1144024264971223112) (lf 14564368585) (lf 14564368585)) (node (lf 3490073) (lf 801734196187250730) (lf 3490073) (lf 3490073))) (node (node (lf 1368103) (lf 1144027565989544014) (lf 1368103) (lf 1368103)) (node (lf 34638576082975) (lf 1008906378532012076) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990851) (lf 1044936275599712312) (lf 1990851) (lf 1990851)) (node (lf 3457357) (lf 1153051258925187122) (lf 3457357) (lf 3457357))) (node (node (lf 26941055131685) (lf 7822239225953552613400) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302198343) (lf 7822320302841473335342) (lf 5302198343) (lf 5302198343)) (node (lf 7584194637) (lf 1099008060578168840) (lf 7584194637) (lf 7584194637)) (node (lf 3506559) (lf 1099009166532264040) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9961448981879698046982) (lf 10939367468) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4094107699) (lf 9371765731446508404766) (lf 4094107699) (lf 4094107699)) (node (lf 1728707) (lf 102262098198586) (lf 1728707) (lf 1728707)) (node (lf 16846315707) (lf 936838887815741476) (lf 16846315707) (lf 16846315707))) (node (node (lf 972861642219094152) (lf 102265521111098) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717040758936) (lf 8264979106917989695528) (lf 101717040758936) (lf 101717040758936)) (node (lf 1810635) (lf 954876376337989708) (lf 1810635) (lf 1810635)) (node (lf 3211559) (lf 8781695107665167712298) (lf 3211559) (lf 3211559))) (node (node (lf 1384489) (lf 13087211632) (lf 1384489) (lf 1384489)) (node (lf 106115691372703) (lf 1008911876090232876) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906676933) (lf 134155989573736) (lf 15906676933) (lf 15906676933)) (node (lf 3473751) (lf 1099008063799394360) (lf 3473751) (lf 3473751))) (node (node (lf 26941189316623) (lf 7822284261949826400280) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147973) (lf 954858786567913518) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826438324303) (lf 134149948538894) (lf 69826438324303) (lf 69826438324303)) (lf 107212584878104)))) (node (node (node (node (lf 1597575) (lf 837759151492251678) (lf 1597575) (lf 1597575)) (node (lf 105015105904807) (lf 927825094175735832) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535388921925) (lf 900819986133090358) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722499121) (lf 1153022669609173012) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1712265) (lf 900815593925050414) (lf 1712265) (lf 1712265)) (node (lf 93696104703966975552176150) (lf 9371846796239801221150) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 581655) (lf 8265042170506912530496) (lf 581655) (lf 581655)) (node (lf 141304358887615) (lf 6567833615037838524454) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 105014032031887) (lf 1144021520621748288) (lf 105014032031887) (lf 105014032031887)) (node (lf 1126004372998078618) (lf 927833890268758056) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1040479) (lf 1008922872280514644) (lf 1040479) (lf 1040479)) (node (lf 3522871) (lf 140749300006960) (lf 3522871) (lf 3522871))) (node (node (lf 92919941079177) (lf 756688307798474776) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362592317) (lf 1144027563506122796) (lf 4362592317) (lf 4362592317)) (node (lf 66527500509225) (lf 765686707470549000) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408241) (lf 140753326932028) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13355835527) (lf 1144021518340046878) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688749) (lf 7600815249972386922526) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405666967695) (lf 927841586850152502) (lf 131405666967695) (lf 131405666967695)) (node (lf 134706416615636) (lf 765702100633337892) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14295441557) (lf 864791194952532022) (lf 14295441557) (lf 14295441557)) (node (lf 9076626847213796245654) (lf 86869472575518) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 954868682172563520) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 140748628918310) (lf 3482023) (lf 3482023))) (node (node (lf 1351843) (lf 116561319460940) (lf 1351843) (lf 1351843)) (node (lf 35738356244527) (lf 927837185984806956) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892581) (lf 1004399484933111844) (lf 1892581) (lf 1892581)) (node (lf 3506497) (lf 7010591508201761865778) (lf 3506497) (lf 3506497))) (node (node (lf 8560118009301034107016) (lf 6862972505321892069400) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 565315) (lf 8264961095818015064110) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 134149545885704) (lf 16040960235) (lf 16040960235)) (node (lf 3375485) (lf 8781713136357328388164) (lf 3375485) (lf 3375485)))) (node (node (node (lf 110511187370119) (lf 107213658980392) (lf 110511187370119) (lf 110511187370119)) (node (lf 105564995961000) (lf 1144001175226777630) (lf 105564995961000) (lf 105564995961000)) (node (lf 62128917192781) (lf 864793390553235514) (lf 62128917192781) (lf 62128917192781)) (node (lf 1693419988264484920) (lf 6789203550022498926628) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1253401) (lf 864793393975787578) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 783718701655769128) (lf 8120639529) (lf 8120639529)) (node (lf 14564270233) (lf 927851482454802504) (lf 14564270233) (lf 14564270233)) (node (lf 3473695) (lf 8560118005998136262698) (lf 3473695) (lf 3473695))) (node (node (lf 88859811084653856798556166) (lf 116559172206676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216672815) (lf 900822184887795756) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 140752455139384) (lf 1876069) (lf 1876069)) (node (lf 3440975) (lf 1062950674377441336) (lf 3440975) (lf 3440975))) (node (node (lf 59926403964965) (lf 9371765728147973521432) (lf 59926403964965) (lf 59926403964965)) (node (lf 8486430125394151096454) (lf 9371846805035894243374) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315497005) (lf 738668408241160206) (lf 7315497005) (lf 7315497005)) (node (lf 89620398571544) (lf 140753864851564) (lf 89620398571544) (lf 89620398571544)))) (node (node (node (lf 10671480967) (lf 116559171977260) (lf 10671480967) (lf 10671480967)) (node (lf 4094058517) (lf 8264979101420431556638) (lf 4094058517) (lf 4094058517)) (node (lf 12544200349672429731908) (lf 927843785336537146) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 208915397443676) (lf 140748494700580) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1269787) (lf 900825489529700416) (lf 1269787) (lf 1269787)) (node (lf 34638710399027) (lf 864783494948585512) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056395) (lf 1144027563506122828) (lf 2056395) (lf 2056395)) (node (lf 3162411) (lf 140753864310826) (lf 3162411) (lf 3162411))) (node (node (lf 57727112241189) (lf 139651063988344) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200686117023) (lf 927851479636181036) (lf 140200686117023) (lf 140200686117023)) (node (lf 15369543845) (lf 17181868115) (lf 15369543845) (lf 15369543845)) (node (lf 3490139) (lf 134153169780796) (lf 3490139) (lf 3490139))) (node (node (lf 61026184060943) (lf 9371810764144247308312) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035269) (lf 9371954891426951331886) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773452463) (lf 1099008060980822030) (lf 140203773452463) (lf 140203773452463)) (lf 83570400190488)))) (node (node (node (node (lf 2483101701) (lf 900809546275553310) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971407) (lf 954846691940007960) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249052440094493458500) (lf 900819988549009462) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13577312605488242360368) (lf 140747420958740) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10134659219) (lf 954858789453594670) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 86868935409694) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827033) (lf 927847081589702720) (lf 1827033) (lf 1827033)) (node (lf 9445881521099197104318) (lf 8707655927592038826022) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 999903581552427150) (lf 954873083104755784) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362575931) (lf 954855488033030184) (lf 4362575931) (lf 4362575931)) (node (lf 2089183) (lf 1144030862041284692) (lf 2089183) (lf 2089183)) (node (lf 3506491) (lf 8560226095687728234544) (lf 3506491) (lf 3506491))) (node (node (lf 128105521160359) (lf 819738698689380376) (lf 128105521160359) (lf 128105521160359)) (node (lf 4362575921) (lf 1144030862041055276) (lf 4362575921) (lf 4362575921)) (node (lf 128108608430249) (lf 7674638242969750470664) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506545) (lf 8707908142365311565886) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1122313) (lf 878297596123529256) (lf 1122313) (lf 1122313)) (node (lf 62125695672361) (lf 9371702681051725103134) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092566125297806) (lf 954863184614424630) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523817079) (lf 1098971778572959780) (lf 8523817079) (lf 8523817079))) (node (node (lf 3691192343) (lf 100066497495094) (lf 3691192343) (lf 3691192343)) (node (lf 4362543159) (lf 819747494782402600) (lf 4362543159) (lf 4362543159)) (node (lf 5973385241) (lf 9371954901322555981888) (lf 5973385241) (lf 5973385241)) (node (lf 3227913) (lf 1153049059096592422) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 13087211596) (lf 1351717) (lf 1351717)) (node (lf 35738356211743) (lf 95665565057068) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876131) (lf 1044957720103157796) (lf 1876131) (lf 1876131)) (node (lf 3342661) (lf 855781789896507442) (lf 3342661) (lf 3342661))) (node (node (lf 90068884532267570048622626) (lf 7822203197156533583896) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1613893) (lf 837765193303277614) (lf 1613893) (lf 1613893)) (node (lf 16846282987) (lf 7674728314962298044424) (lf 16846282987) (lf 16846282987)) (node (lf 3473789) (lf 8781695128555888640080) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13490266249) (lf 100066497314860) (lf 13490266249) (lf 13490266249)) (node (lf 3959840787) (lf 783713204097630238) (lf 3959840787) (lf 3959840787)) (node (lf 14027448521) (lf 7822320309438543102010) (lf 14027448521) (lf 14027448521)) (node (lf 1693419987324829752) (lf 1153019372147982372) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 3825410057) (lf 107214866579514) (lf 3825410057) (lf 3825410057)) (node (lf 66524279021593) (lf 7822239234749645635624) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007709) (lf 954873080219074632) (lf 1007709) (lf 1007709)) (node (lf 3277089) (lf 1044928579018129450) (lf 3277089) (lf 3277089))) (node (node (lf 100616656707719) (lf 1144030866671910996) (lf 100616656707719) (lf 100616656707719)) (node (lf 96114251527134608856891438) (lf 1008908577555300396) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 7315693637) (lf 17180549180) (lf 7315693637) (lf 7315693637)) (node (lf 3375445) (lf 8707718987882426777656) (lf 3375445) (lf 3375445))) (node (node (lf 59927477755949) (lf 7822257240352062128152) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729796874309) (lf 95665028431918) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906717924) (lf 1098969578073276430) (lf 15906717924) (lf 15906717924)) (lf 878301993096364056))) (node (node (node (lf 13892837519) (lf 10939662380) (lf 13892837519) (lf 13892837519)) (node (lf 3825508373) (lf 864777994974527518) (lf 3825508373) (lf 3825508373)) (node (lf 134704470204565) (lf 954865383100809274) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711434935858593852) (lf 8560172045895129923620) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 1532059) (lf 105558217089088) (lf 1532059) (lf 1532059)) (node (lf 33539064487963) (lf 7822320299542938452008) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810525) (lf 1144030862041055308) (lf 1810525) (lf 1810525)) (node (lf 3178801) (lf 1098976177424842800) (lf 3178801) (lf 3178801))) (node (node (lf 57728185999399) (lf 7379409281792660979736) (lf 57728185999399) (lf 57728185999399)) (node (lf 105015911243935) (lf 109959216431148) (lf 105015911243935) (lf 105015911243935)) (node (lf 7449927719) (lf 7674485120582419595272) (lf 7449927719) (lf 7449927719)) (node (lf 3440993) (lf 1062957271447273532) (lf 3440993) (lf 3440993))) (node (node (lf 34637770743823) (lf 8265042148516679974936) (lf 34637770743823) (lf 34637770743823)) (node (lf 128107668971721) (lf 7379535399074901999670) (lf 128107668971721) (lf 128107668971721)) (node (lf 1076488969238724782) (lf 6789140490831622602772) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 89620399194136)))) (node (node (node (node (lf 1006706695) (lf 954870333990141982) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651750) (lf 9371954879332323426328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 954863182198439990) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 1153051256911921172) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 95668451278894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 927828392173748254) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728711) (lf 105561169952832) (lf 1728711) (lf 1728711)) (node (lf 17249059040) (lf 8560090982201348735014) (lf 17249059040) (lf 17249059040))) (node (node (lf 6510092313) (lf 109962102440008) (lf 6510092313) (lf 6510092313)) (node (lf 499771) (lf 9371954888128416448552) (lf 499771) (lf 499771)) (node (lf 141302345441489) (lf 1144037459111116896) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244351) (lf 8781695110963702595632) (lf 3244351) (lf 3244351))) (node (node (lf 128105521160357) (lf 83567984345112) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197744825) (lf 8053981228) (lf 141300197744825) (lf 141300197744825)) (node (lf 1049465172316979368) (lf 7674647250169005228040) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3408249) (lf 8781713133058793504830) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740061028098481635332) (lf 900812295390167080) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 91882494649641645491191848) (lf 864777994169057310) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 44535523156041) (lf 9371954895824997842998) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523800631) (lf 792723698397610020) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893319) (lf 954870335600754742) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558553) (lf 92364077367336) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901705) (lf 954873077803089992) (lf 8120901705) (lf 8120901705)) (node (lf 3244303) (lf 792726996932493354) (lf 3244303) (lf 3244303))) (node (node (lf 125355601207458) (lf 1008919579315667022) (lf 125355601207458) (lf 125355601207458)) (node (lf 69823350956063) (lf 900819985864507436) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892515) (lf 122607358148656) (lf 1892515) (lf 1892515)) (node (lf 3490121) (lf 140749434224690) (lf 3490121) (lf 3490121))) (node (node (lf 1053944579064422562) (lf 9371729699350954491928) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 116561655931074) (lf 9371783754641110941742) (lf 116561655931074) (lf 116561655931074)) (node (lf 15772246187) (lf 1098992667415150600) (lf 15772246187) (lf 15772246187)) (node (lf 3383707) (lf 1153052360450097232) (lf 3383707) (lf 3383707)))) (node (node (node (lf 5033287691) (lf 105564055535660) (lf 5033287691) (lf 5033287691)) (node (lf 1089973376620322978) (lf 7600878300367170224158) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 696403) (lf 9371846811632964010042) (lf 696403) (lf 696403)) (node (lf 8523833403) (lf 1098979475154468900) (lf 8523833403) (lf 8523833403))) (node (node (lf 101715094446217) (lf 1008908582051905594) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288604825) (lf 9371765736944066543656) (lf 106115288604825) (lf 106115288604825)) (node (lf 679963) (lf 9371954905720602493000) (lf 679963) (lf 679963)) (node (lf 3227941) (lf 8707718980185845383210) (lf 3227941) (lf 3227941))) (node (node (lf 8486322024707362447522) (lf 123158389522528) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 106115691405487) (lf 900825483422728236) (lf 106115691405487) (lf 106115691405487)) (node (lf 16443580645) (lf 134154580115518) (lf 16443580645) (lf 16443580645)) (node (lf 3490133) (lf 8707908139066776682552) (lf 3490133) (lf 3490133))) (node (node (lf 34637904994347) (lf 9371783742546483036184) (lf 34637904994347) (lf 34637904994347)) (node (lf 99135754527527676485877828) (lf 927837188266770478) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1957999) (lf 8707691943194918322190) (lf 1957999) (lf 1957999)) (lf 878307490654584856))) (node (node (node (lf 927837191354310790) (lf 139648916504620) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1387139474911428628) (lf 864777997390446622) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 9003002017000365523092) (lf 1008908579166224442) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902398014) (lf 1099005863433928740) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1810581) (lf 954870336271843392) (lf 1810581) (lf 1810581)) (node (lf 94905178124558541550665754) (lf 9371846801737359360040) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820749) (lf 139646433361996) (lf 6241820749) (lf 6241820749)) (node (lf 3375413) (lf 8707691961886615994416) (lf 3375413) (lf 3375413))) (node (node (lf 57727649128485) (lf 711652311524687896) (lf 57727649128485) (lf 57727649128485)) (node (lf 140200551833775) (lf 123151745384492) (lf 140200551833775) (lf 140200551833775)) (node (lf 16040911015) (lf 738665109706276872) (lf 16040911015) (lf 16040911015)) (node (lf 3228003) (lf 1071971067906097212) (lf 3228003) (lf 3228003))) (node (node (lf 97318524510375) (lf 927825091357147160) (lf 97318524510375) (lf 97318524510375)) (node (lf 7969930299079227113608) (lf 8264979114614571089974) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129856946281) (lf 1098975076034150420) (lf 62129856946281) (lf 62129856946281)) (lf 1144021517937393688))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878297595452440606) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221927) (lf 1143997876692156440) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663051) (lf 864791189114060854) (lf 1663051) (lf 1663051)) (node (lf 62129856716849) (lf 828743699323617300) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026924169) (lf 878304193596047406) (lf 14026924169) (lf 14026924169)) (node (lf 93694038668630720082395158) (lf 8265042151815214858270) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 680007) (lf 900825483691229248) (lf 680007) (lf 680007)) (node (lf 141304358985967) (lf 6567806593440074252326) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 4228112407) (lf 105564055994432) (lf 4228112407) (lf 4228112407)) (node (lf 138001260109995) (lf 92367030419496) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810645) (lf 1008919573745631310) (lf 1810645) (lf 1810645)) (node (lf 3359031) (lf 1044931877553012784) (lf 3359031) (lf 3359031))) (node (node (lf 57727649128457) (lf 7379454317788934766616) (lf 57727649128457) (lf 57727649128457)) (node (lf 1581121) (lf 1008919572671741996) (lf 1581121) (lf 1581121)) (node (lf 66528037642313) (lf 7674593206973476683784) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309933) (lf 140753058463804) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13355786375) (lf 89620801847326) (lf 13355786375) (lf 13355786375)) (node (lf 1450033) (lf 7084306415907579953182) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 7822347328837284118582) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443654372) (lf 8560036937906308562980) (lf 16443654372) (lf 16443654372))) (node (node (lf 10268876947) (lf 1144021519413788718) (lf 10268876947) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 9371900839435329765406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1630359) (lf 927847084408291392) (lf 1630359) (lf 1630359)) (node (lf 3187075) (lf 1098979475288686630) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 1144024269602144328) (lf 319523) (lf 319523)) (node (lf 499757) (lf 837765192095219756) (lf 499757) (lf 499757)) (node (lf 843877) (lf 1004417075240370184) (lf 843877) (lf 843877)) (node (lf 3408193) (lf 1153051258790969392) (lf 3408193) (lf 3408193))) (node (node (lf 8560118009301034123428) (lf 83570937135128) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 140750441922736) (lf 819750794793762862) (lf 140750441922736) (lf 140750441922736)) (node (lf 7315742795) (lf 936823494652952584) (lf 7315742795) (lf 7315742795)) (node (lf 3539321) (lf 8707800059272789360708) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10268778631) (lf 92369916395560) (lf 10268778631) (lf 10268778631)) (node (lf 11879702697) (lf 1008893184392396830) (lf 11879702697) (lf 11879702697)) (node (lf 62128917192783) (lf 864793388137316410) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781943) (lf 8707655926492527198244) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282224791) (lf 107214598504502) (lf 12282224791) (lf 12282224791)) (node (lf 4362543129) (lf 92367030157352) (lf 4362543129) (lf 4362543129)) (node (lf 14564368537) (lf 7822347338732888768584) (lf 14564368537) (lf 14564368537)) (node (lf 3522841) (lf 7010564482205951082538) (lf 3522841) (lf 3522841))) (node (node (lf 30239724216359) (lf 1144027568137027662) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216705583) (lf 100063074762796) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990819) (lf 1044957721445335096) (lf 1990819) (lf 1990819)) (node (lf 3490125) (lf 140753864376370) (lf 3490125) (lf 3490125))) (node (node (lf 33538393350187) (lf 8264961083723387158552) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893181639) (lf 8265042160611307880494) (lf 13893181639) (lf 13893181639)) (node (lf 7584194605) (lf 1153051256106614792) (lf 7584194605) (lf 7584194605)) (node (lf 3539327) (lf 140753864818792) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9961593105863866925062) (lf 13086851116) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3825623077) (lf 7379535385880762466334) (lf 3825623077) (lf 3825623077)) (node (lf 1990867) (lf 102262635069498) (lf 1990867) (lf 1990867)) (node (lf 16846250171) (lf 1044925280483246116) (lf 16846250171) (lf 16846250171))) (node (node (lf 972878684850667668) (lf 107214866939962) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864792845495894168) (lf 837761897184313384) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2056413) (lf 1008919572671742028) (lf 2056413) (lf 2056413)) (node (lf 3227943) (lf 1153049059365027882) (lf 3227943) (lf 3227943))) (node (node (lf 26940786663461) (lf 139648916504688) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200686117047) (lf 105560632983596) (lf 140200686117047) (lf 140200686117047)) (node (lf 15906676901) (lf 140753058463827) (lf 15906676901) (lf 15906676901)) (node (lf 3490135) (lf 1153051259327840312) (lf 3490135) (lf 3490135))) (node (node (lf 61026184060967) (lf 8265006119719660945432) (lf 61026184060967) (lf 61026184060967)) (node (lf 110514274869385) (lf 9371900848231422787630) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438291535) (lf 140747018305550) (lf 69826438291535) (lf 69826438291535)) (lf 927848735823216664)))) (node (node (node (node (lf 1335443) (lf 878304192522305566) (lf 1335443) (lf 1335443)) (node (lf 96218744414351) (lf 9371873814539030609944) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710789) (lf 7600959378354602573878) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129454063665) (lf 855765297222090772) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1712305) (lf 900827139535339566) (lf 1712305) (lf 1712305)) (node (lf 93696104730989123407757334) (lf 927828389892030494) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 974871) (lf 900825486107148352) (lf 974871) (lf 974871)) (node (lf 140204310388927) (lf 6789194543922755797030) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 999886538786652302) (lf 109964249628744) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1126004372998013082) (lf 9371873823335123632168) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 778271) (lf 1008922872817385556) (lf 778271) (lf 778271)) (node (lf 3359035) (lf 8707718983484380266544) (lf 3359035) (lf 3359035))) (node (node (lf 128104447402149) (lf 756688308335345688) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362592313) (lf 1008922871206674476) (lf 4362592313) (lf 4362592313)) (node (lf 108807456308923179341512744) (lf 7674611221371986198536) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3441009) (lf 140753461166140) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11208417415) (lf 92369915838504) (lf 11208417415) (lf 11208417415)) (node (lf 62125695688745) (lf 8264898036627138740254) (lf 62125695688745) (lf 62125695688745)) (node (lf 131405532717199) (lf 9371873831031705026614) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443539668) (lf 7010528450110397169700) (lf 16443539668) (lf 16443539668))) (node (node (lf 116558434312338) (lf 878307492667850806) (lf 116558434312338) (lf 116558434312338)) (node (lf 9076653869361651826838) (lf 1144001175227334686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 9371900858127027437632) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 8560145025396877279270) (lf 3514795) (lf 3514795))) (node (node (lf 1368227) (lf 123156241842252) (lf 1368227) (lf 1368227)) (node (lf 35738356244511) (lf 954858784151683116) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925349) (lf 1004403882979688484) (lf 1925349) (lf 1925349)) (node (lf 3522881) (lf 8707691962986127622194) (lf 3522881) (lf 3522881))) (node (node (lf 1400875) (lf 7084333434206809341976) (lf 1400875) (lf 1400875)) (node (lf 1614019) (lf 819750797209681966) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 140746615652360) (lf 16846266603) (lf 16846266603)) (node (lf 3391869) (lf 1099008064604700740) (lf 3391869) (lf 3391869)))) (node (node (node (lf 110512261111943) (lf 1144021519011135528) (lf 110512261111943) (lf 110512261111943)) (node (lf 1466419) (lf 7084333437505344225310) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 9371810782835944980538) (lf 62128917192777) (lf 62128917192777)) (node (lf 1693419988264353848) (lf 801730897652367396) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1677910025) (lf 878307492936286266) (lf 1677910025) (lf 1677910025)) (node (lf 8120639513) (lf 783718702192640040) (lf 8120639513) (lf 8120639513)) (node (lf 1008925627771322520) (lf 9371873840927309676616) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3490079) (lf 8707691958588081111082) (lf 3490079) (lf 3490079))) (node (node (lf 88859811120685952352403462) (lf 116561319690324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823216672799) (lf 102259682132012) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315726437) (lf 129756532932668) (lf 7315726437) (lf 7315726437)) (node (lf 3457359) (lf 134152767111224) (lf 3457359) (lf 3457359))) (node (node (lf 59927477723179) (lf 7379535382582227583000) (lf 59927477723179) (lf 59927477723179)) (node (lf 1646665) (lf 927837185985052718) (lf 1646665) (lf 1646665)) (node (lf 110016382146554406048989228) (lf 8560027918612425900046) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 107212584615960) (lf 140753864867950) (lf 107212584615960) (lf 107212584615960)))) (node (node (node (lf 11745222791) (lf 116561319460908) (lf 11745222791) (lf 11745222791)) (node (lf 3422855189) (lf 837756399626174494) (lf 3422855189) (lf 3422855189)) (node (lf 102762089264516544363790356) (lf 927843785873408058) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 208915397443644) (lf 8560145024297365651492) (lf 208915397443644) (lf 208915397443644))) (node (node (lf 3959676955) (lf 900827140743299136) (lf 3959676955) (lf 3959676955)) (node (lf 34638710399019) (lf 864783495485456424) (lf 34638710399019) (lf 34638710399019)) (node (lf 1663131) (lf 1008922871206674508) (lf 1663131) (lf 1663131)) (node (lf 3195179) (lf 801737494722134064) (lf 3195179) (lf 3195179))) (node (node (lf 31339370061863) (lf 711652306961285144) (lf 31339370061863) (lf 31339370061863)) (node (lf 105015911309487) (lf 954873077803057196) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892455) (lf 17181868243) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 140750239547452) (lf 3318163) (lf 3318163))) (node (node (lf 34637770743847) (lf 900803493458673688) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912455598217) (lf 95665565597742) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773255855) (lf 1153051256509267982) (lf 140203773255855) (lf 140203773255855)) (lf 83570400452632)))) (node (node (node (node (lf 4630585349) (lf 900827138461597726) (lf 4630585349) (lf 4630585349)) (node (lf 131404458746023) (lf 9371900836136794882072) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124504285802504266) (lf 900819989085880374) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13577312604388730732592) (lf 1098982772615659540) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403094675) (lf 954870335063883822) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669491) (lf 86869472280606) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777863) (lf 954868679756578880) (lf 1777863) (lf 1777863)) (node (lf 9445881518900173848766) (lf 1153018272770555942) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 4362330137) (lf 954873085252239432) (lf 4362330137) (lf 4362330137)) (node (lf 35738222026797) (lf 9371900844932887904296) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826975) (lf 1144030862041350228) (lf 1826975) (lf 1826975)) (node (lf 3522875) (lf 8707800048277673082928) (lf 3522875) (lf 3522875))) (node (node (lf 128104447402121) (lf 837753097467297816) (lf 128104447402121) (lf 128104447402121)) (node (lf 4362543153) (lf 123152819290156) (lf 4362543153) (lf 4362543153)) (node (lf 128108474212521) (lf 8560081958509419560968) (lf 128108474212521) (lf 128108474212521)) (node (lf 3359091) (lf 8781695118660283990078) (lf 3359091) (lf 3359091)))) (node (node (node (lf 40133852209159) (lf 878301994170105896) (lf 40133852209159) (lf 40133852209159)) (node (lf 62126769446957) (lf 783713199668428830) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125265038) (lf 9371900852629469298742) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147495) (lf 1153014974101405732) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691241495) (lf 107214598144054) (lf 3691241495) (lf 3691241495)) (node (lf 3825655849) (lf 837761893560320040) (lf 3825655849) (lf 3825655849)) (node (lf 6510288969) (lf 105561170247744) (lf 6510288969) (lf 6510288969)) (node (lf 3293449) (lf 1099008062591434790) (lf 3293449) (lf 3293449))) (node (node (lf 3020234789) (lf 139648916504652) (lf 3020234789) (lf 3020234789)) (node (lf 69823350956087) (lf 1144009971319816236) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925351) (lf 1062965521542905892) (lf 1925351) (lf 1925351)) (node (lf 3408201) (lf 1062947375842558002) (lf 3408201) (lf 3408201))) (node (node (lf 90068884478223274941366282) (lf 8264925054926368129048) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734412161093) (lf 7600896323561772761134) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943819) (lf 8560226073697495678984) (lf 16040943819) (lf 16040943819)) (node (lf 3506557) (lf 8781713142954398154832) (lf 3506557) (lf 3506557)))) (node (node (node (lf 110512261243017) (lf 107214597963820) (lf 110512261243017) (lf 110512261243017)) (node (lf 133603213631667) (lf 6863008537417445982238) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101206735) (lf 8265042167208377647162) (lf 15101206735) (lf 15101206735)) (node (lf 2056315) (lf 828752495416639524) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252196339615170568) (lf 927848738104918074) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115288719529) (lf 8264961092519480180776) (lf 106115288719529) (lf 106115288719529)) (node (lf 761883) (lf 9371900862525073948744) (lf 761883) (lf 761883)) (node (lf 3293473) (lf 1062942977796046890) (lf 3293473) (lf 3293473))) (node (node (lf 100617059360903) (lf 123156241973344) (lf 100617059360903) (lf 100617059360903)) (node (lf 96114251527134608856891422) (lf 102262098051116) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 7315693605) (lf 17181597756) (lf 7315693605) (lf 7315693605)) (node (lf 3391829) (lf 1098982775031578680) (lf 3391829) (lf 3391829))) (node (node (lf 59927477723173) (lf 8264979098121896673304) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120437257) (lf 95665565302830) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941738) (lf 765690006005432334) (lf 1941738) (lf 1941738)) (lf 837759151089598488))) (node (node (node (lf 13892968591) (lf 13087146028) (lf 13892968591) (lf 13892968591)) (node (lf 4093943829) (lf 7600923336363444011038) (lf 4093943829) (lf 4093943829)) (node (lf 9003002018649834406084) (lf 954865383637680186) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 208914457788476) (lf 8560226089090658467876) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 10671579283) (lf 107215269232704) (lf 10671579283) (lf 10671579283)) (node (lf 34638576115755) (lf 8265042157312772997160) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321749) (lf 123152819290188) (lf 6510321749) (lf 6510321749)) (node (lf 3211569) (lf 828759092486406192) (lf 3211569) (lf 3211569))) (node (node (lf 57727112241161) (lf 711652309108768792) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200551866543) (lf 1144024264971190316) (lf 140200551866543) (lf 140200551866543)) (node (lf 16040927463) (lf 7674512142180183867400) (lf 16040927463) (lf 16040927463)) (node (lf 3473761) (lf 140750642249788) (lf 3473761) (lf 3473761))) (node (node (lf 61026049810447) (lf 900803495874592792) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035209) (lf 837769591349788726) (lf 128107132035209) (lf 128107132035209)) (node (lf 1144045712696787118) (lf 738671706776043540) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 83570937323544)))) (node (node (node (node (lf 2617319431) (lf 1008895937332641822) (lf 2617319431) (lf 2617319431)) (node (lf 8781442908838841073806) (lf 83570937692184) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028331806735) (lf 1008906378532192310) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662515) (lf 140753864130580) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 107214061568046) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 927828392710619166) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023635) (lf 1144019866924712000) (lf 2023635) (lf 2023635)) (node (lf 17249059008) (lf 1153019372282200102) (lf 17249059008) (lf 17249059008))) (node (node (lf 158333969612824) (lf 109964249923656) (lf 158333969612824) (lf 158333969612824)) (node (lf 4094124077) (lf 92367030714408) (lf 4094124077) (lf 4094124077)) (node (lf 1013431976714764496) (lf 139646433427568) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277119) (lf 1099005864239235120) (lf 3277119) (lf 3277119))) (node (node (lf 128104447385737) (lf 927825091356885016) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197744817) (lf 139646433361964) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108541313192) (lf 7674674271766769500168) (lf 128108541313192) (lf 128108541313192)) (node (lf 3424633) (lf 1099008064202047550) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740205143286557491204) (lf 900827139132686376) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11216124826914795126824) (lf 900806791724892190) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 53331750412365) (lf 100063612108854) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798647) (lf 7010555471708161441828) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282175639) (lf 1008906383028650038) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023607) (lf 927833887449907240) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973286937) (lf 1008916274136842312) (lf 5973286937) (lf 5973286937)) (node (lf 3260687) (lf 8560081977201117233194) (lf 3260687) (lf 3260687))) (node (node (lf 125355601207458) (lf 113260637323342) (lf 125355601207458) (lf 125355601207458)) (node (lf 34638576148527) (lf 100060658843692) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990891) (lf 1062965522348212272) (lf 1990891) (lf 1990891)) (node (lf 3375437) (lf 8707718984583891894322) (lf 3375437) (lf 3375437))) (node (node (lf 128654538793122) (lf 6863008534118911098904) (lf 128654538793122) (lf 128654538793122)) (node (lf 125357748953282) (lf 864786793483468846) (lf 125357748953282) (lf 125357748953282)) (node (lf 7584194667) (lf 1153035862943596552) (lf 7584194667) (lf 7584194667)) (node (lf 3408255) (lf 8781713156148537688168) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1171471) (lf 107215269134380) (lf 1171471) (lf 1171471)) (node (lf 1089971177395601554) (lf 7822239229252087496734) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 680003) (lf 927843783054819386) (lf 680003) (lf 680003)) (node (lf 17114816755) (lf 1153022670682914852) (lf 17114816755) (lf 17114816755))) (node (node (lf 119309428007061) (lf 1008913531397734458) (lf 119309428007061) (lf 119309428007061)) (node (lf 864792845495894168) (lf 7379535391378320605224) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1007691) (lf 109959216758856) (lf 1007691) (lf 1007691)) (node (lf 3309861) (lf 8560172049193664806954) (lf 3309861) (lf 3309861))) (node (node (lf 8486285992611741450374) (lf 1144037461594194016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691405471) (lf 105558217064492) (lf 106115691405471) (lf 106115691405471)) (node (lf 15638241477) (lf 1062977062656868435) (lf 15638241477) (lf 15638241477)) (node (lf 3539285) (lf 1099005864776106040) (lf 3539285) (lf 3539285))) (node (node (lf 26941189349391) (lf 7379562404179991855128) (lf 26941189349391) (lf 26941189349391)) (node (lf 99135164195684672269221896) (lf 927837188803641390) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 69826572574799) (lf 1098979473678073870) (lf 69826572574799) (lf 69826572574799)) (lf 900809545872900120))) (node (node (node (lf 1171593) (lf 139651063988268) (lf 1171593) (lf 1171593)) (node (lf 1387141674337337364) (lf 864777997927317534) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 729171) (lf 9371954898024021098554) (lf 729171) (lf 729171)) (node (lf 14093884496544365527102) (lf 1153049058962374692) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14765211796) (lf 1008911880586788928) (lf 14765211796) (lf 14765211796)) (node (lf 94905178124558541550600218) (lf 927833887450169384) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761941) (lf 139646433427532) (lf 761941) (lf 761941)) (node (lf 3391797) (lf 1098979475959775280) (lf 3391797) (lf 3391797))) (node (node (lf 31338833158153) (lf 711652312061558808) (lf 31338833158153) (lf 31338833158153)) (node (lf 140200551833759) (lf 7516815404) (lf 140200551833759) (lf 140200551833759)) (node (lf 16577781927) (lf 7674584199774221926408) (lf 16577781927) (lf 16577781927)) (node (lf 3309923) (lf 140751447654460) (lf 3309923) (lf 3309923))) (node (node (lf 105015240155307) (lf 954846689524023320) (lf 105015240155307) (lf 105015240155307)) (node (lf 8560226109437932765320) (lf 837769593765707830) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129856946257) (lf 6789203541226405904404) (lf 62129856946257) (lf 62129856946257)) (lf 756694358199435294))))))
set_option maxRecDepth 524288 in
private def p30086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x159480f414f8bf2369c83382931b0e0a446d8801904ae0a048108d7f024a0ed42ac801b029e363c0e5855b0db21ea40dac6e30dda06d22add0211afe049409c81f902ca36dc6de855b0db9053e09990670526361c1488db1203a17e46d3801905020bac0e190211afe04942d9856f037e1c7404082030f3235d46dd86e7029d17e62fc8db88dbb18ac2cd859f08e615e41fe45f9a0ce006414882950386369c8108d7f03ae36c469380811fca35d41c68109147915be0408d75071a04241a9454d8266187c12f45298266188c12f43c18ede1cca100c201037d08f61cd8191040a09320fcd0211afe154c09281391b3a07e210cc5310a7e17620fcc16d1b0d052e2b18626803300646db90391b7900660999063204235fc2a981c3047a369c1cd8db1043204cc14082931b0e15cc0b680190db21ea40a54019a04235fc09280190271052e8108d7f024a1b8c376814b036a07640fc423d843204cc8108d7f024a41941408291052636c46c38019047a36dc2a9857302da04e436c87a90dc6052c0ec81ef03f307e42fc8d8e847b419414b8295038604cc6928d27034236f430f90250aba026431582e90a0e131c82c8478803304cc8108d7f003235dc04c90251b79086609990211afe08646c781cb1b4d08666d390211afe075c8178db8829f15d4010814e836b07bc17781b5036614a4002814e83d70f2400941c39b2a40846bf81c302ce361c0b28293026605f46db857b02c200bc01880091a4a349c12f85310c4212ac17284cd0b39070e6ca81c305260f0417581eb047a363c2a69061204235fc0e281d9026604947e986dd1aee36ec00c8219027235d436c805b0f521bb40d9423d9b2a070c1e081eb03b240846bf8211041a36ec6d88da703a208f47eb86051b6e156c0ca904a83d70bac1498133204235fc830856f02b6058c0ca857d1b6e36ec2a986050dba363c1808da71b6207440f5823c8dbb04cc8108d7f024a07140f085ab036a1bc43cc86dd027200647e98d768adf0a4c099800904bd0f9600482628783070c149906486ab04cc12e853f038108f61e0838b0db6411411e41c39b2a04cc6c3835503b2401c0f381e31b7636c42dc830103850d566ca83550f521b646d383c1a04235fc09281d11b7a187c1e08db90aae04e480a801b1b6a15a423a862a878304cc30f905d204235fc0928d251a4e158c2b78139202a15642a98fd31b6a36dc14b83af08ea0f941e0456f8ac640846bf801b003236d482b8d7686ab361c6ca90670e321bb43718133204235fc092828120be0a440a4856f0a5215d46d88005004236ec6ba9069036e363c2dc821503860bac6d3838b06aa19e42f95069a04241a46bf50678266419c830825ea0d307446d35067a042026480a50658266418e12e90618c3e36f282fd0211afe049414082931b0e059c0a5505d852a026c12f505b8abe0b841748295052e037c82cc3e5095615e42ce50398aba40e281dc4c5095515362a6903aa0af11d43175055806205826cec12f204235fc6d3901504d636746de82930c3e3f4a3c0c6f90f321e02829c567028541462b08142a09f1ef43cd504d8b7613ca363c64704811ac635886c6a09715ec2cd43c3875e0f0a824c0310955411e015815ea08b1eac37b45f98bf236ea09ec12d0279410e04c9024a0831ea43714141825a15ac0a0503f8aee166a354c6a90dcd1b563c486d48c8f1b8c3d486f482b3152c00981590a96004c323903d81920aba353c6ed0d4e1bd411f503b9b7a40e630f8626a06f1eac377501d83de40746c7503581ea0c3280ec1d903f24072819c56b028704b40a15031875e15b41df502f8b660702816c12d0ac204f2815c7a90dd940860969020a0531314813c50708f5409630f8260827704b409d413f825a15b409f50238b7a0702810cdbd0ad6050a80fc5b30bb11df6354877d0a5540766dd901b8b7206fa2edc5030986147a2ebc5d70a5e176a80cc129004207c40a646c98f7a1b2280bc5770b311b2e24886cb0f421d8a80acd7f1b4e09dc6bb5013826603cc07a8260a01b40347e35011803e15cc0a6500f958e162c5ba500d9f9a17f47e74a29835606942b085988d5f1e7c3d087288b4316845148a8b0b122a22356c7a30f4a1ab4357873b0d8a0f8424680d6a0171e8c804c7930e75401e6c38d9503b6363a802c5110992116428f500380da3fb22d0c5a11466161c51845a18b161634556459f8b4214b42cf50018a22118c26184aa9fff05cc0b38d809fdb03c408743f18a263fb21f2c3f107ca12aa332c5bb037d101618886670cca152a1ffc405092e0ffa7fec3af08ea15a41e14ffb825a15b40a14ff98b6e16d42794ff781e6004a7fac4cd01d1164e3b985918f621d5a293c5930a4e16427f9c7b10ee53fc620484148d0b1454255868509e53fbe21087518d5e1d427f6c3c7086d1a5633186949fd7198c31182608bf316e40e145f78bf214dc2fb4fe98d9e1dec3e2430b837606fc07a85bb01d716f427940e381d6126c0714309861613c41844fe78aba16627f2c0f902213f8e15a832b1fc309441454fdf84a20c5413d4fdd89820b143274fd98c0617fc7c04a7f81ca039c02882e093d73f6453f8cb3023227aa7eccfd91556045c50d4fdb81e204427ecc11d023625fa7ebcdbb1b7218046ca4fd58a8614bc0a14fd38132097a7e8c1250271) (ReplayFast.packedGroup 6 0x117427e865508e217b62c8879c84b3116c05f8ab7144a20bc418811b15720b6483f8493098e13345608abb0bda038c0238ff7011a004c55e83bd013a09641db84490c523ea22f6cac720fe131c56084f7099a2aec55b8a250972143c2f687570f621dcc28d84491579425e0238012a0ff2adc512811b1572116c16c80bf105e20c4073907f01d141de55b8a250a1e2b1c27a85050a0e2b0c5608abd0972046422e898320ee133455d83b7089211b42c9851aa0ef2adc51285051586046c55c845b0232260c16c80bf158e12e455e84f50a1e039c07485ed00a61d5c55d87b108921dcc28d4ab788b62b1c28b80f12106031c0888ab920ee0ca41bf8ab71592143431a865d0cfa1eec3de879b212e260c26082d30c9d425e84b8ac30a0a145c22d80c7105e20c426590990a3d426e164864ea133145c078810f2006021c7f980e4a12f145c22d80c701e204448418ab9021e20bc418811d1306400c7f9807f0026038c2348291013942562918089074d41ee31a8d9ea053118c814505785162ad617e87090e171ec4388445ba0f62b0c282851120ae289422d8ac7156a18e438589830982401455d8fdd0f361e743de87b10f761d5c80e8ac90d3614842618abd15821404839c45d076e11b280ec65920291c2e83d8ac30a0a144455a9057144a02dc22d8ac70996148434d8ac90cb20d3c80a87c10f421c2c839907b1586116c28885050996148434d8ac920ae289455a8659202a1eec3de8755158e03fc80e809f1582423e22e84b309fe11c2383c7bd0e0d41ee82b8a2509f62b1c25c8ab50a1e18e455e82bb0c9e1e7c3d087750a361134562507381ea3f8455b505788b6415c564906b01820314417883100253cb61288f2ca0af415c5618831105e116c01189830cb22b1c55a86391fba1e6c3de87bb20f62b12011c50501e2145c05d84cb1fb63fb4290839d004603fa82bc6590a1a03c45638ab50c72415c4c190730cfa423c3dd50738a2e41ca82bc4fb158e12e432c850d0a2e2ad431c80bb1fb60ca433e87bb0f7a1d543b8851b01e2415c56090938a0e407282bc4fb20ad413e327904f0e0d409e817879a95670f143b0c7bd0ec212423bcc463204d1cbe398872e8e77027c07f445b956a2b1c55c82bf0c721de4512850f016e045c08d89831586132c28885050a3e401421d845715762b1455f84bd0b0e0f14329879b0f461ef43c987610e7612441ee845d08b60ed456080ad08f11de655a8ac715720afc3bc8ab3158542463e1874f8f261d3a559c50501e2145c5638ab50c72401455d84bd1566176c28f8ac10936132c22e8fed130601d405a8abf0a160f142488761211f1ef43cd8fdc95672b1c25e85170876115c5628abf157a161c28583c50812194c3cd87bd0e92108c210805f0bc6177c089908f15651de628b8ab5158e2ae415f8639105e20c428484b9023a260c05d90031fda01d455f9091098e13345608abb09ee110c28d87790ef61e9432750919fe60b84073508f87022b227f0c63905763f82846cac70876116422b8abd15762afc2e285870bbe1842845c51706f23f92844c4bd210f161c329505d8a1a0d4482e508586b60e8a841c0f120b1420625b844f0a3541fe0238ff2a0fb122c1f0507b8a2e143431e867d0cf60ca41a1834d0bbe2adc5598abf01f201ec08950798a2e41e2251c4a3095241e61af8fe48033118c00c46d18e621b4283bc3711fc941d604380e8a0e70ca41a6811300e62aca838c28b20df1e843854d759aea1eea836c51506da1a4c2788110a0d714541b68fdaa0d3145433183790d31419e03a843288f7118c23d447788c611da832c77b0ef1418e1e484aa8bdb027c0568ac108ba12bc238454b8bd617b42a550618cb60c64338505f84a23cd282ec5e10cfd416e15c828a804703a40118ff2a0af12bc22e847108da027c82b50598a2e0d940638110a0af10ec28b80f101fe139455e83b7087e2aec55f8075078e10ca801c0c52005415628280fe8e1b1cc4386504586463492821cd950ead40e605c80bd002540be3de87baa043143431e83370cf9407e07c85171fca0c3406080c704bd407605680fea02b143431e834f0cf9401e31e83371b3d3fce05380129faf0f1c2014dbf8f621eba3acc7590ce21e843d94dbd84a209ea6ddc3e31b731d5c6dbc7b10e6d36d63d087589b630dc40638fe49b3f143432c8d250cfa36763d78d958f621efa6c7c5770d21361e7f987ae9aff02fc07346cf8ef61b3a6bbc7790ef61e926bac7bd0e49349e05f86450555349632c86708e6702ec7f245db8a22176a09cc01b02711c76262850708f10846108901a8e370104371c6e30f521aca2c0c5810afe12aa377c6630c8a1a4a376c12f0b024152362c77b0d891b9e2ae859a8dbb088c2dc81c1826207022fcc59b0b6714e4313456f8ac6174c2adc53f0c4d0f9682286da854716cc0df4003a04235fc0018d9f04e2369a12dc1330c420a8c1f2816083f304cc82141c38b5607dc02d81b6836b04cc00941b38132053e099825a8033140c23d40038386000c1d08dbe8007408480a85f91b4e40846bf814f1b6a156c6c781cb1a4e34940e180190bf2053c6da855b1b1e04cc83382931b0e0a446d8901d1b4e0a0417590211afe04940da87a90db2000c0fc8db70342416a001d0211afe049400181b30dde1eac38d856e8ab7)) (q (ReplayFast.packedGroup 6 0x46451e800310ba217c875d00321d51d5e27e83b70eae11ba3cac4210c221d463a887949b6f0f746db8412812f025c08750eb810643a68668feca1cf18d4872c6590cf9438e24d8feca1c31ecc33850df8a0e42f623c847b0c5f15a41df40039332000c1678b68800726640018b690c5e000c4cc85db217943262f6846c8c5f176c5b184b509fe11c42c8879d0a0a40145ae86550b0e2d9a314c62f0a6218a281ec5050a25000e4cc885d10be2d94001903d147a03c480190c90976425282ec5910ee6146a001d05d13322d9442e885f013e04640018a3ca17b028c5b143e59fa20f94121505d96ca41745b1903d147a217c42e90b1a00603c4862505d96ca266425d905d212b13dc28d859308e141760688998a07b04644cc400381e2400c86b80130006406e060809c800f001c29550118cba19f27ffc6450d253f7e2af83be958b054411147bd82a20aba3d8c15520791eae325848b07b91ea620484208f43137c339479f8bc20d34340479982a20a9a3cbc5df08411e4e32c905c804f032401384aa8187030c00947898882171420984210e921cfa3c2c4c721791dfe28890948ef713ec85846ad897e1ab2185c13106151dbe31e8ac48edb0ad47ef41398ab204e2398c13120350ee60b88ffe836f05dc8084149824e05220a6c127029904a609481b6837304a40dc43ad875a0ee2211c50b084511b622e846c8a37142428d467d8a1a19f2085c50f021519fe286867e8cf7143433d46838a1a1a0a213c50b084d10862858420884b142c21247178e621c5a382c7310e09138e3bd84e28ecf1dec3b3473d8ef61cf235ac7990d691b6e3d586da8e8b1e4c3a247638f421d8a3b5c7a10f3d1c063d087008ecb1ec43b247418f621d0237fc7b10dfd18663de86188ed31ef43b4470f8f7a1c3a391c7230f091d4e39187528e6b1c8c39a46d78ede1b5a360c76f0d811ade3b786b68e3f1e2438f47198f521c6235dc7a90d7518663cb86188a571dfc29544e38eda138a3b4c76909c51d963b584e289231d9424847638ec612423b3c767092142062849080a15b03c4823c0bb02211a0628686809fbb18e47ee46438a2a190a38ec4cd215915fe231871c84b715fc12d41c38252070a100c131040140960979046842304c410850038a2e400a7f6c5171fd93fae09990248ccb04c433246958a2a1a52291c1331fd50276234809c82c304bc0b04163825e058a0ddc1310375147e28885228a27144428f415f825e057a0aec12f02b9056e097815a88fb118c23e447988c611e2205c3b308150ef61d783bc877f0ebc1df44338a2610ca292c5110a490f361d883cc837b04c40de41bf826206fa21ac513086910c62898430886f144c21b44398a2610e234cc5150d311a4628a869084c304cc13042638266098a12fc13304bd0976099825c9fa704cc7e941158a2e0452087c517021d044628b81108d27145434946978a2a1a5a811c131204543760098ff30172039286dc5050a4314442648520a1b30ca47edc5171fb5435e28b900300fe004c0608feca1ab0f1c22a8402a1a7102420950d180e603e41ba81138a2e044a867d0270c9d363e28a8d8ea19b030400950cb8a72166a864d0c516c5431e27d86590c6a42c26c7c0c706fe3f6a321c6431b1d431628380ff218702ac00950c18952039a85fc513078e12aa85ec0e701d202a484b50bb876a0ff285cc3eb09551d1e3bd8746a16f1d743db4db79b6e1d023abcdb907b91b0e3ab848f0f621b0c06b457987fe0ff42ae85790b3542d62538402a16312e485850b3855219c2858c7af0ce142be3ce864a8d5f1abc1cc4d759aea0e6239cc7a10e7142b605d805301c942ae21e8b7ca153194c3cd87bb8f7a14343dd867c9b2b197428683430c7a19f2388cd950e21419e28b83c708aa419a853c2c3214b18e4329446f88ba11ba851c5110a4142862c4858d16e5427e1e283e0a13b185c846c79f0f421e3a355c44d16bd001e003876f0d551bbe28a86eea0ff06246c14b3b8c6218e425580bf167541f6071907781ca3fbe05f82e09fcb0ff425380e48ebb1dec3ae4fa98a22132c29047498f7a1d22151c13105452b161a68ac49b6340bc3c547918f261e42399c3790a2a1cca564c5170e652b1e28b8fe4958b051c14747af8c9e0aa615487ae95872aec560cdbf0e4d2afe2f6864e957b101c279483189fe20c2154c7b10f390a9e15384a9055120c632c863508ba12cc4184abb8cb60c743384ab9a0fa192a55bc0ad017e131c0734a2589ce13a4186447188ba11c24c1c5171b6120be03780928ddf0dcc377445b80a63fd212ccac7156e289412c898302321304561845b09862b0422e84ff105e1ec43ab80a308e120be5638ab7144a09644c18119158641dc8028abb022e2ae456285870a2213043ce87370c961954245863501aa2b241f0869b0876148a22dcab7144a09644c18119158641dc8028abb0a22045c55c850f0a42147c34d843b08ae2b245628abd157e423420483c50bbe3fbc3ca4259a0ee2adc512850f08b62b1c05f8259158614442658521105e2ae416c869b01ce2b24562809f015a18d432c8ac108ba12cc27f883188e21d5c3ae87b10ef61e743df87b70c9619ec2fe866c905f0964561851120ee132c28f845b017e2b1c8028abb158a2af425e8587105e0234072482f958e027c0568ac10592) (ReplayFast.packedGroup 6 0x35c41854de58c520d741948657060a46e48dd91c30a02288c851851f095a020c8678de5172946e627f84b3225e3e447948eed0c6a18e40e38b4aa34f0b74057809520f2026407e91af01ea027c16b82b3061a195c31491a71562471c27f84b3237244bc802848b0c6a18e460c8c251882112c2c38756a38f470c28091c7186e2e5450b83270b9a3f741548674a38f470c8e3919f1685471e880834f238e26828e1cc1d13fe440467a4ab195622a4428091c2956313fc55851c989fa18e489751a79a3a469c8e48aa512fe292c25a8327223242dc69251c98c52472468e91cb096a44643aa8db5205e1ecc80e8671064e2d228e5ccf31a2630d45c985c5069e0c9c2eb8f6aa393272c4d3834f238f0c9c7b651c392f22a9c52f8a45064e3f741548d24a24703f41854d1d89fe14046794ab1955618d431c8a64955712cc8974a2386520d7c8e191c51446286c61d8d1d155612d48914a23895e2ac451189cb12fe448e891901c956312bc08c8ab114c6196431e9119208619f28e2ca151a1e046455251c3a37246ec8e184b92381470e5088d1118622a8432c9100a383470408c91bf142d470655391bf8cb2433e867867ca37b271408c8a5ea37718d431c8c36a37312cc8dc912f0c6a18e48d9811914c946e625991b1225d46de32791b59aee146a8d9c6350c7227328d8c6350c7230f28d7c2dd06c2460404c80aea35b18847e951ab8c3e3f4a8d4c30d0cca0c226f2c3271e163b646f291a903be2f9a8d4c327096613fc238875f1b6a1c143d9827f03a619d28d3cd1714462e8467f84ff096a446419385cd1b6a1ecc33a51a5973a33ec8cfc5d7064e17347c5518784d63d1a8c2c2b3036646148c384b5234603c48cf51858c5246128d1d18709fe44643aa8db5205e1ecc55d8c851802407453851a18b7a06f28cfc2b3036618a48c29187096a13fc88c87551b6a40bc3d98abb190a300431e867d203a0ca48cb8a708e1b1c343e3519d8966466e27f912ea33318d404f82dd0566464c4ea8fdd22021e6c535902f0cfa0ca48cbc111232b03040575193a31a365481786fc9807300c50b8c3718f23f748c687050f4d300e25984ff225e11c431c8db5180646463d98aba8e071d74381518f86863f828c6c31d1b79449e1db9126a1a70edc869518ba04e3652838cc7720e228528c2c9db063a46128c4c7af1575461e63b9071986a345c6ca8343016a094431e90710f8146164e582511e75460e02b82db017e3fd28c0c0f522d51eee3dd8770a2ff12c487a516d848a45b28bec6cd084d45ee32e83470cf945e613482fca2ef0ecc2795175868e44328b9c6350c9d45c6122916f82a2069a8b6c151035545ae331830ca2d30b542c48654a25b17bc34c46e18e6a1b825b3c4cb16bd12962b283be883718e415d86508007000c20d80ad09492d8e2c384bd0c6a143420483c50bbe10843a6874f22b21f0c26d867a894b000c252841b0a06132c23c847b0ad240148964b61879a12aa5afc50521452d763d6866c88372d8c2528505083612c48b48b5c8837000c25284cb0a0a144c21d8b6316be13f48b58b6108a62d745b383b70b8a11b4878841aa2d7000c25284cb0a0a144c21d8b6316be45ac1db900516b945ae27e8ff121e211b28b4d0050949459e23685ed0c95459632d8768a2b31dac39c87630ca60f8405882b322b1458e3b387a4a2c302dc80e863d0ec61f027f3c55d0b663f9a86fc2fd0e2f1c5c3dc46d18da21e9a42ec61d0c4d129642e84a50006217e05684c721bd21760018053094a000c26380ad10ba217c8afc6ab01c9457615d864ea2b7198c34c5159806a03a28abc0bf01d145562c482cd0ca9454e3b587390f55454602980e2a29f03bc8a6c4090ed1452e24c84a901c945261e287a8a0bb13dc2578449076e41728a3c071002501e603c801296cb163485344a5894a2d745b28b6309ee12bc5af859388920edc2c9851aa28b01440715143a0063fca8a0c05101d144fe31e90e48adb15b41e1513d81763fb289dc4a901d144e63a78776a26f02ec074509985c203a25b4c3b5219112965b184a516c91aae05e90dc894b2d9c00184cd00a61aac2528b68967702ec84c44a589ee12bc001851b212a1dd404f876b01ca038c25084a5094e0acc59d864ea26b0dfc0885133859e193a898c74f0f861a026ddc3b709fa36ec237512f957e11c2896c3bf08f144ae3118fd2a25342dc33651278e82106a892c50d016a18f43b387c50cf5424621090910cf5448e3df859108e144862548110a23f132428945a78b4e001a88ec5c52237105c26f866ca23313fc0518470a22f19141bf8698a22b1964883c635220d444e1bc91118cc61a4a366c74f0d99418e0149062a21f12ec0519094a21b178433f510b8cb219ea884c48f0c9d441e2ef867aa20b137c33d44919fe21d1424851038c6a19ea880d015204e3f7287fc55d1fce14e431250fd9b7211b285dd0bb08d910be7fc842f0815429616290a4a1f70f1c2194999878a108a001c99900062d7c5b3844b16ba43e62829004818703240614a3d8cb219b22c9c59308d926665b280030d562d9a001c003147a2d9c22c8b5d16d22d7c22b8b6113320b3c25f84090a0217142c386550f3a43de3a08416a1eb0edc23790f3882643c63a2875aa1df1c1c7f050ed884e424433f505da0ba11ba51ec99916ca))) (q (q (ReplayFast.packedGroup 6 0x4614677501ba19a41aa550c41b05ae25ec61882dd0eae2a8480d918d18e5406e618863923a20acc53884f519de36f45c746e18dc20eb24bdc2d70eae106c4bd86290146384c80d8327168945f683c906d225f0314009501b8c7225ec05182dd083647443ab82b3203644bc27a8a70a03713fc8ca4fe181ee406a4bdc2dd083647443ab82d7138e18e47f089d7232e45f44bd519793ae46344e35193838a3bba8c6c0ef063a196c535517d81e20acc07f84f523113d067ed8f410182053a7f0c2dd083647443ab8a7109ea3f82890c35f022541b606090789fc30b7450082d7138e18e415989a31b7b0c9c2e68d6d8c9e0aa433b470388e21c0c6de4c6b8b1e0104613c6b70f0530063a4843f157f10242124ab5818a43323cbc44b08120f143cb4ab380e6044a535c25106822ad43844a238bae3f324bfc4570a3d1fde25984bd13e519d634d86748fe70da403981148ceb19d48518499093641b233ac4e909ce0db4890836d0d25169e2858ab28a43196c2e2867288370b743ab8a230a42106c33a85a68ecf0edc38acabf08d91c2605b8fe08ceb12cc31c82b309fe46222d3c4b30c72141453882b3200a193c3ce859109fe446423689cf076e274220dca230a4218e43ab90d30a0a29c416e82d7200a18a42d38a6b13aa31d462a850f016e13042c3841b0f361e94817901d18f21a6c28f8d6d08ae1d9c1e28c6a8b4f18a42828a7104a20c742d3463f881613ca2d3c0ff1e7603cc0a745218b4e0acc16e87570a0a434c5118a7118ee19d468b82d70c7e428c24c852119aa147c21d8aa50682474c12584571a0a0f145388c7701de03fc1d384f106d61a445f285dd00c618ea33acaa5068203bc12891d30cba18f414587090e160bf418d8b928c7f1a6c83845a785ba1d5c51182d70b4d18ee8be810a8b4f434c2828a71056618a402e84b50b4e14141598a7121a601740518e1e8b4f1a6c8d140a181e603fa02ec45d23a61fdc3f989db12fe094407783410a1e13fc32d831d05fa1c4c38a870f0e0241bc36784e30f5a463413c82870516042c33a80a5014218ec31f805d0042155c2d34a238eae141453882dd05ae288c60089cb186a028c3148a5f863a384a511c75721a6141453882d714462fec52f8c27073a1a6c61b862906920c747b64c2785ae0b743ab90d31446297c2828a7117f60acc28f919106520e6c8c9836b1756020c22b8c331686309c18d822d00c6376a8c9c5050a42304461b91bb0cba2714260867d0f821dac8438c32a323092c1d351858a024622869c505180703c407f4a238eae14145118a7181ea03fa511c7570c5212cc28282dd05ae0acc51189bf223216443ce900517ea2ffc52bc5870ca9288e18e8a231c26295c1d08f9094af0b7416b8995063a141407f8f0b01e6053c79d826f1cd6414c0a18f8b0a5e07240e08ed892e3295c4b88a23863a028c70947578eae46145388a2305ba0b5c8e88c032322434c52b897114bb13fc52e9118a1a70b5c16e8a2314e24614601919123a2027c8c98bfd138e13fc32d831d223236d43d990d30ce9464e27b84711b6a1ecc27b8abb023226fa8c8d1bd1861300e16e8a7123a2461431482d7144606cc04f82b30c72300c8c8919309f6462408c89d4a32731cc8cb9192a3230acc8f14fe186823f82601c63923a2478c5fccaa114d6296e27d91888eaf46145388c030c520b5c51181b3013e0acc282869b0a3e1484851843b095a115c3ab863914b6467453582511e8d296e31c850f016e478c7a38d6d0c9e09443cd8c55156631aa3abca5b23222fd45fd8bff17ee1d5c5fc51918a1e196c18e80ef232230746138501081219c46b691e589c61eda8c8c4ff08e229766da919094b7297452c8a5f14c2296c3abc5870ead453e32d914ea3c718e48ce51e185ee3bb28efc4710e0609ea8cbcc7304a230c28cad19d231231ca869cb450b9a307a538c2dd14460b5c5388c01139630d432d84b509fe0c7488c8db50f6619d461f85c5184529c66018a2305ba027c159919518ee276c27f84b508e21d6c3af87450e0a46145388119232e141434d851f0a42115c21d8c5b1902319c63785c521a546561289194a333173433951958c520b5c51181b323270c7479d518598060b748ca906a9807288c16e82d71806464c32c9184a32f463463e5193990a196c8c24c039446027c16e82d70566300c31a919d2332465c26091931389465e159809f180618d48ce86590c9e464c3cd902f0cfa0ca41a4919714bd477624d90a2a3330acc04f8635233a196451182dd05ae2fec4ea919901e2440453551998cb2288c8cc51db838a074c0e88ed6a3b3072c0e68f0881970254065519781e2465a8e8c4b923a11d5e1e28756a3af01dc04946518ec21e6c32851d5a0de1f046ca51d3816e02d44bf51d18966130450851cf87ea0fa425551cd8be2087a8e5c4f708e136f618d8dbca38f17b423850f189fa105c8788470a387046455651b99442046455751af9496469e08c89a6a34b072c0e88ec2a30f3a148c38f908f771eec28d50cf8b0606a2558c4f7225d288e8d782dd013e0b5c15980fd234e0e741cd835d0c522ac468e8a230a3e115c2eb85f71e523f347e7860123492ac616e91a7073a0e6c8d782d705662ac26f2c4b31ae313f48974ab181ea02bc04c80fd06ba18a404a907908d2027c5588de50622) (ReplayFast.packedGroup 6 0x83c0df4fd1802a3f42323c0210c8d393610a81be8c8f15cc0f2823f0c8e05326ffc0410e6a1ae26facdf51bfe09dc7264df584da09ac6fa51fb86d22aca8fcc5e90cfd47de1e28443084547d626580e68d2709241d142a589521a44349857d042e0a940b151bda37a33042218ce8a3e311348f851f38882111465f51f1888e113c65d51bd887e112466551b9896e110c28d5175896e457e27d851aa14319748ba501b818e0d9408a4ed5888e177c240867b0906122c28d9139084112063e187c50e9e419421084810a353b1e2ef87970c7a44c223dc0ad0a0e131c23c847b0ad20efc029915e87e7157c1f983be9d7716242c38af69d1b46e468d4c3b856e0ae44c74985859a0aec167898494373a3450d82b918753a3615d82cf138d3a1e31a901a8407080c0df4d85815a11e20f1c131025e04cc7468ec71d0e078c75d4d7b87aa33026bccd7b02fa05cc0c38d789af735ec0c1816d1b0935ee8de8d7a9d7f3afc76a8e67038a3c1a75fcebf038e07447194ebf9c8a072c75f500f84b242848078b9ca3df026413151ed8102023c21951eb897211348db4ee79dce072c73f51e982321fc28f3c98d023228c271fce3f23ce39c40ea8e60a3cf07440e98f6a9c7f38fc78781d71e0147868db8828a3a721541288858a38b01741724e359c6a3a040e48e48a38346d432951bd82ee3882778cc7d04a230ea746cef103ba07bc7464ef19de2076c74d51bb9e62394c13a8e02a367140c26190a2a02318d480851a389f2146a8cfc5350a8e189a8cbc5330a8a189a8cac4f9089a146a8c8c58306ad463e28384768257049c095828ca30b141c538512b8a0244aa897c4df084144b622b85daa25719642e29115223b1efc6df866c8297187c0a550d789ce13a418750cd8cb2406e32790270cf5385e80190c49b5b16c42054a5f8a6e16624e5d1810cc63f4c18784f30a7e1884185912d08152716187912b061126fe7fb90c4930325ec897811492e301bc00949498092004a3abc1c10cc213ca34bd0032035197e03a90d7012516d632e87ba883706a40248ff687a703e408943578936129c200405d8cbe0b7420d805d23a227144a485b507a61d5c31480a31c2e0bac159811909ee11c42c8879d0ebe1c144e5838702ca29c47098a25049e09f47ee83570e321bd488786551c3e0e846fe860f03a2090a32fc05d138a16d4051894905ba106c8e884f708e216443ce83d30eae0b5c3148fdd23a213dc05184710ebe1ac415981190b22197c06b80350f3a25c47ed849b094e443c32a843b0b060f6c2018e13063a2fd232fc0b1016a3f6c4b845b59292271402e82dd0836474416b82b3130216d41d084f70c52197c31c864f0f4a419428d869713b211344e8469789ee297a32fc9bf063a2aec78587b70f6641943b589c90a36183c32a45b585ae0b744a4805d083647444e289810c520f4c7d28dad0c6218e48d98697137e1a4c2da865f04ba07048f08f469b5b13dc15982dd231236b44cb498193020f4c8c84dad864e3e424c0c62907a625244e284f700ba0b7420d91d10eae0b5c15983a114e2289412789811b5a193c3ce86ff0b2236fc23690cd133a0c9c785827903a635b2866c44d082219dc7a0c327134936b631c89c3089a27224c0c51b0ee61dd43a08dbf0ed6193c31c89c3223a27221e9c949138a13dc02e82dd0836474416b82b307a60d7c1b089810146046423889cb1e8229924c0c3d306c20ca402e89c505ba106c8e8894905ae0acc8d98ab1130246fc4e649818566193c3cd870706c20d7c1ce83291b5a260405b86290516343e1368f9087a70e741948949138a13dc02e82dd083647443ab82d70566343c1e991b3219a46fc4ee50cda36646221e9c2d70eae106c4a4805d05ba47444e2839d1a1e0ca41b683d3209e26fa838c53f0c55413e3148973863a3e421e9c4f7056618e44b983d3156125ce31c918912e50f4e31c84f708ba142415980b7219a413c145826d04de41c43b0871509ee0acc8c287a520ca0f4c736819d1f0d0f4e1da858307a6273c02a83ff0876146a8c2c6390c9d41c631c9070a09f18e482750cd8c72413c38450718f36193a7a0c5910f3a3f72687c0a30c52387a4e5c6351561271616e841b00ba252416b89cb23a20acc687836106da2712687c2b323763d0419484fb2312343c63c4f41a37636b619482b3237d343e1af91c097f302dc550cd950e1a463a4e5c94909f6017431482dd083647443ab82d70566272c8de86390c9e1e94832851b154227fc2268a1295430464548844d154527168de863909f647445fc81191389272e27d80f11fb625ec08980ff018a272c4e28aa1063a384c068807f1b592a8646d88d9002527164e289d514bf18e48c449db92f62546801801280bb017416b82dd12a2254c15989db14be400c80d907094bf25444a9917c93b7017416e841b238925ee07b80c10221017602e862905ba28148cf89a680bb1d5c02e862912920b5c0518e13064e25ec83c835f20da29c406289cb944a097c09989bb8a8a004a4bdc119149501763ab82dd05ae18a402e80a314be384c1938b5880bb0acc4e589db00ba0c744bd839d1f2125ee07889db139609440898f41067e01cc4dd494988361d5c16e89491436343c05186291c260c9c5cc494988360b7416b91d112f625244a58aa122fa30c431c82b318e6)) (q (ReplayFast.packedGroup 6 0x4a26259864e87cf133428e80ad07ce0392943c45d09fa1d9287ec4bd0a020edc85dd0fd07b9010e2598d710c9e027c3ce80e50b22129c85d400180860004022464d8c9a120c32a4dbb8896161c6dd4d9f8c6a14041918d9ea50b02b44a7894d1fe549fe27e84b324fd4a0e31c82bf24c54a0616484b324ee49c431c925717fd49de2878c5901de49da8a7c2c9096613f48a7927f8b0e0edc864d0c90ca9453e27e84b308ba143c16485c5064635b433786390f5a303c8a78bf4a2cb03bc8b2527789fa1174665865b24ee2aea93ecce11882345431c927094af13f425984711ae2164431c879d14ae306293dc0bf00a20b6c0745191896611b432a83b5232149e625991288f7b0df432280bf05b61ef2405c8091016004a93bc40923c949d605e804d01c949ce28e862f24d549c625e8766a4df132c936c505011a144a935c0ad0ef14996198831924c90dd61ba8ac6a3bb044c08a84e923b90f8e22583e2a0e314bc83852698c6a0cf46cf4f938a0212e428d87731b7e1d047c950fb88aa43ea237c6350cba177c84843e389fa0edc26090890b0e1e743d18591201211bc06883e2a4cf110420485c50b0e1d0a320c6450c82097a92ec5c524ba19ba3cac5c50b0e112c20483c50f29499631a84fd1b3d498e39d919c88a713242298512a4c317142e68a488ecf14043b3404b80960f241ff840108aa124c31f525f8982028c6b8525d897a112c3d987b50ed61e4492e4743897a14041db91530e86104a92ec5c50b0e19541cb8616a4b7143c20484e30bae356a92cc1c10441495e28083b720c242dc236525588ae494c24b8512a4a701dc2f78436a01742941da865520160f721bdc0c706f63f6a928c4570a26125c24d843309de043a062c0c5012a004a8f9c53d025e04c42a185f10439261e2c48587130d191e0b98646a19b18d486645218a021482535c0ef14d545a62609168a10f12dc8434dbb896236ea8ded1f12379476622391f2a07f157481f479f8c7a1e7a060c0c1021d462e0e291d88c33118430c497f8a0a25fa89ac4f72315408632c9020854b00bc15242038b72080a3fbc4c10fed44660639134827312d488c4125824a04e2927c6210a7e14e42fa86230d3149362868830a49702ec83c50a589864292924c65d06624912923c5df225e19fa922c6350cf9490e840844f0eee1e4430b503b88c640ea920c443247f0f14210523d88c6141c217c42f09e51ebe31a87af1a491e2620485010f1148ee07c810ea47302ec84b80e8a44b0ebc2a285330a0e489291bc3190a412ace0788ab2a46b03c48fd522b875e0ec429d8533098a48aa914c24b075548861d7851d0a66050c2a085d90a8a18b46c2916b9eca3a041388f8aa2c316247e0511b8a7614cc2cd4fb5895e3eb627f87598eb211c27c9c501223536166c285c50b9a21da6c2c9330b8e219a6b0c0f506c245aa4b4c5450a6618b228ec5071b09041e1a490e6819f17541d785450a66143c914869b245a3f24067894112ca24cc48f8969087a10241e286350a0212f432c90910bd2227c9188625129e11741db916108da23143aa83630ec2041c7c940cf8a7615047e485f10a6648b42cc850f1f5a24d448789391252161c31a84bd088a177c1e291151ac23ed43e0851d0e7245643b1909f019e1f927d6c53b0a8217c42998599075e17147d691972466254c48b89551276161c91052338986140c23b52218bbe3efa7d6c5450a6611ac3128fac9f930ecc2a083b10a76115c91084329f5b1714299853b0b320ebc2a085f11f920edc7d58fad0b0e25b42ef89429f93249c48985df1f9148c61d7922f8a8a14cc2618503244948b61d783b10a7614cc264845924570fec1fe80550b3548a62a2853b0a6646cc86d86250b3248a49158935121e161c7e3522b8b8a3f32914c5330a8a18941d78933123e253c1db8fb0a44f0ebc2a28533098e48963138476a12b19a42794fb39f663c543008fb4a0bb12e44a78933212a417421d9217123d488e31a85b4a44301dc2f98430a43f0d3c7cc521da376382c1338df8a3d717cc21c45d58a8214cc2ea4d9788e612aa6c4c639057635e627c91ea877335e46cb83b91c4e05ec6c4521b875e0ec42668400a3d347a44ac4303860613ca8c9d1931c9d485628a84650762191490a5219a43210fc2248912a43324a4221890e9b0b131c6c25217875e0ec402984cd07f9365e6bc8d971c8a05ac7494199833240b290ac0bf0955484e08c87f8a42323dc1db88fca31712bc28d512989fe44a423850a58a0611e217dc37722210be617d84e105f119de04f80ad211e2a8a337c66f09aa19da726c4b9212935062dc8e4c9a7313048c590a49a670d3c1a48b389a5b34cc69681d103ae3502696cd2d03aa34e20dbc13302620c42093c127036d483e29b81be9a7b04c40e08541002534ce6a88d3d03a634ca906c11d12dd482e08b811b1345351e14c8d2f8af60572694c561033e04f2691c1971a5106260c48d2f1a46060c6a34d3594f20edc5394d298af6348601281608b5316a409445cf8056056a2d2c5a50b9d0626690818902fe34d2690cd2903023482904c02502bd481e012815a8aeb007c2ba4215842a01f2902c6050ae2163a0fdc02103f615d2901c0d5007915d62ba814ca4031ad437c51ff84e609d473542899cba3d7c0be8efe850f0a242478286a3fb) (ReplayFast.packedGroup 6 0x3c49588629238a3da434e836d02260f9e04083a28087323c31c9166804f19dc0138cb1097213e453e86a50086302c1f38c8f0b2629be42f8caa87cf0f9c65c8a6f195602b46b7d1831f3529be31a84b923063e6c576809f059a2ac21f3c0bf0a2a19141f386ef189a196c0778645099a02fc25c8509195609f43b991a3087e18a46528d6f217d010e0138cb1008629ba6b8c6590f7529be25c84f9191e112428d87750ed636f2021c677099a18e40138cb1097213e448289030576193c3d29065234610ec029847b008632aa33bc027196229f408c89e8840b126488840278a02009c1028aa9097219dc1468a6105b202fc55b8aa30b26116c544467789722094411879d0f4a164483291a308922a2433b92c4851b18e425c915c840b140414682d9017e2adc31482051a1a12cc22d8cd9076e11b46da87b3157631ec9568b190b3e0b342c68f5e840b0a3416c8ab70c5202fc28084b9040a1a7422d85d71ae23f32102c4b9051a0b6455b862905b2191405f8367055e349c55b850107461ac405385230d3208142be8a6f0496175c09d916b1ae3173493a4a6f817e460c7fa804d02bd1ac61b382d90d62038a146c28d0d3a29bc61c8d1b23620d3c15d91bf09660d2c6864a6f89720d2c3148a6f0f6314042eb8fcd0b9a36145c88875258a1ec2146c28d12b2255c61c8639231a0aec63d80f5212634342598767233a4b2c66c434b8a3a141c263926b244e15a4313854708f50a3625c850106960a32537c4b90a020d2e056809f1d1a468c21f844908764174053834b0c7229bc266805325824a3415983c9233a4a12537c639097235c4669434b9186431c6159097099a0f1c946428d8972140453786290bae0a341a5863925920acc16e864f1ce61e9483291a30892463462c52c981c645148a8808b02760e8c1b581bb1c6a49d65c887b18b262dca1a5c8c3118a4b14863428d897203d4331836123020c3c12787b105660b7473990c70c7202dc327879b0f4a1c1c832828d0516468c0a2834b089246f45e482490bde01dc11150c79866164c60a4d71857635c2746c7730eea16443b58471186636f631c915c94df147428384c724d6489c849856910be189c93a85471fed1ec61b090c125920e8a358c08b074509f66df85910a0212cc23692cd250d009e13e897d15521ac453082cf004e2abc863832714911d7e23184c504af030c85f402792fa191428a82cf09822094411850104ae29bc55d87b70f6641943ae876b234604e43268449087e2a8c2c18a89153a118c26289bf004e435212bc36723024ab412b8a311492175c9308327026e3e2c73487058ad6189a358c97d058a18e4260850114924984959427d8a023a3450c84c1059e09f468d87af064e2e5a13eca191b7a30e432283670a2a0b3c260895712b2143c280827d18f603bc32d8abb23121eb43db87b309121da43ae876b081204e43268d071a1a26fc06483cb207633642c68b1905ae1ec213ecdbd18720d9c16780b30982460496e92ad049e343458c813901461d7c2c887050d621e7413e80d70306193296ec50708c619141b3851525ab03d4331915b061e13cc7fc840b0bde0c2a6dec2cf0982140431c8dbd172d4ace1938d6ca4a73d347c6839d1ed53a3628084b924a6046496a869d1d1a4acc194835b21ce27643df92db9b7e2aea959c635074e4acc12491bf06a226e296cc7ad069240bc87352d586ce4b5296bc5ef08154b5695985d7134a17341938f4d05ae263409d92d3826e39a2968c5cd1f994b3e2e6866ea59b103c33652538972140408c89c90c7202dc958918913b2193c07a879b0f4a1c1c8179065203a468c746843b089210fc331836113ee282c18683c724a6093c4dc834b05154b2e04f92c4a593080c8ad52c7a06211f2962c053099a49d486e51c99882472468a52c388764a32739c4cd00a649d473980e497f330545fc8c58a583133422d8053094e02f4355928d1ce604bc096808f03494afe15d8de4a57b11c463a52bb898e49aa95cc3630d2545b616b916ca56f0f2494652b583620bfa959c2b3059a0e8c125898ca5630b3c15d89c8a55f0d242da52ad85ae092c84252ab86464aa694d92a785521932395c231065a178c1cc86150f221caa952c9f113621714031929ea54708c411b8992a5430c8c3384ac187322b04337529f8bc62afc3a88612957f178c55f529d847208dc12c529b8b8a19ba8b3d27122ce0aec2c38c0aa2cf12f427e83b722cd4a663259297855219b2237c409078a11ba94ac0af01fd4a4e7a68ecf05e63cba8e6cee91f16072c7404dd99bc637440e58dd89d9314f4098854323990bbe1778edd1e7e0bcc7b542ef85de3b5c1768ec885df0bdc1778f36a5230ec423284aa937704cc4dd8260a19312cc8644205840e081434c46ab89361aaa789d1bf1a213c0e24c84a90c8a29fa760d06118ad38d671a8ec103a607147744ec19e4a0734760409d81720272720cf031c82075c78950c18932430283bc0bd00653e6e266805320ee4542739d11b099a014c86e85350a7a0f0c2cd83569b6736cc7cd81831ce53c0657b8b1d0c6a49c277cc133025e0ab21c7cef907260e3c1cb8f009df34a4477c83951e914a461c8838d1ded4a3e1e48032a237014c88d921aa51b100c1fe855f07850bee35282faa517133407280e700ae0b821f3c3e72075)))) (q (q (q (ReplayFast.packedGroup 6 0x48c2ad8e1b8a0a144407d84f3157b115c205455b8a5e156a369c387004e46cc34d85db015640cc0d186d30b9a26945cf84c1059e46fc194808f07451b4e2eb861d256215347a68e5b04d63cba30ec08f2109068e1c3802723661a6c28092e7070e009c8d9869b0246140487d85db0876118c33687b70e8e141428880fb157a105a091c61d0cd214bc42e40458346048c36980449c3318d432c92c08da7175c70c85c50da538662e28e188eaf19643ab4e198bae3d9470d82731f15011609180450346386428280ff09e201741598a7105ca47347ffc69b06ce3ffa8e6d1cd25cb14042eb92e525cf17345ab8a6f173d4b9687d92c11f1618d418e8c829c33048c70c8044947b0d245cf8a3d172138662828a710bae386434d8fcd1c3e3da42e680d3134938662eb85011c3a386470d80d31ec94a4e31c863515b9473625984c114253d5631c91cc9b433d7472d81831b4137767aa81091bb9497e0bc8f1aa3930b3c166898aa1af3bf47ae86051ec501162eb81a3070e009c2e280450c521b4e02e821d8276386c7c582771d01048e0d18628814b086492f4045870e009c2e281a30bae01143148fcc808b175c1c380270b8a068c34e804514e20d8486b83a30d2606fc125852f0a7e04f4312916a808b068c1c380270b8a18a42eb821d1eca386c1e780d30246284436980a5059a1ad44c5804500aa3712368c4c10166193c368810aa1f7196c32c8c829c3b27645378a209c3317345cf928516ad371e4eb82c517f91d5e88e90e68e0b145481187568cc3187c38241a38346130c00c90a521f218ba0d1c5d70a0e29c41c380270b8a198470e8e191ece3e340d18dc701a20c744eb41a3811602347938fbb0c1e3f0c0d183f30afe167a70cc2751f9a38268198e828cc3141c53884630d3a145470490290afe13141dd83af0c4e217429c85470a7e186c33083a1073a03fc4df869909de0f2483181c1207643ec017821b0be9198670490290afe0eec313861b0c3e14fc2a383af0d3a14541c380270b8a175c2838a71137e0f240e0903b019238648e482c50cc138665fe89c7059e4a4a704c387004e17142eb850714e2140410e82b31c32382431c918d16aa315c971c327097a35b270cc59f1d7604ec70c8f8104ee39ea704c2b305ae2ff460989b79576161c953421d8d3a0e1c01385c50bae140470489f5257e268c4eb84bd0b0e112c3d987b5231a1dac3c889c722aa184430b836713161774113822d043a26da704c5c5059e198670480d11b42022c04683a31dfa3d6c34686071ec5087632286990cc205440e0821ca2cb143c8b252e1896612f466852df896646fa96ec409087e17a4240868088070f2420152d99b7e49d2966c63905764622964c43f23454b1e1a782bb237d4b0694b864ea57b0c9c95e9274a57f2aec93a8996a57b04dc3d9870104fd4a162808a6ea4eb1734193866ea37f18d48df5111863a4442935c50720524b1a92fc5630c4948ae3148f68a4473b6c76181d11c6d47268c689d6a2cf141c279471781de2fb41a28716a2230c9c5aa4fa5826e39aa6f8cfa5021237c2271c7b70912138a863c58d09fa0edc86447178cb614045cd871717d942fe0aa8012a0bb1224327469586c21a5270bcdbf0ce132e625c84f90b2529be96c8aba947b09f43df90e68e2f24fc18f81b10e2d24fe32d893e8e2f1c5c17f493f863e466248ec5cd14791ec602f90fa8cef17347c94027804e19dc3d88903196224148a184b909f242b405d893f0a361dd43b5891d181618e494582bb251229ba48ec371123924fe224871d191d1ec605d9083249641ac65c86390f62027c056893f257e343249fc0ad013e18e4856832901763fb427c84b91c2e42fc21f905d00ea24fc8a150bf8972146c3dd87730cba164495e4e17857647223d8ccb90c7202ec835924b215a0ca43d88c7b1a360aec5508485237d1ec605d906b0d3a12e438e885f0c521ec265cc0bb20d6492c84190ad065230e446188c517fe310427c84b90c6a19743dd8449182a25668a1871c923b24746264677804e19dc65884b909f227a4482890312b2302c31c82c513b60ca48c491bf189a0de465c4959804e19dc65880c709f2260c7ed8fed189a01d448e843f1949247625c832906fe488c65c4677a10619dc48e8a191872336426082c512b2420c61c86390a021d9c6869185231231ea48ed0bf218e420c31c84b901e24444958864f0f4a41948d18449123a247c70b5111897213e48b350bfa22212e427c9083182a112428d87731b7e42fa8e6c635188142fe84188c511862aec85f8bfea223431c88884b909f2300c28391679426334c7ee844923694446841922b1865431e25c84f90b26420c863863922ce27da863c46b097213e486346778cee28648e68d0d245625668418c391fba1e746df895712b21404888836d018948ae2838c02a39b420c61c863922cf0b1492f51119a36196433685cd172d42fe1af80c49d1b400c86140c5818a3f6a33bc4b9210619dc74692b1180642fc31c864f0f4a41948d1843b2221457603a8feca223420c9588517246a400c2eb911108c602ac915830b002614d4096854710ea189c2e691cca223175c8e28629172217347b250bfa106230c46290b118653a3625c84e50a0e284c6198fdd0f4a41948d1843f20ce340a739c36d00ea044a33bc46b2106) (ReplayFast.packedGroup 6 0xb5c0d642058d360d8410290a288330d241a78bfa8347162457a40eb87560e8c1b0869c819714c43348e1a80970fb47ef4045808a03ac2e2804b019611cc31481a30bae3f341d0839d1e4a3e7c0848ded21f2020c2cf8fb90c1e3f020d1c62908e603ac2e2809f0a02175c7e68f650d36068c20c8757065204241d180811bd9106628280f5013e10642d7835b24f24a5432b80990619068e2e285010a1e068a2d7cb1705aa285a0d1c1a310621d5c1a489d505aa2b8a239c50501d6171404f805d0c52175c7e68f650d3616bc23944198a0210622d7c0f51f1601747b29295013209947a1447380ba171428081a30eae0d2423983290af309141d141a3a1f21fdc0d144198af212cc23892790eb6164426f87450f3a106420b83b70876447c2d745ed896611c22bcca17058a30da0d1c1a30b8a140426f865b18f2317422590f48347171428092790cda335c50b87b70f66035439e876b034511ce28788310eae0d445dc40cb8096011407585c5013e140406584730af2199c32d85ed01ea175c7e6869d073a460404c80fd252917b68e88c7313ae2b9423885ed22d1199e93c866d14222c443d9876b22d115e623980cb008a03ac2e285d723923d922a6c0f50cc60c3a065c04b008a03ac2e2809f00ba11cc511869d0bae3d942a6836706c2032a2a6c05d0af111ce02586288197371c065865b24f230c2065cdc7058a196c93c8a108097011407585c5009646cc06583a108e6153433392331f163c9409f8e8103a243e42cf900f1f81199e2ed84630ab60acc21d85c50a02386c32b866d0f6e1ecc3a3876b082e193420485870b12199687c845715e5153607580cb08e646cc1ce85db0b8a15347cf8109010637b22a6c54d019516be60c8fdd13f5153605582d70a9a46cc1ce83a109861a6c91285db08c640cc79780f506120c34098808d10ba26fc2ae866488e7141c28884630ade48cc2b284730ba216bc30ec0fb09e516c67ab81091bbd11ce2b285b10ba106d63b58654819746cc34d85db01d6171487c84570bae06d42cf80cb011e0e8c842835d0bee261486b40cb81d6171423191b30d3643e42ed85d71e5e032a0dac0eb0bae43e42ed84630b8a092c065855b2066023470d81ad0aba2172065d233206245aa025c04b0196011407585c50a0206d4172847306520d9c1ad83630eae1c5c63f4473944615bc7d081091bde02041d341b58096032c02280eb0b8a0b5c51180ab0ade15347c68f4504d63822025c04b008a03ac34e851501960e7415980ab0a0e118c04f81b505ca191496a84728bf313cc7fc92d688e7191428a84630b8a175c7cf8667021213146f6922520c626fc4dd85430c3906d6022869d0a2a032c1ce850708c60b5c0da80f5139506d606582d700960e7402280ab01d617140a785d71f3e3e2c7a1831d04d62ff4740828503163ada025c04508e648942ad80eb0ade3ff434e851501960e7415980ab0a0e17142fc82e50c8a199c3bf80f50cc6456c0da903f00951dfe04f81f90c3b1874369cae5257a2d52333c5150b8a140475d859f0c9a3e543ce87a3021236fc3c88de90cda195c32d86990bba48f430880f50896315a2fcc0450ab603ac2b780cb073a1a7415980ab0b8a140416b854d230217e430ec1c105dd17e65fe89d716aa18e426092b28197011407585c50196288c02280eb0ade171406585f92392286c956903303f23a0c1338f448bf33d9c2b78f68836b06d48c040cb8196472434e8a1b06ce15e612583a2834712f42c3844b1571032e02280eb0b8a068c26280cb0cce1a742e28ffd0ade15e4346839f21ae15742fc45798746377404480850af1032e2e2866700aa092c34e851508c61714080856f1dfa0e8c346868b06ce3d8c86b86071eb6473c065802f206606920d1c5c50346092c30e86678bae3d9230ec69d0b8a15bc1d1868d1fce435a0d1cebb0b3e3d7c2b78f5c81d703ac30e91c5070e009c0d185050cce1a6c1b3877f1be1199e1c3802721f203ac30e805d0566027c8e686670cb22712075c61d03460e1c013809f01d61a6c1d2836706c21b4c2eb8f691f9a0b142e689a481d7187407580ae8ccf288432c8ef881d70e1c013809f0c3a141451e80f50a22003c0088469013242fc29785370cce03ac202466b8b9a2e4230ec387004e176c0d192330c3a46cc34d866b1ff6118c87c83bf0a5e14d42af92e91c3519ae15990fa8c3b0e1c01391b30d36176c280866b256218741678e1c8cd70e1c01391b30d36068c87d8387004e46cc2eb869b0bb63d947a785cd0cd626945cf91010c3a2d1a87dc5011c3a130497241a3834618a2369c6d30cb62ffa85fc387004e141451e80f521f60e8c84290bf06ba06fc18886571df20b1436950fb811e092428f81bf073e0c2285fc0f5074642141ae8f55037e46741888a131a2a30cc32b9100947b140428790fb217e17345cf8b5701de28f285fd0fb24f2345463a83490ead1b4e61986d3168d3be650989a50da7173493c42ad893612641568ef9217d068e1c380270da6068c2ad85db08c640cc70d885d0a6a1574974c657070e009c26180f523660e741d082b30d3648942ed809f21f202344df8665138a269495e898c938b02cc974466585ae06a44e281530cc94ba62608501239a18d432792c10f4a17343628b7304b24b9e01d80d6a39b2e7c95e8b209e5f)) (q (ReplayFast.packedGroup 6 0x49d2091c1170245275e2c392aa927f14043d78caf20e6324a423cc49189a49fc62244a58ade129423b477981461d62110c1c51cd9048e16780030b9a0c9c09182e30bae3d32091c123000617343bc837d00060c9c2e682210bae20f63148f8a844343e428284632366176c42384f10d0e1c14047808304411de6421883d0ef2028c93c41238006130428085cd0246175c49f8629064e3e2a49fd0f910bb176c423c7450986118c2828e1b0a5e156c1df847690871a7c8d9483d8cb2196c627477998924a146574123a1f2000c282865709e203fc04f92790376048c2eb883d2366176c55c87790d12023c0848e3e907b18a4624831d1f151de62ed8ab901063762091c12315ca0efc9198c49195e0c743d746d18c720afc32746cd8a0224fa348c33d066a30f22d9c5b3046208dc59845b397d208ac5cb407180e2004a271c15303510ab615684e3138e01144f3833514360c8c4d185cd158208dc50c45978a0e18a22cac5cd04562b02271c2ad1436045c271457f86720cd45d644e38982011460486390c9e1e746df847da4ea000a156c0cb008a0ab44f38501064649a450e84798d4a1bba156c117008a0ab426080cb004e1a9428085c50dde386465a441b864e000a207c151048e086a1f8c45507e1030e2208063157d01c60618155009201c41e5803287db1104031810b0d9a2afa174c64d211a1842076c4090e921da424387a88197011417480cb01da196c5358c09022e271a065c04505d2140406580ed15761eb435285011aaa3e448b28ffd0ade3ddc2078f8c8197032c314804505d21a947c842e986460c74625429b826a433a10ec49b244903b6625811713ad032e02286a501960ba428383ed0c8a145412b80ff043a13c4194829b05320a441be869101da49ac8c340ed89de141c2ad83bb01da18bc2fa8479092e47b2076c045055a03b428391970c5e11e424b841b0c4e050c2a38ff7009200cc0d4805f00e2160c271864d24164b643ce441b8a6a15ac2ae841a87db0fb41918594843b141c07f821d0ef211f424c849b075e0efc298853520263fdc0aa82b0843b141c07f919701e63fac283862f08f2126424d821d056204bc7fb44e38a020ab428789e71896328c368865b15761024271421d801205540648feb0561032e02282ad043a0114156859704ae032c28380ff01e63fac0a081ac877714b42d94257898a15fc81483bb244a156c313885d0a8e186c12b45978a2a1a846a6425784ae3fdc1e4c0c30791095e262850708c613cc12b840a8b2b0fb42809269022e28721f6cc4b250a32d2065c04501960ab616482cf13cd032e28380ff01e6032c10ed26b0403382c7a782771cb9032e8cb8feb019506b66fa8e571e5609bc70341a7a1be2aea065c62f055a11e2022c04504022d9c34d85050996144c68a80cb05660b741ce834b034e29c404f90050a1e06b410e859f07d910662e28fc087db18a404185ae835b3d5493e859f0c5237941f68cd31866163490f41a796ce032c1a5839d05ba0acc68a85050d36069c04f90050c52167c0d6850f043a165420c8f988b2b143c4188a56835b3d5493e8bf924e22bd20d3cb6701960d2c1d082dd0566345434d85050996144c87c808d0b3e04ec07280cf0d5604bc1dc9293107a49c442140cb8a0a132c289808f034e032c1a5850f03590fb656c8b13057646720d6c50514e2027c5b3869b0996144c87c808d035a167c09d812f1d6e0ee410e8846834f032c68a824b00a2132c07480bd0696141428983a306ba069c1f683570b2e16540b18e7d828606920d3c1a7035937c62c0816085130a2473e81691d6528f673d925f1eb9032e5b3869b019637c4056809f0c52175c09d8a3d0b8a45aa75bc12f02620ee475f82589be3132c93680e2819701440654deb8a7615143249290819745142829005019531e60978ec88b3315142a083b32129032e26580cb035a14d429e8598986f14cc29d8598835b03a405e922121b9032e26580e909422d9c34d85050a26092c0d681431faa032a20cc419186e463463c4d1585b202fc265926d01d12bd668a928518e9288e265927a8c4314ec1d88541076647aa10ec5870b122bd44188afc834f14d429e812f025a16640d342019bd608041c38027042b18a451142019bd601141c3810104020b7416c839d0c5237c407a80270d3a171428a866323020c3c10e80df01ba3f4c298853908ce0864310859b1f3e1a647e081091d7637b486a90630429087631485d70439387658892bd171d09f628780ef0cb609f2100cdeb070e18a4013869d0b8a37c407a80eb06c2198c18785d71f3e04246f685d722d63f541004df1870e009c2e28deb1be13826639918d186137c631485d722223e2a6f7c3b7077a3ec2511c5c5144537ae1a580449bd3141c913847a87df02b416e80e300ae217a1f6c3ef07da15b40d64ddf811e147a6eec34f1c7d371e04f8a709b77034c06a8dba98ff14bc29b859a87ef0fdc2cf4b1788aa475a572c52f0a6219a2571c09904c12ae681990312465285e30d86270a5a1922508c15b02ba00bc2c049cb80963f9c91949c58212108a4ddcf8b1e4a0744740498587de0efa3bfcf651dfe182c7af47458986006431790a48e7b0d8407a8663061e118c28385150d260c2a38bc4c10166035a1e4c3c92075199e0e88e828b5f3e640848dea88e7) (ReplayFast.packedGroup 6 0x10ec22c927b0b3e165414d8aeb0b1210662eb84188b2b323c8638aec88c30b242358145018618a426585050a2610ec2d884610f56115c8a784b30b8a165414d850501ea4a0c2eb8b3d15a2303c11b83251e4a1df412385e3174916c60a280c309961414289846108b2115c940850501ea4a0c60a8b47076e49d485b863088c3051406180bf0966132c282851308761d542e284610566039c04f927909be43c2230c0c3028a132c282851308761d5414d85c5096616543d585b124f6030c0a284cb0a0a144c56f84610cc916c63aa80c3028a141423586290c8a132c289851101ea198c1b9915b0bba1d6c16d8d4b085e16c23adc43b0b8a12cc2ca829b0a0a1d6c3324595847216242ca475b86461df23aac2c90f56030c0a285050966132c28987550eb6431c92b927b15cd1d6e22b92768eab191405f84b309961414289843b06e6456c2ee885d218e0edc3b3863109161d543ad874920121ea41ef803501d20b6c22b8b0a90bb03d421d85050646115c6658b730b9a1df23d5d0f902891df6931866f09161eb43a487a8853713f41db858705351bc615d8c0a88fb039c04f847d08e11b4e56f858918b11a46191929a8c6312cc27e846c8b2b427432a457f8de213ca23fc64506e6456a1abc51504ad0a6e25e877c842b1c1c3d54145842a051442e41c38c7235b20a2c0c3008a0b241ab809f015a070c26680530f6a11fc0a284b309fa11c46f287550c62123c31c86c905f611e4614857f175a0c8c3ac806309c2042a0a2c0c306ae027c05681c30592387419180c300a60b248c18c310c720cd405b893f0cde2b043d687b3044e1c1c380876b051e09fc3268145053511fe164847f096613f42388de51b6a18e43d9859523060b2427e84b308e236d43d987ed0da516563f68bfc88ff143c6398d010a02196c07787ed08121eb43d987690ed611fc82e41c386ae027c164804503861a446f2863105f611e42ca469181860d5c056809f059238740618357015a0c8c28092e105921a4461886391ada24fe2e68b8e8d231ef44d841c381860d5c05683bd25c218a404f8045038613f42388db50f663b041db86a51f61070e6688c73038634321abc2c9018601147818691099a014c8a8834b1f3635bc53f86290d4a02e470f893f05f615fc2d989b1136a3ca425984fd0c7206843278b6906ad24fe0a78d0f1e8d1a4602280c31e060b2442f92e1127e0bec4d885950d22274c5e3898716e1274e27e83b708da43246da858d0f6649d412c4595859215fc4da863924e22f1c2ca8b70936b2d145d68595864a16524d8cbe3171e261e19183390b2924fe97082c9127e261c62b927f18f5261e8c689870d22495c57b827d0f3a455466c4987a4ae304a49fd2e1059233447048c730d221fb458887b30b1a06d242ec0450a02030c42e809f015a32a423e85ec90bb240447f92c50a02323425e885f19520edc236847d9b6a1ecc23e47b5878e1154946469185b6451210ac0c30d2208543da834b0592140419192691a3634442e292ab096616246b68b1d230646c210ac0450d42030c013834b04291fbe280832523311fb628090608f6b337419e8d9e8d23011435080c3079e12f43da82c90fda1a448d8927110be3c4a3f6c2c9097a0f3c42f86291ed20b6c3f787ed1a211fbe1e784fd076e3c042c690c88fdb140419187ae8f6b0f3c02286a10186217c65486291bdd1eae3cd9288855b101c3b240c3808a030c156477d88da1d6c2c890090f3a1eaa3a1c5890c991bc633185c1861e16162de840a818743e40614461888217142048501143a4182076c76b2211030e4f1812301da171406184610b0a27c422085d7133608dc952862905923c949558247130d16163fb85c50a02161c225858524ce0edc3a1899f22a6137c19290e08b0b17142808a091342295c192929a88c3030c07689e3024614144bf84570d3e4954230858513620ce44cd8325059216522c2c5050a26124c2e285010a22161c2258585136a275411880f50cc6185c279878d080e43da2c2d27f07264972230c7f70b8a0cbc18c8461136208c41648ac088c3140491b87b50f2217142c3844b24ae185c11889b4818703b44f181231086030c230866310b9118689685c50a02273c4e98a57064619ba061d12d0b8a140428780ef065e196c91b87ad0f6e1d240e189f10812030c3b489b108fe496c1be92cd1381070e18c925c81db14044f1812313ee12f449f8a131086176c21d845714160f1407689d9134a0c942e682c924ea35b43d686310c721d244e487a906e617748ad40ed881212f43f787ed13ca17342e085cb0cb60c6419780ef078a102425e85010a1e41843d687b30e1e1d248b280ed0ed60bfc211848908c2070c32586f10b0a1df24f2c65b0632140433987ad22ca12241649188927f12f428083b708da36d43d9893f1349278e09185010a0a43e44ef89e90b8a161c4f689e5135e49544f18a5700060c9c94d4a578812112c50ec7b70e8e105a4f2c12321f2277c4f4844b0b0e17142808003045a185c3c5878d0e92030c4f184570bb6449c4f249eda1f2277c25e89ed0c6a196494c4a1b923a000a50cc0f50a0a217494a49e79aa6350c0ea8d6883d70ec40f54123822e048a49fc325259d048e87c8123127e198c00185d7064e17347c5885d0c5124fe001832710860b3c260893f216e))) (q (q (ReplayFast.packedGroup 6 0x17142268f9284ff046404484fb0972000c4f0898524e9095e166813702763972065c27f04ae032c5004257930e09fc065825687930c9c2e3877c868b41948dc425789f612e44e88abb14de1a643db87b3140e41943b583670a3611cc4f7864f04ae18a44ce8a030bae455422385c71f3e26244fe834500aa2c5c4d942578c8a14543f287e30792095a327c24b140645544c44473a102280a13fc27f0232032c2608c6314ba33ba13fc119130e032c13f4357868a178c31d427f859e1304631831d231a307c1ab864f19f20d9c67b827f0492092c5e98b7d0bae2c0c09d83450b8e04dc738427f99ee027c16784c116fa171c33787b70f661b14380876b0e2e09fc3269155006a04d42c184731605193e1a491be86af318c8c68c1f063a2df467b85c70cde1ecc3b5864d0c9e161c31a8cbf06ae33e22d7c3270b5d26c618f8672930f032c044898713c11de627f8778930f022406581191931032e06584b90a020224013844d0a361dcc6df8119257d26163db90650a3624fe22680268f5718d432c87aa90bb04246f648478d3a0e923decc1f23c633ba3d5c7150de2104496047a796fa175c67b85c724a51d9e25e8b648e5317342e28b468bdb027c8ce45af8b8e19ba19cc43d22910cd604f908e8643163432640898b5e0ce4190811b01120cd4259834b19dd022608d808906720c8467c45af867216ba19ac2c906690ce61c380890672129634f8b6686730e1c044884305920c8487c87f7022e281c19ac33d237d0bee27f83c5097a0bec32682b301ce03a404f80350bda36e41f042fb89fe12f43ce87a30b2240242f6909f013e00d407240898672022408d832105f6307c8c68c6285f7129419c808906460b2408b811b06420e1c60f8a0119de18e419a919d2512027c3d38f030e5e0bec5be839904562f4a252c339022e046c190892f1bd2280219cc0890642129426587290f560b2428285130a1e43e422b8767067218e405b918d18c231443de8c5e8673303460e833917ed1ef625e8587078a117432847ab89961414289843b01ea141419182c921f2115c3b387ab0c720cd43de90890f361e743d387491b7e1cbc3aa866f0732171c300923f16f11ef69418cbc8f57303459f85870b8e19343bec2a90cdd1d9e2878c21198233a46788639016e12f41e2845d22c64a22394c019094b022419182c90642129439446998d32270a394c1170e511d6e38a83d10ca11ca64e18a0313fe18e425984ff1ada171c4ce44a5870e0b8c16481170642129234cd18d13a1129628184c30bb6280c87c84a513de26742c385c713963d7231fc6af0c9917ae02983fe8b5f045c08d8321140102260448321070e1a9437783870d4a0b2408b811b125e318c5008cf71bd218a46778f6909fe0b6c55d8b030f661dac022437d89fe418219cc4ff136d082e2cf8f5e81130c8c16483210eb6082c04490f906460b2408b833909960df43be87290ed6193493d838a86fb3194678927b09fe0e2c9538aba86730c8c16489ff13a2280c27f8ac30ef9022616483230eb6082c314832121f2045c164833901122ed45e88bd51782196c27f8587254e4a82044c4cb06fa1ef42cf80891f320e2e3d58cc10b1a2c12044c32f0722319462885050b0e144c2d780891e3d0ce64ff89ef13a213fc4db8a02841718a41b9820b06723db2105c629064243e408b876706e6082c7ab8d5d071626cc5e082db0b0e167c7cc438b86e6191433186990a2a17ac2f780f50a0a18fa105c1170ece0dcc32286630d320e1c1c8838b0996082c5e0927b0b0e167c1268f1e84171ef42cf820b0f5716242c38af0841716bc1058f1e871717744d989ef0bde161c1c589fc8ecf0dcc32286630d3214545ea8a030f7a43e407a8505160a167c660858d0b5e3594217475b86460b2408b83210eb618543b387b30cde171c42f899c8efb0ce411883988ecf199442f89ee8eb7140c2618a03200a49ca30ac4590bb50e2e3268445078a1e6c3ce87a30e9236fc3c884210c2a137c269838b0ce10f261e490c28eab137c26992a08ea313ec378c4b9236d1a4630a8751084d19ae127870104f503b624280ec8ccb161c2d8c4bd03690c8608d83208187112c14d4043818605140218019899602b428e85050a2600642b48985075e132c2d880e4808b0b343a14043808a0c8402180c3028a132c28285130a02116422b8c8b194232ac00185c514ae49d22cacd5f0ca10c8616481450186132c3d592730f56165402186650cd608dc2e483212556161c5608335182119ae4eb8b6e8ccb1eac2ca80431866334c28083230c7212f43358d6c8b63189c2a386aa8b2b0b240a280c3099649ec0a285050186132c28984570f56030c0a28b6709961414289859f008a1a7c42f8043087616542d892ab0347161c0d145b18c5231d45898d0319a61fb42c6850108121eb46b191648b2b19141b9915b0bba165494e85c50c261e346df86908b2b175c3148b1319a619ac2c68fc08087010c061814516ce011434f447d876e18c2230cc0505862baa021c461028a030c26585050a2610ec022804308fa1bc414d84590576301223ec2b309fa12cc05f847c8087011423581450186118427e84b309961414289843b0b2a1164021829b180a4b3431c85b1108d010e0218c0a8b6303d49314595808a11ac0a280c308c218a426585050a26) (ReplayFast.packedGroup 6 0x3b640e48f0a8c7f13dc23646378cb6171c4d843fb898a0fea190d1351aee0c82319d1392371018622280608c63091c41745c38b1a0b3432945bf8bbe44c43d445659fd2042a2b1c4f925b9106625c84f7238e01121f1c49922750d5e6dd83e28697112c3cb85df08120f143a6909109b61d8a17dc05f158901861168060836f03d40db415582aa00ca13fd2a3137208ac4d2427d80862c0a13dc6352151085631c82150e1109e602189ee84ab05c42ba42398472162431f41a382aa4a3a065c13302620c22003c0070112143c06582550346278464b84cb08ba12cc87c8c871936161c13c8c07016e18e4325879b0ec20f1464a8457207909e664d8587099602fc81e84cb0876115c17d8c9484ab032c0038089034600644f041a38196146402141458aca158c23b4061878a018c2f18690807311141e2806306ad001e044811904f2032c87c8043190e161c00381a3098200dc3ce82cf0ca900de2c88138800f032c2ed845708b210ec4218089023209e426080cd0086321c64a8587078a0b3c8058007015605143318a18800f0f142c388f111ea1304059850f0cca402c3a687b3013e0c7455d86550cde1344269879d0d5a170c2df865108461bfc01c80370c6e18cc030827b04aa001a13cc0431935082e26082c50c7219420d1c043192d05164f18c468197193c0d18145019624bc1058de904f2454422d809f017e1ef415d8c1e84f324bc6f4893105660b6496587bc8417193c0d18145019632fc13c885f19de18a467b858704fa318c33b80eb183e092c15d820a84fb13fc25e865b063a2aec3ac87b3013e1dac8a28321160509e625e864f03460514065850f05660b6416e8c1f160618e405b87670b1a1e8c3c8834b19de117427f87150ca233dc1e88b7d0b8e08d430b42578ba638d20d1c64f019602241a581a3099a014c12b84730e7a014c26682b305b20b7413e911b0c7222d4962809f184239343da84471835095e06581a300a613341a5864f09f6022412b87b519ca09e422d84a7017e4a3460e843b0c720aec378427989f60acc16c8c1d0c721bc42238cf084af0d2c27d84b9127e146c3b987751b7e1dac93a82571b7a116c05f8b4284af12e428d87750ed60acc16c82dd0de218e456a8045004d068e0658257069618a432784fb097202240d18279083219dc3188c0d04fe146c7268775013e1dac8a2832115a518c615d86311e9e0c9c5b54677a55a167c1c58f851ebe0c9c1668258883313ec25c82d905ba10646068ad304fe19ae8da832088330b743188af116d60c9c09b813b1cd509fe606844f184109e61a5862909f612e42c98279127e146c33b87750ed636f459e4279a55a19ac013859f201e10620d1c0cb04ae0d2c32783bd0c5213ec25c850f034632f413c827f183a18e415d80b71b7a1bc46a486991eb109fe65e84fb255a42141138cf10716490c2e38b7a84f313ec15982d9183a18e4378844f19e1068e0658257069618a432784fb097202240d1893f0a361dcc3ba8dbf0ed649d46de8b4283474ab4013859f0bae17140d18fc084af193c065808904ae1334029834b04f211cc13f873da2a2116c04f84a72586393213fc4cd09f612e415982d904fa18e45fb865b063a2aec3ac87b70f66027c3ae876b2322039213ec4cd09f612e48ce87150de2027c1da843b1fc909e613e82d904f2261213ec053099a13ec25c845b094e02fc946843b0a361dcc3ba8dbf0ed62aec6de8bfa84f313ec25c82d905ba09e48c68abb15aa1ecc3b59155004d09e616c82b317f618e46bc802684af193c27d84b9019620c4235862904ae09fc13e82788e03027c8a2463188ba13ec25c850f0e7909f627d84b904fa196c18e8abb0eb21edc3d9809f20ca1dac8a2908106422c1213ec4fb097209f428d8e4d0eea027c3b5914506422b8213ec44f18c909e6628827d0cb60c7455d8a6f0eb21ecc662809f0e020d9c8a28d2716d62bc41278137059a09e213fc4fb05660b6416e827d0c622fdc3ad827e8c63463455d863115a51d6e22e84fb0972143c5fb8ae10c7202dc2c6875a84fb31448c68c0c84af13ec25c859304fa261c5a692750f6e1d74847809f228a095c56f498785b2261c5fa427d88ba13ec25c827c930f46346de879d1b7e49d45a6483189f6032c418885f197a318455d87b720ca42046784985983a4634630483189f612e4065885f1062146c3b98dbf157649d45a94831811224fa3f1c7c10f4f1dac325477d88863392190c2cd0641193e065808900060d2c314864f0d4a326c2eb85c71f991cf631c82bb016e36f437887150d331e6c1e887608cd724fc33b46318b1a0b34953427d957609f43d687b70ee645943ae851b081a18c2327c0030d4a175c968427f8c721bc2065c27f028a280413f81450196193c167866b19de028c09c87bd0b224ab43ce8b03008a33da335c27f028a032c32782cf230a027c5be832719ee1e9c2eb85c706523e34337869d0f6619ac8c0464f811209fc0a28c9884ff032c044850f0972046413f8699013e1cf42398a0313fe423c4188591140e1e741b091550c9e0e8c02e89888e7b0224065811904fe1a6404f80f50bae11cc501899d064e171c7c6866f0d3a1ecc33183610e7a1c0418682b3049e09ea38bd0e72086423a34cc089019604648c286290bae11cc501899d064e171c7c54473804e)) (q (ReplayFast.packedGroup 6 0x13cc2a18abc8e6b1284348903909e6150c205403f8e6a1ae401f4af582762d9c87c84cb24de1a6c83e80ad0c52167c28c80fb22323c7c7248d990b42060c575810295df0e2c0818cfb0b16330a575c0430715064e28a837701ea198c23f82230d22064c0978ff315d3054c012909887072ba47f6838295d302fc05d83828bf3145434385f895cf3fe4215840a83270ddc111915b2182452c0c982e095cb18d494441b5966206d459a4ae195c23f647bc85fd1ef52b867be8f830c123e2256fc081021d025e04b91db23163af204bce3d1cd207247164085817603a491c8085012d2b6e31a87e3020d2b661af836504c52b4e04c8fd306b60982567c0bb24752b0e3a4902f0f52122c33d4abf8b9a17145c84ab78a0a031407f46958bba1a52537c2d921091c461a38a6f0e2245ea558c4b708921b3453fcd87234529be32d831f2569297632c910c890317a4204848123f128ce31c89b4834f196c0d3498f8cb6094418e81a69097132c81e437186e242b23b2c0c71fb5013605e804d1fe91bce7c68e6d039a3b6a340cdbf0ce5137621f91a309ba1dc2228c1bf06ba07021d6c41107ae0eb21fcc5ff083e114213bc49b053e00ba0b0c3f9217100be3768161005e12aa136c26d04ee1a041358e0284db37e4735826d1ca51a06709827784ee09bc79d45a58bfe1692244c2a11a450fd61fa859e8827019c36086f2820729744c7810315de045c519884d109643ac5378b1b14ba263c0818aef21f22bec08b8a3308b22c34583843d08120f1428285db0a262c5424d84fd1fda017c3b28422820729bc58d8b0702062b6c24484131465122658f90f915f6116433a9235161a2c8c567834d1d8d104e5378b1b163e17140818adb21f22bec2258413162a44b433b8b0d164604161a78ec6820729bc58d90f915f62c7c2259083146617142098b15225a19dc5868b230cb2177c3cb84890e9e040c08287c30d01104e52e898f097e29bc58d85050146104c26f912894df29744c7811d15de0464519908305ca2b6c61d9003109a212c4df86291e9e0c9c12c4a5d94de2c6c52e8b15095e13ec426884b160e2c7c2268593226a2bec4eac773258a164404f893e8e874b6c3b9473f93aa1edc55d44dba05e1d242ef84db02121d0a209c3b709fe11748bf8413013e1cfc538916515d129be28284cb0a2610ec7d4900508ae2c1c57d8b0d163e14041e284090b8a297458a83b722fe1e2404f85df24de2c8c07280e30d363fba535c5c504624a7a3b2c74b082b1d0420a40f7817603a491c808701ee043a244c5df078a1434204879721221d2c24485010ec9116622b845894bb2134425847a94b702fc05684c701e2043c03f80e494af02b48c24a1d943a09d41378f32943b38341338e04943305ac0bd8e969427284c50c8dfb04da395250cc27704d63812509ce6d1c2a09bc79e4a119b5e0f647bb4a098cc61a72500cf0b04da3bd24f6c40908ba47924f2c31d1f690b0e31c82c31369278e46f88c112ba463441049e1a40200024ebc4b9238101b60368a1120ed2756832913493a702ec8354415876e10524e8c0bb021e024c07b9096939703e433190691a820c3a4e1c5bb038120c64188e531e7609c47984831906239ac1338f4e906309941358e5c8d9f145c07886908d9706c418d82511d8919f618d8251026e393a26dc749205e136a33bc69b236519be16c8ab6829b00840f2814c8c2f00940c680588b7f38ec72c81731c450b2e16582cd134d044e07881128b0316045b044e186ba0dbc17144dd8a1613e48a644db884e1094245910488b301d492884e509d210cc253810e86af0b6422d434b869619f43e087c50ec61b3c26e810a8697138426d86cb021506d62828b33036a2cdc31a8b2b200a2ca422c899306962cb422b85db06ae2cba1a5c4bd089618d4286846f078a0d2c59385bf016202cc1948ac7146d11668028b29099620c42898457165906d65998b2b0b8a270c59785db236610ec22c869b1652000c33b84bd0b0e264c16981b50f1e1ecc30b83950cdd270e59580c321f22ca24dbc5bd037d26d625c8a5a930f261c08c8992930f26d44c38b25136e463459349b7936a261c592863901ea424c59789b7013e20be15d882e936f03d48498b2f09f612e442988511656164c9628b28936b046c001498785b2261c05f845a930f0b6455b8b2f130e2cc427b84b31652164c59543a58d360e924d8d027204119de0018089146e2cac28085c50cee2cbc4d8879d1b7e41843368b270cb21ccc59b4677965619dc592863900060afc2e28501011228dc6bc8b312366140c34f8733164e0c646b684bd200a2ca233bcb2b0b8a14042eb8003011228dc4c18b2705920c8c55d8f4d0f660b6c3b5867704b126c625986d1018619dc5928b29230609624c3c987166923c684884d911e1261e28c885310a22cac0218023146d26168e282e2927f12bc8e5463f895e18fa47ac4b925c1030607b80c091e312f48ac483188822d8a417c4b31561032e065901e8f7b140491b476f86ee456a384c3270e111d6e00880ae8ce71964339446788d2119c12f46818cfe1a04270848f091618ea3a1c6810916491a39ec2c10edd1c262e386728dff12e48e5449f8cc603d428a830f06161cc424f915a8d5b0d44873469989f62aea348c46522ed19de16887428cab161c308464f9f16) (q (ReplayFast.packedGroup 6 0x141410247b9a1f21ee2431c04314990e16039838490c302ec1ba47b996ea218443187b90a3229dc001802314f129de1c3849d0f7343e45b990f916d643e453b80030a3217143dc8a3f08b22db42208ae7036a178c1188ab70c261e2c3c68749205e36fc3d487bd09162d3488583d306f22dda573d0f90f7228fc53b800321a20dec5a68b3d0f7a1eb4817902116ee2af61c08ab28f7343e44cd8a770f71070e25981c2956f110402f8073253e06d2558c08912dd29de87c8a7695570b5c8424a77933614645ba8a7714f328fc0218b6a94ef2dd443088630cea420c20d8b77167a2d3405a8aa0854b45041528a288b0341242c04a6189620edc21e83c521750ea61b183a894b71c1c7f14a55869a0d0c5934a018232268205cc45b009a02e400947018e0209624f3c11d134d2726752817d1d1d0bce0a3833f1d120bcc754485f828e217a4c7c7cd0232200249bc11d0005240e08c8994918b0da44ed48c382ba173c29d898090bf0cfc74d4843932a02dc4b747ed81461bfa3dcc11700051e26195905e8eab141428f47358e6a110c855473596e210fc5b54713935204645264619822e269a209d1b300b907de08b8a4a83e307c4010901900ca1b0437541b980b607dc20f8413037100fe00e80170aaa0f5c01f83ac84a718e412986188e0b022454c87050e261cd467c47138e0a1c4c67a8089153202ec7f6805f09fe24e449b895900ea331467691b9078a110c3b887730e9236fc3aa84228e6b24e449b872989962cec425470581122a641c38a0705a61ca404f87048e531c4c67a8089153213fc555908f0c7236d461287b313060df46344713870e1c4c4218cf88e270e1c0448a99023a281c05680bb10be296c945470581e2327c5039055023a33e2345c31725691a1e42f83bc89e344642789116855f0b6432282ae8d0b17a487644df8972110c26f91f70e921d3c3b887c30a36135492244df897218d426f84d30f751a062838623815a300a2dbc0bb22b9158e8dc85e90ee21d2481791052481120619d856287d70fac6058481139216dc08b8a608b6f30841f58c0b0902272446288c30c462ffc1638b4721a22ebc11583250a021ca44ed832906f20e6462086810e4d102e2db840a89030fac24e84811871188e1f58c0b0632196c46188c5090230e42828c3f01120b24530849d139213048028459182a30ac1e2852318821de461985db0876276c610838108121fb45d787ad0f721d243978339084607b419483988bf346cc915452385920cc48df449d96ce002434f448187d6302c46188c509f6046c08e8a611392256423d8c15184230cc233c4b70b250fae1f589c90852298423381191871119e61f8519085229840218c20885310a446188c513b510a64619003118a10a461c835f06d20db46208c2117fe19745d78329085a30ac03a90e8885b13e421f84808853231446183eb139230fc260867518824ac48df832913b5106e078835f156d0fae46188c518420fac530924b12b2008c5ff8c1518722ac45a343eb87d6308220bc6ab01d10fae1f58043187d0fae61f85190236009c610438f885a17da17ec4ab07d603a2153c133025e0a9a14dc0f90cc60de4187425784ae112c21e8bdc84af2f242208bc2843f13fc83d40f388ce3f4c31184f280af015c7fa40ed859e2aaa072c319064a2d6206cc409082d00c631c85ec80130024047884a80330d044c74009801200c45b3869b09961414425851921f20364079841b21f2212c22b843b01ca32746488ca70b8a140420483c5003232b425883b71b6e18143c440e5800e29dc53a8a7308120f142e28501018612f42c38a791b6e0ed428e40d991da241c479890310be030c47d4009909610ec06c80090a6a151c31392bb21f221e4430886d10ca0a6c43a406f8cb60c8c16482510c7201bc26b92a123121eb424290ee80df18e417e905701da1c4a016c82501122592004c0d916ce132c282884b01e6064c28c84cb0a0a2d9c34d803101b2212c079821f08524a7493d805121ba002405e806f15d20394019849d0d0e00b4111421f836a08c40c9cb9d01122922079c51501e242b459d86890d210366018884b099608ac11b80d9215a0e0444e889f16750366018823704562d9c34d84cb0a0a212c291868521f2115c2eb80f324e618a407f8083011a279c2fc80d901d2064c3828e35043e062c09d40d98a2a03641c7873481e703cc07a825701cb03cc00980bd212e03ec072468597de022452a45239046001c4b14257801a14cc2a0922712d234f40a18256885321ec04488028837326c53e8043196d00c600c8030880b115c425438f8d120e3a1c1c381215900c6265862900620e0c07d8d7f14010e0e2658629006214147858af51096145482a80a707062af48a043839dfe148c57b403189962d9c34d8af50c52141434282db1402350c4258f0b20aa029c06c802d1e220e3420d402d8a2a1a343458689095613cc214840b0b0a14bc29b85430a7e004c12f8031005a101410f8382940303d407980fb029e2802342c0110a8a485412f8ae71dfe1a1407d8a01940237f2342c3b30762350c34280d901fd2b9e57383931e152b9e48482bb115d1a1e28a868715ce13ca57ad26f16ce1a6c26585051096145483e80a7015a18a457a82e101d203ec55e85231dfe3c2c57bc2651de92af625086912072) (ReplayFast.packedGroup 6 0x17140478fb88923015c4a183af0a8a14cc282820514e2251c04f8627246624ec926894087f7140c913405791ae124449d85450a66128c45d862712860ebc919893d09720c7434c84fb0f6e1ecc832876b0a3610ec1fd8f4f059e0b343f38841017e015c90c43fb92860ebc1d882b305ae193442085830b1a0fec48944a3a32e250c15d8639075e48cc4da893c892300442a2826111ae250c299846b12d2124445d82bb04a23cc402e8841027a394c09b886a8923250c25980110a8a098446b84ff0cb60c7424884a3013e1d62251c46b12d214cc0a1826fa3764874134826f1cb9124646b831d0cb6250c25982d90ef21f9a1efc43b242e48621e6c2cd059e2642179cff5099a42d2160c0d107bd07ae27d873e815312c42c3864a80db0da405481eb17d60db41b480a903d62fb40368365175a0ca42608257858a46fa0f5c36903d62fbc03684c103d60d941b4836d06520fac16291bf17e107ae22c836506d20db40f58bb317522ec48958ba683d71164036835f06d20db419490f903d62eec3868bf283d701b419484c1058a46fc31c806d058a130405a835f06d20db45de8be1179a142c1e28587041613448c441dd8dae04820adc43d078a117427e83b7092101b61b6836900da26f41af89ad06ca26ac19481dc815301b41af836906da0ca4054815b135a26f40eec1dd1325056e1b6836906be02a40ad8bbd05720f320adc0a9065244fc3e290650c7a196425d84fb0f7610ec1b4835f0e1a221c442815b0cbe2ed49648bb682b7092c0ad40a980da0d941b489ab09760d7c5d18ba7164a02a46c386cc8153220c44092c905822ea2036c36906be01b45dd836d177a0d945d1865903d501b605480bb06ca0da41b6832900da2ecc5d888831fda45744ac802300be2ea45d284df175901b6054806d06d20db419484a317e618f432e84eb09ee12bc17982570f7513ae1b488a300462faa251c0a906d20db415d84a3114e008c1e68bec894719740f5c1eb05e70b740ad41eb8c7201b4259832904ae0bcc27b87ba815301b41af836506d20db44528881110a22842598d95204e36f2036c36906da0ca403680a905661a040f543cd94662fca0f5cbe717ca12e48df40a980da02ec1af836506d20db41948257015212dc3408bab17ce2ee431e865d09f61eea054c45b111a223c3c28bc480db02ec1b484a300da02a41ce845b079902a68d990db178901b625180bb06ca0da428b889911362f1c5f1871d099a014c22d846301520b740f5806d0025128e1b484a30d022f8a251c3cf079a0e745b343cd8a2e0db41b483650176132c6f5845901d2011c251853d0a8e22541e686492001128e05d84cb01d247d403f89d085e702ec1b48fed24420b0c44c9143228a056a161c4cb20ea212a12bc0bb08b60da42db825705862f1c5ed843d17a50b0e2db80bb08b60da41618bc3088e2f22161c44f08862f7212bc43b0176116c1b4836d0bb647d404f825717aa2f645eb924d17a1097644784431125056e1af8369010a09740ad8133025a20cc33e888484bb0da40428533106a04f41b4835f110e00442a28ad90cf9056e1408369200603c41af808502b602ec8a181bb0276004c04e825d0a6214fc2ec8adf012f0c9c04b415ba00603c41af836906da0ca404290c50586056c5de42c38c7a43943df859103ba26b409c8bb883bb18f487287bf1b7e1b3438689b282b72f9c4de84ff096a028c15c8702810b02140ee815b06520db41b4835f166e264c3868b2685832ad48ae415b83ba056c140828910a6276a147d1a9037e14fc12f42898a2e01cc86891fb0fe6092414484eb093612a401785370afa4962144c07321a2092436e821a83bb056c0428259050207640a381dd11860adc14482e51d450a2612c81dd02b6076415b833f069a0a2443f89da851325ec1408675022601d414480f9094641a43318d410626493c12f428996aa2d5c5ac8b5109f618e42c482c283bb0964042832906da0d7c14482b703b90a264cb8b5b016a1cf483787c1227d07761b6832904b2051c04281dd135202d457a8ba1051e1304383879b226507761948259028e36543e0906f04a20a1a0adc08504b21f3405a82c110f218e40ad8851028e0774194836d06be0a3c43e91d510b107760ad885104b204c4097813301ce2164179885e82b704c4097807306d2092410d40e78266434407c835f2351021605d87f3249609641408289028e0214006801110ee216c88d8c3710f6056c0a7858904a23a72042c259249602ec3f98289028e06ec140808501ce077438e81b30b9e3a7c8e989588b9f0e7485642c3888e275a0eec59f201e3a2c75a839d07423abc0ee8e9281cf02ec3f982810b9e44f2042c259056e492c05d87f30512051c140845b0b3e403c04284cb098e18a40738f611d4a1a741b688c2851306d459382c31669039e09780e710a1021605d845b201e167c3f98259050203a4903813b010a14d42a388510c4e039e0a382b71d4d021605d80e70f0a0214314828893a303dc04289d09637058c5144b178bbe2b0a581c3430e1b18f43868d9486731f0c3a7833895f7161c13d4af7857a0afc4d34af58c7a18e45d0472b8b0e1caa574c3c5088a177c897910282d305a477d41b7836e004a573cb9d00862dfa386c70d016a094482d482f8c7220ba55bc2d922ad29e631e848094ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c39f821502b600b402b8767090e12e42a085330d3a174408c80ef0fca1f541a080b70cb617141f684dd0fa20dac6ad448780ae1d9c22384b90e861cfc10a815b01de00b42ea81190d3a1f941b3865b0b8a10248ca84dd0ee2121c6ad874913891d9e39f875902b51d0e39f815b0e861d6602189308e871cfc02b815b042a47a407784b90baa046432d87e50b8a35ac26e473f82b6033c01647038e06161c2c688488e07247c2c4883e842b056c01680cf075e1474016922105ba446c16c82b302b60404175805713c6085451988bc842b08541f588371166111c19042618a8a004416c836704c2349a366c43f1259166621f875089d719d42cc415b805a0bac232815b0a221414366867509d51b36016815b2462015c2a085450a7614cc4128625245a205c61b85871f8e1a6c2f8882d0bbe3f120adc05702b6208441284470e85133e25c84fb23c1056e06f815a87f7050c3ad826e82b700b40ad85d506da0bac00885452106098c2a09235037a3614177415b805a14ec267853307f615042f88545244a18940ad44cf87f64894016805d0d3a48a21fdc02d21060bac2a0853b0a66003424d906b1fb617c41b4816307f6092c36684cf00ba015473e46cd893641ac078851708ca1b321fdc0f10a2e11941fd86cd8a0e16621fdc96902b714cc29d859b2106150434e85d11b0a26147b2900d2561037e17580110a8a00b484182630a2e0ebc299851d215a02ec1b692211bd6017406f813d0c5609b2016c3fb005a056c366873f245a2084498851701e21c0c6c7806f11811cfe021922d12611b360ad84b907f600b402b873d0d9a1cfc964844712651cfe25c91a3023a1f92366c73f0ef61b3239fc7731b7e13dc830473d89720ebc28e805307be486c2c182c90e1a1dd43b5864c8e1b468c89a892c8e071c0c4b046898d124182381c2eb08ca19e493285990a0e252a22dc0bb08b51a26154928882b70fec0ad8057005a1dec4a9896512ba111c89a87731b7e1ef449a415ba1f200b6016815a841702d4105446f817637aa016c51105d61194282802d08de13ae078859888df1464237882512ca010c499446f805a0fec02b846f124625b427587c30e9e1e5c49a446f805a015c0038817105a11142378818805b0fec01680090fc2248c2609231122e045c1be88170f66363c3b586d1116500b61fd8057078a1a24918802d088a1c0c0038587103a43f440c47038a1620a44a989350cb614043de80ef13d91a2628286cf0e061c3434480830a3d1c367ed849b010640f2381cfed0226126c3448b5e82b70fec02b815b1246246c25c8007102e1c0c49392490f8a4194964890e8e07248c27d811d1b1e1f844598639057e0f7c37846cd823a1fa22fac11d0ff9056e02b85f502b51a2e76d8f0d03923e3233ec073227917d622184fb0d99056e0ad893089e30cb4345415b80ae0fec21e840912ba12f41e280071042056c7f6805f08461d343a7876b0f8649244b08d8f0da223020adc95d097a142c24d80b1018e230431c815b244a252a1fdc73d0bea240433e83fb1026001c48443fb9076242402b8905245a13c42c488ef115e12f41e284450ece1e8c804909f07ba00ec3ee83fb242119f648485f5120219f438145f59212015c2fa873f0e0613ec386473f887e23da386c909121a18d432e84b90f760d0c1a3873e8beb1cf4386805689e3150429d837b0bea13c2386c9090e061d64477911b0fba23bc484870d11fa1dee26292248e1b363c47b88af087e1c323acc83b1212110c8ba87750ed61d9c6c788ae8e7f22bc1bd888a8e7b015c39e87dd0e7e2404482844712121d0e25c84fb0e86146a39fc9090a22132c5118007102602ec0048dea8e7b2414484873f115e0b1405a86390e7a130406680570a161d6461b88ef078a19441718d448eb3242402b922d1202111c27d89d68e7f1cf448482eb00ae150429d873f079e30dc381837b111606f42fa85e31dca06c4001403981de00e239fc909098223bc39f8d8f0e051cfe02b922d1202111c484890d0cba177c88187c520ca468c47b473d9212015c1d783b10b06161c477922d00aa24042008447098a443c47e470da26a1dd43b58fdc8e07001c40946dd8ce236fc85746cd8e8645d2214d08308510e167ed83851fd90ea612483a88d23102445b467d85d614fe2a085450cd2141436744eb86620b0e32e85df0cfd015e4a1853f128e015c47c82c3103613ac46b8d8f117601be195806e89d714fc4a384eb0cc6173e288850501ea1a42161c2c30fce015c08b88f88a7f0b0c3f3805711f2173c49d867d0f661dac29f89428cfb015c47c867d064a21aa33ec5cf127613fc69245cf875e48bc275c2c30fce015c27588f88a7f0b4c57244eb823a24f2161c0570586206c0038942858713ac49e84cb0a2202ec948853f11761d947f6829d058514fe275893d0a22132c05d853f050237aa29fc4eb001224f2275c943075e147449d84af00ae23e4044881b215a0ca42758947237e0e4c10f44eb80ae23e4044881b06f2363c46b88bb0632196c31c82bf0ef5124628b80f90d21015e248805700ba21044a185450a6618942a0853b125225042e8859b0b8a4582251c4fb09721eaa248c4a300af124449e8057075e147491287e70936046483c881a8947015c248893d1252151429986250a82250407585d1089a) (ReplayFast.packedGroup 6 0x97601680cb001a004429f88de842b003401680110196237c28280f10a2e119427540cb82220044006807d042a1fac12e908320f2230424d8639058a48944a585ed001a09741af854514e2139c065425d842a0044006807d02221fac260890105a609744608639053a252c051919a853b141c24886630da226c44b0425d9306003210ac00d1306044403e8057042a126c28285cf244a198c538809f04ba0dd414e87fd249a1fa21bac8cb249a22f214ec639058a46744aa912b125909767aa83eb129e1fc412bc2c523390856006908b001a044428b807d1bd612b410a9079158e1f74457890d0652095a10ac07d001a145c6f584c3095a04445638329042a1f5446582d3237d085619480f90c720afc10a89550a0a498a10ac2bf237d044600685170176044410a825d0996128a12ec215001a044492580bb0022145c03e890112c2260c56488c11bd60ca415f84ad237d0856006873302230034008802d11be0024282853b0176145c26592910a8a192428980f10176145c26592910222043c14e8087226d058e3a687c115d100460068517005a0974008924b02c6234c26680f10429058e016801124960dd41e780bb0a2e01f402b83af01e2420c28e90ad20d6488410a88db073613dc0b1437587da004603e802d00ae0dd400887d911a6420c4558639058a110c27d89d70b0e238a12fc639016a1d82008c9830a8a004429983e712d2097c4c283fa87cf087483c43758ef60dd41af807d00ae420c1e983fd0faa13ec31c87e5087e1bc415983e687fb420c03e805707fa22f431c82c509f61b3437843fd86ea0d7c7ed849b00fa0f4c841805709ee12e41fe84710b221e743b98fdd259222da1fec4f700be034c1fe91350de21dc424586390e921a4421143fd875e0ec421d807f07f90dd603e802d00ae1f6427d9083115618e416286f1087e235212ec00d005a09744678415005a003412e88cf00fa12e402b83af017603c428e90ad1fda236c194805f09ee0dd446991b909be1dd4475876b22321b4445543758e7a01f212ec07d00ae164c237825d121a18d427d922509361314477856306ea222a251c9831bd50976868846f244a131424d85930a0e0ebc28e85f50d9e195c03e84b900ae18d427d84a304ba43643dd44a38ac61204487446f8b26146435084a30b3a1514299862509f617ec4c190d108de220a2cec4a30a8a14cc31285190b261a842fd90d11115128e2518593121a255403e870509ee124432b807d0972015c96487731b7e4a82251c5930b3a015c03e84b90e6e4b243b8902f0946126c86c90e68e6f151429986250a32164c35085fb21a222422fdc0570a8214ec0ec85e90bf63f3a251c59309461676486893900ae01f425c92c90eea1dac36889831195128e27a859300fa12e402b84a311ee4b243b98dbf1435128e03e84b900ae128c496865925921dcc6df87ef10dd128e03e89830a2e37ac05d811d0faa1f9415f84a28b271464267d08b09521a94889426384c641a2160d11304c712a484540d98582204a006c2630f96036402b859310422094223807d097200b44078011001a13ec28d8771205e445441686ef099d098e06c8825075e15042a285330a3a174413182f58c4a3f3206cc0570b2620844128447075e0bd428e881d09ee44d43b987411032098c06c42f5805a203c02b859310422094223807d0f960bd434e8011001a11fc267c80b0c720b1426742f580ae164c4108825088e01f42ee881905ea0b3c2674593a46201f42c98813005a203c40e84ff0b9e198c416863505924a243ce8dbf2089164e016880f00fa48c4282881d14e2081404f882d249a209226ec1170fb1121e27f846f8646401a20ac11d0fb10bd621f84f90906122c28d91390f510bc61ae8692858304743e542638b8a20620afc4f90812196476a415b8bbe18f433d41478b16427a03ec02d11ce056c03e814712ba2184414815f1246446c08d890905ba48820afc93502b6051c4ae84b709f20ebc28e859312a5051e03e815b126a00b447380570a7614cc9168861124620a4004896d028e231c511836f109a16744b680570a8214ec4b285f10bbe162c7cb80cf067a24220a3d22d12460d3c763896480fb056c01688e700fa257428884cb028e20a405d89830e6637aa0a3c0cf093901f602b802d11ce056c4518263126a0034160882900fa0ebc28e88a30a8a14ec299800d02362424910805d05b21894426815f118e051c6ea42c1a4961ccc484896d130629e4463426380be018c567882882b7015c0ad895d0ff200b44738119023a20a4484835f21063f6c24d92250a8a14cc3128953118e1fe44c2875b01460ae4705415b8ff224d420490f9246221ec4918d1d12a617341e2843d097e0edc20a917f0e6e0b0206fc0f9224100b60ad846f12ba196c02b83af126a00b407781190ff214744a9845d095e1372016c15b12ca196c237895d00ae13ec49a84091daa25b42e285330a8217442a2802d05d6142c00888292106037c1b6906b04c61fe424d84bb244a4b244a987731b7e4a1c29082f105ea3cfa237c02d02b6121c0ad802d0a0a0bac2a085450cd21b3c23744878cea11be067882887db02ec3f94163801a14ec0b1853305ba03842ce813d077220fc42788352526158a1a0c7732591085610a836d208d085682c846e82b708540ad873f23d2)) (q (ReplayFast.packedGroup 6 0x11dc2ea40398c2a134428181450cee0a9c2ed84572366130c01c80f7028e33346758a9f0a0217140ab8c2d05b22adc93d814101220fdc586858b1479055e32c911d2029051e2ed86150cb210ec2ef86cb19860f140a38c230c7a056c84887bf09a636fc3848b80828f19bc01cc6590bb610ec30a867b03921b2c6618a05078a055c633831d00722a5c1bd901b17ae017c1a3868480730f142ef80b3069203bc01c82c30c762f5c3df87c100be0d8c385873905fe051c0d7840f160d055e0e486150bb610ec3658cc3078a19ec32c84d10cee0a9c2b78983152e018c5eb8249255a167c58389bf011a055c1dc406386a2018c34241c98cf619642818615028a176c22b867719d617140e4852118de0d6c4c18741153e17dc5ef83511f39148632c831d0a421eb4817867f21420d245ef837b153d07262ed845719d6171433d86590a0618540a285e117be09241bd8363153e1d04637831d069203bc2908f0f0f5a18143878f9517163f9c0e447418bb6115c506837b153e02cc67585010c2a333425f8b8b0e121d143db92ad05e2027c3628b0d05664b9a33dc5030c2a05142ed845708761d045068c2d160631bc2b7867b0bc22f7c12490d106ba2a7c1a78e3f171519ee2ed84570c2a10ec3a08c2d19d6140431e86590cf61efc6df870917151d0632c85df0d96308c6618a050c7a0f1425f909109b24492365c5df0cb214042e28ac316b90b0e1a482c2828f12fc01d81468adf185455c44d18a6a467c2ea40f793b60e7407b4145898615bc0a285d48793195c175845921f2141491a900301e2420c07f81bb036613441e48c4317e61b2c5d044d188522fc43658b9e87930b3c260800d063a196c3bc83c9124a26fc66b43c98b0e134432683c9171913461e2850b0b0e0b3c326879d1b7e2aec2d784d104162d2a32bc4590e82003432b80e781ce45f232bd23518e231a46418c850cae178c3ca474188b2003487c892522fa317239fc133025a09b239ecdaf1cda060c7c34649898e037485e461b8c3619222f6c5ed1e8d1cde16e91448e6b014c26690dd1bd24ada2f6c5ed1ed105360f286c702991c5600f857318d51c363c082408443488c38682211e191c368d281c71c9510c61d883b30862003220ac4fd082916ae39a8b8716f211245b641b98b5606e20e4c1c905fd1c0e5a983491489072678881c91f3d164e50e85931bf51b8e29781c0842b102410a42af86ce0aba294d1b316ce02ba187c3090a520c3a370cb090b8a2c82366c2bb1e591a9e7a48e610d4e09d47b681f91c1d1a9e7a48e6104ce3cd2341c69f0a3d159621884330bba017c2b286828d230c74954465780da22141fe89da8c6316441a04621a21636c430845fb8cc60c4a11bc23704662b322fac4ff0cb20b4c31a90b3251117b61338e8489bb137457b8b488bab0efc9194575807a1b8c2ba45cf8392077c35381108b8726541f689a68b7f351432845b784022b8c41845a99db607bc756459d9ede3cf417b8eda8b27397c1348e548ac7113453f852089bf15bc7c842b98572137a2aec2d722e1156616780a31c15155634d8fa883c33ce477781e10aa911de2af855d08ed0d5e05f83568aab06f4762453fa4c2290229dcd75227d13ae22b91d689bf0944795423f83da08fa26ec2d315ee2652251c173029912460c6920888e7063c8164471833a40b20a6c5730299090e121811d000109560f3825488df1284249808b01d1119e00e804088cb107c0fd86eb0d82019a0a0d031028211da229c4b52251110e2319166882b12c483943058cb23eb2100c201060a47fc7094305840247fc1388df886070c1418143fd91220ff444f800d114614149188453112e030c44743fd91360ff4445800d023a046c3e885b7100d0ff644d800d07fa201c20a8455242e04643e84415911e0ff4403889b11220ebc08c87d10a3a0f9c44b43fd801a01d4036811284ef12a413b43fb86f2272a14ec9870369049627f829c8037006c09242af817e0aba1d6c55507590fb615d8a3287cf13e42334111839204421efc1951a8d013e064804e85a3188400642a79f920032107c20f204a14dc8fe4159854e056211cc2d104710dd6280891c853b12cc38a4261897a170a12ec4c12265085627e917e834712cc6de417589fe2aea0b7c0490c61013e02781a282d30b641d141258ab21b84092411183be016c2d440cf819e044472181731ced04460b681671e29033e7588e9102fa3892065c0cf019616fc0b781751c89033e06789c902f2060474940cf9c4638840c28e268197059c0b6816880fb155c7e840578a62432a016c35f00ea0f4a008c33b14b90036088802d0022003403e8057070e046423987e480af0044006875900f900b6008802d00fa015c52b922100ba446c065894b1262211448d85010b1a2982065c02d14ae01f4008922100ba446c47a82b307be1c343ba876b0e061932016c00d0196044401680cf0d3900b608880cb001a01f401680570d36237c10a88df11c6111c25c84fb0a361dd43b582611b7a22aa088c00d000e01f2065c02d0196044400688df119e2d9c26e40cb805a032a10ac1190fb10446016801111be032e00683af0a8a14cc08c85d50fb214746c282f48023033c006c07d022200b406587d90982004446f800d01e2141410a88cf05a6097488c92311156236c31c873b2335) (ReplayFast.packedGroup 6 0x339487c8cbd078a058c3e1874f0cb212fc0a0843b0255058e32c90210cfe307419487648257212c09589ff05a633ca07bc659125a24ac27d811d13fe02ec07b895922ba19fc65e8ce5068a1f120a0c421084e136402f91251fda031c60e412ba19a33ca07bc32906622b2463040d78b9a171c1c58cfa816b1614181408782c6177c1e288f0807319dc153861509a211ec01c8677010e33f42808d1f0bb6115c685861519c212f421d8a21059e1d1404f80f7091e02d43db87b30d8a1d1c2d880d707b23fc205ac0390cee021c05a8cfc81ef00e433b80871a3e288467e825d0f3a36fc05ad275173d021e30a80870cee0a9c268847a810f140c01c808719f618540a284c3016a050458f81c9173902d62ed84570072021c684861519be0f1432c81470876092c05a863d07d610a416b8aad00c62fbc55c916e816b092c01c8615010e337c50f84bf0bb6115c68483c519f6102432c850d09a219dc153843b212217742f48bef118a2ab405980b519022c0c1a483eb06960d8c17d40b58072140c043861509a219dc15388c5155a092c0a2856f255a0d745ce8ddd07d5021e01c861509a219dc15385db08ae130c28c863501ee06bc2808087199612f41f78a0b059e4624636804301ce2a72043c615007203dc04384bd09820fbc4fb40878c2a130c33b82a709a200e407b81af0a02092c31a8087091a0f1405a83eb24f60b5c4fb82cf2312421462c40b585762a848df8c59069e039c54440878c2a130c2ed8677054e134401c80f7035e1024280824b0c6a19642868147087614641c390910bba17942f485e7010e46fc8b983290f361e74383902f1b7e19b42e583a305ba0b5c1f5901d04a609dc05a825f0256117c0ee852a84ef276c4be408784960b3c15d83eb24f626e41b1916d010e2b120d7ccc1097a06bc16782bb140649ec1f541af849646fc19489db152a0d3c1a483eb1556319207bc635007218542ed8457087603dc5828cc119d20e2c25e83c504c21e8c804909f07ba00ec1da851d140503de30a85db08ae00e431a86590a0206bc07b8ccb097a163436e8327171103de0d786150986140c01c8141028a03dc5b981c9864e173496940f7835e140430a84c30bb6140c22b8677007203dc0a086350cb2051c21d84630a2212f41e282610b1a46fc74387a30dba0ca42f49009064e427c1ee8035076a48cc1dd81c904922cca0e4c3a3077209dc2c082a10c3506be30a8677054e134401c80f70a322be425e91bf0652276c0adc043146103de16782cd0576263433783ea8073176c22b843b0c2a03dc32c80390c6a056c0d781c9059a0b0c28086cb0cda2bcc3d984bd0b0e1e9a161c63507162bfc2ef8620839318542618503035e05040ad80f70072051c0a285db08ae10ec8d981c907160ba47ae85df07422bfc04683f68393196428086cb0cda1ecc3b58665008a2bca0d7c15b01ee00e431a86590c2a140c0a381450bb6115c21d91b30cee092c0d782c305ba0e7416b81c90a021b2c33687b30ed6199412e89f0839318d432c82ff09820974743879b0bc2177c8178bcf18362acc80e8a8e835f056c07b80390bb6115c21d84c30c2a0b3c15d81af0b0e072489582ff24f630320d7c6350cb218842ef81af0a0219b43d9876b0c9612f40e4cc0f24f627c20d7c2ff24f6306a0adc0f7007218d432c8615028e176c22b84c30b8a07241e4815b057630340d78c1a82b7176c22b80f70072171c0ad85870f710f26125927b05ae0bfc26082cf1d0e18042fe8efa85ff18d44fe89ef035f12f42c381ae8393171431a838b02b60b3457f8af1097a06be3d3816282b717142e386590c9a1e6c817910716f103de33b81c901ee056c30a8503028e05142ed84570cee130c04781af24f60b5c16182cf140e27ec50785870f2a3f042f189bd06c615743308798835f176c04681ae85871dfc86b855b077617c20d7c6150986140c0a091b30bb619dc0a2814702b603dc047845708762adc1fb83cd16122bf458784090b0e0f143328f5d0d221d341ce865708463e540848a3481ef056c30a8503028e05142ed84570cee130c2318511035e050417f80f7058602440e48da1079103de33b815b035e0bfc30a84c30a0605040a384d1028a0a9c2ed845723660e8417280f70c9207241fb8afd161e4a4c56e8a35097a161c1e2850b016e16521fbc5891e3637040bd8e7a87930bfc5848afd2526096428092e285870bfc161877e85ff0b3415d8adc8587156c1dd8a170be200bc06586e115ba0aec86b41af82b61854281814709a2051433b82a70bb6115c12581af058611ec50389fb139a17142c382bb1eb90b0e26082cf0efe156c1dd85f121ae17146768c25198a142c31c80b50b0e0f142df41af8cee06bc0e4c5c70b8a2e0a0d7d1b3073a0b74159815b0c2a140c0a381450bb6115c21d8677035e309460c89cd185e10242c383c50cca0f247ca874d138a29920d7c2dd0566056c30a8503028e05142ed84570cee18e40d78a0713f6283c28084bd0b0e0f143ca850b231235b46af85e313ba0c9c32889bd21a2210a0d7c15b0cee14641e48fdd0f3a36fc2d788631705056e2b786150986140c33b8145028e056c12586770c2a140c0a384d1028a0a9c2318511137e2e8402480970352054c185415b99fe17146718b230282162c73d81371741051e28184c31fce))) (q (q (ReplayFast.packedGroup 6 0x5fc3c38ead1ea216942bd8f8f040e34bc14986e7230d02d61ed83d71f0e3f7c7bb40a5814a355c6ac84270a0a2d9c87c8b5f12fe147c24d808f01063fb42eb8f0d0866103c7c6839109063dbc05a868b0a7d12362e28a40890b10447bb447d8006175c1e68f8c88ef198c2bf427984f225d2154c2a92541029605280f1084e2d7c3aa849b0106043a21cd1d91992112c6734425804e346213cc27913f109f613e8102814b02945b38426814b10e423b847d014a109426f8f8c814b46cc86d83bd014a3ddc4bb8979076e25d2052d0db2366121405292611f1902968d980a51f21121654a8a6900da2a0454b837d0b0e0b4c953447d88ee001c08b847d13d511de242847714f5121623b8c99008632ca241c007022e11f686d91b3077a3ddc4fc8a05076e285223bd0db081f46cc1de84771eee001c2074477a1b646cc1de8f77192232741db8cac88bf14043394439884e10ce2198f0d075600e402e90db0a0a2d7c28f83f51f0e168457780430206061c0be81731b5e39b430b8eac886714146ef44278bae109a217d1a12099109e1fd8f8c884b2aa42e28a9287f70fec5cb85c516f9108e2e385cd19f9108631a86590db9103e69a8a7487f7171c2e68cf687ef05c4714434d869a44fa1f7c5c70b9a280a1bac375216e11f21eece6904ce3cda1e6c5c70b9a326a1e4cc8f076e326a1ddc4410d950bfe24182ff0f590eb61ce839f1ded0b46006807505a1045628b83b107660034948807508721a3c08a41db83b61e6a1c7c2bf0d5e1b421b4c639057e0da21c5c44114d50da627f868885130da414441dd86ce077207cc66301f10d9600b83ac85fb133417e41c389fe070a091c0cd02450a261bd828883e3016c0f8435d896a1de2076c0a301d90d2e319833988120ce21a2d14707e10ce621e8998862717a419c91f8861b10cc00642778b8a09da17fd02f21c90bee006897085f322941fe801285d3149c6138000858701d456742c1817a011c07441db8e0e1c3c0ed42a587ce316a07cc37901f20c4a143c5ef001a152a142cf2b1d420a147a441db850e076c17c427b84a21db48ef86fd090a120c52d4277889a184a12fc5ef0edd049e820812684bb184c3c5878d0e9236fc3d0842484a7133402987b4846f11342248cd283bb0b6469341c989da13bc18641af81de19741a4856482832e4c15d8b42825708ac11b40f784e645ca048c4390019021e02e857880db024464b808719ea05040488c9702562a440438cf500da33bc60e863d09f604740d789fe812303dc548809118c201b46779083183a0fb467941afa15a0ca405d808719ea0244630865d00da33bc496892b039225648ae81af0f7503de0488c61010e33d41a4806d19de33cc06fd0111b3a1a62048c0df010e01b40488a911306492c1af8985108d02460488cf3010e33d407b835b255a0b641ab8b0105e2167c1668bd106a20e2c7a940f780da33bc67984b9010e33d49638c1c812301b40488cee81bf325c0958a91010e33d486880f717a1024608c89fe810f037c0438a910256325c0488c6119e60d843148cf103ba0e8c7a7824b059a2c020eec087152204ac64b8f9100ba0e84580825f1e15037e1938b7a812333cc0368cef09f6021c548812b192e04644ff8cf1231a2aec60e87b706ae419406f4087810e27fc679809118c201b467790ad06fe0772043c08700da33bc679809118c2420c0eec3ed1839037e8408cbc8123024439989fe81230de4043906b09520fec1e9408780da33bc08e8c9680db02440368cf319e21a6c64b8087152200240b189ff18c20b4c18c845921f22af46728cbd03ba2f42048c087152224b44958cf50122325c0119083083627fc60e8b0318c102461c3869f00db33c45b389ff00da325c67984c105a6024467a86590282307486d833715f632f2048ccf300da325c0438a91058231846c7806f183901b65b389ff19e2021c548867519ea01b4292851f19e6126c26484e920f232f482c8c610b0e34e460e406d810e2a440488bd100da01cc8ee4091810e2a4433a8cf516ce27fc12980df23ba0244630425399e2021c548867519ea17840ec838f04a631844c1835f183a0d347d14253810e2a44678867519ea17840ec838f16ce27fc1a38fa301230d945818c1c810f04ac64b809113fe132c2878cf119e6021c67a85550d36139c27a852521b63ffc21d8457197a307467280b704a61e3c3d98b7b0b8e18dc32a869518c1094e65e83c519e618e46788587097a1dac39c8763214e422484f8d6716020acc01a864304960a92043ccf119e602444ff84cb0a1e196431a90f9109632f421d84570b0e021c672409199e6094c580825d21b632f401d858d0a0a167c13b851f0122370a13bc25d21b632f41298b010b1a33c42cf8f2104bf08d45bd425d84a62c040958c970d3633d46798cf10c6a130416a85890ca61e746df85af16f5094e0958c9700ba092c87c8cf119e632f42c384c104a61a6c67a86590c6a0e8c194827b058a30741b1835b17a23184077871116f5094e6798629059e3da20eec4450e550726496892b096e12ec65e895913fd06be3be8cbc82c70de433180f10a2e14147ed82630226128421741418282058c5e8414186f605020b1c0f702832a44095c08919e503de07b85e119e103de09580f719dd04ae496892b02561ca44ff412b88b2) (ReplayFast.packedGroup 6 0x3c8a147c28f1e2d17967d986070c1a3efa2e7c6050c1e3eda2e5c1cf1b9115e60dd809688fb158480b443186ae29421a2c579143d09be096919f04dd0bee220847d0bbe1e2c308427380ee0bea0f0cef117d631f418e81e084cb0d140068455086105560d6815504e609946f944c189ee03b222fc4c108bd0e961b383a488bf0b3c8df44538146114a17fc45f05fe158a152cc77054a319a217c2cd056e298a0dec42f0379129e73f8f6102fe370a17ec2fd0b3d03a624b84a701d116fe31a87e321cd16c627c86f08b1313e427b806c86bb009c54a41b398fa29b40218c62829f196c1ae40a1836602840a7435d863a0d72145d1d5051516062c082d705ba271a2c0c98b05b22b5a2b4c1650ad10fde2c4858114320fda2d2c4b32199165631a919c8b1316046c181671b1516066cd8a191c9509f613e8a2e8aff009c5824579804e280a2b7c6350cb24a5c944421da0f208740734091801a01dc04845698b1a1b4a048c53301211596266859e875b0eb47a8450398021dc2280c5e122150c3e2249174851f17f478c4277851e0c3a117c777045e1e4413b448986f20a6e1318501053511f62208b1682730b3c09c440f85ba11f2138c43909110556138840e816b061c05a40c981920552186c08d00fe0c341b2427b862a09ea0a2c503028907860ec81e082ef05dc38a455fa42e1cd203dc3150f1101e603d800d00f11576125808489e3046c90644d780ee0fc226ac4d709aa13c22abc22d046a2b2a2aac133026203e4466454f86fe42b212bc63904ad152e833899e8a7f2d7c24d875501063fb2261c4ff098504e626084ff027114ae22b8fa68273028c09c86c301d9137e26f8a1e8a4b171c2e68a948a4340841158d748a3f010c03645118a5e297a286c08f18f112d625a80830225142e131837901f214066a083d289eb17142e38a4101122e02277cab1134d134e2698a1e89db2b9c52444e992fa139e0448a1e88bf171422f437786ee17ea26fc1171559136603b84570951134e4be8043140513263d68d248553196431a82a92135130e280806c860b12cc18244b58a0a3f6c24d8512895714148718512895310dc21a849709ca144a250cfab1cea073476f44858bb60ef2219c4ff09661eba210c4b3084106e600e81b8853f10cc24240a5853e0292244d1bd19b233dc21e8d068137026c0a744859ef2369c1ec8f708907479c58c4439a3e210e2186c3b107660c32057c00f015d11f601280db05b203846f8423f847e38f46c981831e0d0a1e29781be84ab079c3638254813b027484b40918a8a0ecc143809088cf3b2c7a681cd1cad10ce2198f7307b63692219c3d507ae36a2213cd7d1b5607346c64269881e393c1348df6881f099c13a8e0087bf0f7c7bd44039da239840e68f6a87f3483c0ae43e59b9a07346eb43df9da6073473243c1957e01b21b2cab51fd90a861ec84668487074c7c0423f847e35f40c38e66847f05f40bd8da8833308341ef4091876202420bcc3cf0c5e3e2a05ac3d9016905861e783d71fbe3dd20a6c2410df21ad4901401b8bae006a088c60f029902d600b855100b3119c61392048037006c0458058814b0a842554059803601640cc8f0d1f1a02347bf860d1a523e1c0528055027e121458240a5a0623ddc2088d7a80b33c3400d8d571ab239b4052816502f205f40b38f511f0e3ab40128d2309120a4c14f816100b2037450940a59f1a3c3473681d30036029404682591efe01543068b7308922dfa00dc01b022202d40ccc165027502d60cc812d1b5e3e3405a808f07fe0ebc2b684c5080626fa05ac08f01023dfc6f3801d0169044600d8daf014a3c340888165030e40b47c341119e1a36bc7c681110d1641447c3860b0a9e08fc1e782431ff60ffa121cf0d0106379c1218f8f0e62084c7b783a7072211f2121d20503da1e0c39186b70df6000408e8240847f3e347c38f0d0c1640c450885cd198102d681880b51eee005c6ff836482233c346d78f8d20a23e1c305823f1efe04441ff856d098a3f5c5bf843f171108fe7c68f870a9e3c343058243079e020c6f386470b9e3ab476d82111f1e48143c0823e84873c347c68f870c1640c45088b72822340c405a8f7708222daa03ec01f0e36095200dcdaf1f1a0294736801b1e1a044400a81d302f601f436f86b7079e155c1218f7f0c1a000408e83e4848700540e9817b00fa1b7c35b83cf048504466d7801b0221090e23383c082df03540004111814a39b4786817b1f1a074c03e86df0d6e1b6c37b816f0db240ac1218edb02220f060418de684873c340e9817b00fa1b6c37b86df0d6e155c00a80a50106379c00e803d023a0f9411d860103b21cc47c7416f9e1a3e347bf860d016a090a00dce6d1b5e3e346ab8d590036073476d816f02ca1cf40b5817f1d5a3d442bd81fd07be06ec185815d052628920b7cf8d1cda006c0e68edb1b5e05bc1e083cf039a3b6c1018f8f002a02046f3801d00821ae43a985cd07f105be1e082031f1e04c47c6843b0bfe02d4218840f1eee0efc1de852f037e2be40b789be881f02d47c78f8d0bfe1044660401b80360f060478f7e803739b46d7801b1eee0f040b2873d02d6157c8258eac878336bc00a807d0dbe1adc1e085691f210f066d783bf079e010400e80811bcd006e73685571b5e0f5c208836500360f040b2873d02d6)) (q (ReplayFast.packedGroup 6 0xb4841803b147e0d5c4b781f7091a114a016c10b028218f40af8771205e06bc80e834d2216177401681b50bbe07de5249235166506d65219235165900b601683f100ee28da0d7c15f0ee240bc0a0803b035e407451f41afa46a0d34594415f8062057c08c9135021612bc0c99195088e29040168b78832700c45248b7f005a064a01bc0370f7d057e01d815f034f069c0189135095e46542238b6b08d6094c5bc41a7806212bc2358b7304a62dfc0c9d2c91711057e0189135133a11344d2414187d6050459f803b167a00c425791950ee240bc018815f221614045a085dd09ae2c92085c10b034e2ce40d78141032506be1a48347147248d459241938216069c59c819321c9069e0d781a70cb218f401884af09ee06d43dd843f169d06d61a78a55246a28ea0d7c031095e13dc0d7851b0ee240bc6ca8b56835f00ec01884f708ba142421d887510ee2dcc5ab8b891b2a0f1c3df81af1492157432f41af8cba18f405b80ef055a06ba0a0c6351691042e0da8b3910ae215401d8b3d021628e44ac814f1329042e59c865d006212bc27b845d0a12050469980ef03ee146c9578771091e1b243b484db0216101c3d88b4083ef21540fb41b5807600c425784f70c7a069c42c8b4d0cb206d451d834f02321eec4cb81f78876157a0dac1a70c7a00c425784f7246a29543dd844d169d069e6ca81938f7e36fc0ba403b832600c427b803b21021dc481781a716921e7c80e8b35246a292a0d3c0310a3219e401d869d032613dc8408771205e420c52581470f260b641d48b34832700c427b803b21021dd43b586350151051e8d380308283240c0184101853a2cd201dc03b1739039608c8030807700c428c8387004e2dfa018c031034e1ee425884bd097e02140a089a68063069c01880030f7200ec2828101065200e404284b501ca051c27680430b0e2e0c56d924d1b8e2d3a080c101028e069c01880030a0a03c407f809f007600e422c808503262e845c08b9d07762e2a0c9c1a70f7200ec38b8b8301862e7a0a3c1a70f72292c520814701862922080c10101ca010c0d387b900762e0c27685870b7d03960d3803100061ee41e7803b174200e42768b810bae0ef4042844b0b8a0eec1db852b171500c60728031070e069c24e861881cb0c8c0d380310a0a039407f80f1149503960188a4b013e069c3dc80e50cb200ec0c981b506760b4422c81f721d642c481e8085095a3eb20fbc865062621a20c9c1a70076064a03cc97b00f2044a0c9c45900e60034255850d06c90396018803b174100c601d80e505a6064c0fb8b5b022e03d40d3814700761414526898301fe00c45a541f7832603940d381470076141408b837d149a1edc078875d066a03fa0c9c0e505a6069c0a385f5071a4b7a072c1a7028e13fc25982a9070e00ec0d3849d135100ee0d3803b0006039400484ef032607dc3dc81470112030c52040e5801214140b180f11b1e03fc26e809f04c203945ce88790f7211642eb800d17022e2c87584450b8a3dea130c147211e478c6da8b39040b1ecc1be4139829e28ea01dc1a70012141433b869b040a02143dc862912e6265c5ac8139059e00ec2fc841304b1069e5cc826110e221cc55a8fdb0652069c4d1845f1736363c835908b168a000c0378b54834f21c443981a712b244f423d8b7d16e2017c03a8085170e0ce43a58591082909861308a46834f069c523426180862df200cc0ef003107762a6869c834f2df40218b98828f02140a38459001a1ee41e784d12161051e04287b9079e146401c85d709da051c001858709ea0c8c7c04141815a1ee41e78744810b07740d38b9303ba02145c7850501e203fc437886d018a0ca43dc8141172a196431a84bd248a1f043b5909a83bb02145c78141172a1964437886d00061ee45c984bd03ba291420d802321062d4c4d08b4306860b1457d8b9083bb02142454141810a2e3c0a080030cea122c522414183ba2d4c0a08a451b1e2e4c0378b4283bb02145c78163034f29140a0c0891725021604281a7000502160428141148a026e1af906d210603c48688276810b05045228b5303ba363c55e8b43165e0cfc0d3800320d60db4042809b00ba1b345c941a7834e04744d041dd834e268449b8b95034e26840a08a4521062c0c5a141a78282291489e805f10de21b44ac807516de01b42c4834b170905065c9806d034e2d0c0a086391af22e420d3c62900da069c13084b903ba2d4c18e85631721077603683290a9a11fc2eb8abf1a8221720d3c00709f60984314811913420d445a980ef063a0fb40d38b43049e07721a8c06d06c22afc2eb8f9e84c32e54080800704c20d3c381835116862cbc1248a6f140109860038b95097209849638b4284c32e5408c89a10c6a12e428c835704c216242d583e08917147c5c9426185b209821f0cd71172909865c9886f10da02e40368b6f04c2096425b873684c3173c436886f01722dbc2c684bd00da038c01a926f171e11248d187750ed61ce41f0848b04c1173e436886f01722dbc03684b7a28629140218449096e21bc43685cf04b21cdc05385890a361dd43b5807117222d0c0a08639210d173e25b85890cd5089e11385cf0bc917f634581c703aa3baa2f4c0970005179e37985e71d06073c71b45e78396075c775428f851e3c5478d85ff1e390a3e14786090c06) (ReplayFast.packedGroup 6 0x26c00380d88137484c414408592ba1d644104045808a0e541cb8f4c808b3c241c98efc806f075c72540318bfa1a2c76181cf1e4d00b608481f080330ad412883150346076c1c74003808a00b4001866f14ae00dc6f4803109f6216400c8854806f00b40af80448007011401680cd0062000c08d8140805b00c401b802d09e2000a016c037005a0114018809b010a265c05b86450b8502de01b8045005a026c04280b7133e269c0228037005a026c0428997006212e434c87b720ca4b244ce40b7808a00dc016809b010a06d44d38045006e00b404d8085132e1f3c0d7803107da1a644ca87b70ebe4194187899a81371454283846301ea46146b08361015611dc32080e6810b00dc0188119100612ec01681af008a13ec51d8abb0f6e41948af80850c8a026c520875f2592290a04dc031147e112452040858062046451d8a3907da07da016c02d0e2600c201bc02d006200dc0019083013602145a58b5b07da2e82042c085210603c48fd836d0d2e21548e988510aba078a042c0f1005a0034739887e806f0114018811d006d011601884fb010a12bc0228003023a046c19180b701de04044b78d8f132a041c04f899d022a265c60181eb09ca10fc2a5411580620de413183d30bba017c03a899f0a064b22083c2b50062046c08e896f095e09ec8ef8997049e142a080c0ef008a000c01884fb010a040408d84af1482041c04f893f04a616441a08a42820f00c408d84fb0202200440192c482031334018811d023602dc05d87331b1e045438e845b12b2027c159885904f62152077c08500620114001811d023602dc28c80ef147e266c89e873300ea051c5a640ef810a00c40228003023a0f9c4ce808500620f9c0228003023a046c05b80310a32290489e873300ea051c5a740b7805a00c443f887d135229344ac8b8307ce2dda022c045016e00b443e887f006202142578b8307ce2ddc9628253013e2e34318893e816f011404280b7055e0d9c077854d042211fa077c35705b200c4077865b13ca027c35840ef80622d645ab8b4d089e0c843808e4c816f01140428031095e13ec08080b701de00645a78107232a2d5a083c7750ed6068c5ac40ef88ba00c427d8509167205d40f5865b01de1eb43db87690eba18fc2068b3e816f040401882eb01ea041c09c80b710ae2cfc1f58cb9089a097c59e40b7816e049209cc031095e21ec5c08b9d07ce46544ea8b74824b00c4257845d0a120aec14686390f361e943a881250ec241941e881a68203274c0188a39027228ec0808a411b12292209cc9d3147200c41f68a4a808b02140168031008a26a45d08119014629344178156808b18a40428045130a04e41178133015e09ba09cc0850f9e1d6c2ac887a808b00c4257845d09f6142484181f7027225bc02289970d3207ac32d80ef0f5a1edc3b4875d0c7e10344ce4045a10600c495681b5134a09640228d77232904e68418031095e04643f681390b224ab43ce87730326011412c422f810a00c411789950232053c51c8489167108be01884fb0d2e07dc15d863901da26946bc822e84bf4b2c726422f90ce1a5c0da41f7a35e00c20dac031133a046452041af931e00c20abd0831695050601b8140820f04cc09888590cc60c42080c3610536292a073c25f093d0396819926a806f03c4283862301fe1f3c3e68e8c805b039401880370232292c016808501ce0b3c5209185015618d440084bb0ea2433421f84490bba290c1328a3e81cf00c401b8119149618d451d82cf136903960168085020e000c01b85070cf203c482c9003246a03fc16890c301ce21645818854806f00dc4ce8101006e055c4cb834901ca00c20abc03702ae26540838003005a02148c292ad015609643e680310596269c25c86350ea2433421f84490bba267c132899a82af00c427c80370202055c2e289a481cb037c4d34037805a021408380030cde00dc0838003005a021452b866f01ca34cc05b863d020e000c016808514ae19bc056873704b237a48e98859056e0a2a0afc681028320046f441078062047408d8101805a021407287cf0f9a42c44b740e5805a021428e83af01ca200423d40e5805a1a04042403790aa215c23d402d806200b4001810101ca00dc4c1811d090e2652072c107006f00dc0728a4a8217087c1c992de820f040407a9047065221844c1802d00061964243913d00ea00c45928b41085a2cfa080c0310a320404083810b227a050443c887b12b201d40a3c5ab03d50506080802d000649243df8dbf06f9042e0168003020200dc01884af0a46292a083c02d0006040419880310632087c4f3410196b203960168003006200ee25784f7055100de0168003023600c2016c101007600b4072899a805b00ec080803109ee00b404f873704b22dd416686350de22dac2268b72805b040401d8b7316ea040401b802d007600c420c810704b24ab45a64101805a0d5c01b80310232042c31a8037005a00c427b846b020e265c1ad80f70d5a04040438259059615bc09287510822267207bc659095e13dc3df87c10b2236fc3b586ff01ee19c2083c635095e19740778349020e1efc3e0870b0b221dac37f928901ee45e2072c0e5006d042e0a38037807600b48418a3f06ae25bc01b802d210600c4257810b1492420c01885e1214228ec9568a4104b208bc8ca410b8cb2)))) (q (q (q (ReplayFast.packedGroup 6 0xe9c0cc83f680ef059409d800d01be032c00582d90006175c69680e7008e014c06e808d00fe425c234840f019e212c7fb8271013a03fc1aa84e5060210d41d380770e6103be0778e6704863c1a073c5d7000608fc07380ef81de07440eb8f1a81df39ec0ea8e4481cf000c2eb80df0772032c16c816507f2083471f8289041e039c2d081370212372c0c38d7281cf0034065800b1bd2037c1dc82d902ca0fe410683a70dda000c2eb8d2d099a43e486a92c50802161407e80fb078603cc3718d610d39037e0b2813b01b3175c05c40cb82ca04ec1d181650bae02e4228852f0a6e166c065820d02ba0d6c05b40bf9cd63a040ea8e48813b003406e809c816f15e4001409b8172026c0014029801a00a400940af801a276a03dc07b0d3a0d9c125816880f7017491440778bde1a7202fc35d1559003e18f80f51901002e05b800b120e02dc005805f0fb601ec28c812d0266467c08c8811015e003a02fc0b7001601ec2a3853500be189c8568329257623ec03b890b015f363c2aa83ed115901de07b90e680bf02dc00580071021004627d84b90551003e3509186801701ec27d80bf064601dc00588e1022a221400882310236203406c833307321c9c396859120ca4204468811d0fae1c7404f80ad127e2362005c07b023602dc03d80bf00ee0c8c28c81310266002c411889d01f202bc35180e70676260c001852107d5002e03b80f5064604c400781330016017c07c85fb100a0ca41b982310006202c2e382b51581017e03d811d016e01dc19184fb0a32003c00586a301be20ac3fd82f9227a0b0c118805f128a111c2f180030b8e097206fc07b00ee0c8c27d80e7002220144c1900711010046118833b1aea004203bc07b017e01dc08e87d70cfa03ba03bc07b00ee03d406f811b21a220aa03bc0b700f6146407a80df0d46046c868832309f6003c005807706de401c4054077904603d406f8543025a14d403b80030ba6091c2e387ff026e3a0a073c547025a14d409982b3058e0b242f685930c5a11d428e87f481bf04c40998376817f02fc03d811d01be039c55e812500de041a092c88107d61f4c05d913d22ba017c45c838b1169041e0838abd1142258c15a865b063213ec11883991c2e1c9a06fc07b063213ec06f806f200e25aa06fc0bf00f6047408381250ff6037c3fa4125817e02ec05b807b0a321a8c08e810705d6150c29e838506f6467c2f98125026204bc7768eb903e63f3a092c12501be0dec4504125801e002c464837b05f1041e194832b065a0cc408390ad0ff5041e07387d30706220205fc13900f6041c092812f02660504194832b1012191405f82b0828301ec4118519016e1a94191807b025a04cc8cf88270bda0fb411c880905b61ffa092c07b024a04e441580df104d04e608d807a824b0cbc198882a822b0b244724107823a1f22077c11b1019036647480e7115102be098813312ce03e4470407b826204cc03d80d9015e03bc40f80f901ce237445f806f12b503be044895a81cf1914097813306fe031c15840af80f600248cf80af0a6a18542ea40d9816e23fc098812d01ce204408080d90bd1039e05b80e711e501ee05b807b012203bc0808106815f151c29a80ae820f2044003890680f703bc03d8107022a02dc0928139094a1f2209cc45f104d049608b80ef024a212c04487f4824b023c0484115801e434c29480b70d3d041e0778091020e04060788adf09360402083c82b016e242c044896a8203023c81e407b816e04c409983290612040448588e900f60cbc464876510550406098813306520c2405b8101119a0d0c1a38349115a22241bd8810820304c4099832906120cec19e833706622214406837b115103be05b88ff12be040405b80ef11fd040619e83370662207c45f898311b903be4978d9f12b502be31680af0e7d039e021890681b3150c29a85d08187055413440b9812e000a03bc131025e01da05bc003026204cc06c83270a8604b429a8091016e02e40618e4f039a174c17740b7801a04c409983090a8e150c096800f025e14d405b8249110a039c1d086a702b222a4141828481cf04c409785a91edd03660488003073e0c9c06c40918006150c098812d0a6a024206cc003026204b40998e6d1e7a3b6c1108267038a0e6c1d640b7826204cc1848003025a04bc79a8ec51d32393c0f780b7026e22141228838818702e4001831b026204cc184812d05ee1a9c1d08f6e8173000c18d8131025a04cc7628e2d04ce3b2c1d0859c816f04b4099919280ef47cc03b821a81370e7c2f340918bb2025a042c0b9001b0214048800d075e147491292310936457404d40858186024491880b70109030e0018091075e147491284c501861f843f2830f25b21dca061c091244a126c00180c30ee636fc08c800d22ba49d440c40c381224894262849b001a0464061915d102d030e048922509360034187915d103102de04892250936141c2a08545043a41ac33486ce8123003405b897f0a6615042ec800301860e1c00683b30a920ec46c2869f01220ff411591ed064a3c22061c0c301b223da061c0b701b248b406140d98a6615042e880b70a8a18946c28fcd0d360a9a061c90911fa23bc0618904816f36142a085490a66174c05b869d012206fc00185450c4a00341d983b123da050c71a40b78a8a14cc17a409b810a) (ReplayFast.packedGroup 6 0x2aea056cd1b0a7632c2011c0ad004612743524023817641ac00580230d3902b6056802b14f902b6056838700121a92056c387093a1a8a054c1171511029e193801a81370d1404d80272386346204dca95023233da04bca2b02322622048c1430a5e1142043c0fd0c3902167bd8e6503a63c12006c00d12a101ee00690b080e300341b2406d801a2522031c00d036d0186006807080af00340624053801a430a026c00d137d011e0068980807f00348754023801a008a009c00d002500e60158003007243e41de800f007e01340298a0719fe161c2eb85c7008e33b422b897f00ae092c03090ff1f723e2c7d78f2507ae07446e28d291d0101860018fc1206603ba02bccff0006167c58482d5046a3d741d08f1a808f01340298cff007201b400780030b8e175c0238a990a1e00fc2c3802b140e117487c83c500c2082c5ec8c2506c6021c2cf86291f81014e01f8039009a003c036802b0006171c261865900a6114c50240538cb218d494b80a8809b003c01f804d076e000c2e4803921f20ef400185d7064e3dd2026c00f007e112c00185c9008e00e40268d17154a175c32c80531a0a115c1938f7a80a7112c00185c905f60f1408280630b1630d45f28b1505ae4ae2026c00f007e011c01c8519009a010c553404d8b0e112c00185c9008e00e428c86350086196431082fb0bba178454d84d914a500fe02390f90072146401f8cd500da010c542403f801e43e40158003009a27bc66285c7007d0136007804721f200ac00185c9009a25d401f8a8c809b14640218003001e172487c802b13f2338c01fc65908a5003e02390f90a32003c5448cdf00863302007c03f007243e41de850500a633ec21e8d130006175c02685cd001e1cec10a4053807e011c87c80390a3200ac00187f700a61174261807b087a33f45018a950c6a02cc02b85a7099101ee00185190072011c029803f0056130c03d8cfd140618d4076407b881210541db85cd21e5014e029806c808f12d41af8101200648d484190f9007200ac2eb8091016e0c3409d8143130a14b458d403f808e00fc02bc3270005014e0218aa306ea2aba023d0f90a32332c66f8cc108b2010c544403f807243e41de802b008e00fc22b8d031a162c2c5058ce91a120edc02e80571e9500fe023803921f20ef40158003207a126c2eb804d007e457486984291a06282c04f8256807f000c01c90f9077a175c02685190056134c029824b00ba0e8c194803f00da33f4219805781a60c1201fc0430b9a2a8c01f8aae80a7056c5824047a1f205942cf8039077a000c2eb804d0b1a011c2118f80809b33ec68983b70b9a3dd2023c5d70b1a3e042618421078100fe27f8756805700fc16e802a807f00fc0298102807f014c0668003001637a401f802b05660b6456a83eb09660c9c2d784ff08661edc3d98add20ca1d743b5800908da19342c083b50b06161c89a8ad1087617aa01fc00d0016000c026803f099643e45af80230056167c2d085d7074204ec077403f80a6002c6f4803f008e015c001404d80a6002c6f4803f008e000c026805796220aec19385c70385013600184cb21f22d7c015859f0bae0e8409d8aeb01dd011e006800b16322c4c004802309662c849638a30807f014c28c803f070e15fa01fc00309720aec31c83270b8e13ec6b6402b801a026c053800b002600fc1d183ab0582132c03d80030d3a0dac0dd85d70056025a01fc09b015a0b0424c84950926011c02680bd00f603340018249049606ec09d82fd0bae18a4040808f077a021402b84a11f0237847bc803f1b51026e0058de9013501ee52b807b01371cdc09d86290401021606b916a80f7003400580cf01d6175c125813b014e0bc400180fd002611bc16084950616179c04d81dc80ef0c9c327402b801a050c2b585610ace14c4297812d010a37a4067800300ee032c06e80e3013e3fcc09d824b00f606ac0a980eb23de00ac049843b0c9e03ac00180df03c20c7c15240df8006037c79281c71dd1037e1e08e4d07f50376028813a819f0034265903d0582023486e40cb828614bc2288693037d01de03b809d849604ea03bc3a307561a3434e90f908fa01dc2fb8217013a14b409e8051035502762f8852f027a014451440778756101434e405780ae39ec0e58ee280af075c0e78e3280a7003404e800b00ae014c1248165019a000c040808f0276006c1d0839f07c6038c6f4855f014e1a1c3558ff3082e167c24b80770066032c1558ae31fd6086409b916b1afa39946e6803f1cc5032e0ae852d0a7218ac2db409d82ca04ec029808f0016157c00680530102032c04e800b00ae0594001813706360d9406785a100ee0e6c1d08db30212374a03bc053011e212c02b824901c601dc07e839f093e1a72067c56918b6162c64040cb82ca167c029800b011e157a04ec05304920594001809d019604ec73f40cb826a075c77382a31f85027602b80530492059400183a1027602740e581d7019605fc6d082a31d99032e6e082a31b210276006800b00a60e7c02b83a101c6276c0b2813b0312023c179846f010209246c08e591cde373c73b8109085e455c26383bd01fa0c2c73a8e3307ae07d42184077894e01dc0c081831b4501de83f8e5e80af022c029c00d02ca032c03b8c7f0b3e014c87c8057205a037c00582d903824b147e98d610d3a)) (q (ReplayFast.packedGroup 6 0x79c2ba409d82e201f2013c02700ba43e42424027804e017602e8f8c804f3dec0408027013a3e0478486071f1243e423e8d410171009e7c680c321f200ac05680270197046c08e8023001d030e7ba80811f1a00ac7bd80fb018602b41388075017a008c08d8c9b079237a411b40c38bb620f205fcf8902ca3dec7c08ae107b615c42a981770b1e3aac3c181910d6e05bc7a640b182063daa04dc08d1ef5025e0cd804480373e0400d80859ff63dd203fc3cf07b20efc7ba407780560eaa034c1171539018e0958557177e08a45764053872e0532024c049074d010e694808b01f60c3404680530085017601586a48087000c04280b901f61d5405683fb1f1a01743988213074e38fc1c68c9914f60314021855f13d50176065810680a7022c0018d29017e00ac35290f91fcd00e60f481090722293a019c10914f900ae024807700be175c001802b073a114429785bb0b7a04f4029402b80be175c03b803301f602bc02483a30276000c02f8e3f00c6043c046808500fe00ac172828100ba0fcc04b80391c8e3c241358ef2807300ac01c8003070e01a40e88de3021207a405880c3000a110404d40c38d7e1aec36a86f50242113409b824080d3018c1c38e691ba2394408481e905da0d4c39086c10dae0484058843f000b01a4002806a816300ac01c8003070e28ac11a809a812f00ac01c8387012e183404d40978006017c71f80dd1a5a018c01c8e410822025c71e8e391b960bb40848a69144a041204bc1d71bb6042409b8a2a80bb000c02f8085005600e41c380ef012e026c11a86090162391c108816d1d290126019805f0bae03ec061805d00920132061c07701d601dc02f83a30bae11442de85bb00a6000a019c0770066018c061839d021e039408880390d39043e0e4902281cb03942eb803300be000c06e8d2d00c6021c2ad826c81cb01dc01980c3073a018c81a81c08187017c2eb803300ee0e8c22885bb0b7a000c02f805381ba34b40318087018500ce09d810f00ee017c2eb80fb00ba062c7fd8143206614bc0df80e5231e014c05582730065043e03b80eb80be02441d140778006017c2eb80b9206601da06bcf091f0218147c4409d8c12183c7844063813a043c30f805f0006052c69680dd2026045404c81f9235603f4569830714de421414a806301ae044c07583cb1b2d0456087861f2026165c07f410f8bae043a089d01301fe026494a41118cc6270a087c05f000602fe08780bf03ae074c785410f9376000a062c44d0189010600f83d9002e006c020822d024e1aca083cf271e1a392c0eb80028207084c39840bd801e02b405e811d14f903ee09681310171035e2e084f2812b06346904085810a035c0ea81d11cf100a60148095211500a61bc908b0052044a07cc29105260892061c0c3035903de191831d1889039e2dc85ad0171037e15f92de812f09f4241844d012d02762eb80b900bf017c1cf83a101cd017e04e8249073e0e8402f81bb0cc626dc28a80f5088606fc24f907101fa080202fc08f073e00e4125809d0742022c040802b00060e1c2eb854d0226037c07b810301f20424292805f020e113451781b3063e03ea083ca2b12ee0b5454b4033892e126c019410581ea282427940f781ee100a07ccdd907ca075c07c410387be040c0e781d71c61040e77081cb1cf103ee213817f1cd103e62e58dd880731a6c01c405780ae434a07bc0f7039e072c73840f79c5e075c76e40f38b0a36b405c40b784560c5c0d880b681e305cc088401b802e006a075c2972359039e01c884681c71c5c18283890b29037e23380df1c56075c76740df8396073c72d40dd81ba34ac69b81d51a61037606e81d103ae34fa06ecd4f03a634ea06bcf1703ae390a067c42b0815032e06586070c1a3f2a065cfbb0c023ef2063c449087e2a0a062c44b1919029605282e0817b02b408c800e81630a3c113860b0bc9006e2a883d902ed003e0018f41016225f40078a21017a27a4062838106f226e413f89d90362006c0dd81011d79006e05e8f410d4a006a062c0bd13d23d04058897d001e28846c7829b07d627642eb83ef06563daa05ec0b112fa003c51083870cea0d12058c0b109ce27a2058c0bd0162276205ec387001e288453b8344816302c41f5918d143d02c61c383450006003c510869b0dde276418f8677074a0b5c314813b1f4a2632007c00f13d213a405889d9001e27a44c183eb21a20cdc4dc834d0f8e1cbc15a8323073208ac00140b1801e27a407880bd021e02c406383eb0c7a36543e0906f1fc502f650180bd001e27a4198865d00ea282c2168073137102f633c80b2801f19e40078519070e0d12013cc9b004e32da059c00f015a1a7c05e80b3000e14fc55740bd996e127429f84de816702cc003849d0a7e25f2059c63521b6001c059853f151229f454a82d324e102ce8d98aa3129a00fc3aa400f801e02b60568387084a33da056c00319620314059837b015902ce0598aa9015a02f48688c7a817b02cc55483eb015a32c44ab8317157a346c03d8d9519ee34343df84fd1b7e0fec33940b3817a32c2056ccb1016602b44c180c4815b32c405680c5955202f60448d18815b32c41928be907d60ccc2d982b5015a133c059ccb118f60c5c5f4832d0b6602cc1cc82c91a3102de0dd8ebc816732c463d8be90e4a1c9c3878dbf09aa) (ReplayFast.packedGroup 6 0x44c03085db0871005600f8001000a3d340458dab1cd200540478f7b004e378c00e817f24061acc35d81d9002e3b5c02d806700ca107c0848f8904123daa00bc001000a3d340458dab1cd200540138de3003a05fc90186b32082080c0fe8f8903f63aaa002c0011cd2023c7bd80271bc6005c01081d900460094755801b1dae080c0ff8f891ed6107c0fd81090dd61b04002401b8002022c6d580170046009475581d90036009c6f1801d011e3dec02d802d1ed608242328f88805b016c00a801d0212019435e86a90d6a052401e8281019a0b7a012c001004e378c0458dab011e3dec09781fd047a081c76b8f6b1f12042420f81b905de03e4376843700f228b2011c001002e006c0478f7b011636ac0138de31a9e35440b581831d563e040fe823d040e15ec76b8f8903720bac17780f904b600bc2b282e6804339a400b801f80360934000401b8002017c7c640178002022c6d58015004e378c00e808f1ef6059412381a1017e06443988f811d563b5c2b983db0e364062000cf0900023e2400d801f02ca009475580171cd202e40108dab0352005403e83cf0a2206fa010c01f00023e2478480210045005e00f8165004a005c7554025803e00940c58077003e00940c580330036009c6f18f0900023e240f68045177d00960128dab003e059400d80271bc63c240008f891cd202e400a802d1f0202d42a98f7500b20f3c14383be805b00cc012801f004e00b2019c0271bc600946d5801f00363c240008f8903da353c6a880d71f1a063c0ca80b91e9a00ac02280d5135e448c8a24025803e00040cb80d700450086303809a803f006c7848f8d0056018c001401b80023e2478480fb004e378c00d8e69017200843038f7b1f1a02340158dab02f6007c0128eab041a3dac1c88109008e289a012c01f003639a40008f891e1200843038f7b011a36ac00a817b01ae01f41e7859e803f006c73480010042035c7c48f090c0e3dec0468dab002a05ec01380b9004a3aac11181a500fa007c1e780cd0a2213840e040259cd205440ca8f4d22d60f7413a91ab1c21008600d80270042008c012802d812639a40118dab002a009c6f1801d02ca02e478480011f1207b46a78d5100a63d340ca8eab04aa007c08e80d1015a02cc708845701e60102012c01b0042008c05c8f0901f6009c6f181a909c608347b5801301820124019402380023e2407d80271bc60144046806d001e3dec7c680c1083e00ac05e84a900d23292010c01b1cd200047c48f09004e378c0108f8102fa008c7bd841f16160fc421b843515f2125c2728b050892144c05640239cd2154c784817d00023e240138de3011a36ac00a80b51eea05e402c4021803639a40138de31e1200047c481ed1a9e354401080231b56007400a802500a63d341fa859f079e0fa404e8f8d1d5600ac05240259f12009c6f18f7b083e2c2c1f8816115f1008e7c6802b15da032c0214021803602e47348f09004e378c0b3817b1d5636ac1068d231ed60dec7c6802b0065006e78480231d56005c0b881731b5634a47c04017804e378c0108f0900023e240fd86eb0d6e006c30380d7205a3dec0ce819f1e9a36ac0258f75002e480a00dc0271bc600047c481fb20821bd478481ed048204ec04b801b08e2011200dc01b1b55008e0008f891e12009c6f184731f02035c0168165030e06146d58f4d011a3dec7c6841f0056008c30b83f1194a08cc0014023804a009c6f18d4f1aa2008c07080db021237c414c8f6a805b000423980d71f02009c6f18f091f1200b401a8dab016a40c47ba4035811a06347bd8af9027e0f547ba402d800211cc06b8f811f123c240138de307e200b409f8b0b1eea107c05a8f7b011a36aa016c3cf0002035c7c080271bc63c247c481ed00aa062c0a88dab1e9a0fac01682bf058a2784120402d85d2149c15e870c80030004755802d08e63e0401680011d5615f478480271bc600d4046809509223dec7c6837b042e183c0158f6b00670e440194035805a00047558211004e378c76b805b1e12077c07d8dab003a061c01a82171ed6011c1c8810900ca1afc36a8f8d0056289c0c58f4d01aa047a01acf09005a000475582111dae36ac0138093006a03ec6f185f71f1a00ac3468f6b008e00e201ac187004e378c00e805b03be107422a806720621af47ba86b5002e0a82016c0011d56084405c400180023c24016817102ce36ac6948e68805b000478480271bc600b46d58d290172039c0e08731011a43441098f7b1f1a3dac0158391021229f4513805514e6113c021402d800215dc0138de30042353c6a880350126012c7ba8017005a00f406a80d11e9a384423880b901ce1cc406780410be213ac02e40418222021a016c001004e15dc6f18f0903ca008435986bb0e32414405c80e703821cc417582131ed60e44084835900d619e420e85f08003009c6f18f0903ca00847c084a30dd61b040418ed700b6019c20e81730ae607c405c90410dea1adc3729037005a3dac058808d1b563e343468041047604a408b85a3000217c4296807e808302346d58f091f0205cc020808481633c240138de31ef63e34078860f01961a3405940839f023c2404183910161020e2dc80271bc6128c374871f0daa079439881c11f1a084c175802b1ed604241ac86790242146435140278106009a00fc171003e))) (q (q (ReplayFast.packedGroup 5 0x19f4161863d19862f2c240801680370054646801f00362a1a00fc02318ae007c0118c57004a260c6094025802a3374646833719ba00940138cda804b005466d802318ae32340158a8706e21a048568c130e6633441948024804700540168023150d00b600a8c8d005a304c0378cda805b00b46c78cdc805b336c00a8919191a00ac543807b11ea148a015c0150047323400dc08919b5004600d8011150e13ec0118a59057e18e401586f08047004400d8a8700462a140168a67005607aa016c0150022006c543802108f22a32015c0c71501008e008801b150e008c08e8974804720546f44021902a00ec542811d1bd225d2008c01b002e0084011801119ba009c19483370eca304a013c45f13e9004601080170036008c008811d13f5008e00a86a10d0242b4194802306e200ac013810b209e3172015ccd119ba315c18c821e804742b419486810046304c668802581be3372011d0ad06521a040118025004f004466b40258c720afc856832925be1d4421f8704804730640858c108043006c00b80210d02153c3998023004a30445fa8c0d087e07aa012c2bf0c7201bc2cc8c508047315c609836919a1008600d80211b1e304c08e89c08043007c0378c57023a273a00fc015099d006e00a801b003a007c00b82d3150a0084546849d0fee009452c802309fe0dcc8c083230146093c8ef402589fe18e40764023829e299a010c5a50bbe2a2200fc015003e1a7c29f401fa1a6027c6c7801f182222c484780291b6a08145fa401fa1a6027c16991e3122a00a40378c54803b005424e87f713e625d4869809f01c6423c4fd85911b1e1e7436889c08037006c1918a81028a000c2e680008037434c055800b0019005e00a8c891222005c6648ccd003a333c00d8a8300ae363c1bc8c0f00de314a00ec015002e332424e89f11912007408b8a82803b005433c8c89002e332434f8ccd21a6027c8d980e3198d006e00a8c89002e332424e811713e1005e00a801b18a6322400b8a831222333403d8983198e43446078bc3057e0ccc96f8489199d006e00b8a83199a12e400a8911191201ec6638cbb06fa49943d98ccf0ed6363c3688c0e802f005408d8c88802b005c2eb802b0006005400d80910061006e01583a6802b007400a801b1cd9005600a8666803b3c3400a8f268037074c000401780be029c001401583aa00da009c0fd1fc1001608683030379000600090331f1500060138001011639a40028f4d1f1600541ee82750016005c30f8e1101d23f4c04c80c90025005e0058001011636ac0028f4d01aa003c00a8e69011e3dec0138f8b07ba09d430f8e111fa603f404c8013009e) (ReplayFast.packedGroup 4 0x6c0088ce1003e1224544401f800e007c003801b00223384004800f02c602a200ec101016e000a00dc003000e0c942e385d70001005e00f80068023005400886790d3e46cc00d85050d06001c08b8017124200fc5454017802246cc29f80168037005424e800713f2022400e4017804203d4008850501fe027c003808901c62a12008c021000e006c00880168043005433c80250d3e14fc00a80250a32127413c86790d3e46cc00380211516299c5409265150900960038011004a001c18c8c5a804b001c008801b19be316c19882ff1985008608b8007802a3244010800714e5008600a88ed004201ec6454021802a32440128c930c6a008400d8027005213044ef4027802a321c01080268053005485683290042006c27b8635097216d428d8c450eea0dc43b581a31809009600a8021190e0094013c0c5191d00966c78015190e23b403d8c8b1922301431c8021003639342d8809f0566034c230914513bd008600a849d13be321c0108a7302463242010c015192200846498015093a277c47680570652117a010c015093a277c869850511da363c0148c0505c6311405080f70571005e08d80171515004600d811b004a008405d915d0021009600d811b023a1f7c4ba807b007627ca011c11d0035007e08d801a802f04744c189f9182e)) (q (ReplayFast.packedGroup 2 0x3cc05c800503760c04009400f802a1272004c0150799001e00b8011003e006c0038c591512337c01083eb0656007400780090d020e0c66988f500322f2200ec0070036007c62c80171512004455e8bc9003a008a010c011002e006c6c78a88802f005400d8007002e127408b800e8023004400d8ce0803f) (q (ReplayFast.packedGroup 1 0xfec292811b00110016801800b015e01c4039800d010201d4186803f009a000c002905305460362002c0050ada41441ff8007064e0a7a002c4690a2e) (ReplayFast.packedGroup 0 0x60c9c2eb80010006001400383ef0a4a045c0044007801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30086 : (runProg 6 (evenMask 217) (s30086,get4 s30086 0) p30086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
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
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6681 := (m.poolC false [51, 57] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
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
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h58 h62 h64 h70 h72 h78 h90 h94 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4194 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1177,(R Z5031 u102 102),Z1177,Z1177⟩,⟨Z1887,(R Z5660 u124 124),Z1887,Z1887⟩,⟨Z2844,(R Z7239 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),Z4374,(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1360,(R Z5277 u102 102),Z1360,Z1360⟩,⟨(R u43 Z2212 43),(R (R Z5747 u120 120) u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3236 u64 64),(R Z7484 u58 58),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z724,Z4572,Z724,Z724⟩,⟨Z1503,(R Z5391 u102 102),Z1503,Z1503⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5838,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3566,(R Z7652 u94 94),Z3566,Z3566⟩⟩,⟨⟨Z1004,Z4936,Z1004,Z1004⟩,⟨Z1618,(R (R (R Z5485 u86 86) u102 102) u124 124),Z1618,Z1618⟩,⟨(R u113 Z2617 113),Z6788,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3795,(R Z7787 u94 94),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4236,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1198,(R Z5053 u120 120),Z1198,Z1198⟩,⟨Z2017,(R (R Z5683 u102 102) u120 120),Z2017,Z2017⟩,⟨(R u113 Z2934 113),Z7399,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4410 u124 124),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1395,Z5298,Z1395,Z1395⟩,⟨(R u107 Z2234 107),Z5768,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7522 u94 94),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z4610 u124 124),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u26 Z1530 26),(R Z5414 u120 120),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R Z2484 u80 80),Z5972,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3611,(R Z7681 u64 64),Z3611,Z3611⟩⟩,⟨⟨Z1033,(R Z4960 u86 86),Z1033,Z1033⟩,⟨Z1669,(R (R Z5507 u86 86) u124 124),Z1669,Z1669⟩,⟨(R (R Z2680 u120 120) u124 124),Z6844,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,⟨Z3861,(R Z7814 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4288,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1226 u8 8),(R (R Z5214 u86 86) u102 102),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2052,(R Z5704 u120 120),Z2052,Z2052⟩,⟨(R u107 Z3037 107),Z7427,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4496,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1421,(R Z5321 u86 86),Z1421,Z1421⟩,⟨(R u43 Z2252 43),(R (R Z5792 u102 102) u120 120),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3388,(R Z7576 u58 58),Z3388,Z3388⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),(R Z4660 u120 120),(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨Z1584,(R Z5447 u86 86),Z1584,Z1584⟩,⟨(R u113 Z2516 113),Z6480,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3672,(R Z7710 u58 58),Z3672,Z3672⟩⟩,⟨⟨(R (R Z1093 u69 69) u86 86),Z4993,(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R Z1781 u66 66),(R Z5551 u102 102),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R u62 Z2742 62),Z6874,(R u62 Z2742 62),(R u62 Z2742 62)⟩,⟨Z3883,(R Z7844 u58 58),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z315,(R Z4334 u86 86),Z315,Z315⟩,⟨(R Z1305 u90 90),(R Z5254 u120 120),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5726 u102 102),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u109 Z3145 109),(R Z7453 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z611,(R Z4538 u120 120),Z611,Z611⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5365 u102 102),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2311 45),(R Z5813 u120 120),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3496,Z7619,Z3496,Z3496⟩⟩,⟨⟨Z986,Z4708,Z986,Z986⟩,⟨Z1602,(R Z5466 u86 86),Z1602,Z1602⟩,⟨(R u113 Z2552 113),Z6677,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3716,(R Z7762 u64 64),Z3716,Z3716⟩⟩,⟨⟨Z1152,(R Z5013 u102 102),Z1152,Z1152⟩,⟨Z1862,Z5571,Z1862,Z1862⟩,⟨Z2796,(R Z7140 u94 94),Z2796,Z2796⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4206,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1183,Z5036,Z1183,Z1183⟩,⟨(R u45 Z1892 45),Z5667,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2852,Z7253,Z2852,Z2852⟩⟩,⟨⟨(R u72 Z389 72),Z4382,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1382,(R Z5281 u120 120),Z1382,Z1382⟩,⟨(R u43 Z2217 43),Z5754,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3241,Z7493,Z3241,Z3241⟩⟩,⟨⟨(R u16 Z732 16),(R Z4580 u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1513 u94 94),(R Z5396 u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5847 u120 120) u124 124),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3574,(R Z7656 u94 94),Z3574,Z3574⟩⟩,⟨⟨Z1009,(R Z4944 u102 102),Z1009,Z1009⟩,⟨Z1626,(R (R Z5490 u86 86) u120 120),Z1626,Z1626⟩,⟨Z2646,Z6801,Z2646,Z2646⟩,⟨Z3823,(R Z7791 u94 94),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4244 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1202,Z5199,Z1202,Z1202⟩,⟨Z2023,Z5688,Z2023,Z2023⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7410 u64 64),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z489,Z4470,Z489,Z489⟩,⟨Z1408,(R Z5303 u120 120),Z1408,Z1408⟩,⟨(R u107 Z2240 107),Z5774,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3322,(R Z7531 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4624 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1572,(R Z5422 u86 86),Z1572,Z1572⟩,⟨(R u49 Z2495 49),Z6012,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3616,(R (R Z7687 u58 58) u64 64),Z3616,Z3616⟩⟩,⟨⟨Z1038,(R Z4965 u86 86),Z1038,Z1038⟩,⟨(R Z1676 u80 80),Z5525,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2688 49),(R Z6851 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3866,(R Z7821 u58 58),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4300 u120 120),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u72 Z1235 72),(R (R Z5218 u86 86) u120 120),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2060,Z5711,Z2060,Z2060⟩,⟨(R Z3047 u124 124),(R Z7432 u58 58),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u107 Z558 107),Z4510,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1426 26),(R Z5326 u86 86),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2273 107),Z5797,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3460,Z7584,Z3460,Z3460⟩⟩,⟨⟨Z957,Z4674,Z957,Z957⟩,⟨Z1588,(R (R Z5451 u86 86) u124 124),Z1588,Z1588⟩,⟨(R u113 Z2520 113),(R Z6561 u58 58),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3680,(R Z7733 u94 94),Z3680,Z3680⟩⟩,⟨⟨Z1099,(R Z4998 u120 120),Z1099,Z1099⟩,⟨(R u107 Z1819 107),(R Z5555 u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2750,Z7069,Z2750,Z2750⟩,⟨Z4054,(R Z7849 u58 58),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z4342 u86 86),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u26 Z1310 26),(R Z5260 u102 102),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5731 u102 102),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3153 u126 126),(R Z7457 u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z616 u80 80),Z4550,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5370 u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2317 109),(R (R Z5819 u102 102) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3503,(R Z7628 u58 58),Z3503,Z3503⟩⟩,⟨⟨Z991,(R Z4720 u120 120),Z991,Z991⟩,⟨Z1606,(R (R Z5470 u86 86) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2556 113),(R Z6694 u58 58),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3733,(R (R Z7768 u58 58) u64 64),Z3733,Z3733⟩⟩,⟨⟨Z1156,(R Z5017 u120 120),Z1156,Z1156⟩,⟨Z1869,(R Z5577 u120 120),Z1869,Z1869⟩,⟨Z2807,Z7163,Z2807,Z2807⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4214,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1187,Z5042,Z1187,Z1187⟩,⟨Z1955,Z5674,Z1955,Z1955⟩,⟨(R Z2861 u64 64),(R Z7261 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 Z398 72),(R Z4392 u102 102),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1387,(R Z5286 u102 102),Z1387,Z1387⟩,⟨(R u43 Z2225 43),(R Z5758 u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3258,Z7506,Z3258,Z3258⟩⟩,⟨⟨(R Z773 u80 80),Z4594,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1517 u94 94),Z5403,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5856,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3591,(R Z7665 u58 58),Z3591,Z3591⟩⟩,⟨⟨Z1020,Z4951,Z1020,Z1020⟩,⟨(R u16 Z1633 16),(R (R Z5495 u86 86) u120 120),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2653,Z6813,Z2653,Z2653⟩,⟨Z3829,(R (R (R Z7796 u58 58) u64 64) u94 94),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4256 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1210,(R Z5204 u120 120),Z1210,Z1210⟩,⟨Z2043,Z5693,Z2043,Z2043⟩,⟨Z2999,Z7417,Z2999,Z2999⟩⟩,⟨⟨Z512,Z4478,Z512,Z512⟩,⟨Z1412,(R Z5311 u124 124),Z1412,Z1412⟩,⟨(R u43 Z2244 43),(R Z5779 u120 120),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3339,Z7552,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4632 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1576,(R Z5426 u86 86),Z1576,Z1576⟩,⟨(R u113 Z2508 113),(R Z6314 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3620,(R Z7695 u58 58),Z3620,Z3620⟩⟩,⟨⟨Z1044,Z4970,Z1044,Z1044⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5529 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2713 113),Z6857,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3875,(R (R Z7832 u58 58) u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4314 u86 86),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u26 Z1255 26),Z5226,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z2072 u8 8),(R Z5717 u102 102),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z3076 u58 58),Z7440,(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u16 Z576 16),Z4518,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1431,Z5354,Z1431,Z1431⟩,⟨(R u45 Z2298 45),Z5802,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3467,(R Z7597 u94 94),Z3467,Z3467⟩⟩,⟨⟨Z967,(R Z4682 u124 124),Z967,Z967⟩,⟨Z1592,(R Z5457 u86 86),Z1592,Z1592⟩,⟨(R u49 Z2525 49),(R Z6588 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3686,(R (R Z7740 u64 64) u94 94),Z3686,Z3686⟩⟩,⟨⟨Z1106,(R Z5004 u102 102),Z1106,Z1106⟩,⟨Z1838,(R Z5560 u102 102),Z1838,Z1838⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z7078,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩,Z4068⟩⟩,⟨⟨⟨(R u72 Z333 72),(R Z4350 u86 86),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u26 Z1318 26),(R Z5265 u124 124),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2178 u58 58),Z5737,(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R (R u62 (R Z3181 u58 58) 62) u64 64),Z7464,(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4557 u102 102),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1469,(R Z5382 u102 102),Z1469,Z1469⟩,⟨(R u109 Z2327 109),(R (R Z5824 u102 102) u120 120),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3521,Z7635,Z3521,Z3521⟩⟩,⟨⟨Z995,Z4925,Z995,Z995⟩,⟨Z1610,(R Z5476 u86 86),Z1610,Z1610⟩,⟨(R u49 Z2576 49),(R (R Z6712 u58 58) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3758,(R Z7776 u94 94),Z3758,Z3758⟩⟩,⟨⟨Z1160,Z5022,Z1160,Z1160⟩,⟨Z1877,(R Z5583 u120 120),Z1877,Z1877⟩,⟨(R Z2834 u120 120),(R (R Z7172 u58 58) u64 64),(R Z2834 u120 120),(R Z2834 u120 120)⟩,(R Z4108 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4224 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1193,(R Z5047 u120 120),Z1193,Z1193⟩,⟨(R Z1968 u6 6),Z5679,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R Z2916 u58 58),Z7283,(R Z2916 u58 58),(R Z2916 u58 58)⟩⟩,⟨⟨(R u65 Z440 65),Z4402,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1391,(R Z5291 u102 102),Z1391,Z1391⟩,⟨(R u107 Z2229 107),(R Z5763 u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3263,(R Z7513 u94 94),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z784 16),Z4602,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u62 Z1523 62),(R Z5408 u120 120),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨Z2435,(R (R Z5863 u120 120) u124 124),Z2435,Z2435⟩,⟨Z3606,Z7675,Z3606,Z3606⟩⟩,⟨⟨Z1028,(R Z4956 u86 86),Z1028,Z1028⟩,⟨(R Z1647 u64 64),(R (R Z5500 u86 86) u124 124),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6827 u58 58),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,⟨Z3854,(R Z7810 u58 58),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z156,Z4270,Z156,Z156⟩,⟨Z1219,(R Z5210 u86 86),Z1219,Z1219⟩,⟨Z2048,(R Z5698 u120 120),Z2048,Z2048⟩,⟨(R u43 Z3009 43),Z7423,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z542 107),Z4486,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1416 26),(R Z5317 u86 86),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2248 43),(R Z5785 u120 120),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3359,(R (R Z7566 u58 58) u64 64),Z3359,Z3359⟩⟩,⟨⟨Z906,(R Z4648 u102 102),Z906,Z906⟩,⟨Z1580,(R Z5443 u86 86),Z1580,Z1580⟩,⟨(R u113 Z2512 113),Z6336,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3654,(R Z7702 u94 94),Z3654,Z3654⟩⟩,⟨⟨Z1068,(R Z4975 u120 120),Z1068,Z1068⟩,⟨Z1754,Z5536,Z1754,Z1754⟩,⟨(R u113 Z2720 113),Z6870,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3879,(R Z7838 u58 58),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4326 u86 86),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1296,Z5249,Z1296,Z1296⟩,⟨(R u72 Z2093 72),(R Z5721 u120 120),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7448,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z594,Z4530,Z594,Z594⟩,⟨Z1445,(R Z5359 u120 120),Z1445,Z1445⟩,⟨(R u45 Z2306 45),(R Z5807 u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3488,(R (R Z7603 u58 58) u94 94),Z3488,Z3488⟩⟩,⟨⟨Z982,(R Z4696 u120 120),Z982,Z982⟩,⟨Z1596,(R (R Z5461 u86 86) u124 124),Z1596,Z1596⟩,⟨(R u49 Z2532 49),(R (R Z6600 u64 64) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3710,(R Z7752 u58 58),Z3710,Z3710⟩⟩,⟨⟨Z1148,(R Z5008 u120 120),Z1148,Z1148⟩,⟨Z1853,(R Z5565 u102 102),Z1853,Z1853⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),Z7103,(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩,Z4080⟩⟩,⟨⟨⟨Z343,(R (R Z4358 u86 86) u124 124),Z343,Z343⟩,⟨(R (R u26 Z1329 26) u58 58),Z5271,(R (R u26 Z1329 26) u58 58),(R (R u26 Z1329 26) u58 58)⟩,⟨Z2203,Z5742,Z2203,Z2203⟩,⟨Z3211,Z7475,Z3211,Z3211⟩⟩,⟨⟨(R u109 Z660 109),Z4564,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1487,(R Z5386 u120 120),Z1487,Z1487⟩,⟨(R u45 Z2331 45),(R Z5831 u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3547,Z7644,Z3547,Z3547⟩⟩,⟨⟨Z1000,Z4931,Z1000,Z1000⟩,⟨Z1614,(R (R Z5481 u86 86) u102 102),Z1614,Z1614⟩,⟨(R u113 Z2604 113),Z6779,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3762,(R Z7782 u94 94),Z3762,Z3762⟩⟩,⟨⟨Z1166,(R Z5026 u124 124),Z1166,Z1166⟩,⟨Z1883,Z5656,Z1883,Z1883⟩,⟨(R Z2838 u120 120),(R Z7200 u58 58),(R Z2838 u120 120),(R Z2838 u120 120)⟩,(R Z4112 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4196 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1178,(R (R Z5032 u102 102) u120 120),Z1178,Z1178⟩,⟨Z1888,Z5662,Z1888,Z1888⟩,⟨Z2846,(R Z7246 u58 58),Z2846,Z2846⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z4376,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1361,Z5278,Z1361,Z1361⟩,⟨(R u43 Z2213 43),(R Z5749 u120 120),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3237,(R Z7485 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z726 16),(R Z4574 u120 120),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1506,(R Z5392 u102 102),Z1506,Z1506⟩,⟨(R u109 Z2356 109),(R Z5839 u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3569,(R Z7653 u94 94),Z3569,Z3569⟩⟩,⟨⟨Z1005,(R Z4937 u86 86),Z1005,Z1005⟩,⟨Z1619,(R (R Z5487 u86 86) u102 102),Z1619,Z1619⟩,⟨Z2628,(R Z6792 u64 64),Z2628,Z2628⟩,⟨Z3799,(R Z7788 u94 94),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4238 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1199,(R Z5055 u124 124),Z1199,Z1199⟩,⟨Z2018,(R (R Z5684 u102 102) u124 124),Z2018,Z2018⟩,⟨(R u113 Z2937 113),Z7401,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4412 u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1401,(R Z5299 u120 120),Z1401,Z1401⟩,⟨(R u107 Z2236 107),Z5769,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7523,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R Z4612 u124 124),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z5416 u124 124),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R Z2485 u80 80),Z5992,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3613,Z7682,Z3613,Z3613⟩⟩,⟨⟨Z1035,(R Z4961 u86 86),Z1035,Z1035⟩,⟨(R (R Z1672 u80 80) u94 94),Z5521,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2681,(R Z6847 u64 64),Z2681,Z2681⟩,⟨Z3862,(R Z7816 u64 64),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4290,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1227 u8 8),(R Z5215 u86 86),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2054,(R Z5706 u124 124),Z2054,Z2054⟩,⟨(R u107 Z3042 107),Z7428,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4498 u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1422,(R Z5322 u86 86),Z1422,Z1422⟩,⟨(R u107 Z2269 107),(R (R Z5793 u102 102) u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3433,(R Z7577 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R Z4664 u124 124),(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1585,(R Z5448 u86 86),Z1585,Z1585⟩,⟨(R u113 Z2517 113),(R Z6486 u58 58),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3674,(R Z7728 u58 58),Z3674,Z3674⟩⟩,⟨⟨(R Z1094 u69 69),(R Z4994 u102 102),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R (R Z1782 u66 66) u102 102),Z5552,(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨(R u62 Z2745 62),(R Z6877 u64 64),(R u62 Z2745 62),(R u62 Z2745 62)⟩,⟨Z3884,(R Z7845 u64 64),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z320,(R Z4336 u86 86),Z320,Z320⟩,⟨Z1306,(R Z5255 u124 124),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5727 u102 102),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u109 Z3147 109),(R Z7454 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4540 u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5367,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2312 45),(R Z5815 u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3498,Z7623,Z3498,Z3498⟩⟩,⟨⟨Z988,(R (R Z4710 u120 120) u124 124),Z988,Z988⟩,⟨Z1603,(R Z5467 u86 86),Z1603,Z1603⟩,⟨(R u113 Z2553 113),(R Z6681 u58 58),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3719,Z7763,Z3719,Z3719⟩⟩,⟨⟨Z1153,Z5014,Z1153,Z1153⟩,⟨Z1863,Z5572,Z1863,Z1863⟩,⟨Z2797,(R Z7141 u94 94),Z2797,Z2797⟩,(R Z4090 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4208,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1184,(R Z5038 u120 120),Z1184,Z1184⟩,⟨(R (R Z1939 u69 69) u102 102),(R Z5668 u120 120),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2853,(R Z7255 u58 58),Z2853,Z2853⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),Z4384,(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1383,(R Z5282 u124 124),Z1383,Z1383⟩,⟨(R u43 Z2222 43),Z5755,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3244,Z7496,Z3244,Z3244⟩⟩,⟨⟨Z750,Z4586,Z750,Z750⟩,⟨(R Z1514 u94 94),(R Z5399 u120 120),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5849 u120 120),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3575,(R (R Z7658 u58 58) u94 94),Z3575,Z3575⟩⟩,⟨⟨Z1017,Z4947,Z1017,Z1017⟩,⟨Z1627,(R (R Z5491 u86 86) u124 124),Z1627,Z1627⟩,⟨Z2647,(R Z6805 u64 64),Z2647,Z2647⟩,⟨Z3826,(R (R Z7792 u58 58) u94 94),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4250,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1203,(R Z5200 u102 102),Z1203,Z1203⟩,⟨Z2025,(R Z5689 u120 120),Z2025,Z2025⟩,⟨(R (R Z2996 u90 90) u124 124),Z7413,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u78 Z492 78),Z4472,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1409,(R Z5304 u124 124),Z1409,Z1409⟩,⟨(R u107 Z2241 107),(R Z5775 u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3325,(R Z7535 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4626 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1573,(R (R Z5423 u86 86) u102 102),Z1573,Z1573⟩,⟨(R u49 Z2505 49),Z6302,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3617,(R Z7688 u94 94),Z3617,Z3617⟩⟩,⟨⟨Z1040,Z4967,Z1040,Z1040⟩,⟨(R (R Z1677 u80 80) u94 94),Z5526,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2694 49),(R Z6852 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3868,Z7823,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4302 u124 124),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u72 Z1244 72),(R (R Z5219 u86 86) u124 124),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2061,Z5712,Z2061,Z2061⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7433 u64 64),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨Z559,Z4512,Z559,Z559⟩,⟨(R u26 Z1427 26),Z5330,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2275 107),(R Z5798 u120 120),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3463,(R Z7588 u94 94),Z3463,Z3463⟩⟩,⟨⟨Z958,Z4676,Z958,Z958⟩,⟨Z1589,(R Z5453 u86 86),Z1589,Z1589⟩,⟨(R u113 Z2521 113),(R Z6562 u58 58),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3682,(R Z7734 u94 94),Z3682,Z3682⟩⟩,⟨⟨Z1100,(R Z4999 u124 124),Z1100,Z1100⟩,⟨(R u107 Z1828 107),(R Z5556 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u62 Z2751 62),Z7070,(R u62 Z2751 62),(R u62 Z2751 62)⟩,⟨Z4056,(R Z7850 u64 64),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R Z325 u8 8),(R Z4344 u86 86),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u26 Z1312 26),Z5262,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2155,Z5732,Z2155,Z2155⟩,⟨(R u62 Z3167 62),(R (R Z7459 u58 58) u94 94),(R u62 Z3167 62),(R u62 Z3167 62)⟩⟩,⟨⟨(R Z617 u80 80),Z4552,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1466,Z5373,Z1466,Z1466⟩,⟨(R u109 Z2324 109),(R (R Z5820 u102 102) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3505,(R Z7629 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z992,(R Z4726 u124 124),Z992,Z992⟩,⟨Z1607,(R (R Z5473 u86 86) u102 102),Z1607,Z1607⟩,⟨(R u113 Z2557 113),(R Z6697 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3735,(R Z7772 u94 94),Z3735,Z3735⟩⟩,⟨⟨Z1157,(R Z5018 u124 124),Z1157,Z1157⟩,⟨Z1873,(R Z5578 u124 124),Z1873,Z1873⟩,⟨Z2828,(R Z7165 u58 58),Z2828,Z2828⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4216,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1189,(R Z5043 u120 120),Z1189,Z1189⟩,⟨Z1964,Z5675,Z1964,Z1964⟩,⟨(R Z2864 u64 64),(R (R Z7263 u58 58) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4396,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1388,(R Z5287 u102 102),Z1388,Z1388⟩,⟨(R u107 Z2226 107),Z5760,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3260,Z7507,Z3260,Z3260⟩⟩,⟨⟨(R Z774 u80 80),Z4596,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1518,(R Z5404 u120 120),Z1518,Z1518⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5857 u120 120) u124 124),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3593,Z7669,Z3593,Z3593⟩⟩,⟨⟨Z1023,(R Z4952 u86 86),Z1023,Z1023⟩,⟨(R u16 Z1637 16),(R (R Z5496 u86 86) u124 124),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2654,(R Z6820 u94 94),Z2654,Z2654⟩,⟨Z3830,(R Z7801 u58 58),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z139,Z4258,Z139,Z139⟩,⟨Z1212,(R Z5205 u124 124),Z1212,Z1212⟩,⟨Z2044,(R Z5694 u120 120),Z2044,Z2044⟩,⟨(R u43 Z3002 43),Z7418,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u43 Z519 43),Z4480,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1413,(R Z5313 u86 86),Z1413,Z1413⟩,⟨(R u43 Z2245 43),(R Z5780 u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3351,(R Z7559 u58 58),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4636 u102 102) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1577,(R (R Z5427 u86 86) u120 120),Z1577,Z1577⟩,⟨(R u113 Z2509 113),(R Z6316 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3639,(R Z7696 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z1063,(R Z4971 u102 102),Z1063,Z1063⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5531,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2714 113),(R Z6862 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3876,Z7833,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z4316 u86 86),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u26 Z1258 26),Z5229,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2080,Z5718,Z2080,Z2080⟩,⟨(R Z3077 u64 64),(R Z7442 u58 58),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u16 Z577 16),Z4520,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1432,(R Z5355 u102 102),Z1432,Z1432⟩,⟨(R u45 Z2299 45),(R Z5803 u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3471,(R Z7599 u94 94),Z3471,Z3471⟩⟩,⟨⟨Z968,(R Z4684 u124 124),Z968,Z968⟩,⟨Z1593,(R Z5458 u86 86),Z1593,Z1593⟩,⟨(R u49 Z2526 49),(R (R Z6594 u58 58) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3696,Z7743,Z3696,Z3696⟩⟩,⟨⟨Z1108,Z5005,Z1108,Z1108⟩,⟨Z1840,(R Z5561 u102 102),Z1840,Z1840⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R Z7081 u64 64),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩,Z4074⟩⟩,⟨⟨⟨(R u72 Z334 72),(R Z4352 u86 86),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u26 Z1319 26),Z5268,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2197,Z5738,Z2197,Z2197⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7467 u64 64),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4558 u102 102),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1471,Z5383,Z1471,Z1471⟩,⟨(R u109 Z2328 109),(R (R Z5825 u102 102) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3524,Z7639,Z3524,Z3524⟩⟩,⟨⟨Z996,Z4926,Z996,Z996⟩,⟨Z1611,(R (R Z5477 u86 86) u120 120),Z1611,Z1611⟩,⟨(R u49 Z2579 49),Z6733,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3759,(R Z7777 u94 94),Z3759,Z3759⟩⟩,⟨⟨Z1161,Z5023,Z1161,Z1161⟩,⟨Z1879,(R Z5585 u124 124),Z1879,Z1879⟩,⟨(R Z2835 u120 120),Z7191,(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R Z4109 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4228,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1195,(R Z5048 u124 124),Z1195,Z1195⟩,⟨(R Z1969 u6 6),(R Z5680 u102 102),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2921 113),(R Z7288 u58 58),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4404,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,Z5292,Z1392,Z1392⟩,⟨(R u107 Z2230 107),(R (R Z5764 u102 102) u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3300,Z7514,Z3300,Z3300⟩⟩,⟨⟨(R u16 Z787 16),Z4604,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u26 Z1524 26),(R Z5409 u124 124),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R Z2456 u64 64),(R Z5865 u120 120),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3608,Z7678,Z3608,Z3608⟩⟩,⟨⟨Z1029,(R Z4957 u86 86),Z1029,Z1029⟩,⟨Z1656,(R Z5502 u86 86),Z1656,Z1656⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6828 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,⟨Z3858,(R Z7811 u64 64),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z161,Z4276,Z161,Z161⟩,⟨(R Z1222 u8 8),(R Z5211 u86 86),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2049,(R Z5699 u124 124),Z2049,Z2049⟩,⟨(R u43 Z3015 43),Z7424,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u107 Z545 107),Z4488,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1417 26),(R Z5318 u86 86),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2249 43),(R Z5789 u102 102),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3382,Z7567,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),Z4652,(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨Z1581,(R Z5444 u86 86),Z1581,Z1581⟩,⟨(R u113 Z2513 113),(R Z6458 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3656,(R (R Z7703 u58 58) u94 94),Z3656,Z3656⟩⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(R Z4976 u124 124),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨Z1771,(R Z5539 u124 124),Z1771,Z1771⟩,⟨(R u113 Z2725 113),Z6871,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3880,(R Z7839 u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4328 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1301 u90 90),(R Z5250 u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2102,(R Z5722 u124 124),Z2102,Z2102⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7449,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z599,Z4532,Z599,Z599⟩,⟨Z1447,(R Z5360 u124 124),Z1447,Z1447⟩,⟨(R u45 Z2307 45),(R Z5808 u124 124),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3489,(R (R Z7604 u64 64) u94 94),Z3489,Z3489⟩⟩,⟨⟨Z983,(R Z4698 u124 124),Z983,Z983⟩,⟨Z1599,(R Z5463 u86 86),Z1599,Z1599⟩,⟨(R u113 Z2549 113),Z6613,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3712,Z7755,Z3712,Z3712⟩⟩,⟨⟨Z1149,(R Z5009 u124 124),Z1149,Z1149⟩,⟨Z1856,Z5567,Z1856,Z1856⟩,⟨(R (R (R (R Z2786 u86 86) u102 102) u120 120) u126 126),(R Z7109 u94 94),(R (R (R (R Z2786 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2786 u86 86) u102 102) u120 120) u126 126)⟩,Z4082⟩⟩,⟨⟨⟨Z346,(R (R Z4360 u86 86) u124 124),Z346,Z346⟩,⟨(R (R u26 Z1330 26) u58 58),Z5272,(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,⟨Z2204,(R Z5743 u120 120),Z2204,Z2204⟩,⟨(R Z3232 u64 64),Z7479,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4566,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1488,(R Z5387 u124 124),Z1488,Z1488⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z5832 u102 102) u120 120) u124 124),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3551,Z7647,Z3551,Z3551⟩⟩,⟨⟨Z1001,Z4932,Z1001,Z1001⟩,⟨Z1615,(R (R Z5482 u86 86) u102 102),Z1615,Z1615⟩,⟨(R u113 Z2605 113),Z6781,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3763,(R Z7783 u94 94),Z3763,Z3763⟩⟩,⟨⟨Z1167,Z5028,Z1167,Z1167⟩,⟨Z1884,Z5657,Z1884,Z1884⟩,⟨Z2839,(R Z7201 u64 64),Z2839,Z2839⟩,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4198,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1179,(R (R Z5033 u102 102) u124 124),Z1179,Z1179⟩,⟨Z1889,Z5663,Z1889,Z1889⟩,⟨Z2847,(R Z7247 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z385 72),Z4378,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1371,Z5279,Z1371,Z1371⟩,⟨(R u43 Z2214 43),(R Z5751 u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3238,(R (R Z7488 u58 58) u64 64),Z3238,Z3238⟩⟩,⟨⟨(R u16 Z727 16),(R Z4576 u120 120),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1507,(R (R Z5393 u102 102) u120 120),Z1507,Z1507⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5840 u124 124),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3570,(R Z7654 u94 94),Z3570,Z3570⟩⟩,⟨⟨Z1007,Z4940,Z1007,Z1007⟩,⟨Z1620,(R Z5488 u86 86),Z1620,Z1620⟩,⟨Z2636,Z6794,Z2636,Z2636⟩,⟨Z3800,(R (R Z7789 u58 58) u94 94),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4240 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1200,(R Z5193 u86 86),Z1200,Z1200⟩,⟨Z2020,(R Z5686 u102 102),Z2020,Z2020⟩,⟨(R (R Z2993 u124 124) u126 126),Z7405,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u26 Z479 26),Z4418,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1403,(R Z5300 u124 124),Z1403,Z1403⟩,⟨(R u107 Z2237 107),(R Z5770 u120 120),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7526,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4618,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 Z1534 62),(R Z5419 u86 86),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R Z2486 u80 80),Z6006,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3614,(R Z7683 u58 58),Z3614,Z3614⟩⟩,⟨⟨Z1036,(R (R Z4962 u86 86) u120 120),Z1036,Z1036⟩,⟨(R (R Z1674 u80 80) u94 94),Z5523,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2682 49),(R Z6849 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3863,(R (R Z7817 u58 58) u64 64),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4296,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1232,(R Z5216 u86 86),Z1232,Z1232⟩,⟨Z2055,Z5708,Z2055,Z2055⟩,⟨(R u107 Z3044 107),Z7429,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4500 u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1423,(R (R Z5323 u86 86) u120 120),Z1423,Z1423⟩,⟨(R u107 Z2270 107),(R Z5795 u102 102),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3437,(R Z7579 u94 94),Z3437,Z3437⟩⟩,⟨⟨Z936,Z4670,Z936,Z936⟩,⟨Z1586,(R Z5449 u86 86),Z1586,Z1586⟩,⟨(R u113 Z2518 113),Z6549,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3675,(R Z7729 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z1096,Z4996,Z1096,Z1096⟩,⟨(R u43 Z1789 43),Z5553,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u62 Z2748 62),(R Z6879 u58 58),(R u62 Z2748 62),(R u62 Z2748 62)⟩,⟨Z3885,(R Z7846 u58 58),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z4338 u86 86) u102 102),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u26 Z1308 26),Z5257,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5728 u102 102) u120 120),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3150 109),(R Z7455 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4542 u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5368,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u109 Z2315 109),(R Z5817 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3500,Z7624,Z3500,Z3500⟩⟩,⟨⟨Z989,(R (R Z4712 u120 120) u124 124),Z989,Z989⟩,⟨Z1604,(R Z5468 u86 86),Z1604,Z1604⟩,⟨(R u113 Z2554 113),(R Z6682 u58 58),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3721,(R Z7764 u58 58),Z3721,Z3721⟩⟩,⟨⟨Z1154,Z5015,Z1154,Z1154⟩,⟨Z1866,(R Z5574 u124 124),Z1866,Z1866⟩,⟨Z2801,(R (R Z7143 u58 58) u94 94),Z2801,Z2801⟩,(R Z4092 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4210,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1185,(R Z5039 u124 124),Z1185,Z1185⟩,⟨Z1944,(R Z5672 u102 102),Z1944,Z1944⟩,⟨Z2856,(R Z7256 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z4386,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1384,Z5284,Z1384,Z1384⟩,⟨(R u43 Z2223 43),Z5756,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3246,Z7501,Z3246,Z3246⟩⟩,⟨⟨Z764,Z4588,Z764,Z764⟩,⟨(R Z1515 u94 94),(R Z5400 u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5853 u120 120),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3579,(R (R Z7659 u64 64) u94 94),Z3579,Z3579⟩⟩,⟨⟨Z1018,(R Z4948 u120 120),Z1018,Z1018⟩,⟨(R u16 Z1628 16),(R Z5493 u86 86),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2648,(R Z6809 u94 94),Z2648,Z2648⟩,⟨Z3827,(R (R Z7793 u64 64) u94 94),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4252,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1205,Z5201,Z1205,Z1205⟩,⟨Z2032,(R Z5690 u124 124),Z2032,Z2032⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7414 u94 94),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z498 78),Z4474,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1410,(R (R Z5307 u120 120) u124 124),Z1410,Z1410⟩,⟨Z2242,(R Z5776 u124 124),Z2242,Z2242⟩,⟨Z3335,(R (R Z7538 u64 64) u94 94),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4628 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1574,(R Z5424 u86 86),Z1574,Z1574⟩,⟨(R u113 Z2506 113),Z6304,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3618,Z7689,Z3618,Z3618⟩⟩,⟨⟨Z1041,Z4968,Z1041,Z1041⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5527,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2708 113),(R (R Z6854 u58 58) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3873,Z7827,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z176,(R Z4304 u124 124),Z176,Z176⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z5221 u86 86),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2063,(R Z5713 u120 120),Z2063,Z2063⟩,⟨(R (R Z3074 u58 58) u64 64),Z7434,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨Z565,Z4514,Z565,Z565⟩,⟨(R u26 Z1428 26),(R Z5336 u120 120),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2277 107),(R Z5799 u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3464,Z7592,Z3464,Z3464⟩⟩,⟨⟨Z959,(R Z4678 u120 120),Z959,Z959⟩,⟨Z1590,(R Z5455 u86 86),Z1590,Z1590⟩,⟨Z2522,(R Z6568 u64 64),Z2522,Z2522⟩,⟨Z3683,(R Z7737 u94 94),Z3683,Z3683⟩⟩,⟨⟨Z1102,Z5001,Z1102,Z1102⟩,⟨Z1833,Z5558,Z1833,Z1833⟩,⟨(R u62 Z2754 62),(R Z7073 u94 94),(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨(R Z4062 u86 86),(R (R Z7851 u58 58) u64 64),(R Z4062 u86 86),(R Z4062 u86 86)⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),(R Z4346 u86 86),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u26 Z1313 26),Z5263,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2176 u58 58),(R Z5734 u120 120),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R Z7460 u64 64) u94 94),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩⟩,⟨⟨Z618,Z4554,Z618,Z618⟩,⟨Z1467,(R Z5378 u120 120),Z1467,Z1467⟩,⟨(R u109 Z2325 109),(R Z5822 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3517,(R (R Z7632 u58 58) u64 64),Z3517,Z3517⟩⟩,⟨⟨Z993,(R Z4728 u124 124),Z993,Z993⟩,⟨Z1608,(R Z5474 u86 86),Z1608,Z1608⟩,⟨(R u113 Z2558 113),(R (R Z6709 u58 58) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3739,(R (R Z7774 u58 58) u94 94),Z3739,Z3739⟩⟩,⟨⟨Z1158,Z5020,Z1158,Z1158⟩,⟨Z1875,Z5580,Z1875,Z1875⟩,⟨Z2831,(R Z7168 u58 58),Z2831,Z2831⟩,(R Z4105 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4218,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1190,(R Z5044 u124 124),Z1190,Z1190⟩,⟨(R Z1965 u6 6),(R Z5676 u120 120),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2865 u64 64),(R (R Z7264 u64 64) u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4398,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,(R (R Z5288 u102 102) u120 120),Z1389,Z1389⟩,⟨(R u107 Z2227 107),(R Z5761 u102 102),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3261,Z7508,Z3261,Z3261⟩⟩,⟨⟨(R Z775 u80 80),Z4598,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u26 Z1520 26),(R Z5405 u124 124),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5859 u120 120),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3595,Z7673,Z3595,Z3595⟩⟩,⟨⟨Z1024,(R Z4954 u86 86),Z1024,Z1024⟩,⟨(R u16 Z1639 16),(R Z5498 u86 86),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2664,Z6823,Z2664,Z2664⟩,⟨Z3831,Z7808,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z141,Z4260,Z141,Z141⟩,⟨Z1214,Z5207,Z1214,Z1214⟩,⟨Z2046,(R Z5695 u124 124),Z2046,Z2046⟩,⟨(R u43 Z3005 43),(R Z7421 u58 58),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4482 u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1414 26),(R Z5315 u86 86),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2246 43),Z5782,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3353,(R Z7560 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z883,(R (R Z4640 u102 102) u124 124),Z883,Z883⟩,⟨Z1578,(R (R Z5428 u86 86) u124 124),Z1578,Z1578⟩,⟨(R u113 Z2510 113),Z6332,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3641,(R Z7697 u94 94),Z3641,Z3641⟩⟩,⟨⟨Z1064,Z4973,Z1064,Z1064⟩,⟨Z1731,(R Z5534 u102 102),Z1731,Z1731⟩,⟨(R u113 Z2718 113),Z6863,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3877,Z7834,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4322 u86 86),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u26 Z1260 26),(R Z5231 u120 120),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨(R u72 Z2082 72),Z5719,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R (R Z3078 u58 58) u64 64),(R Z7443 u64 64),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4524 u102 102),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1433,Z5357,Z1433,Z1433⟩,⟨(R u45 Z2300 45),(R Z5804 u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3472,(R Z7600 u94 94),Z3472,Z3472⟩⟩,⟨⟨Z970,Z4692,Z970,Z970⟩,⟨Z1594,(R Z5459 u86 86),Z1594,Z1594⟩,⟨(R u49 Z2528 49),(R (R Z6597 u64 64) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3707,Z7744,Z3707,Z3707⟩⟩,⟨⟨Z1110,Z5006,Z1110,Z1110⟩,⟨Z1849,(R (R Z5562 u102 102) u120 120),Z1849,Z1849⟩,⟨(R (R (R Z2783 u86 86) u102 102) u120 120),(R Z7093 u58 58),(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R (R Z2783 u86 86) u102 102) u120 120)⟩,Z4076⟩⟩,⟨⟨⟨(R u72 Z335 72),(R (R Z4354 u86 86) u120 120),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u26 Z1321 26),(R Z5269 u102 102),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2201,(R Z5739 u120 120),Z2201,Z2201⟩,⟨(R u62 (R Z3183 u58 58) 62),Z7469,(R u62 (R Z3183 u58 58) 62),(R u62 (R Z3183 u58 58) 62)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4559 u102 102),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1472,Z5384,Z1472,Z1472⟩,⟨Z2329,(R Z5827 u102 102),Z2329,Z2329⟩,⟨Z3545,(R Z7641 u58 58),Z3545,Z3545⟩⟩,⟨⟨Z998,Z4928,Z998,Z998⟩,⟨Z1612,(R (R Z5478 u86 86) u124 124),Z1612,Z1612⟩,⟨(R u49 Z2588 49),Z6742,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3760,(R Z7778 u94 94),Z3760,Z3760⟩⟩,⟨⟨Z1162,Z5024,Z1162,Z1162⟩,⟨Z1880,Z5654,Z1880,Z1880⟩,⟨(R Z2836 u120 120),Z7192,(R Z2836 u120 120),(R Z2836 u120 120)⟩,(R Z4110 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4232,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1196,Z5050,Z1196,Z1196⟩,⟨Z1996,(R Z5681 u102 102),Z1996,Z1996⟩,⟨(R u113 Z2924 113),(R Z7289 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z455,(R Z4406 u120 120),Z455,Z455⟩,⟨Z1393,(R Z5294 u120 120),Z1393,Z1393⟩,⟨(R u107 Z2232 107),(R (R Z5765 u102 102) u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),Z7517,(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4606 u120 120),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u62 (R u26 Z1526 26) 62),Z5411,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨Z2478,(R Z5867 u124 124),Z2478,Z2478⟩,⟨Z3609,Z7679,Z3609,Z3609⟩⟩,⟨⟨Z1030,(R (R Z4958 u86 86) u102 102),Z1030,Z1030⟩,⟨Z1658,(R (R (R Z5503 u86 86) u120 120) u124 124),Z1658,Z1658⟩,⟨(R Z2678 u124 124),Z6833,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3859,Z7812,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4278,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1223,(R Z5212 u86 86),Z1223,Z1223⟩,⟨Z2050,Z5701,Z2050,Z2050⟩,⟨(R u43 Z3018 43),(R Z7425 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z547 107),Z4492,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1419,(R (R Z5319 u86 86) u102 102),Z1419,Z1419⟩,⟨(R u43 Z2250 43),(R Z5790 u102 102),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3385,(R Z7569 u94 94),Z3385,Z3385⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z4656,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1582,(R Z5445 u86 86),Z1582,Z1582⟩,⟨(R u113 Z2514 113),(R Z6460 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3658,(R (R Z7704 u64 64) u94 94),Z3658,Z3658⟩⟩,⟨⟨(R Z1090 u86 86),Z4978,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R (R Z1779 u66 66) u102 102),Z5541,(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨(R u113 Z2726 113),(R Z6872 u58 58),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3881,(R Z7841 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4330 u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1302 u90 90),Z5251,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5724,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u45 Z3121 45),(R Z7451 u58 58),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z605,Z4534,Z605,Z605⟩,⟨Z1456,Z5362,Z1456,Z1456⟩,⟨(R u45 Z2308 45),Z5810,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3491,Z7608,Z3491,Z3491⟩⟩,⟨⟨Z984,(R Z4700 u124 124),Z984,Z984⟩,⟨Z1600,(R Z5464 u86 86),Z1600,Z1600⟩,⟨(R u113 Z2550 113),(R Z6622 u58 58),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3713,Z7759,Z3713,Z3713⟩⟩,⟨⟨Z1150,Z5011,Z1150,Z1150⟩,⟨Z1858,(R Z5568 u120 120),Z1858,Z1858⟩,⟨Z2787,Z7133,Z2787,Z2787⟩,Z4084⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z4366 u86 86),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R u26 Z1331 26) u58 58),(R Z5273 u120 120),(R (R u26 Z1331 26) u58 58),(R (R u26 Z1331 26) u58 58)⟩,⟨Z2206,(R Z5744 u124 124),Z2206,Z2206⟩,⟨(R Z3234 u64 64),(R Z7481 u58 58),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4568,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1489,Z5389,Z1489,Z1489⟩,⟨(R u45 Z2334 45),(R (R Z5834 u102 102) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3563,Z7648,Z3563,Z3563⟩⟩,⟨⟨Z1002,(R Z4933 u120 120),Z1002,Z1002⟩,⟨Z1616,(R (R Z5483 u86 86) u102 102),Z1616,Z1616⟩,⟨(R u113 Z2614 113),(R Z6784 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3769,(R Z7784 u94 94),Z3769,Z3769⟩⟩,⟨⟨Z1175,(R Z5029 u102 102),Z1175,Z1175⟩,⟨Z1885,Z5658,Z1885,Z1885⟩,⟨Z2841,(R Z7236 u58 58),Z2841,Z2841⟩,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4200,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,(R Z5035 u102 102),Z1181,Z1181⟩,⟨Z1890,(R Z5664 u102 102),Z1890,Z1890⟩,⟨Z2850,(R Z7248 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z386 72),Z4380,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1381,Z5280,Z1381,Z1381⟩,⟨(R u43 Z2216 43),(R Z5753 u102 102),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3239,Z7490,Z3239,Z3239⟩⟩,⟨⟨(R u16 Z730 16),(R Z4578 u124 124),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1510,(R (R Z5394 u102 102) u124 124),Z1510,Z1510⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5843 u120 120),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3572,(R Z7655 u94 94),Z3572,Z3572⟩⟩,⟨⟨Z1008,Z4943,Z1008,Z1008⟩,⟨Z1625,(R Z5489 u86 86),Z1625,Z1625⟩,⟨Z2645,Z6800,Z2645,Z2645⟩,⟨Z3816,(R (R Z7790 u64 64) u94 94),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4242 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1201,Z5198,Z1201,Z1201⟩,⟨Z2021,Z5687,Z2021,Z2021⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7406,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z486 78),Z4420,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1407,Z5302,Z1407,Z1407⟩,⟨(R u107 Z2239 107),(R Z5771 u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3318,(R Z7529 u58 58),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4620,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z5420 u86 86),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u49 Z2490 49),Z6008,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3615,(R Z7684 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z1037,(R (R Z4963 u86 86) u124 124),Z1037,Z1037⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5524 u102 102),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2687 49),(R Z6850 u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3864,Z7819,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4298 u120 120),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u72 Z1233 72),(R Z5217 u86 86),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2057,(R Z5709 u102 102),Z2057,Z2057⟩,⟨(R u107 Z3045 107),Z7430,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4504 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1425 26),(R (R Z5324 u86 86) u124 124),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2272 107),Z5796,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3439,Z7580,Z3439,Z3439⟩⟩,⟨⟨Z941,Z4672,Z941,Z941⟩,⟨Z1587,(R (R Z5450 u86 86) u120 120),Z1587,Z1587⟩,⟨(R u113 Z2519 113),Z6552,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3677,(R (R Z7732 u58 58) u64 64),Z3677,Z3677⟩⟩,⟨⟨Z1097,Z4997,Z1097,Z1097⟩,⟨(R u107 Z1815 107),Z5554,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u62 Z2749 62),(R Z6880 u64 64),(R u62 Z2749 62),(R u62 Z2749 62)⟩,⟨Z3886,(R (R Z7848 u58 58) u64 64),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z4340 u86 86) u102 102),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u26 Z1309 26),Z5259,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5729 u102 102) u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3151 109),(R Z7456 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4544 u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1464 u124 124),(R Z5369 u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2316 109),(R Z5818 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3501,(R Z7626 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z990,(R Z4718 u120 120),Z990,Z990⟩,⟨Z1605,(R (R Z5469 u86 86) u120 120),Z1605,Z1605⟩,⟨(R u113 Z2555 113),(R Z6685 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3722,(R Z7765 u64 64),Z3722,Z3722⟩⟩,⟨⟨Z1155,Z5016,Z1155,Z1155⟩,⟨Z1867,Z5576,Z1867,Z1867⟩,⟨Z2804,(R (R Z7144 u64 64) u94 94),Z2804,Z2804⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4212,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1186,Z5041,Z1186,Z1186⟩,⟨Z1949,Z5673,Z1949,Z1949⟩,⟨Z2859,(R Z7257 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),Z4388,(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1385,(R Z5285 u102 102),Z1385,Z1385⟩,⟨(R u43 Z2224 43),(R Z5757 u120 120),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3255,Z7502,Z3255,Z3255⟩⟩,⟨⟨(R Z772 u80 80),(R Z4592 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1516 u94 94),Z5402,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5854 u124 124),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3589,Z7663,Z3589,Z3589⟩⟩,⟨⟨Z1019,(R Z4949 u124 124),Z1019,Z1019⟩,⟨(R u16 Z1631 16),(R Z5494 u86 86),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2651,Z6812,Z2651,Z2651⟩,⟨Z3828,(R (R Z7795 u64 64) u94 94),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4254 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1208,Z5203,Z1208,Z1208⟩,⟨Z2038,Z5692,Z2038,Z2038⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7415,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4476,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z1411,(R Z5309 u120 120),Z1411,Z1411⟩,⟨(R u43 Z2243 43),Z5778,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3337,Z7541,Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4630 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1575,(R Z5425 u86 86),Z1575,Z1575⟩,⟨(R u113 Z2507 113),Z6312,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3619,Z7693,Z3619,Z3619⟩⟩,⟨⟨Z1042,Z4969,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5528 u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2712 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3874,(R Z7828 u58 58),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z177,Z4312,Z177,Z177⟩,⟨Z1254,Z5225,Z1254,Z1254⟩,⟨Z2066,Z5716,Z2066,Z2066⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z7435 u94 94),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u16 Z570 16),Z4516,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u26 Z1429 26),(R Z5337 u124 124),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R Z2294 u124 124),Z5801,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3465,Z7593,Z3465,Z3465⟩⟩,⟨⟨Z962,(R Z4680 u120 120),Z962,Z962⟩,⟨Z1591,(R (R Z5456 u86 86) u102 102),Z1591,Z1591⟩,⟨(R u49 Z2523 49),(R Z6586 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3684,(R (R Z7739 u58 58) u94 94),Z3684,Z3684⟩⟩,⟨⟨Z1104,Z5003,Z1104,Z1104⟩,⟨Z1837,(R Z5559 u102 102),Z1837,Z1837⟩,⟨Z2757,Z7077,Z2757,Z2757⟩,⟨(R Z4064 u86 86),(R (R Z7852 u58 58) u64 64),(R Z4064 u86 86),(R Z4064 u86 86)⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),(R Z4348 u86 86),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u26 Z1315 26),(R Z5264 u120 120),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2177,(R Z5735 u124 124),Z2177,Z2177⟩,⟨(R (R u62 (R Z3180 u58 58) 62) u64 64),Z7463,(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4556,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1468,(R Z5379 u124 124),Z1468,Z1468⟩,⟨(R u109 Z2326 109),(R Z5823 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3519,(R Z7634 u94 94),Z3519,Z3519⟩⟩,⟨⟨Z994,(R Z4922 u86 86),Z994,Z994⟩,⟨Z1609,(R Z5475 u86 86),Z1609,Z1609⟩,⟨Z2575,(R (R Z6710 u58 58) u64 64),Z2575,Z2575⟩,⟨Z3756,(R (R Z7775 u64 64) u94 94),Z3756,Z3756⟩⟩,⟨⟨Z1159,(R Z5021 u102 102),Z1159,Z1159⟩,⟨Z1876,(R (R Z5581 u120 120) u124 124),Z1876,Z1876⟩,⟨Z2833,(R Z7169 u64 64),Z2833,Z2833⟩,(R Z4107 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4220,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1192,Z5046,Z1192,Z1192⟩,⟨(R Z1967 u6 6),(R Z5677 u124 124),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2866 u64 64),(R Z7270 u58 58),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z437 65),Z4400,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1390,(R (R Z5289 u102 102) u124 124),Z1390,Z1390⟩,⟨(R u107 Z2228 107),(R Z5762 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3262,(R Z7511 u64 64),Z3262,Z3262⟩⟩,⟨⟨(R u16 Z783 16),Z4600,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1521,Z5407,Z1521,Z1521⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5861 u124 124),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3596,Z7674,Z3596,Z3596⟩⟩,⟨⟨Z1025,(R Z4955 u86 86),Z1025,Z1025⟩,⟨(R u16 Z1642 16),(R (R Z5499 u86 86) u120 120),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2670,Z6824,Z2670,Z2670⟩,⟨Z3833,Z7809,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z150,Z4268,Z150,Z150⟩,⟨Z1216,(R Z5208 u86 86),Z1216,Z1216⟩,⟨Z2047,Z5697,Z2047,Z2047⟩,⟨(R u43 Z3007 43),(R Z7422 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4484 u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1415 26),(R Z5316 u86 86),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2247 43),(R (R Z5783 u120 120) u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3357,(R Z7562 u58 58),Z3357,Z3357⟩⟩,⟨⟨(R u26 Z894 26),(R Z4646 u102 102),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1579,(R Z5430 u86 86),Z1579,Z1579⟩,⟨(R u113 Z2511 113),Z6334,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3653,(R Z7701 u94 94),Z3653,Z3653⟩⟩,⟨⟨Z1065,Z4974,Z1065,Z1065⟩,⟨Z1742,Z5535,Z1742,Z1742⟩,⟨(R u113 Z2719 113),Z6869,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3878,Z7837,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z187,(R Z4324 u86 86),Z187,Z187⟩,⟨Z1293,Z5247,Z1293,Z1293⟩,⟨(R u72 Z2084 72),Z5720,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z3105,(R Z7444 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z589,Z4528,Z589,Z589⟩,⟨Z1444,Z5358,Z1444,Z1444⟩,⟨(R u45 Z2301 45),Z5806,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3473,(R Z7601 u94 94),Z3473,Z3473⟩⟩,⟨⟨Z979,(R Z4694 u120 120),Z979,Z979⟩,⟨Z1595,(R (R Z5460 u86 86) u120 120),Z1595,Z1595⟩,⟨(R u49 Z2529 49),(R (R Z6598 u64 64) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3708,(R Z7746 u58 58),Z3708,Z3708⟩⟩,⟨⟨Z1113,Z5007,Z1113,Z1113⟩,⟨Z1850,(R (R Z5563 u102 102) u124 124),Z1850,Z1850⟩,⟨(R (R (R (R Z2784 u86 86) u102 102) u120 120) u126 126),(R Z7098 u94 94),(R (R (R (R Z2784 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2784 u86 86) u102 102) u120 120) u126 126)⟩,Z4078⟩⟩,⟨⟨⟨(R u72 Z336 72),(R (R Z4356 u86 86) u120 120),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u26 Z1324 26),Z5270,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2202,(R Z5740 u124 124),Z2202,Z2202⟩,⟨(R (R u62 (R Z3184 u58 58) 62) u64 64),Z7474,(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4560 u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1477,Z5385,Z1477,Z1477⟩,⟨(R u45 Z2330 45),(R (R Z5828 u102 102) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3546,(R Z7643 u94 94),Z3546,Z3546⟩⟩,⟨⟨Z999,(R Z4929 u102 102),Z999,Z999⟩,⟨Z1613,(R Z5480 u86 86),Z1613,Z1613⟩,⟨(R u113 Z2602 113),Z6758,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3761,(R (R Z7781 u64 64) u94 94),Z3761,Z3761⟩⟩,⟨⟨Z1164,(R Z5025 u120 120),Z1164,Z1164⟩,⟨Z1882,(R Z5655 u102 102),Z1882,Z1882⟩,⟨(R Z2837 u120 120),(R Z7193 u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩,(R Z4111 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4234,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1197,(R (R Z5051 u120 120) u124 124),Z1197,Z1197⟩,⟨Z2006,(R Z5682 u102 102),Z2006,Z2006⟩,⟨(R u113 Z2928 113),(R (R Z7292 u58 58) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,(R Z4408 u120 120),Z459,Z459⟩,⟨Z1394,(R Z5295 u124 124),Z1394,Z1394⟩,⟨(R u107 Z2233 107),(R Z5767 u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z7521 u64 64),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z4608 u120 120),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u62 Z1528 62),(R (R Z5412 u120 120) u124 124),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R Z2483 u80 80),(R (R Z5870 u120 120) u124 124),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3610,(R Z7680 u58 58),Z3610,Z3610⟩⟩,⟨⟨Z1031,(R Z4959 u86 86),Z1031,Z1031⟩,⟨Z1660,(R (R Z5505 u86 86) u120 120),Z1660,Z1660⟩,⟨(R (R Z2679 u120 120) u124 124),Z6842,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,⟨Z3860,(R Z7813 u58 58),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4280,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1224 u8 8),(R Z5213 u86 86),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2051,(R (R Z5702 u120 120) u124 124),Z2051,Z2051⟩,⟨(R u43 Z3019 43),Z7426,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u107 Z548 107),Z4494,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1420,(R Z5320 u86 86),Z1420,Z1420⟩,⟨(R u43 Z2251 43),(R Z5791 u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3386,Z7573,Z3386,Z3386⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R Z4658 u120 120),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1583,(R (R Z5446 u86 86) u102 102),Z1583,Z1583⟩,⟨(R u113 Z2515 113),Z6478,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3671,Z7708,Z3671,Z3671⟩⟩,⟨⟨(R (R Z1091 u69 69) u86 86),Z4991,(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨(R (R Z1780 u66 66) u102 102),(R Z5547 u120 120),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨(R u62 Z2736 62),(R Z6873 u64 64),(R u62 Z2736 62),(R u62 Z2736 62)⟩,⟨Z3882,Z7843,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z300,(R Z4332 u86 86),Z300,Z300⟩,⟨(R Z1304 u90 90),Z5252,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5725 u102 102),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u109 Z3143 109),(R Z7452 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z607,Z4536,Z607,Z607⟩,⟨(R Z1460 u90 90),Z5364,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2309 45),(R (R Z5811 u120 120) u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3495,Z7613,Z3495,Z3495⟩⟩,⟨⟨Z985,Z4706,Z985,Z985⟩,⟨Z1601,(R (R Z5465 u86 86) u102 102),Z1601,Z1601⟩,⟨(R u113 Z2551 113),Z6673,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3715,(R Z7761 u58 58),Z3715,Z3715⟩⟩,⟨⟨Z1151,Z5012,Z1151,Z1151⟩,⟨Z1859,(R Z5569 u124 124),Z1859,Z1859⟩,⟨Z2795,(R Z7135 u58 58),Z2795,Z2795⟩,Z4086⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),(R Z4368 u86 86),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R (R u26 Z1333 26) u58 58),(R Z5274 u124 124),(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,⟨(R u43 Z2210 43),Z5746,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z3235 u64 64),(R Z7482 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4570,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1490,(R Z5390 u102 102),Z1490,Z1490⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z5836 u102 102) u124 124),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3564,(R Z7650 u58 58),Z3564,Z3564⟩⟩,⟨⟨Z1003,(R Z4934 u124 124),Z1003,Z1003⟩,⟨Z1617,(R (R (R Z5484 u86 86) u102 102) u120 120),Z1617,Z1617⟩,⟨(R u113 Z2616 113),Z6787,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3773,(R (R Z7786 u64 64) u94 94),Z3773,Z3773⟩⟩,⟨⟨Z1176,(R Z5030 u102 102),Z1176,Z1176⟩,⟨Z1886,(R Z5659 u120 120),Z1886,Z1886⟩,⟨Z2843,Z7238,Z2843,Z2843⟩,Z4190⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30086 ok30086)
