import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s33432 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124898341) (lf 1143997876692008984) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062963875027697804) (lf 1144050653250650170) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104127639725) (lf 1071984264193359976) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 756688309476966532) (lf 1135014318682636312) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 135802102669479) (lf 7600977385056530694184) (lf 135802102669479) (lf 135802102669479)) (node (lf 974871) (lf 9298239990318203011150) (lf 974871) (lf 974871)) (node (lf 9224480056519836713138) (lf 11812519974) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893319) (lf 17046683715) (lf 10268893319) (lf 10268893319)) (node (lf 4362592311) (lf 9372062976718496792620) (lf 4362592311) (lf 4362592311)) (node (lf 8389369933) (lf 15838576723) (lf 8389369933) (lf 8389369933)) (node (lf 8523833403) (lf 101167015591986) (lf 8523833403) (lf 8523833403))) (node (node (lf 10773348923201055662114) (lf 1080987068958376032) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15503794375) (lf 139654083887216) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 6567806579146423091212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522841))) (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 8265060162915189489688) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405532684431) (lf 7822347334334842257472) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298226494919463764140) (lf 792724804888477732) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624500363) (lf 878301994438541356) (lf 13624500363) (lf 13624500363)) (node (lf 31339772715033) (lf 105564659515436) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798002143725928598) (lf 116010289037324) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1117027414004498644) (lf 846773498377895978) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10268893321) (lf 112161125400634) (lf 10268893321) (lf 10268893321)) (node (lf 12886466742) (lf 13825065018) (lf 12886466742) (lf 12886466742)) (node (lf 1925349) (lf 1044913188003184648) (lf 1925349) (lf 1925349)) (node (lf 139105067180221) (lf 107764488110136) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 819747502366670982) (lf 7600815246673852039192) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912455614601) (lf 8265060179407863906358) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608430249) (lf 101164465455116) (lf 128108608430249) (lf 128108608430249)) (lf 3506487))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 7449436199) (lf 9371954879332323426328) (lf 7449436199) (lf 7449436199)) (node (lf 1008921229322191048) (lf 9298239982621621616704) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1144046262788374758) (lf 855780697230000164) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 13825597574) (lf 12215148598) (lf 13825597574) (lf 13825597574)) (node (lf 136902151184537) (lf 9371765739143089799212) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101272265) (lf 122607359049770) (lf 15101272265) (lf 15101272265)) (node (lf 16577880247) (lf 103365502009386) (lf 16577880247) (lf 16577880247))) (node (node (lf 483355) (lf 954870336271843392) (lf 483355) (lf 483355)) (node (lf 12953575601) (lf 112163608428616) (lf 12953575601) (lf 12953575601)) (node (lf 7852597349) (lf 114361021562888) (lf 7852597349) (lf 7852597349)) (node (lf 1148555360443678942) (lf 134153036005436) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 97318121824421) (lf 9371720692151699734552) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 1135012667535654970) (lf 1663051) (lf 1663051)) (node (lf 9150666052578913616040) (lf 765702106136264740) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178821))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 100067571941522) (lf 131952670539816) (lf 100067571941522) (lf 100067571941522)) (node (lf 134704738771141) (lf 9372062992111659581512) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507191877809) (lf 8781505953182282924068) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182981044251920580612) (lf 14227767331) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723839311931) (lf 9150503889449974857772) (lf 68723839311931) (lf 68723839311931)) (node (lf 12765696388744587329562) (lf 14161477688) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 136905775456441) (lf 1044939578966605886) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 19193643030) (lf 1135017070347386952) (lf 19193643030) (lf 19193643030)) (node (lf 125907840344261) (lf 123159127523406) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 6051198665889813790732) (lf 16443547813) (lf 16443547813)) (node (lf 3293453) (lf 15973613678) (lf 3293453) (lf 3293453))) (node (node (lf 128105521160329) (lf 7600878297068635340824) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551661581) (lf 954876376337989690) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712141) (lf 11946541106) (lf 62129722712141) (lf 62129722712141)) (lf 3440975)))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (node (lf 59927477723179) (lf 8855301930079440338968) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028197556295) (lf 7822320312737077985344) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057823917) (lf 16375726196) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 900812294652502148) (lf 13087604776) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 105015642742935) (lf 9150512894450206359592) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777863) (lf 9150593983432754987092) (lf 1777863) (lf 1777863)) (node (lf 68727597867093) (lf 101166210285606) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 819738705199775878) (lf 878307492667850806) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8523358271) (lf 109963377180726) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 8781280757807751200776) (lf 1843297) (lf 1843297)) (node (lf 17114816755) (lf 7231979458684443410482) (lf 17114816755) (lf 17114816755))) (node (node (lf 95119098552453) (lf 1135030264486920288) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503777927) (lf 864791188308705334) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642281) (lf 8707628891700623392780) (lf 66528037642281) (lf 66528037642281)) (lf 3473695))) (node (node (node (lf 1409392645) (lf 3375473) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511117) (lf 7822347312344609701912) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781650092566125265038) (lf 9298086860234290741312) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523751535) (lf 91270471270436) (lf 8523751535) (lf 8523751535))) (node (node (lf 5167489029) (lf 918828892922937388) (lf 5167489029) (lf 5167489029)) (node (lf 66524816023577) (lf 123156845821996) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901717) (lf 14966980750) (lf 8120901717) (lf 8120901717)) (node (lf 8121147507) (lf 11812552746) (lf 8121147507) (lf 8121147507))) (node (node (lf 12416393365) (lf 113254932701242) (lf 12416393365) (lf 12416393365)) (node (lf 139650863194294) (lf 16643981370) (lf 139650863194294) (lf 139650863194294)) (node (lf 1925351) (lf 9530572808) (lf 1925351) (lf 1925351)) (node (lf 139105000063164) (lf 129754720993336) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1035927981061849222) (lf 9297915701458217795608) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455598217) (lf 9298086854736732602422) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899593) (lf 7231979437793722482700) (lf 136904835899593) (lf 136904835899593)) (lf 3391803))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 166033638277158) (lf 9372062965723380514840) (lf 166033638277158) (lf 166033638277158)) (node (lf 1080987069898653896) (lf 9372081002112122585152) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1144045712696983758) (lf 11812503588) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 2228236) (lf 1335354) (lf 2228236) (lf 2228236)) (node (lf 1116998273120780440) (lf 1008900880973905964) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14564270233) (lf 116011094638652) (lf 14564270233) (lf 14564270233)) (node (lf 9372063017957968363702) (lf 13960036394) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1269901) (lf 1116999922857476160) (lf 1269901) (lf 1269901)) (node (lf 869299194305118384) (lf 131954818023496) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693605) (lf 103363220307976) (lf 7315693605) (lf 7315693605)) (node (lf 9408965512754617893054) (lf 127556100358206) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 101716705222823) (lf 109961363914776) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893214411) (lf 954873077803057210) (lf 13893214411) (lf 13893214411)) (node (lf 16040960235) (lf 11007016996) (lf 16040960235) (lf 16040960235)) (lf 3293509))) (node (node (node (lf 4899020807) (lf 10939990040) (lf 4899020807) (lf 4899020807)) (node (lf 1499191) (lf 819747495050919976) (lf 1499191) (lf 1499191)) (node (lf 972894631594852500) (lf 9298113888429124780108) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1085498367919587536) (lf 1062963872275464228) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14295408787) (lf 15033172003) (lf 14295408787) (lf 14295408787)) (node (lf 1423205656064114732) (lf 8855392013067104190508) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1728715) (lf 14966816828) (lf 1728715) (lf 1728715)) (node (lf 136904835801273) (lf 12752126014) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1843393) (lf 1008918477656555596) (lf 1843393) (lf 1843393)) (node (lf 125908377247941) (lf 139651802185806) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 8781316788803793485836) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 134155988795496) (lf 3457297) (lf 3457297))) (node (node (lf 8560118009301034123400) (lf 9150404799263056248856) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12249124504285601103884) (lf 1144027563506122810) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68727060930637) (lf 114361826918460) (lf 68727060930637) (lf 68727060930637)) (lf 3375445)))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 7527172385566955733016) (lf 59926403915789) (lf 59926403915789)) (node (lf 183625824460870) (lf 9298059838636526469184) (lf 183625824460870) (lf 183625824460870)) (node (lf 139104127590605) (lf 93468420816916) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9597722763) (lf 900827139132686376) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651925142) (lf 9150593959243499175976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023635) (lf 9298240000213807661152) (lf 2023635) (lf 2023635)) (node (lf 139104664576213) (lf 104464745218086) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 31337759285257) (lf 1008906383028650038) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 123157516910646) (lf 516155) (lf 516155)) (node (lf 23623114844) (lf 738668413341433864) (lf 23623114844) (lf 23623114844)) (node (lf 68727732084845) (lf 1062963873214988338) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8412490009117514285188) (lf 1135039058432458864) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 1008906378532044854) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820840) (lf 855780695619387404) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3227941))) (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 9371873814539030609944) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178595533) (lf 9150539929242110165056) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735787) (lf 6936741473815424745508) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13758472331) (lf 1008900885470511148) (lf 13758472331) (lf 13758472331)) (node (lf 106115288719529) (lf 139649520484396) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288921) (lf 116010289233956) (lf 6510288921) (lf 6510288921)) (node (lf 8523800691) (lf 8707664936990316838954) (lf 8523800691) (lf 8523800691))) (node (node (lf 12416393353) (lf 136347495383075) (lf 12416393353) (lf 12416393353)) (node (lf 1441187619047702584) (lf 112163071557696) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 90169080578056) (lf 1990891) (lf 1990891)) (node (lf 1720444884832141422) (lf 104466221613116) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 57727112241189) (lf 774702702684110872) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311039013001) (lf 9372080996614564446262) (lf 119311039013001) (lf 119311039013001)) (node (lf 136905372803241) (lf 104463000387596) (lf 136905372803241) (lf 136905372803241)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3506557) (lf 9597689991) (lf 9597689991)) (node (lf 132504104607913) (lf 100066832859176) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728707) (lf 9298086864632337252424) (lf 1728707) (lf 1728707)) (node (lf 202317723713644) (lf 8707691955289546227748) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 3422724115) (lf 13087801408) (lf 3422724115) (lf 3422724115)) (node (lf 34638710399019) (lf 1144008871808286764) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007709) (lf 116011631509572) (lf 1007709) (lf 1007709)) (node (lf 66528306077753) (lf 1044932981896839218) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12684845197) (lf 918844288233209928) (lf 12684845197) (lf 12684845197)) (node (lf 1663171) (lf 113263388508236) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 104462731952136) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 13960249412) (lf 3318163) (lf 3318163))) (node (node (lf 97318121808009) (lf 123155503644696) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893197963) (lf 1135017065582231610) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 96768432914474) (lf 16846282987) (lf 16846282987)) (lf 3408201))) (node (node (node (lf 4899282953) (lf 900827138058944536) (lf 4899282953) (lf 4899282953)) (node (lf 93696104730989123407757334) (lf 1008898681950650408) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729159) (lf 9298276018015710412876) (lf 729159) (lf 729159)) (node (lf 1085497268139327664) (lf 9003083054849314373668) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14295408773) (lf 16107462768) (lf 14295408773) (lf 14295408773)) (node (lf 16980091053) (lf 8855446056262632734764) (lf 16980091053) (lf 16980091053)) (node (lf 1663131) (lf 116012436979780) (lf 1663131) (lf 1663131)) (node (lf 9187586568371679461560) (lf 129756332163180) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 319523) (lf 1135019269370642508) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 138552693194836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 6789140486433576091660) (lf 16577798375) (lf 16577798375)) (lf 3277077)) (node (node (lf 3959775243) (lf 900803493190123544) (lf 3959775243) (lf 3959775243)) (node (lf 130305886871749) (lf 1144030862041055290) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 12751847486) (lf 68726792233005) (lf 68726792233005)) (lf 3359063)))) (node (node (node (node (lf 1597579) (lf 3342697) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 9150485864056349065240) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967751) (lf 8855355995265201438784) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298240007368016167116) (lf 1098992668220751892) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10403045515) (lf 1135014319756378152) (lf 10403045515) (lf 10403045515)) (node (lf 1515577) (lf 9372062974519473537064) (lf 1515577) (lf 1515577)) (node (lf 1826967) (lf 9372081028500401651824) (lf 1826967) (lf 1826967)) (node (lf 139104664461525) (lf 127554489745446) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330573028832560988168) (lf 105564055535674) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8523341879) (lf 139650191573046) (lf 8523341879) (lf 8523341879)) (node (lf 942183) (lf 801718808124735496) (lf 942183) (lf 942183)) (node (lf 14020088513050138345532) (lf 8781496956978144444472) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88859811120682653817520134) (lf 92369177608216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12101532535098123517960) (lf 1144014369366425654) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 132506789404873) (lf 6936777489418304241676) (lf 132506789404873) (lf 132506789404873)) (lf 3162407))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486540) (lf 9371900836136794882072) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085556937) (lf 9150593972437638709312) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735759) (lf 93469494558756) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9597698182) (lf 1116987276527599660) (lf 9597698182) (lf 9597698182)) (node (lf 136901614297257) (lf 8264961094718503436332) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101272277) (lf 14161313828) (lf 15101272277) (lf 15101272277)) (node (lf 17114800375) (lf 101166478721066) (lf 17114800375) (lf 17114800375))) (node (node (lf 7969822186296669536392) (lf 138551552344122) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 175926223011896) (lf 131954281152576) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990819) (lf 7010528434717234380808) (lf 1990819) (lf 1990819)) (node (lf 14093884496544902529086) (lf 127555966140476) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 31338833158153) (lf 8264916047727113371672) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560226109437932765320) (lf 954868679756480570) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579048063144) (lf 127552744914956) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473729))) (node (node (node (lf 10134610055) (lf 3408255) (lf 10134610055) (lf 10134610055)) (node (lf 131954281685160) (lf 112161460944936) (lf 131954281685160) (lf 131954281685160)) (node (lf 64327135043605) (lf 9371900862525073948744) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 8707709969688055742500) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7748434236364146507923) (lf 13691543628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 9150485875051465343020) (lf 34638576115755) (lf 34638576115755)) (node (lf 679963) (lf 129757338796140) (lf 679963) (lf 679963)) (node (lf 13872496543862660726840) (lf 855787295105073212) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 103364428988556) (lf 1080973874818842696) (lf 103364428988556) (lf 103364428988556)) (node (lf 97926681079912863791333380) (lf 136353133035596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 8707908112678497615880) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 1062977069367787624) (lf 3293449) (lf 3293449))) (node (node (lf 128104447385737) (lf 139648178307096) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710789) (lf 1080976068271767610) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 103365905334332) (lf 15772246187) (lf 15772246187)) (lf 3391821))) (node (node (node (lf 110512261111943) (lf 1008913529116033048) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015777091751) (lf 7600959370658021179432) (lf 105015777091751) (lf 105015777091751)) (node (lf 974931) (lf 9298113889528636407886) (lf 974931) (lf 974931)) (node (lf 16443662515) (lf 7010528451209908797478) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 16912769148) (lf 3691192343) (lf 3691192343)) (node (lf 4362592315) (lf 9150666019036560490540) (lf 4362592315) (lf 4362592315)) (node (lf 6510321741) (lf 1728720) (lf 6510321741) (lf 6510321741)) (node (lf 8523849851) (lf 1099008063262589036) (lf 8523849851) (lf 8523849851))) (node (node (lf 1400995) (lf 1080980471888609364) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 138553498501216) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 8707601870102859120652) (lf 16040911047) (lf 16040911047)) (lf 3408153)) (node (node (lf 1053936882281627786) (lf 1008889885857628184) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306155323533) (lf 1144037459110920250) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091627) (lf 127557308629096) (lf 139104396091627) (lf 139104396091627)) (lf 3539291))))) (node (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 7379562404179991855128) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 1144052852273938490) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 130307900154029) (lf 15570419816) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 900803497552822404) (lf 1144003925751349272) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015642841255) (lf 8265060171711282511912) (lf 105015642841255) (lf 105015642841255)) (node (lf 12618104419557378146326) (lf 9298276019115222040654) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 2007157) (lf 6936777503711955402790) (lf 2007157) (lf 2007157))) (node (node (lf 12282175639) (lf 17047249022) (lf 12282175639) (lf 12282175639)) (node (lf 69823350956087) (lf 9372080991117006307372) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843423) (lf 16376389748) (lf 1843423) (lf 1843423)) (node (lf 17114833147) (lf 7010609522600271380530) (lf 17114833147) (lf 17114833147))) (node (node (lf 88255274378863047984037892) (lf 1117015863829921888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512007) (lf 138555109113976) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 6789167508031340363788) (lf 1908841) (lf 1908841)) (lf 3359007))) (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511141) (lf 9150503878454858579992) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125297862) (lf 8265069192104676802624) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007367613317292) (lf 6567788577942053109796) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7453250302387237781643) (lf 94568939208748) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279136281) (lf 109962706092076) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777753) (lf 122607358803980) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980628) (lf 855780697632653354) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12416393367) (lf 112163272884282) (lf 12416393367) (lf 12416393367)) (node (lf 139650863194294) (lf 14227767354) (lf 139650863194294) (lf 139650863194294)) (node (lf 1990885) (lf 1062927586512699400) (lf 1990885) (lf 1990885)) (node (lf 139104664527037) (lf 1098992670636671032) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1035927981128999074) (lf 7822176175558769311768) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128106595147913) (lf 9150503894947532996662) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803301) (lf 7010609501709550452748) (lf 136905372803301) (lf 136905372803301)) (lf 3178809))) (node (node (node (lf 11074183301) (lf 3539321) (lf 11074183301) (lf 11074183301)) (node (lf 7449600043) (lf 9150666008041444212760) (lf 7449600043) (lf 7449600043)) (node (lf 1080978823360118984) (lf 9372026958916594040896) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1080995317913796814) (lf 114361021792292) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 113259295359110) (lf 12214362166) (lf 113259295359110) (lf 113259295359110)) (node (lf 136901614182553) (lf 900814488306401324) (lf 136901614182553) (lf 136901614182553)) (node (lf 16711950553) (lf 122609506533418) (lf 16711950553) (lf 16711950553)) (node (lf 17114783975) (lf 8707718980185845383210) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269907) (lf 1008913531800387648) (lf 1269907) (lf 1269907)) (node (lf 12953559225) (lf 113263120072776) (lf 12953559225) (lf 12953559225)) (node (lf 7047258181) (lf 1044931879700856840) (lf 7047258181) (lf 7047258181)) (node (lf 1148555360443547838) (lf 936856487383826494) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 101716168335525) (lf 100065759117336) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302231115) (lf 1144019866924613690) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 846766899429081124) (lf 1925227) (lf 1925227)) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 878294296514854936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133053122240674) (lf 136350717116456) (lf 133053122240674) (lf 133053122240674)) (node (lf 119311307415701) (lf 9372081006510169096264) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057856689) (lf 104464611000356) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1243039678052057092) (lf 14228414548) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 68723570860077) (lf 7822347323339725979692) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827019) (lf 14966784056) (lf 1827019) (lf 1827019)) (node (lf 136905641238745) (lf 1062953977476120638) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 157234323734550) (lf 1144024269602144328) (lf 157234323734550) (lf 157234323734550)) (node (lf 112713432342661) (lf 131955220676686) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 792714907673067532) (lf 15369543845) (lf 15369543845)) (node (lf 3326221) (lf 16376266868) (lf 3326221) (lf 3326221))) (node (node (lf 8560118009301034123428) (lf 7822239225953552613400) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12249124504285601153092) (lf 1080977167783411770) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68726792478797) (lf 855785093800116280) (lf 68726792478797) (lf 68726792478797)) (lf 3457359)))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 9150449835259330035736) (lf 59926403964941) (lf 59926403964941)) (node (lf 1504262753983479878) (lf 8265042170506912530496) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 139104396091597) (lf 7231862348601457147924) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1138699) (lf 819747502097350696) (lf 1138699) (lf 1138699)) (node (lf 135802505322663) (lf 9298086847040151207976) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023641) (lf 9372026969911710318676) (lf 2023641) (lf 2023641)) (node (lf 13724936101522781798484) (lf 7010609516003201613862) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1253401) (lf 900827140072210486) (lf 1253401) (lf 1253401)) (node (lf 4228341815) (lf 112162400469046) (lf 4228341815) (lf 4228341815)) (node (lf 193520556802136) (lf 9002641686692668473352) (lf 193520556802136) (lf 193520556802136)) (node (lf 17114816747) (lf 8560145031993947045938) (lf 17114816747) (lf 17114816747))) (node (node (lf 125905692598437) (lf 1144037461594194016) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 900819985864540214) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129453998121) (lf 93467883945996) (lf 62129453998121) (lf 62129453998121)) (lf 3490079))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 130304812916909) (lf 8855364980474223640600) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092016033906830) (lf 9371873836529263165504) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 792727003911766052) (lf 7584211023) (lf 7584211023))) (node (node (lf 5167751181) (lf 918841537910636588) (lf 5167751181) (lf 5167751181)) (node (lf 66524279021593) (lf 131952938975276) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973385241) (lf 1728654) (lf 5973385241) (lf 5973385241)) (node (lf 8523817079) (lf 6936777505910978658346) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563877013) (lf 113262784528442) (lf 14563877013) (lf 14563877013)) (node (lf 17047216310) (lf 16912449594) (lf 17047216310) (lf 17047216310)) (node (lf 1990887) (lf 81372987424776) (lf 1990887) (lf 1990887)) (node (lf 1139548161054703804) (lf 130854232637496) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1384489) (lf 9371702677753190219800) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 9150593966940080570422) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899561) (lf 8707718963693170966540) (lf 136904835899561) (lf 136904835899561)) (lf 3522875))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 106114751766697) (lf 9372080980121890029592) (lf 106114751766697) (lf 106114751766697)) (node (lf 696403) (lf 9298077857433082495048) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 6936777502612443775012) (lf 1974385) (lf 1974385))) (node (node (lf 2228232) (lf 548922) (lf 2228232) (lf 2228232)) (node (lf 1116994424628641944) (lf 1080958476085575724) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 16711884953) (lf 122608164405308) (lf 16711884953) (lf 16711884953)) (node (lf 2039929) (lf 9003074050948594499626) (lf 2039929) (lf 2039929))) (node (node (lf 1548443) (lf 1135014321366990912) (lf 1548443) (lf 1548443)) (node (lf 565315) (lf 136352864600136) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 8560145008904202862600) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 129755123646526) (lf 3162371) (lf 3162371))) (node (node (lf 97318121824393) (lf 112160387203096) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772262603) (lf 1008916274136809530) (lf 15772262603) (lf 15772262603)) (node (lf 16846266603) (lf 846767998940708902) (lf 16846266603) (lf 16846266603)) (lf 3342661))) (node (node (node (lf 1677795333) (lf 13087473688) (lf 1677795333) (lf 1677795333)) (node (lf 34638441930803) (lf 9371765736944066543656) (lf 34638441930803) (lf 34638441930803)) (node (lf 1098997070630109332) (lf 9150593979034708475980) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1085498367919587504) (lf 13959987236) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10268876933) (lf 15033720928) (lf 10268876933) (lf 10268876933)) (node (lf 12953559213) (lf 9150539918246993887276) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 12751364158) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933528) (lf 114362364067908) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15033958552) (lf 1008918479804039244) (lf 15033958552) (lf 15033958552)) (node (lf 117111747289221) (lf 123159530176596) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 6272631652368769122316) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 130857722298476) (lf 3490065) (lf 3490065))) (node (node (lf 8560118009301034107016) (lf 9297978751853001097240) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912724082885) (lf 1008922871206674490) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930605) (lf 1044938477173276732) (lf 68727060930605) (lf 68727060930605)) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 1597575) (lf 1597575)) (node (lf 59927477723149) (lf 7600959361861928157208) (lf 59927477723149) (lf 59927477723149)) (node (lf 1504262753983479878) (lf 9371846814931498893376) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 139104127590573) (lf 103364025614356) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403029131) (lf 918841537642201128) (lf 10403029131) (lf 10403029131)) (node (lf 9076626847213796245654) (lf 9298167911833444024360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 9372026976508780085344) (lf 1728663) (lf 1728663)) (node (lf 139104933028069) (lf 107763280150566) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330428896601853558792) (lf 1008913531129298998) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8523341883) (lf 131953610063926) (lf 8523341883) (lf 8523341883)) (node (lf 23623114840) (lf 747675612596191240) (lf 23623114840) (lf 23623114840)) (node (lf 68727329366077) (lf 1098992670234017842) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1026913085091496068) (lf 1135039060579942512) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12101532535098123534404) (lf 1080963973643714614) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 108807456308923179341512744) (lf 114361021595660) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260709))) (node (node (node (lf 4630814725) (lf 3309941) (lf 4630814725) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 8265096191712208519192) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573321) (lf 9298113881832055013440) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192090831) (lf 7010528450110397169700) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11610988677) (lf 1008913530458210348) (lf 11610988677) (lf 11610988677)) (node (lf 106115288719513) (lf 819749694074175532) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120901705) (lf 122607359000612) (lf 8120901705) (lf 8120901705)) (node (lf 8523800679) (lf 97867943788586) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563877001) (lf 136347495456826) (lf 14563877001) (lf 14563877001)) (node (lf 1441187619047702584) (lf 113262583201856) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 792724803009429512) (lf 1925315) (lf 1925315)) (node (lf 1720444884832141374) (lf 107764756545596) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 31338833174537) (lf 7379472332187444281368) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035209) (lf 900825483422728250) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789159081) (lf 8707745985290935238668) (lf 132506789159081) (lf 132506789159081)) (lf 3375425))) (node (node (node (lf 10134560903) (lf 3539325) (lf 10134560903) (lf 10134560903)) (node (lf 105564995944616) (lf 11274764328) (lf 105564995944616) (lf 105564995944616)) (node (lf 1990867) (lf 9371873840927309676616) (lf 1990867) (lf 1990867)) (node (lf 202317723713640) (lf 101166076067876) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 10134659219) (lf 13423108168) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 7600959372857044434988) (lf 33539064487979) (lf 33539064487979)) (node (lf 761883) (lf 14161674416) (lf 761883) (lf 761883)) (node (lf 13872496543863466164312) (lf 114361558761528) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220749) (lf 954873083104755784) (lf 1220749) (lf 1220749)) (node (lf 1613893) (lf 116561923440716) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 107761266884616) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 129755526299716) (lf 3350935) (lf 3350935))) (node (node (lf 128104984289445) (lf 131951596797976) (lf 128104984289445) (lf 128104984289445)) (node (lf 15772246155) (lf 1144024264971190330) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 846770197963964458) (lf 16040943819) (lf 16040943819)) (lf 3424585))) (node (node (node (lf 79791760605869319544422404) (lf 918841536568459288) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 105015777091763) (lf 1144006672785031208) (lf 105015777091763) (lf 105015777091763)) (node (lf 974937) (lf 9372062994310682837068) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 130852890460196) (lf 7852679219) (lf 7852679219))) (node (node (lf 954846693886673028) (lf 16107724912) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138551351550124) (lf 9150593961442522431532) (lf 138551351550124) (lf 138551351550124)) (node (lf 2056347) (lf 13154017348) (lf 2056347) (lf 2056347)) (node (lf 1121531562716496056) (lf 130855843790958) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 417827) (lf 1144026466477916236) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 139652204838996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 6936714439023520940044) (lf 15638257863) (lf 15638257863)) (lf 3293461)) (node (node (lf 129204227498123) (lf 918817891968040984) (lf 129204227498123) (lf 129204227498123)) (node (lf 130305886871693) (lf 1080987063388209210) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623630630988) (lf 114362363789380) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3424599)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 9298059816646293913624) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858267791) (lf 9150503900445091135552) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298240007368016167084) (lf 13959856148) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476787339) (lf 1144006675268616232) (lf 11476787339) (lf 11476787339)) (node (lf 35737953558569) (lf 9372080988917983051816) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023623) (lf 122607358771208) (lf 2023623) (lf 2023623)) (node (lf 9298276040563618513108) (lf 129753513033766) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10330573028832560971784) (lf 107215269134394) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8523341879) (lf 12885426234) (lf 8523341879) (lf 8523341879)) (node (lf 942187) (lf 828740405889007624) (lf 942187) (lf 942187)) (node (lf 114852565098911132447113276) (lf 103366441533496) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100616656707719) (lf 756688304174596120) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455614661) (lf 9150449851752004452406) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404841) (lf 7010564465713276665868) (lf 132506789404841) (lf 132506789404841)) (lf 3457327))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 8855446045267516456984) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178579145) (lf 9298167925027583557696) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773485263) (lf 801737501701455908) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113259295359110) (lf 1116999921515298860) (lf 113259295359110) (lf 113259295359110)) (node (lf 136901614297241) (lf 8855256905078282829868) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564368585) (lf 14966620196) (lf 14564368585) (lf 14564368585)) (node (lf 16712130791) (lf 7010609518202224869418) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 139651063988282) (lf 1269787) (lf 1269787)) (node (lf 12953575613) (lf 136352327729216) (lf 12953575613) (lf 12953575613)) (node (lf 8929278100447367282850) (lf 93467615510536) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204578889919) (lf 9003074060844199149628) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 57728185999397) (lf 8855211858086892765208) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262138234951729288) (lf 1008911876090232890) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8855486620552901755048) (lf 9003074034455920082956) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506497))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (node (lf 1080969475564863656) (lf 113260972589096) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 102762974726248130400632900) (lf 9150593976835685220424) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107185) (lf 103365099356196) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1220629) (lf 13690830915) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 9298059827641410191404) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007691) (lf 134154580000884) (lf 1007691) (lf 1007691)) (node (lf 13872496542763149099064) (lf 114361827196988) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 19193348118) (lf 1117002669690388552) (lf 19193348118) (lf 19193348118)) (node (lf 97926681115941660810297348) (lf 138552156323916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 127552476479496) (lf 15906676933) (lf 15906676933)) (node (lf 3391755) (lf 1071984268622545000) (lf 3391755) (lf 3391755))) (node (node (lf 101716705222793) (lf 819738698957897752) (lf 101716705222793) (lf 101716705222793)) (node (lf 42336231399437) (lf 1117004865827602490) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 104465416962110) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457357))) (node (node (node (lf 92919001325701) (lf 1080971123154092056) (lf 92919001325701) (lf 92919001325701)) (node (lf 105015777091735) (lf 7822320299542938452008) (lf 105015777091735) (lf 105015777091735)) (node (lf 679959) (lf 9371900865823608832078) (lf 679959) (lf 679959)) (node (lf 16846348531) (lf 828759099599945766) (lf 16846348531) (lf 16846348531))) (node (node (lf 188423) (lf 16913031292) (lf 188423) (lf 188423)) (node (lf 4362592315) (lf 9298239971626505338924) (lf 4362592315) (lf 4362592315)) (node (lf 8389402717) (lf 1827024) (lf 8389402717) (lf 8389402717)) (node (lf 8389615723) (lf 15839133804) (lf 8389615723) (lf 8389615723))) (node (node (lf 1466531) (lf 1117009268907638868) (lf 1466531) (lf 1466531)) (node (lf 5302198343) (lf 139653010145376) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 90169349013516) (lf 16040911015) (lf 16040911015)) (lf 3424537)) (node (node (lf 1053936882281627786) (lf 1080947480969297944) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886822541) (lf 1135039055815114810) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873101) (lf 129756331884652) (lf 132507057873101) (lf 132507057873101)) (lf 3318163))))) (node (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 59926403964965) (lf 7527136356769936703512) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062963875027648652) (lf 7527172407557188288576) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 139104396091621) (lf 15838855276) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 900812293645844612) (lf 1144021517937393688) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105015642841239) (lf 9150503887250951602216) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777875) (lf 9372062995410194464846) (lf 1777875) (lf 1777875)) (node (lf 68727597867123) (lf 7010564480006927826982) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282159251) (lf 100066497347638) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 12214288438) (lf 532543) (lf 532543)) (node (lf 1827023) (lf 792710509358055432) (lf 1827023) (lf 1827023)) (node (lf 16980599027) (lf 8560136024794692288562) (lf 16980599027) (lf 16980599027))) (node (node (lf 10773348921001831055364) (lf 1117015865977405536) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503843527) (lf 139654620758136) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642343) (lf 6936741460621285212172) (lf 66528037642343) (lf 66528037642343)) (lf 3408159))) (node (node (node (lf 2483101701) (lf 3162479) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 9298077831044803428376) (lf 97318390243469) (lf 97318390243469)) (node (lf 8191291231262545068174) (lf 8855365002464456196160) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 7010510435711887654948) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 107213926907948) (lf 1155085) (lf 1155085)) (node (lf 35737953443865) (lf 112161729380396) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288981) (lf 950363984375562252) (lf 6510288981) (lf 6510288981)) (node (lf 1135043461982748884) (lf 114361021841450) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 101715094462601) (lf 113254932627491) (lf 101715094462601) (lf 101715094462601)) (node (lf 139650863194294) (lf 15033172026) (lf 139650863194294) (lf 139650863194294)) (node (lf 1876163) (lf 1071934785767456776) (lf 1876163) (lf 1876163)) (node (lf 139105000128748) (lf 13960151096) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1035920284480454790) (lf 8264898033328603856920) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 119311039013061) (lf 9298077847537477845046) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789388489) (lf 8707709956493916209164) (lf 132506789388489) (lf 132506789388489)) (lf 3227961))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 7449600039) (lf 9372026936926361485336) (lf 7449600039) (lf 7449600039)) (node (lf 1080987069898670284) (lf 9298276011418640646208) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1144046262788374734) (lf 1044931881579905060) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 18253709320) (lf 13087719478) (lf 18253709320) (lf 18253709320)) (node (lf 864792845495894168) (lf 927836086473277484) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272217) (lf 14161362986) (lf 15101272217) (lf 15101272217)) (node (lf 17114783927) (lf 104465013653546) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269899) (lf 1080969474624847936) (lf 1269899) (lf 1269899)) (node (lf 12953559217) (lf 116561655005256) (lf 12953559217) (lf 12953559217)) (node (lf 7047258149) (lf 11812274184) (lf 7047258149) (lf 7047258149)) (node (lf 1148555359906676926) (lf 107764890763326) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 92919941079177) (lf 10201022488) (lf 92919941079177) (lf 92919941079177)) (node (lf 7181279307) (lf 918844280247222330) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 855774098683838500) (lf 7449976939) (lf 7449976939)) (lf 3227973))) (node (node (node (lf 1122313) (lf 774708756306296856) (lf 1122313) (lf 1122313)) (node (lf 1089971177395601554) (lf 138549740404776) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 9150512914241415659596) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057660081) (lf 107763145932836) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268876947) (lf 14227767363) (lf 10268876947) (lf 10268876947)) (node (lf 68723839311917) (lf 8265069181109560524844) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056415) (lf 122609506680892) (lf 2056415) (lf 2056415)) (node (lf 136905641238713) (lf 1071961176730878014) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1581209) (lf 927853686511222860) (lf 1581209) (lf 1581209)) (node (lf 125908377215173) (lf 136353267253326) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 7010429357724455305228) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 9003074085033454960744) (lf 3375377) (lf 3375377))) (node (node (lf 8560081976655523119240) (lf 8264961083723387158552) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12249052438445024641036) (lf 1117005965339246650) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727060930661) (lf 12349194296) (lf 68727060930661) (lf 68727060930661)) (lf 3490127)))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1138823) (lf 1138823)) (node (lf 33538124849165) (lf 9298023787849274884120) (lf 33538124849165) (lf 33538124849165)) (node (lf 183623744045126) (lf 8855337980866691924032) (lf 183623744045126) (lf 183623744045126)) (node (lf 139104396091565) (lf 792727002838024212) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2885787659) (lf 878301994170105896) (lf 2885787659) (lf 2885787659)) (node (lf 7010591510958326464662) (lf 8265096200508301541416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777815) (lf 9298276022413756923988) (lf 1777815) (lf 1777815)) (node (lf 139104933028083) (lf 103365233573926) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13745439023113) (lf 918834390481076278) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341815) (lf 113261912113206) (lf 4228341815) (lf 4228341815)) (node (lf 193520556802136) (lf 76974940848136) (lf 193520556802136) (lf 193520556802136)) (node (lf 1144052860663513322) (lf 8707718984583891894322) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 774711505958748292) (lf 1144037463741677664) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1646665) (lf 918834384642457654) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 828759097855115276) (lf 66527500509225) (lf 66527500509225)) (lf 3522847))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 9150512885654113337368) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858317001) (lf 8265096213702441074752) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523735119) (lf 6567806592340562624548) (lf 8523735119) (lf 8523735119))) (node (node (lf 9887797121270128132100) (lf 954857689941966892) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11511308769138242404392) (lf 136350985551916) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510288969) (lf 1826958) (lf 6510288969) (lf 6510288969)) (node (lf 8121147495) (lf 7010564482205951082538) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715094446217) (lf 123158389325882) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581121) (lf 17046683706) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 792723703497785352) (lf 1892547) (lf 1892547)) (node (lf 139104597409980) (lf 134152767569976) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 31338833174565) (lf 94568200896536) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595131529) (lf 9298167919530025418806) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 8781505939988143390732) (lf 128108474212521) (lf 128108474212521)) (lf 3244349))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 132503030833321) (lf 94569274638376) (lf 132503030833321) (lf 132503030833321)) (node (lf 679955) (lf 7822347338732888768584) (lf 679955) (lf 679955)) (node (lf 62129856946281) (lf 7010564478907416199204) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 18253709320) (lf 1597498) (lf 18253709320) (lf 18253709320)) (node (lf 1116998273120665752) (lf 1116987273641410604) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 9150593986187708924056) (lf 116011228856382) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 66528440393833) (lf 129753781469226) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10403094669) (lf 1144021520621748288) (lf 10403094669) (lf 10403094669)) (node (lf 1614019) (lf 138551887888456) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 8707718961494147710984) (lf 7852564517) (lf 7852564517)) (node (lf 3227907) (lf 130854635290686) (lf 3227907) (lf 3227907))) (node (node (lf 128104984289447) (lf 113259898847256) (lf 128104984289447) (lf 128104984289447)) (node (lf 13758980235) (lf 1080973869248479290) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 855775198195466278) (lf 15906726091) (lf 15906726091)) (lf 3293511))) (node (node (node (lf 2751668233) (lf 89620398686232) (lf 2751668233) (lf 2751668233)) (node (lf 31339772796967) (lf 900812289283145768) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098995421161226388) (lf 9298167931624653324364) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1085498367919390896) (lf 127554355527716) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14295441557) (lf 15033172035) (lf 14295441557) (lf 14295441557)) (node (lf 139101174472877) (lf 9298113870836938735660) (lf 139101174472877) (lf 139101174472877)) (node (lf 1728667) (lf 14161526846) (lf 1728667) (lf 1728667)) (node (lf 1121531563521933496) (lf 13154779204) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1335331) (lf 1080976073842098252) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 131955623329876) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927719) (lf 792723703766220812) (lf 7449927719) (lf 7449927719)) (node (lf 3522833) (lf 134156257230956) (lf 3522833) (lf 3522833))) (node (node (lf 1400875) (lf 9371765728147973521432) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 1117009263874179130) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722466349) (lf 12617629756) (lf 62129722466349) (lf 62129722466349)) (lf 3473749)))) (node (node (node (node (lf 1204363) (lf 3228009) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 7822320290746845429784) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967755) (lf 7600977398250670227520) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307497500845) (lf 107762072190996) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476770955) (lf 1008898686447255592) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651826838) (lf 9371954888128416448552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827015) (lf 9298276029010826690656) (lf 1827015) (lf 1827015)) (node (lf 139104933028053) (lf 1044949473900167206) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330573011789929414664) (lf 1144014371850010678) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8523341883) (lf 136351656640566) (lf 8523341883) (lf 8523341883)) (node (lf 15101272273) (lf 765690011105705992) (lf 15101272273) (lf 15101272273)) (node (lf 14020088513050675347548) (lf 13960101938) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1026915284114751620) (lf 1135043458626453624) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460469257547055112) (lf 1116992771199549494) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 108807751456828358694338600) (lf 1062946278478807052) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309861))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486564) (lf 9150539907251877609496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178595529) (lf 9371900858127027437632) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735783) (lf 936842191987621924) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13758734477) (lf 1080958479508570156) (lf 13758734477) (lf 13758734477)) (node (lf 136902151184567) (lf 7527091331768779194412) (lf 136902151184567) (lf 136902151184567)) (node (lf 5973286937) (lf 116012436717604) (lf 5973286937) (lf 5973286937)) (node (lf 8523800631) (lf 7010591503803715354666) (lf 8523800631) (lf 8523800631))) (node (node (lf 14564139161) (lf 136352529055802) (lf 14564139161) (lf 14564139161)) (node (lf 175926223028284) (lf 116561118134336) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925283) (lf 91268592222216) (lf 1925283) (lf 1925283)) (node (lf 1720444884832075838) (lf 1062963873886076988) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 57728185999399) (lf 7600833261072361553944) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443769540) (lf 918839882200645690) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 1062963870664851468) (lf 136904835670185) (lf 136904835670185)) (lf 3408193))) (node (node (node (lf 11208302727) (lf 3359103) (lf 11208302727) (lf 11208302727)) (node (lf 131953275011240) (lf 105564391079976) (lf 131953275011240) (lf 131953275011240)) (node (lf 1728659) (lf 8265096218100487585864) (lf 1728659) (lf 1728659)) (node (lf 202317723697256) (lf 7010609514903689986084) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 12013707411) (lf 13423370312) (lf 12013707411) (lf 12013707411)) (node (lf 33539064422427) (lf 7822320301741961707564) (lf 33539064422427) (lf 33539064422427)) (node (lf 680011) (lf 127558315540584) (lf 680011) (lf 680011)) (node (lf 13872496543863466164280) (lf 1044936280431722552) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1548437) (lf 954873085252239432) (lf 1548437) (lf 1548437)) (node (lf 46734412161093) (lf 123158993305676) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 1044949471886901256) (lf 15638241477) (lf 15638241477)) (node (lf 3514795) (lf 130855037943876) (lf 3514795) (lf 3514795))) (node (node (lf 101716168319113) (lf 136349643374616) (lf 101716168319113) (lf 101716168319113)) (node (lf 8634004080183119200394) (lf 927853678659469370) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 855777397218721834) (lf 16040943787) (lf 16040943787)) (lf 3457353))) (node (node (node (lf 92919001325703) (lf 954870333587488792) (lf 92919001325703) (lf 92919001325703)) (node (lf 101717107957911) (lf 7379562412976084877352) (lf 101717107957911) (lf 101717107957911)) (node (lf 729111) (lf 8855392031758801862734) (lf 729111) (lf 729111)) (node (lf 16577896691) (lf 134151425392676) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 16644333688) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 9298167914032467279916) (lf 1564735) (lf 1564735)) (node (lf 1126021966727823514) (lf 14966882372) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 1121530463204868280) (lf 1704112) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1351843) (lf 1144026468625399884) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 131956428636256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 7010501415318493364236) (lf 15638257831) (lf 15638257831)) (lf 3326229)) (node (node (lf 94569476931722) (lf 927825091356999704) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323589) (lf 1117015860944044090) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824881924623630630956) (lf 1071964472984059972) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3359067)))) (node (node (node (node (lf 7158066364012550996100) (lf 3195245) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 9371846792941266337816) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967695) (lf 9298077853035035983936) (lf 131405666967695) (lf 131405666967695)) (node (lf 8855504637150434525356) (lf 129752305074196) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13624270987) (lf 11544059948) (lf 13624270987) (lf 13624270987)) (node (lf 35737953558553) (lf 100067101294636) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630359) (lf 14161084424) (lf 1630359) (lf 1630359)) (node (lf 1135043461982863588) (lf 130853024677926) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10268893333) (lf 109962102112314) (lf 10268893333) (lf 10268893333)) (node (lf 1040447) (lf 13422362682) (lf 1040447) (lf 1040447)) (node (lf 106994141370981130044981282) (lf 882783601417551880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245805) (lf 104465953177656) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 127005875314855) (lf 7084306412609045069848) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147973) (lf 9371810780636921724982) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 8707691942095406694412) (lf 136904835915977) (lf 136904835915977)) (lf 3162419))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 9150593950447406153752) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353741) (lf 9371954901322555981888) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452495) (lf 828759099465728036) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 113259295359110) (lf 1135014320024813612) (lf 113259295359110) (lf 113259295359110)) (node (lf 106115288604825) (lf 9150404810258172526636) (lf 106115288604825) (lf 106115288604825)) (node (lf 16711885013) (lf 122607359016998) (lf 16711885013) (lf 16711885013)) (node (lf 16712130743) (lf 936852087995072554) (lf 16712130743) (lf 16712130743))) (node (node (lf 221203) (lf 900827140743299136) (lf 221203) (lf 221203)) (node (lf 106115691389105) (lf 138551351017536) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 801737499822407688) (lf 1876069) (lf 1876069)) (node (lf 140204578824383) (lf 129754989428796) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727112224777) (lf 9150359763266782461976) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 1080969471201902650) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150634525732254580904) (lf 129751768203276) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3522881))) (node (node (node (lf 13355835527) (lf 3473791) (lf 13355835527) (lf 13355835527)) (node (lf 11289920813158002606098) (lf 116559507521576) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102762089264516544363790356) (lf 9298239987019668127816) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074449) (lf 8560145024297365651492) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46730922074117) (lf 13825761358) (lf 46730922074117) (lf 46730922074117)) (node (lf 1548349) (lf 9371846803936382615596) (lf 1548349) (lf 1548349)) (node (lf 614427) (lf 1728688) (lf 614427) (lf 614427)) (node (lf 136905775554793) (lf 1062952877964492860) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 157234323734550) (lf 1117002671837872200) (lf 157234323734550) (lf 157234323734550)) (node (lf 97926681115943859833552900) (lf 139651667968076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 129751499767816) (lf 15906676901) (lf 15906676901)) (node (lf 3178765) (lf 15570960488) (lf 3178765) (lf 3178765))) (node (node (lf 128105521225897) (lf 7379517368183718068248) (lf 128105521225897) (lf 128105521225897)) (node (lf 59929625468997) (lf 1135019264605519930) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941613) (lf 13960085646) (lf 1941613) (lf 1941613)) (lf 3359055))) (node (node (node (lf 110511187370117) (lf 1116982327987077144) (lf 110511187370117) (lf 110511187370117)) (node (lf 135802505339063) (lf 8265042157312772997160) (lf 135802505339063) (lf 135802505339063)) (node (lf 974919) (lf 9150593980134220103758) (lf 974919) (lf 974919)) (node (lf 16577880243) (lf 855780697364217894) (lf 16577880243) (lf 16577880243))) (node (node (lf 450583) (lf 17046683683) (lf 450583) (lf 450583)) (node (lf 69823350956091) (lf 9372026947921477763116) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820749) (lf 15570985064) (lf 6241820749) (lf 6241820749)) (node (lf 8389615675) (lf 15973351534) (lf 8389615675) (lf 8389615675))) (node (node (lf 1351717) (lf 1135023667417153620) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 136355548954736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 7010510422517748121612) (lf 16577781927) (lf 16577781927)) (lf 3473689)) (node (node (lf 128654337392778) (lf 1116976278525132824) (lf 128654337392778) (lf 128654337392778)) (node (lf 1062963875027697860) (lf 1144046255204073530) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057873069) (lf 130855843512430) (lf 132507057873069) (lf 132507057873069)) (lf 3375457))))) (node (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 33538124898317) (lf 7600923333064909127704) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695823) (lf 7600959383852160712768) (lf 1695823) (lf 1695823)) (node (lf 132507057823949) (lf 15973073006) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 900812294652502150) (lf 11275624488) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 100617327796375) (lf 9371864816135868874792) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827033) (lf 9372081009808703979598) (lf 1827033) (lf 1827033)) (node (lf 68727597867109) (lf 8560090982201348735014) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12282159239) (lf 864791194952532022) (lf 12282159239) (lf 12282159239)) (node (lf 8523358271) (lf 105565330604086) (lf 8523358271) (lf 8523358271)) (node (lf 2089183) (lf 7231754255613330292744) (lf 2089183) (lf 2089183)) (node (lf 16980599019) (lf 103366038880306) (lf 16980599019) (lf 16980599019))) (node (node (lf 10773348923200854310916) (lf 1135030262339436640) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893165191) (lf 139654889193596) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642313) (lf 7010528436916257636364) (lf 66528037642313) (lf 66528037642313)) (lf 3440927))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 9371864807339775852568) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297806) (lf 9150512907644345892928) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574799) (lf 936839992964333604) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5167489035) (lf 900814494413422636) (lf 5167489035) (lf 5167489035)) (node (lf 66524816023593) (lf 116559775957036) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973385289) (lf 14161412238) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 1062946280492073002) (lf 2023543) (lf 2023543))) (node (node (lf 10268876937) (lf 113260637044794) (lf 10268876937) (lf 10268876937)) (node (lf 17047224511) (lf 16107044922) (lf 17047224511) (lf 17047224511)) (node (lf 1876131) (lf 1098956383531728904) (lf 1876131) (lf 1876131)) (node (lf 139105000128700) (lf 127555697705016) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 8486322021408760414342) (lf 9150341748868272947224) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035269) (lf 9371864823832450269238) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388457) (lf 103363488743436) (lf 132506789388457) (lf 132506789388457)) (lf 3359035))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 166033638277162) (lf 9298275989428408090648) (lf 166033638277162) (lf 166033638277162)) (node (lf 1080987069898670280) (lf 9372062987713613070400) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1144046262788341966) (lf 1062946280089419812) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 18253709320) (lf 475171) (lf 18253709320) (lf 18253709320)) (node (lf 1116998273120780456) (lf 954857684640153644) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16711885001) (lf 122607895969848) (lf 16711885001) (lf 16711885001)) (node (lf 16577781943) (lf 1062963872678117418) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269909) (lf 1080971125838446656) (lf 1269909) (lf 1269909)) (node (lf 12953526449) (lf 123158724870216) (lf 12953526449) (lf 12953526449)) (node (lf 7315693637) (lf 101164197019656) (lf 7315693637) (lf 7315693637)) (node (lf 1148553160883421374) (lf 13960200254) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 128104447402149) (lf 105563317338136) (lf 128104447402149) (lf 128104447402149)) (node (lf 5167996939) (lf 927851479636181050) (lf 5167996939) (lf 5167996939)) (node (lf 7315742763) (lf 114360216305700) (lf 7315742763) (lf 7315742763)) (lf 3260741))) (node (node (node (lf 1677795335) (lf 878296495538143256) (lf 1677795335) (lf 1677795335)) (node (lf 133052920774802) (lf 139649252048936) (lf 133052920774802) (lf 133052920774802)) (node (lf 1098997070630109380) (lf 9371873843126332932172) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132506789224625) (lf 1044949473765949476) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117108257235091) (lf 14228676692) (lf 117108257235091) (lf 117108257235091)) (node (lf 1423172670715281452) (lf 8265096202707324796972) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1826971) (lf 14161510460) (lf 1826971) (lf 1826971)) (node (lf 136905641107641) (lf 1098982774495150142) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1843353) (lf 954875284275494988) (lf 1843353) (lf 1843353)) (node (lf 117111478853765) (lf 138552290541646) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 7231790286609372577804) (lf 7449944167) (lf 7449944167)) (node (lf 3440913) (lf 130857453863016) (lf 3440913) (lf 3440913))) (node (node (lf 8560118005452542083208) (lf 8855256894083166552088) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249124504285601153036) (lf 1135020364117164090) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129722662989) (lf 855787292823371836) (lf 62129722662989) (lf 62129722662989)) (lf 3539279)))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (node (lf 59927477723173) (lf 9371810764144247308312) (lf 59927477723173) (lf 59927477723173)) (node (lf 183625824460874) (lf 9150485886046581620800) (lf 183625824460874) (lf 183625824460874)) (node (lf 132507057627309) (lf 7010528441314304147476) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9814001136677395988491) (lf 92369915953192) (lf 9814001136677395988491) (lf 9814001136677395988491)) (node (lf 9076653869361651925158) (lf 9298113868637915480104) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728711) (lf 9150666047623862812768) (lf 1728711) (lf 1728711)) (node (lf 136905641320661) (lf 8560145025396877279270) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 31337759301641) (lf 918841538581725238) (lf 31337759301641) (lf 31337759301641)) (node (lf 69823216705591) (lf 116560447045686) (lf 69823216705591) (lf 69823216705591)) (node (lf 193520556802136) (lf 666610819303374856) (lf 193520556802136) (lf 193520556802136)) (node (lf 2072701) (lf 104465550524466) (lf 2072701) (lf 2072701))) (node (node (lf 1026915284316102818) (lf 1117024662070427760) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729259987013) (lf 954863182198292534) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820872) (lf 846773496364630028) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (node (lf 103915460010125) (lf 9298086838244058185752) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573325) (lf 8855392024062220468288) (lf 123709085573325) (lf 123709085573325)) (node (lf 110621361578709332567834702) (lf 6789167521225479897124) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 11610988683) (lf 954870334929666092) (lf 11610988683) (lf 11610988683)) (node (lf 11511308765289750265880) (lf 138550008840236) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8120967257) (lf 116010289102868) (lf 8120967257) (lf 8120967257)) (node (lf 8121147447) (lf 8560090984400371990570) (lf 8121147447) (lf 8121147447))) (node (node (lf 119309428007061) (lf 131954482479162) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738356260921) (lf 109964048269376) (lf 35738356260921) (lf 35738356260921)) (node (lf 1892515) (lf 7010501413119470108680) (lf 1892515) (lf 1892515)) (node (lf 2089087) (lf 8707718990081450033212) (lf 2089087) (lf 2089087))) (node (node (lf 22542605918217) (lf 6715389545532692463640) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668971721) (lf 9371954895824997842998) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803273) (lf 9002866868873060663308) (lf 136905372803273) (lf 136905372803273)) (lf 3277117))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (node (lf 132504104607917) (lf 9150359772062875484200) (lf 132504104607917) (lf 132504104607917)) (node (lf 1745107) (lf 9150512912042392404040) (lf 1745107) (lf 1745107)) (node (lf 1657386792662171752) (lf 8560090981101837107236) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1812111379) (lf 12886237248) (lf 1812111379) (lf 1812111379)) (node (lf 34638710399027) (lf 1135001672419328044) (lf 34638710399027) (lf 34638710399027)) (node (lf 761931) (lf 122608298623038) (lf 761931) (lf 761931)) (node (lf 66528440295481) (lf 134151828045866) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12684845205) (lf 918844280247222307) (lf 12684845205) (lf 12684845205)) (node (lf 1630403) (lf 139651399532616) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 8781505937789120135176) (lf 6778560549) (lf 6778560549)) (node (lf 3260675) (lf 134153170223166) (lf 3260675) (lf 3260675))) (node (node (lf 101716705222821) (lf 116558433779736) (lf 101716705222821) (lf 101716705222821)) (node (lf 15772278987) (lf 1117002666804314170) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 114360350523430) (lf 15906726059) (lf 15906726059)) (lf 3375433))) (node (node (node (lf 4899151881) (lf 107212584730648) (lf 4899151881) (lf 4899151881)) (node (lf 93696104730989123407855638) (lf 918826688061063208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729171) (lf 9371954907919625748556) (lf 729171) (lf 729171)) (node (lf 1085498367650955440) (lf 129753378816036) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 117108257235077) (lf 15033983072) (lf 117108257235077) (lf 117108257235077)) (node (lf 16980123837) (lf 9371900847131911159852) (lf 16980123837) (lf 16980123837)) (node (lf 2056395) (lf 14966833214) (lf 2056395) (lf 2056395)) (node (lf 1121531563521802424) (lf 127557308907624) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 303139) (lf 1117004870861127756) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 136353669906516) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 6567779557548658819084) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 134156391448686) (lf 3178773) (lf 3178773))) (node (node (lf 3959791659) (lf 864774695634288664) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 1135023662652096570) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792429645) (lf 114361961136190) (lf 68726792429645) (lf 68726792429645)) (lf 3490133)))) (node (node (node (node (lf 1335435) (lf 3309929) (lf 1335435) (lf 1335435)) (node (lf 103915728511147) (lf 8855337958876459368472) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858300559) (lf 8265060184905422045248) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127393965) (lf 1062963871201722388) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624254603) (lf 1080971124227833896) (lf 13624254603) (lf 13624254603)) (node (lf 9076653868811560468630) (lf 9298275998224501112872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023647) (lf 9372063005305799114848) (lf 2023647) (lf 2023647)) (node (lf 136905641205973) (lf 13960003622) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573028832560988180) (lf 1144021519950659638) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516151) (lf 138550679928886) (lf 516151) (lf 516151)) (node (lf 123709958062288) (lf 96766553817096) (lf 123709958062288) (lf 123709958062288)) (node (lf 14020088513050675216444) (lf 129754318340146) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3691323431) (lf 1144050657881211000) (lf 3691323431) (lf 3691323431)) (node (lf 12101532535098123534344) (lf 1135007169977466934) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136905372803303) (lf 11812306956) (lf 136905372803303) (lf 136905372803303)) (lf 3326245))) (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (node (lf 8707655931444491223180) (lf 9298113859841822457880) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353743) (lf 8855446067257749012544) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058063) (lf 8707628904894762926116) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 918828891447050372) (lf 1080971124496269356) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107875993) (lf 7822239236948668891180) (lf 101717107875993) (lf 101717107875993)) (node (lf 8120901657) (lf 122609506484260) (lf 8120901657) (lf 8120901657)) (node (lf 16712130803) (lf 8707691958588081111082) (lf 16712130803) (lf 16712130803))) (node (node (lf 119309428007049) (lf 138549404860474) (lf 119309428007049) (lf 119309428007049)) (node (lf 175926223028280) (lf 123158187999296) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990851) (lf 792727002032717832) (lf 1990851) (lf 1990851)) (node (lf 1720444884563640382) (lf 13960183868) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 57727112241161) (lf 7822194189957278826520) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 927847081589604410) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063176) (lf 13959790604) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440961))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (node (lf 131954281685164) (lf 109962437656616) (lf 131954281685164) (lf 131954281685164)) (node (lf 1744981) (lf 9298113886230101524552) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 936852087592419364) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 13690830883) (lf 12013723795) (lf 12013723795)) (node (lf 67624059232299) (lf 8855337969871575646252) (lf 67624059232299) (lf 67624059232299)) (node (lf 1007699) (lf 129756533489772) (lf 1007699) (lf 1007699)) (node (lf 13872496543863466033208) (lf 12349472824) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1548429) (lf 1008916280780783688) (lf 1548429) (lf 1548429)) (node (lf 97926090784102505085681668) (lf 131955086458956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 13959757832) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 134153572876356) (lf 3547567) (lf 3547567))) (node (node (lf 128105521160357) (lf 138548666662936) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 1008918473160097850) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 114360618958890) (lf 16846250155) (lf 16846250155)) (lf 3539273))) (node (node (node (lf 110511187370119) (lf 1008895936929988632) (lf 110511187370119) (lf 110511187370119)) (node (lf 135802102669491) (lf 7527172394363048755240) (lf 135802102669491) (lf 135802102669491)) (node (lf 680007) (lf 9150539936938691559502) (lf 680007) (lf 680007)) (node (lf 16846332147) (lf 6567806593440074252326) (lf 16846332147) (lf 16846332147))) (node (node (lf 204823) (lf 16644595832) (lf 204823) (lf 204823)) (node (lf 35738356244535) (lf 9371954890327439704108) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 1704019) (lf 6510321749) (lf 6510321749)) (node (lf 2056315) (lf 15570698344) (lf 2056315) (lf 2056315))) (node (node (lf 1368227) (lf 1008922877850550356) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 136354475212896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 7231862344203410636812) (lf 16577847527) (lf 16577847527)) (lf 3375385)) (node (node (lf 128654404575394) (lf 954846689523875864) (lf 128654404575394) (lf 128654404575394)) (node (lf 114912724033677) (lf 1135030259721961530) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016382146554406048989228) (lf 13154500676) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3391835)))) (node (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 130303739125925) (lf 7600977376260437671960) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532717199) (lf 9371864829330008408128) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007368015970476) (lf 134150351650836) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11476885643) (lf 819749701120606252) (lf 11476885643) (lf 11476885643)) (node (lf 66524816023607) (lf 11543199788) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023575) (lf 14966390792) (lf 2023575) (lf 2023575)) (node (lf 1135043461982863572) (lf 828759099868381226) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 101715094462613) (lf 109964249595962) (lf 101715094462613) (lf 101715094462613)) (node (lf 140200686117047) (lf 13690830906) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892581) (lf 114358739861512) (lf 1892581) (lf 1892581)) (node (lf 139105067245757) (lf 936856486981173304) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 127005875298439) (lf 7527028270378879615000) (lf 127005875298439) (lf 127005875298439)) (node (lf 110514274869385) (lf 9150485880549023481910) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915945) (lf 8781478918390379118604) (lf 136904835915945) (lf 136904835915945)) (lf 3424567))) (node (node (node (lf 11074117765) (lf 3473785) (lf 11074117765) (lf 11074117765)) (node (lf 4228210727) (lf 9298167903037351002136) (lf 4228210727) (lf 4228210727)) (node (lf 132506252353737) (lf 9150666030031676768320) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762366017742) (lf 846773497975242788) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13825597578) (lf 12214255651) (lf 13825597578) (lf 13825597578)) (node (lf 136902151184553) (lf 9297978762848117375020) (lf 136902151184553) (lf 136902151184553)) (node (lf 14564368537) (lf 14161330214) (lf 14564368537) (lf 14564368537)) (node (lf 17114783987) (lf 8707709972986590625834) (lf 17114783987) (lf 17114783987))) (node (node (lf 221195) (lf 918841539252813888) (lf 221195) (lf 221195)) (node (lf 12953575609) (lf 139650862661696) (lf 12953575609) (lf 12953575609)) (node (lf 7315726437) (lf 855780695350951944) (lf 7315726437) (lf 7315726437)) (node (lf 140204310388927) (lf 130854501072956) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 57728185999369) (lf 9297933715856727310360) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443753096) (lf 1116998268757737530) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579047833768) (lf 134149814779916) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3547567))) (node (node (node (lf 11208417415) (lf 3506559) (lf 11208417415) (lf 11208417415)) (node (lf 133602945163411) (lf 123156577386536) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726248130400632852) (lf 9298276015816687157320) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 8707718976887310499876) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1243006692703223812) (lf 13826023502) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 35738222026797) (lf 7822338316140471222316) (lf 35738222026797) (lf 35738222026797)) (node (lf 1007643) (lf 1826992) (lf 1007643) (lf 1007643)) (node (lf 136905775554745) (lf 12617908284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 19193643034) (lf 1135017068199903304) (lf 19193643034) (lf 19193643034)) (node (lf 117111747322053) (lf 116562057658446) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 134149546344456) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 15839395948) (lf 3244301) (lf 3244301))) (node (node (lf 128104984289417) (lf 7527091320773662916632) (lf 128104984289417) (lf 128104984289417)) (node (lf 51132458639373) (lf 1144026463994478650) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930667) (lf 1441934) (lf 68727060930667) (lf 68727060930667)) (lf 3408207))) (node (node (node (lf 110512261243017) (lf 1116999920173121560) (lf 110512261243017) (lf 110512261243017)) (node (lf 101717107859607) (lf 9150485872852442087464) (lf 101717107859607) (lf 101717107859607)) (node (lf 581655) (lf 9371954909019137376334) (lf 581655) (lf 581655)) (node (lf 16846315699) (lf 1044931881714122790) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893331) (lf 17046986878) (lf 10268893331) (lf 10268893331)) (node (lf 4362592311) (lf 9298276000423524368428) (lf 4362592311) (lf 4362592311)) (node (lf 8389369941) (lf 15571083368) (lf 8389369941) (lf 8389369941)) (node (lf 8523833459) (lf 16376004724) (lf 8523833459) (lf 8523833459))) (node (node (lf 10773096719422698307588) (lf 1144030866671910996) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13893181639) (lf 138554572243056) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 792727002301153292) (lf 15503777959) (lf 15503777959)) (lf 3490073)) (node (node (lf 1417261) (lf 1134990677303050264) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 1135043453861691450) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139104127639757) (lf 1704078) (lf 139104127639757) (lf 139104127639757)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p33432 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c392450d895a1432402c7b30f76215c4038783100a42ec0ae50eb8a1603dc874c80902ba1e363df878c8f3f20f43cf50e79002439641e877aa1c717a47b650e18d76437e35b853aa1bb419c0ae484b909a212c38c50db8f661eec42b88070f0620140ae90d989a6143a831d06310a9435e31c8422a153050428687fd10ae03dc18890a8a15742ac3c150d58e161c2429d50d388a61c2434050a18f16428419a50d1889e11aa867c35f08cd433607e907ea1971eec835815ea193154430d50c7889e119a862c8071009430e7cf8116a18303dc83f408987061282043c0870006022285fc70305e541c62d19070a17b0a7419b501d8ade154480e50bb88ea143a85cc58305321bca2cac8130b2942de0378394a1631ae4283868d0d261c0c85850b58de6154c35150b38dfa0b8438b50b18e8242be31886350a7542b63148734a157215c3fe50a98f060572853c50f0ffa215c3c1885520f11de6255844b0ef142967c0833321472014850c8070f75427e26385af0de5427637c8f812122426e3fe909990ae215284bc60b0e51425635a83030e65424e3fe8f80a1231ad418d8732a11f1ccc42a908d90ae1ecc199508b861213ec83087eb109611cc42690898ffe143a843c0eb01ca0072842c5af21070dfc1de5081909a212a83fc2fb028205723e8c84d0fa141f63f28f80a0f7112c252845f1f6a3e023f5c6f920c21ccc425884d10b11de622f81170fd621343bc50799f5e057283bc7eb109a1e1283ac56f0e8141ce38b850f0fcb1f9442550718d72141c2cb853b0e1618c43a0506f889e1a5c7de853aa0db1a34349853aa0d7201c3c55069900a201c4205067866641963c1906390ae1eca830c6f90e2d417e1bd8394830700cc0c1505d897611a282dc35f08d1416615484b702313eae1e88faaa0af0254311503d8afe15f425050178baa19027e0c1770afe405a163c177058e0a04250857f20790b1e0bb81a3058e1aec7e050558a6a14a402a81a4a0a721043bfc8070efd41462a885b8a09f154430e504d88ca1a820fdc5cf012a08840fd409f813e13d2825c56f03cd412600180b6a08f172c1f950458b9e07da141c17b050615d40e681a2904705ec41150438b9208ea820c575039a401a81fc05909413f1e244848b1f8d1ebe41387aea07b01840d2503b813607e281cc12901e51f263fd87c8a06f1e643c7418782de061a1f9c3f309e940d61c083bca0670c5458d50318ae214ea817c33d04b140b610c81faa04b1934812481b8c9a206a815c383003940a604680aca04f0d2c22c835aa04b17142fa50238c961862810c4bb0941407e2a985ba873b0e742dd501d8cae16ea80dc02b203305bc2a28186a02f01840d34fc18afe128237ac0451f811bb6376848b0de9205641a8814a02b1cf43204f738a6219023a5c74b00010dde1a683fb06ed0d761a5854b08b20d72419c1751ee50fc61f884f48f3b21143ce475782321d5c3c0475189de1002345c68b01c61d44419481b8b8a159c40d419382ea064a40dc5f50a3a206c422880a8327155c0c950138aba40460ba8192a01f0174250500d869a0dda805c061094140262b785baa00f016c0d250058ac2063e0ba818e9fc305d47f0482381aa3fa23a9c75310451e664228798a00705d402385630325400630c8fff8b96173427a4ff5838205d47ff81910a3e14847fa4fff800600140d2852903f13ff62e781f8832b05d400281949ff705d40ca4ff9869a011c2b183728ee70d34023856306e91d463a887729fef05d42ab818e9feb069400681f89fe70d341bb801d079a10027f8c4c907793fbe7db81588ec31fec3b04fed897611aa7f5c75f0f8b20d43e24fe98cf2099a0c6c17503193f9e0ba80470ac606427f2c81f0f2320d43c84fe38bb202840fd4fe18ac219e4133800703291d763ae80ac8c4717540fc461f8c3e14843114fdf8eca3f7642b87829fb7156c39240c189061e1c41e87f2817f02fc00680c09fb33c9479b832f1e8d3f5e0bd814304cd3dbe7b78f689fab161c7ac4ad993aa01bc5a54a4f949e162c56c4f6f9eda19347b74fd38b6e074c2a8823a9fa305147e7c0a109e9121e24384850132027427a4fcd8136173c0fe4fcb8d561b647e4c337107620f43db4fc78a0614543a084ef0845170641687d48b7f170428f85be9f8b140c22784b909410eae281842f079210921cec3ab073a12827e1c5d50c850efe7de863e87730efc24483b89f830d34232855f06ed3efe0ba856303293ef62e985d109e93eee1e784f50ba210aa7dcc4c902713ede0a1814500393ed63ff8fb3909a1faa3f2c84d0ffd0f961e183e48e77141c250873b09e91d563aa87e49f63130428184330a2d3ebe24087329f5b14141bf83c9085a10927d5c37f0a0610cc2124fa98a0610e428b4fa787920ff27d2c67f04cd191e2ea81fc8c8b191c29486449f4712dc07b82a902c23e8608c8f9f8f06215c3bb4f9d8d8a0c9a7cdc1410e02057c7ccc7331f2f1e2c403885e9f2b1b1c29d4f938b8e17d27c8c5530b6d3e3e30086130a753e3624d848b1f1701fc1dd4f8991ee23d429d4f878d322314460853a9f0b12dc15186d69f070c047bc4f81894a3dfe27b850e9efb13e42884f7b93aa2cec14e8b149ef303f40ae4f778962144a7bac4f90a1712c428540938126025c27a4f73808606527b8c16f0305) (ReplayFast.packedGroup 6 0x45541a9868308d9472e3448f84a35f45ec08c4fbf808e3efa8bdd0e522810e4e23e8392a2ab161c36d51419002144a86bcfdd0ffa144a854c7d30fee161c1c9847d0db141ee31c906f8e061d02822d1a30e81102e1e1840aa05b01141b943198c520c6439b50258bba10023d1c74b0f450fb61f684f49fe71be487f474d8e9a1d7a7e9c1550e4d3eee1bf83b49f370a848d74f87806e00ec234485780ae1282426c369218d211e082801c908b01147f9483d8d1e41ba41dcfd30b7d119e2278466906b1a447c3482d82824502413c14122f5209635a9154903b12c4854481989ee41ea187c4af061d203e2828fba901b0c547cd480b886a435a0c1c54f0305201e29f90248ff705e482247bf82f240b212ec17304b90d661a5835886b70d2c1ad435786960d5a0c0c16f0301117e225845e88b7112c22d418582de06120bfc16f02fd1eae3df87aa8ed7201c3b5474d906a1d323d2c8350f491f3642387cc8f87211c3e147f9908e20723edc82d0fb51da64168768890720f424147f7907a20ea3a7c84d0e9d023e426808e8fb321343ec475b90ae1d6a3d3c8570f4d1ec63d888188f971ec43e5437d8ff60df23acc7fb0eb11dc641387708a3b211428e474b908a1d2a3fac84510491476405851c8fe7203c28e47cd901a1472270c7f909c11d6e3fa84e08e9f1fdc27044838fe6120a1bec7cd06f9023e3ad808e80031d3c000474d8e9a00028e4c6ab238f1c0489ac141226906662b5817182e206628e2c01504cd433e25d90ce9f0b1abc7c250758a0e41d28bec4cb22f94176227905c86bb00c41ae503b82f240ea803c177200d415e0bc90569f9b05e47e64fe982f63fa28e1c57b1f853e960bd8fa48c8f05e4323436f869a0dba1bac34d06e91a06229868081b3115406c419182ea06420d3c177034d06a60bb81a883eb05e40fa45178a06145a0d2c1770349068e0bb81a2834305dc0d0446d889e11b2234c44f08d10f561a883d486e30d341b84373869a0dca212c50508490e2e1a7838a83fb05e40fe41f782f207da0fcc17903f1109e28284268847141421144298a0a10a2215c50508551d2628387488e83141c3a047458a0e1d12133c17b04cd09960bd826484c305ec130426382f6098a3a1c5070e851d1e2838746a3831c0c8a451bf863e44ba869c6bf21a507ee0bc81faa08305dc8204fe382f23f8a7fac2151fe93ea62608fa8a37b160c37650ef8dde1bb48a686b721dd46ee05280cca37312f434a86eea36f0e0425051b582b646ce26e840ca363003c07951af81f246b625881192357439c285475789621d5c7c051a9879210023abc7571011469e2d786eaa34b00d4040514b889e1a648a550758d8641d28d1c6990d2242ba8d0c5f9222d467e282837f09411ea63d4878487470e8c250519d88b2336a3f7c7ef10a143c62c186830dd91f4628190f087cb0dec1f283950fa21f628cdc103027146660cb8e8c8fab20b423e87d5072d450607b9140a32f046482986d8a32b10bc1fe519381ee05728c8d0e50231463e8318336a31b036c868518b8f660cd28c4c7070e0a14ea8c3c4f30e551f4e41e87d28faf18148c3477b8ef620f43db83328f031e041ca87bf0fad461e2fc853aa2571c0489551858db220dc42ac85710aa1cca8c1d0690db1460618a90a7a14e45fe23a8473226145f635e82bb0de545ee2578701062a429a8bcc6af0db13ff63ee87ce88bb112c22e446788ce433c1b2861c8f073ff43c151778b92445a8bac2a7066d2b5e2c4858d15ad11ae25e846aa2e7195c30e51718d2a2a9a8b7c6f30ae612828b6c6b90ddd09c63c3879f04e1188e0bc8622a2d703dc08b5111889e44428b4c06d0231459e18d8f78a2cb06fc6985163862e3de286bc37f21ad45862e0877c8fdf201c3f7515f819a1db63df876ca2bb0a944d6515ba1ca1d9a3eec8570fb945662b7863ea2af01b403889b29ffb215c414411b82f23ff2089c11b08ea044a8aac3192285454e87287b688d7113c23550cf889e433a82dc44f20b520ae416882aa2a3123424f86eea29f182c39250bb89ea1c9485d860b07a9453635d85970dd5452e1b28466a293141c35c8742a28f0c1c19b446b8d2a11aa8a2c7b3066d450e0cb82708f3720b43cd51418dfa1aac89a506585f603dc199906520fd44fe8658334a27b42043da5135862a44c2147c4b7051d1e2e18e913502c2215c3c587fd100e143c42f84d10e6544ee1e484f4a273039c00e513789f61be488251358f0621540ae913389be1cca147c11720a61b5a146c28d093e0a3a87ad0f50da544c67cc815ca25f1b14884c507221144b6225868908bd44ae35582fd211d44a60ae9127a0ca0cda892c41d017d448e8318334a2433ecc41c47eb8d561faa88fc4af20e713ec8394fed889e3fb23d4c84d0f514476225835508b5446e41c86d6a233426441b47f190ae1fc424151178d7e1b0c29d508d860242348665115a1460cda889c4df2121444625f846aa21f1a0c36b510d8a0610fc2608516a11b1e0c170908c8f7b1efc3de510b90ba1f8e41687e2a2131c0c3a1510780de0462187c6af0e020c3c882c7332137426c2875103896644062c386d8a1ff0c7485650fd8aea16ea87dc093003943e60378396a1ef1c1439350f588fa0e5a879c6bd0ddd43c621e8516a1df168c85d853aa1db11fc08a50bb8bf2)) (q (ReplayFast.packedGroup 6 0x4b4e57692bd89f64af295dcaad1f021ffc3fe8fdd155e1a2495d5299957a2b340a0830d23250c3e1878aa8a227216c889430f95424a6418792d313594b660a083150e02429a96bc03f1ff54b56580924315994b4e7bb87fd1fba4b4655892cfa4862a7a966d2c715614b2e2d085ad0a7549367bb87fd249a2a72964caef22262ada963c6ab0f154b163fe924da1323f748898ab0861f0c3c55491bf249a26dc950c9af1f021ff495f89b0a49b4a848df924d156e3ddc3fe8ac7257f3f74929524d85de1c0c39485dd1f021ff440088031fba1fdc415924d114346fc07b88bb1f0a227c450917705ea058245dd1bf117622e455e917705ea3de40a08acca2ef44d417787030e52156488491770e8949369269266a5431a0c89ac70305de1c9a187d29f067e0d1c1a192bf061e26e457b80f7254244d434192c515720ac415a8a4d256a2bca962c31b1dd14b0e2ac86a0a26b1c9c56486f722694a8635586b515e60ad455c430f85320c3c34192a1136e2bbc7bb87fd100203dc7ee909921ca0464889806d156e0ac452652a1935a3e0440087f725420ac415a8a4d255e2ab2950c4f705324a8c52682bf25422ab2187c30f136e2bbc7bb9181958e1ff47ee9242861f0d0c27b830f13821c9c4d886f723010c3e14c830f05622934960c06d01ee1d5a187c4f705324a8c52682bf155a2a7c54e830f15614afe1a1833f253e1c0c88487450d861afc95f88b311621ca439385590b9214ea95fc33f22121a9c38191c1237e0d0c3938683257e26dc55b8aeb1eee41a47c252bf85323e0440087f70dae2ab294cd299154d4af640e8ac6a5334a64557529d903a2b3a94ccaa1253e4a644d68aa91f021ff43ff88011fba1fdc94e8a9d25761a0c34490f315594aee07b838d0bcb17940ad529d89fe4a7484e91cb149a2ac455685b524cd4ae63f987c906b14ade362863d25494ace00292b2a54f420495352b580da4abc15588410efe0462959c0b11fdd4ac67c088010fee1b5c2408756a55f0aac2c486daa55b01b4065524fa49e103a955c5b50de5179626f81410bc94aa6063815b014a04ec0ac52a78bd21c5426f815aa54b0c7c86a87428bcb42047d984ff08b6117c38b871500620b9c2f485e50f5a1f141ac52438282490a823c3cb07fe0ff40a49046a53f4a7c4db84b115cd4a7e25584a513714a665539299068e1b2c34f929f1dfd4a867c088010fee1b5c3578a9ca53f1a245575299955a0afc52682b505324a6494f84ff05324a844d78ab9254701b407b91aca54313fc94ed29d13594a7e55f89bf15ea03e40368756a53b2aa47cdc06d1f354a6e3e58796a53326dc5768ab715ce01b427d8f9aa52f16c437652958c7a18ec29d52938ab60dca948c7410e86189417a9291082148ae1c584a08fb703f491543e988b61f6c1f452918fce1e340af528f86a6100a92ad25502b54a367ee815ea517154c7c8852b0d39214e2af836e8f571eac4295289879a100a943c78d10854a16862850ea50719dc34e528186fe108a93fd0d108d21a0c1a98392a4fb136c1f3527b8fee1f4c1c9527980ea040492d52778c721d028d0c605234149d62788400a4e7132c2d882c30de549c627b84a506aa1172937c5b105861bb2936c3750ab61002935c37b236949a691b872a9f4f10c47d352678d721bca8c0c141230149962ee8654a4c71c0c930c6b90e81497e244849d027149762d5853aa4b7132c1618138a4b3158c80652578fc6200a92ac47f0819494e18681411ef14946208840f08fe493e26e815aa49b160c32a524ba1321f7437c86270e6211f420852498b921872923c49b085548160379204a48b15bc3215243862a464a920c04106e51fbe3f78714a47f43943f0523d86f61f8491dc7d3072d43b61cc839708b243b2000c7af000148e68c887e0a41b12d4341846d06a60e649068394a46f13bc2015235833a1b1c2c052338d7a1bca918c03b010548be25d869706ca431a887d10f21a148b62da85ab06e548ae0a091d8a4530144041522781ee46d2912c7430e820bd43128161081e488e3f18788811301640445221a31213d290fc4810dad4876277840124370ff40208374a433136c3985217812602da8b3cfdd2132444e8899166a42b12e428b47f98ff2204a909c6f90d561cc27ccc31d1f320582908c03507fd47e605891f88c47026c31147e18f0e1f848da520fa3ee414c7c25091863647bc848520d88fe1b4408c520ba22e1d02904c46b0d2a05543965207897a11ac34a80db218e04541a9847f07294816258858707320e5c23f847d022a116436952038bba1942900c70123ff1aac399518d8d0646328fecfbd083e0f528bcc2a322f145368a691890e4d47ee1aa91e8a3f30f341ff51f781f20a8c08c51f586f610328f9c03b06e143d62c390f4908f041c42351f18e6e47be42f906b02c147b62618516a3d73f743fe850ea3d313dc3448fb59f023ed422d47218e4213d28f3c7fd21133f740ad47db8fb61fb222ec45d1f6642223aac755105d479635591e38df21cca8f0c5e90ca1477e2c186f0a3bb157c1b951dba242116a88dc3c908451a9631584108d3f1a94291869e8ef312ac34484ff08be1de47d9848122354766380830d2261475e1e1840ca3ab15147b851d38e061d128e8c79102fd473e3628742a39b15541b9439387261b4a854c7f72152) (ReplayFast.packedGroup 6 0x26dc4dc8af715e603dc35588ba936f46fc56389b7138226f427b882713612b1e8df8b0315de2bac07b91c9158d2c0e581918101ee46fc96392d4960746048df8ad115ff0504188919295472aa443386bd056a46fc55189b71376270427b909f136626c42868af582820c5455cd28d0ff92a8e4338aa715560ad435e909f09ee2ae47ee87fd0a1a2a8a55cc2b50d7a427c8df91bd00de22cc55c8315153d219e94f886715522bd44db89af15e2270257acaf5154d2bf6155916895f70bd44594af19f022ba68b387fc95bf10c421349bf80aa4692433d29f10ce26dc97789b890cf2aa438182ef10ce2ba4563909715be13e440e486790ce44d417787030e52156494f86a10a7214dc8bb82f501ee26fc7bf48b381ee0582457c03b201922b61a884f490cf44d417787030e52156494f86b90d1a1d0445688af15ea219443390af137522be4598af1116242c2456c8af115a42c45744af589ee42d24dfc7fd071f3f740b040c7a53e0ab406389bf135a0e3c57a8af715e62bb607b86ab0ad31be47cc438f81ee0e3c9648aea871f03dc1c78b03258e2bfa1c7c4f7089603dc7c087fd0ffe20047ee90810fee4b5434491e925d6472435590610fe21b5c36982e70556150c2b4838f156f164c40a87ac937f031c550929f055a26fc18f86c5156e26ec3a38ae713612ade3628aa1063e2adc578874715922b9e31c80bf062237c255bd2d309ee4a7427b86c5063e2aac3a186f7156e1a2488f82dd15ba293403682ab25612b761588acf84a20d2255bc81d159926fe4df89b7254226e24dfd29f155226fc5768ab709f62b1c55fc8a10a1d26fe56e8acf157e26fc9294ae585ea0d2256ecf7f0ffa20047ee87f72532472c54e4adba3960c3e8348f80818f2a8494f82ad018e26dc4dc89bb09ee0c3c4e092d913612b2e03880ca861f13dc35c89bf061e4bb44d784c7063e26cc3a3850d0c4a18e43fe89b50fba2b061bd8410937f3f743fe8f7e818f26fc0638aed15ce2bbc27d92d9158d031e4df80c7155213dc5608acb0a1a1ff47ee92ce95974b645614ac189ee20745684ab995722b7255dc06f15731434404876d0195031e4df8aa1055a031c15a86bd213e2ba457886bd056a13dc84f8afd25b22b2a204c31d02c1031e4df929f018e2bb45738ab715de1ad418d9136818f03dc26389bf15424a7c156844b018e2bc457a8ab915ee16bc27f86f90d6a0c6c96e8ac9213e1bb4921814109361a0c3c2878720d63ecc3a7848310be116c39c835308120ed421a8ae4818f0ab455d85af154213dc26392c51efe427c37687fd0ffe202424d86831fba3ecc840876d08b60d4c1dd83b500ca10ec3d28abf15822ad437c871507c2031a55dcafd15f6427455d49bf95424a7c15689bf063e2b6c8c88aed257a2b9a8c8c6b915523dfc07b87470ffa3f7497387dd1fba2b0c565926b0c722b1256dc6b9063e1d0c38484c715b526fe550929f055a46444df8aed15ce2b5455b8ac709f64bcc92949bf937e2ae455992f789ee20724dfc9bf24a63f743fe8f7f15514bd631c8422937f2b3c56484ff137e3e02979cfdd0ffa143296ed2dd1539464694f9190a5e318e43a35191953a03dc26386b925ba427c3798acb0b6a494c526878700da0a848c852dd81ee0a6415f8a4d00da04643bb92d19fba494c54f5181a1563e02156caa102d22aa44d682ad15424b748df929f25a22bbc8c08512a5a32a8415692dd1f021ff47ee92d086271c0418952d1a37e4b4296ed29f25ba26dc977c9af09ee481628790ed8ffa03f497050b58a1e26fe3fe8fdd137d0ab61568aa895b70ad436290b522d90ab615689ac899b160c329430fa4a626c2156caa1061e0ab4266929f25ba4b4c2458adb1f021ff484c90eca37b2b749218ac2a1db2ac47f98aae95b70c7c3a186f71f0220243b6880121ca1f4c3ff908109ee0ad407b929d240a01bc08a80db15b60b7438b8683237a43b2902c81d158546ee173871895b71d0c27991ba937f03dc96f881d156517962b790d4855b0ab44d68aa7253e0c3c7c088010fee1f4c872920515b63e0440087f70fa6439490287ff0ffa1a247ee80f70bc90ab6550830f253e0ab44db89bf137a3e043fe8fdd21324bb47f989c0a5db219c43286b91362494c4d7831f255b0ad4926c7430e8e45b4379870b0e122c062b785530a750ab6956924d055a2a9a189c31321590ab67c087fd21320ab457f8ff316010ab67c087ff1002439407b88090eda1f4c84087fd1fba13dc1348aa1056a1af4976924315860ab456752ed81ee4bae7ee8ad125cf05040ad47a581ee4b7a156c6f900de1d5c973871705ce1eb43d282aca5d301bc08a80db237746ec0ac52e78d06477c87652ad95424b749738aac855b4ab415652e7863e1b1415a86f30dde1d0c2a992e58e121a8a971c7fd25c33f7496fc31702c14b767bb87fd1fba4b7455b9253158d4b7627b881d153d4b3686a8740a58b0a6415f92a314994aee7c088a1861a05043fe8fdd1ef10c3e550830f25764a7c4508aa89177471c56448a1935a131c45d92c51eee03dc45091bf25934b1c57748a18ffa42647ee88a125914b1626392c501ee46fc96652c581ee3e0445092c5258e2b02450c8010fee1ff47ee91350d06228245dcf770ffa3f7445d92d4a5772aa494f830f257626b296dc1410622057a95dc4c72576))) (q (q (ReplayFast.packedGroup 6 0x4ce62e481ff0a0e187432d92a7242e4c12998c8670b714b9e0ff82d91b46082c1018f2f257a3952718c2111c614b8e02782caa5c3023c16552df861a3ba295ec5c90aba45e47fd4fdb8d323f6c86352b183de2c92953c5d503ed49f60db8e20a3ef12bc2c491830a1d46960e8818ca2f715740c751798012002c88b5161895e143a8aac40f2283133c287510f81b61aa2880c2ef0e59430e3a287470d86435282dc5b32321411627c850e9eff12c4037851321ce47da680c671083a19aa679c043008e11a2574c52d0a66190a3d2c5210c850af627d9204811f0af40b4808f0f4a2afe257851291db03f435784af06364694474cae90a1d0af687682bc91c32afc4e248bf8e520f1439342bd8f4a05a4047804f057a0ac414c89c301ee238458488e5117e2c2a472c0f709f212bc28787fd1fba4b9c58248e182d2023c15e82b1138603dc3d284af22820af415889c302d2023c257829921ca441a45fc4bb095e416c06d917b0f3d204627d84f916b51fce27c8b5c8df71fdc87286fa8fe320ac32847c789f6143a3d2c169011e0afc15e89d5056203dc58a804f05321e9496f84bb09621e1c7ee90e50ffa045c28580db09f2416c5ac47a593aa2d2c56c84b502324b843bb44d58f121f8c26a8786873312dc2c3806f023245841cc44d586f6120c26a840c8f3f12dc08b46fb896e1bec7c2477586a60e6237dd18d022d178e2ac869c878f3e3c394426f8d3a157c23441f18d5e12dc92981410f0e430c3fb80db221d038e8c49282811f178c15e89d105622c4407c82bf16ee1abc25b88ed11d2013c22b829925be1e143c390e50f3e045c08c826f01b60344037806b00ce2d1c07184bb20b61dbc5aa874b014e04fc1e3808f03e22c92356c447088a1aa625d905a8bc70ac42efc3171621161606c801c8a3b153c1ad929b0309113601e804108d10f1638191a120890df688b874686af00fc95e404f82d2013c5b582b116220afc5bb91d916f21a7c19f8689062e3d3a187c6fd0e2d043604880bc809f0c3c15f804f16de0ac458a80f909624b8c7bf40dd886a18e4337404f809e4ce402784f701ba0c3c25882b105321a249988f810ef247a495887fd0ffe20041a98065021a3f743ee87f722aa1b5c36d8b0908fa160c1dc9227161a10b49538b0a819f1c54055927c809f0c3c25891d916e213ec287830f05622c3c3fe8fdd009e137407c815a809f0c3c25880dd11c223948ec8b7105622c3c35780f90ffa1ffc14c88010fee44047c286850d0e45e42c290e50232045c1be84fb019e14743b78357009e1bf459143578046113407140cf861e47645b884fb05622c3c07c84b10df6177c027844d16a6008c07187750f960d5c67b8d0107ea33ca027c02311ca23843f8874f009e033c071876f027e1d2a1bec0230fb213ec2f4837d07c60d6c3e087c70a3a1dc437d80e3089a033c3a7437d89aa0f0c1e287f10fe6013c1be40dd81ba47645b884fb061e12c428787fd1fba0ac43d28b0e81bb0c3c25882b1053206ac27b8f810ffe20047d990810fee4ce434491cb0dae116c22f86db117e230c24086a90d5a03742f183912359178e2a185931022204c28e87c30df60d642f18714a6733e043fe8fdd23b20ac458b925316554aee2c987b10f2d0c3e15f91d902d20af4158829913aa27444e789c313ae4b4c3578689061e1b5a8ecc2bd02d2476415889c313a2271495d89cea65f1c0488251d982d20afc15e82b1265e2c9419f92f923b14cde27783fca65f0afc158932f162a2dbc95d8b28a66b46047bc532f85624cbc58793350d063e1441b8fdd24a62c8a99ad32f05622c3c07c9135164647245b9532f856213dc9978683266a44d4582882716314cd69978683226a2bc4999d2bb16594cbe9979331861e3e12997c4f7057e0ac4582882702822c6497c82f52302464a996c5310d414cae35a9136a6534a6c1ac53278c2e1ca2992c41d08894c8e1e1840ea6431a0c147531f8c1a1ca298ec0fd25bd4c6e2778744a633187c7b653178c5631ea98ac5e90dfa1c62989c5310c391e8683587a0855b0ab40b143e989fa0d541f450c381fa430c7bc53118e161d22987c1f526094c363c8875ea61717c438c4fcd84663f3411e53098d122daa983c60d04794c1698293071d4208346bf53078402080c6c753059c7e35b41038e2aa60708041028edca60314ac35051b1800646c297fc04325fb15847fd52fb800a005407952f985de4b0e89a870322121ca433a92c2a3b305048ec52d3895e4b4a977c60d04694bb607b90c323254bae022900ca5bb10d4337511980de46b236cd1190db14b56268850ea5a712a425b8a32a59f15cc2b884a0a59313dc22f4c89946a12c464448678aa6219a8eccb7b164a2ddc58889d101ee1aac8ec52c7885a0ffa962c2011d514af62ae82311ff54a86283832aa53f1b5c834850ea53b1aac3578baea53312dc3fb90e50db2120408b521d800a07e28dec2210235469626984d1226146461bf8435077945a618080fd21b60cca879c36701e24172457c8af076942d6886843d0c16487484b509d8c163e9a581c6250cd52bce15a86bd213d2bbe30583fc95d7131c2d783b4958f42043c24aa3800a020a4e0c2b521e526de3148736917718a432948678aa21cb2063caa102d2031a156d2230821031e1568aa1018e4a7c43391bf1546) (ReplayFast.packedGroup 6 0x3d928cac34d06a246529cec4b9218d4e6e3448f689b670d542f88db2a7330d3429b8525097e4e5e34e90c6a72b1c3427a5393894e12cc4bd47ef8d121fba9c8c5250a6e14cc2968f88a71f1904215538d83a206429c5c0b908554e262798728a70f21fc2c38870a6934d244c05385869a0d3c26483baa7070c5483c5381890205729bfc2510b6207a29bec06d23594dee0be8d73041e35e29bcc65704694dde2838451069e46063629180a6eb0c540af537388622bba9b8c34d11ee22e44734aef869a0d44577430b897e0c2a6a1c351069e4bd257ccaf91a8639140d78e7e95d70d341a78aeaa6df074c9ae536d828225fa9b5c4bd08d14da62658451069e1af48c0c103094125fe8c0815c92c725d44b1835512fd1efe04a87bea4bb360430c85cb0e811fbe27f87ef08bd3eee21a8fbaa49b11941ba51bd8b3e497266cc56f0ba214ea665c4c30d724932660c5eb0ca107c618682a303e132ce26884df21d5328e6598ca3012a46f466c4cb3999632cc1008cc099b3332c659820f19b10dde020855b06ed4d1e2828503268d4d9e03280cca6cb0cdc8318736a6c705e40fc853300394d8627c92d89d1f00fc747535f812a07d29aec557007e06429adc5750345328e6518cb3041a332a9acc13102d54d5e0a09192a67f4cfc67753558eb21e529a9c5290c394d460ef866704b54cfe671832f19d14cee283891b062a2532663c315171132f66638cb3035a32f2961c3052066141c1888bc2a32f03dc8cb4c818c5a320293ec57b0345335602d81a08bef17142fb4c9b9966331c0d681b90356335465e927d19354af602a81a4a57701540d0527d80aa49ee2ba81a48fb71ad43ed520f89f64b628ecc507065145de0d280130a7545ce27b92d8a1d30c345e1503b8a4207f27edc507064d05c602681709f1b141428386449e17159c2c94f09861229ca782c64b1b013c0e301853a9d6317547584ebf8136191a758c57b0c913abe02880ba9d57192c3224e87805605fa061c09b00b6030a66accd5198d3a161888e838282388a73bc4cb0de5335666a81bb196534be69781bb0372352a697ce5d037e34ba72cc0251ee1393e2e7821b207539362a48e371fca17da725c5670a8a4aec71bc02b1ee138c67fc8373007607aa716c3a91ff1388e86b815e9b4b18b439a4d99893e1d043a1857b051206a26c4c52b0d1e3e426c0c5c90c3135be2248422917312f434a90c6916b18dc1c2842287d3129c1f448b18aa2156437548a7895a1f1a44fc4ad0a25206e29f881a911f11c423f90e90a1d222e05a815890cb12cc2c3927a906b363c71f82111db9195e0fb81fd012a08f21f9c5cf0aba087c30e430b81da11a20a6c2ef23824b0c283814d22ee0d4488484910e0613d41a6848b1fb505b64158802829b0fcc177870302f605d40bc814d02da0c2c6b788648617002400b80b707f61ca20b6c16d05de442436191c10496093c998888a82db0bbc8e091bf267d053617791090d861c0c3a291c1106a053432b8728829b20d40bc82ef02f614d40ba816d0a4e0fcc88486c30e061d148e081ab111e05346b788a3061639347848f031b3600cc2a781830f2a1f2444f88a907c245cc758489f87ae425c1ac838d0b6d05360048017029a02da432c17b07e63c3c185c8a3237e0c2c44f483582f20bbc0bd817507e6222c41a888f10ca393c7828f0b1d5e080416888a2911f05e40ba82ef2212122c1258233069247640a98468906b14d400b82ef2212124424587030e8a141c84b8639106a0f5495e48658a6a149c177870310ca18743944865911605e40ba817b07e60bbc884849b09161c0c8e091bf0e4e1a0c0a68d6f1172227c45a8587114e3ea41dd8f8d1162019443284af241d222e17783f302f205ec0ba8177111636047168e4d047e388a445d1bf1116223c185817b07e63c3a6c0cd8102f205dc0bd81b11cee3a1474182d1119136060bc817b02ee3a1c785823f1d5d34ce2ad855f0e5934b6530858714ad2be657c81bd036234ca56bcad71dbd2be693e8d2c95af39241068d968c2318443944a4f949a2b5c5278af89adf35bc6c48eab041a36026c4c201040636626b7ce2d1c96081c6b74d859b0a38e46c5820d1d8136166c28207040235ea6c2d33b1cb535ce6c48da51b0a08146b94da5841638c26c4cda51cb2080c75f4d799af2081c1068e369af336241008d789e1b06c40c04eb19e1a0b4475846578cae41429a7c09901714d363818728a6974d2c9a68ec3040e36aa9a6c2090426361a9a5cf2f1d76082c6d15349930a161c4ab534787f211129a2c12701014d0e0088013222d4d067518e4104023b62973ce411dc6083c76c4e8f8aba06426b3c02f006600ac6b3489d85a63b1241ac2ef04a247641a443f38e061d1417787290b921c9c8e092c307e644243618491091646fc28392e722ee20d444e88c90c1a0c34747933f86924ce60b292e09d1f23c447a81770496414444381970b123a3a973c351069a4af627a8fdb828e11a21f9d1090e061d1417783f303fe1244394848b23824b0c7ed92bd0b9245e499c814d267e4b9c76087030e8a0bbc39485c902f207e400c9176a67f07fc16782d3267e08349538d86a67f07fc9538e32a67b10bc28b533b9b4e080c76043f3919223348bb414d85de1c0c39491c125864424248848b0a0e0fec1f9814d08d1)) (q (ReplayFast.packedGroup 6 0x20b45bd870f0d960c7ca0884bb1fda41741b29397104d504638786cb0d3e4c241888f4e95db2bb45bd4f9981ee3e628edc58d09fa0d548ed520b8ed20312173c2e7095e481627c920481bb060c06e84ef079e169490553fd83de3aa2470c4af09f22382472c0a5156d0b9e4f382e711ca12bc27c850f0ffa3f744e1941127fa2762472c9e711ca0b9ca088f750ffa3f7425784f927fa506627c881d903a2cb2a08c3d7063e1b143a3863908824be605f8dfe956f01bc06648e585ce4be47ba880121ca1f4c3fe90990fba3f7407b8b09118a2304037926b241a2c344728b1705de5094a048b1891cb3dd4404876d0ffa3f743ff80f7019e2a7417592a8904f46fc55b869c8bdf506442442e789f223942f78fed20ba0d341b282e72822209ca1794058d5612bc27c9404a85f46fc257942989f250a2398c7fd1fba1cc2413c6cb13fe1a744138ab714955046365870f0d3a2adc257850f0ffa42644ec93ff863a4792173cf750ffa20047ee909921ca0b9c952c0f7285e0bbc9ff42e79eea1ff47ee8683071a1b2c387869d156e4a947ba87ff21021ff47ee84f905cd4a9657f8b2c956f1b0429c852b254917be47285ef156e13e44eb89c5237e209c4ec4ab7938a50444e745ef91ca0e347ba87fd1fba2adc17782eb0bde50be57f8b2a8bdf3dd43ff908109f217bc3448aa726162c8a55bcf75100243943fe90991fba03dc4728ab727ff50bc355924327fe0bd457e8add14a550be07b8afd28624d5c17a942f237e2b745325431965646fc596542f95ba299a55bcf750ffa3f741c685ef0d122bfc59145ef8d961c3c34f8f750ffe42043fe8fdd09f217bc55b82e7a4860b9a55bc4f9156e504459645ef9eea1ffc84084f9063e1b143a186f70e2a17c4063824f1dfd0b9e37c85ef05cd4ff635593fc85cf1ffc84084af09f21be438a85f105cd239647289c2a5f312bc27c88e513c650bc4f589db0282209c4f692f905ea388aa17d41113b550b61278348a8571ff47ee8aff16091eae0f787aa8bdf17bc38a530b8dfa4c2aa14d1eb0e6117f62fe853a8e63280418887308f571eac16d5201862a4802985c2e326152ade51c881d17e11cc651d8a0085cf20043fb87ff21021ff484c86ab0df2418436b86d30e620b9c1558567156d509e2778740a84b18e4381874123421ca2a11c2f526ae22cc4ed542189761bea4f3cb3902ca279aa0fc55b25d550761aa8f50a2bf457c404540fa1023ecc28084a90d12116ca0793b69f6b0d547da541b8ac21a724f3c9e716e95056213842b06fe1122988cd81262218624f3d41513cd506684c91e4a82b50544e9541780de4832a0ac501095e143c3fe8fdd28272bfc59354118a0212bc287844b23d21a243ff90810ffa14040a086fd0eb6503e1ec8714a80f03dc57e532d80aa06a2067d0810fb214042f880ce93cf279c5bf52bf9ff211b24f3c16513cd2e4e25f932c947705040af49e7a80e2e4c51d84f9147612bc4f3850f0ffa4afc4fd4b93a80e2e4aa06c0f701b60444954540b83de0b6aa03d40716ea46fc5c08f750ffa4264a04c6ab063a4ffaa03ca3b09f246fc52286ab095e501628787fd1fba4264a0244678976119aa02c31d27f61cca9ffccb30e652e4e9ff9135029a1a0c17a8b931eea2dd25c9c7fd10023f743fb93571f0a2e4aa01d1ab22d55006341872aa7ff03dc59391c917014ff618e910527f7137c0af53f9855227229fbc0f7238d4fd618082fb17314fce0a082e126fd4fc61709064a7df0c1c8c791e4a6cb1aac314830726c94fb63159322a27b44f419a53eb8006001405c53e9898210cc84153e7860a449c0b053e58786056c9f1d22308194f6e7ee909927b54f8607b82a910a9437618490dd09be423a9efc14105f644a29eec0e901e2007242ac6ab06120cdc89487b309be21529edc3090f9b47fc26f91928bc3179c2f087cca7b30b8416f8aaea7af03243b293d59fba42640af84df23fd2fee2f685f117f5465e25b9196a7a7050417d82df227d4f462cd85a721a94f3e72393031d4d4f3659e868916694f2e1a784510941476e25491daa7930c2c25f91dd26593c867908f2907c236829e3c10100c54f166a88f49037a398a9e1c17b02ee0a4a9e0c49108a6099c14953bf8706018a9dec55520194eee028803501094ee67648f1505a63cda9dbc44b09fa1d3a36ac6d508e61b6a8edd1db0db51fbe25487eea65b03b486850bb89ea0d441ea90bb0a424cb28bbc17722ed39361088e4ca62b140498a52f9a3824be257ec4b715f947ee25691faa55f12dc957509181fa42429bfc305227d4d1615f937e806f00dc9a243198d6a0c62786c5451e1932269698c88a3d312948f453a18a0e4e82926c55f24994ed637c9094937f072c4df4d9980be36628d2c03923494ece04d81f49017130c8b641838a0e202a0b7c16f0305117625284f708b94ec625c8468a29712ec8a553af8e020bf48ff53ad887e190a9d5c6f90612429a9d4c50d100620ac32a46c38d861afc86a90af0e8940862279020a74f3f7437e907f028211ec3ad51fd89ea02748fe53a580ae0e7c1c553a380de032a9cbc34d0a6e14949cb53a188a20d3c26586b909414e7e170931492e312c42558976917b22ac45e89710bda264a4b6c8e70d1223ea45bc4bd218d22ae45585e90be222da455c96d0bd622aa7b2c5b72692) (q (ReplayFast.packedGroup 6 0x1b641894d898e063bdc83a933095ef0cb41738af7022e26e4027829925a61474365915b1b122dea8adc0f7152601b408c8e1da2b6032a6c4d1bf25c531560219010952b17b432a49b993a2362454a8c5505561cbca1f94311372092c5384d89952a315418e83411e392bde355872f01ee50fc8f84a9598aa38746c482ab152a0d040a64a9597f250fc54a935704961e2457b876927af02ac0644d8998aa38741a0814d1b1147c631491f09e2f1b5c41b8fdd213244cc8c94c559c3a31548df8f16937326e405593d6822f05a408b532d8a42148c386531380820562957c0d504cd045e28e81170d062de489a8c54822f05a408b41a38cea1a7428f86c8834306840d1805f20794a1e25c90d123ba4ec28e6c3a91f0e0dca169c5ed01563652147c33f0299045e62a82d30a3a036c8e6932d13a212dc07b8117051e1ddc3578fdd175a508c0a651cda37e2de2890c0a103f93f561c190209f0b148c9894f2d82ea05e41194f17a65a3b5a169cf1705a614743658b79237e4b82794cf29062a0c345d74f2997f20c6c5c84f17865a0b9c1698f17067e0d1c7748f2914820c544fc4f2981ee12dc95a944a9e2f023c1694f019f0a4a1c92942d398aa14741698e1d05de4d3270ec51d16f10b4e5bc82ef237e44d4996869104c60b4c0fd85cf02b205140fe4d89a87e3c7262ad433148250d44fc42d39e363ae478082d316492b262c38f5c93732b244dc943115ed14760b4851c951b192ca0c4827874e473228ec9d118aa17a428e8a5f0b1203dc57e865510561df228ece1d0a3a2bb462a85e901b61c3c1eb808f151a3ca4996831f104e3d2a546c9d1096e192c30f824b151a1b44996831f0d8a4c442a888271dc12a36592916b0eee3f7441393568a3b05a428e484f896e03dc95a47ef895244b228ec51d1c3a31542f480db0a022a343f786fd109d2a3628e8c550bd251247b68e1d18aa1474a2481550bd2192c280870f07ae187c125804f2881213e9698beb13f229c48969121255d1fbe3f7871514662a3442787f7255d14760b4851c8bdf0a8c58c451d9c3a31542f483d70a3a0554325870f0d96362419f85ee9b130d1c77f45efa8aa208c7a58f3d289a3c5a28ecc550bd2192c280870f07ae1b2c796943d0a3a3db430f82eb0bdd147670e86cb07ae1c3c62a864b0bd23cb4a1e81ab08ae140437a94551ea605546c4838d0a3a39bc97f85ef849617bc1a44f2d9e5251547964d898d960f5c325945508922d1c6c48fd48a3b00cc28e54658b9e1862a31c5290c3136262a98d890d3951862e781fca8bf010c079545d8cee1c3262ac32d18a9516e1c180790775516629085310d395156a2385e2a8a7014404054198b1234b298cca3906aa2872984c31f239d38760b48e1d28a64c641a393091dfd4c66a29832d05ce17a470e94190a020f5ca2a9318a8af089c30f54558e1e4c247968f6d0c3e092ca1e5319a63251061a493090bde3cb2a1ed43d13a14cb6a2089d0820b0a3414a810504cd3b9e4138ee683d7078c99681eaa6331c3c17593092631514e365870f1c3a1a7aa28c2192615513e020900ca8931b2c387869e9c3b05a419682e70bd20f5ca0c8e1d28920d1c77d544d859e2c92a25ca95062a29c22f7c2f50bde0c7ca2586fd0e2a21247ee935724a62792a25c9f905462e422f7d44b09be050438a85ef17f1512ea2588490e2a1bf437c8bf8a8973f7484c919323ca290282ec22d0c3d387619682e70bd250641eb944907ae387479489d102223d7c6ae844907524172a24c70f0d96511ca248d810c321a742e590d109161d04576caed13a151262ac855b08d9511e29185310c3151061518b10a8330cb43258c5582d20b9a572c4a909663152470c38307790f1625d905a85cf0b9c57283c501b6238407e8f750546439c3cf43c5878a2b92a04c55d1ff52b964f382e715ca5102985c095016d2b9657292a5895e3a144e24ae5895e036c7ba880121ca45ac15582990ffa3f7498592a5162e2c1452882ef26ae094457252a59eea200487287fd21323f74952530b895e036c7ba880121ca45ac15582990ffe42043fe8fdd09f250245828a5126ae4c2c12882f5153a0bac1a454099eea1ff484c9409095e036c7ba880121ca45ac15587fd0fba3f7407b9419063e1b143a386250c72055456e924f14b551064e8944113cd51167ee8408a8835104a198b79237e2c42a21c561202151065768b11104e0c7c3628df10e8e18e405f543f863a0c445fc543d8556297a413c31116490b9e41382e7078b0f144f352bf9fda4afaa1dcafd1519444e3c3911281bb18e406e54398f0e439457e47ab870e10aa1e2c9d1164a1eaca1c83c528622de45bd90bb8c1a4d321e2c2a3287209a41eb86cb11de23ac5bc92e115523384671943116f602ac89a8703284a3684394809302920f1485d47ab964a0a8c13486cb25c21eac1278ed68f571c3c3d582e3155150e616e82ef05d61eae4e8943916f22c9428082f502821bf455487ab261550e61518b2504d21b2c18692e11e3950de8d28e5a904f0b9c41389d0a86b1aac406482785ce279c4138b1128660c7c8df86c50e8e2b9c5fb543381ee2c948e48b7aa8631aac9fb4827904e2c42a17cbcb0b1a29c2413c82715da0c7c36287470c7203dc5928b4716c20504a08c37b27c909be13790d0905b0c447984827964a) (ReplayFast.packedGroup 6 0xd7c185547386be0ee2a1ec35f0d5247e47ea542f89fe42ca9f3c2a920c94a7e40283349fab43cc7ea93dc906f51cc41b88411fba431486c8f82a4cb0bcc90fc60f016a10028edc4af253d1d563298755082145a63ee924e9e3f11d490f4cc78832128253ec305066d285e4eb90c11655210e14f8b0e8fdb0a7c15489c28eeb12bc14f9168822f1fb40b381168db70bec1808b0489530c6c663445f86aa2cba1c9c35509510e3e27e83550b0e0e4a08bc7ed142e52dc08b949f0da21a0c5c98b25251a050417d870326fe4f4c0af82dd15521e2439590bb1056177432a8b748667116478f411788be285c3f683d7022e1abc14f8301071e2d1c25986d7106e210c5b58fdd0f7a3de4199813b05ba4c4a1c7c301053e0e3a08bcb1108be1fb41eb81030db60a64a5c8b6b08be045ca1e8b25168e05041aa815f20ee12a236dc7ed08be285c1eb8a7d08be285c3f681ab29622f2ca1784b323b601c436d877517d529f653e949115ca4f9a53eca7d09664f9a22fca1708be52b493244a9895213f422d438f81fa1abc25486d7071e20da932c45f142e5264588445f8fda1324a5b8a1702064ddc362949f05324f0c1828b2502824fcc9e9937f02be0b743c287891f661da441594b301b603b45b58b79155212a427e845f0e0642ec34186d116ea499439554b382063ee4032807d00ee03140528feea93f285ca4f8b24a96352cc23a93dea7cf0c14a5893e6a9670beca5954b981da5292989c30b279203b498954b796f61aaca5ac80d164952ce9ef94b189023f2242ac0fd10a946de36391b690730f0c41c54af88a61b0425054ad853e2c42a55c21d261552a60ff9216a94f0c749ea54a5897e4f24a51cf8702711dd641f830b0b821dd2a48c4bf01da4f247c39466872712cc1c9546782060adc09c546385e242eaa26c70326470c843a1528d96d61a245bc4a2b820601fc15b8fb8942f045c59b47ed822e519c1cc87ed2922528c94689c5293e0a7c4e182fb0282529438186c50e82189450b89c90982145c219944d1399285e50b84c10a2e057c219878914561f8c991528d87321fb4a4894a3138a527c14f89c3293e0a7ca5382fb02821c0c36287410c4a274ca31928d1051529e381948313861b1405f87411bfe19846ef54a5a21a2722a51d4a307322712a51c399294551360a082fb289a057a7e9c4b91fa64342a51d43513b1528621b9214a93f050417d9127a24e057aa4bc4d309a2057c7cb91fe90734f8c0b047ed8732525c4eb439388b61fb47d985c110720e4a7e4cfc90dad527623d89cca9370a7ca4cc0fd27cd11ee1e1850102820bec37e815f08ee1e1423d874ea92f52441cc93f31389525689e8718a9271ef419a51f5878647d2a48c399138d523e13a84a0a91b147c321547f89724342a3cc4c106fe10cc1db502b869e40aaa3ad0e50f6e0ce2a25c2a3160d489e3b280caa31b0dec9135053a312512a1ccd48507313fb635590dc915f1a0c780479f88660dfc26088af27d10e6658d8fed07320a8c0a080f7160e51e438186c50e8251d431293570f1220ac3cf8b39231a19423cfd10d290651fa1cccfed28f21c0c07b86cb0f3e414c1cc84c10a2e10cc59983c3244a1b1416480bf1bc90e6607b8b2f07322cd2a08c7692745414e59c910d028203dca469411165d1e7e90a879f291a414c2198b32a0a703dc8298b2ea91b2ce4a418b328f3f12e40a0879ea31b17742f6872905e22a821ccc35507311e7e07b84b727ca056c23e87870fee439436b918d0f3d522e15480f727bd52263db83369e2f0aa425b86ab06123c5aa43c0af108d3fb67f69485855251a21f3c0ab0bda0f9a8cbcfdf01911f568cb87d50ef9520e31c843728fb3f1c28b540fa15e1d0291cc6c50e8111de1e193e502b611dc3a787849fdb2cf47f68b1b166a050437e940f0f0a51f27f6c0f71fda2c6c0a09239167217a458d86fd0a0251ec3c28789210220ac38a94818da21952a3dd47b163551f6a3a9192a4734854886843728fd3fb691c947d247203dc58d8b390282414c59794810d063fb406d879f21121ddaa40c6fd0282140407b871521122122829c39920a60d4c341939ca0a712dc03785870232414c36a523981ee12dc90a910d086e48e40a0947f965e5044599523981ee2ecc5db806f06f648e2a3ec5e9167151eea3a9356a8f303dc58d91c9167d51de37c86fd178551d61888b1a9f9f3f3c0fa54738d5e0a7c36b54718aa216da9dbc3c3276d51be344871690971ed426f884aa8db056ca35d223264551a607b93e6a8cf045c0b547cd9fba42643e654638b0e194aa26d22327d9512e39487270d223e3aa24c6472242051427a544189e60562a1ec30506222eeaa19c03f28853f564238fd4a8470aa49f854198a4a14dc34e539589d210aa9c7c1a9070a15ec2155331a07a069a971c5250a5a16e292cc51f28c547c629b853306a24e528c2c5250a5a16da8adc68916e54126296834f0a660d449c74d898122412405c411782ca045a57bc1030529290610d861e937308948d249a580a202e208bc169022d268e03889a28db3011c92c451d8cb21d0219ec35513ed0c4e699836e822f045c28e832d05ce4b4c4dc8299009e2bdc51f89a50b1227e436c8a41029a0cf418946d98d561c0418a918486274b4c14c804f05de27e44d285890c961b2c6c48a410d56))))) (q (q (q (ReplayFast.packedGroup 6 0x2b7a033c06705cd1fce282913a89b71f747ee84df09b649522f7c36b08d10b9e0b292a480cf14240b2832d00ce192c17388a90bde1fcc5ef45ef80ce248c17788a901ee12bc365860b212e1cb4277870522f2054c49085ef25322d3c21d86a907fa34cc35049219246019c17788a901ee12bc4908512924722a449180f723962e1a491c8a90a12059419680670c960b9c5ae88a9095e2e1c3e388010fa6439449182dd068a055456d86a9165a2d3c37e9417223d2b6e365869f22b63bfa491c06711522e1c07b84af0f8e248640090e515fa1ff47ee90f515ba461a454c50902ca0cb4033864b05ce12bc56d82ef0e06053439494fb06823a0c491892111524684a884adb895e546c59587c70ffa3f7445982f500ce2b9c2848165065a192c173951b095e2cac3e387fd1fba03dc40090e515fa493c5678155160a3dfc56d94d70eb93a0e0a682f5095e3a0a927d31d14d12b3e0478ace95cf019c25786c5063e1d1c312863915ce144c07b87fd1fba1f749278b2095cf0c7c3628ae70e8d503618e94a70ffa525c2875321879210b4a84529980de46ba033c06702ca4a6425785130ffa529c4ec51cb895e1f1c40087f71632472c7bf82a316e650845a7529980ce4a643c5c6ab01ee12bc3c552999eee1ff47ee92db16594a3e35490cf01b64c82854c4af0b0e144c4009299215147de05280c8a3773cdc3898f5ea30f4b6c53950f585ea3f7445950258c2e461c4454b8b8c4a1942409c4f10292100a3ecc6171116036c0a9928f08b91f0e24d80628d0f1f0c40943e7855647da033d51b00cd0f8e96d8fdd00d71ff47bb406782ca2714284816500ce0f8c7bb806b0ffa3f7407b816105ea053459543e3865a2e2a035c0f7095e1f1c404876d0ffe42043ec87fd1fba13ec0ad84df00d61c542f48b1e80d70cb434486872746032c0358b1f09ba17a41f383e30f5a1f141ad43e789be13742f483e723752e2e1738bd880cf12bca89951d0a261ff47ee92db00cd1d2e03790f480cf12bc2898803105620243b687fd0fba3f740b2806713fe21b443784fb263a032406589db014a1b1418f874b13ea0f2449289f10b0e4ea403886530bd6266c31289b105621d24175824b2a3e1c2486a819d020924961e4842d2a2a100431292028e9718ac928406780ce1d2c257851310121db44924929a81a0452492d3a316391d7698e8b8a8e970f242578513100620ac404876d085a545431280c90ca20294812406781ee12bc28988090eda1ff43ee8fdd0e96019ca9293a3178d1d2ea918be680cf03dc257851310121db43ff90810ffa1f747ee83d709f6549449489252a420324065815b0042019c26f813f027a1c543a585eb0eb9549607b95238c56493aa90c6830d12433c5f0551f816a185411e856308055476593951b895e3a12a8cc7fd2a2f3f7496d5515879210b4940551382ca12bc8df814d05ea144c3fe8fdd147622cc98e89da848f07bc12354f18792185c05a87290e5a10042168964a853182c1e484311f4e22d42008157212e34cc8c451418f123f743f187fd228210329c5c29922d51fce0a084af0fe650a451347f3895e03dc0ad8fdd0ffa1fcc287517989de100421d896589e613bca788158848f057c123879b0f1122a60a687030e5242ec3fd8bd524ee17e430290bb0e06141c248849b0e7e45e49a192171152468400c835127162592454c175260a22a2a88c7410e86189417a950502be134c26e850f24ae103aa85c4f90a1e1ff47ee87dd2a15543e0a084af01fa494c186897f09aa2cd4a488b2eaa1b1b1418f8746aa170f0c92a52f18d8a0c7c978550986be1aa40a983feaa0f056c92784d30fba1ff428555058f123f743f187fd22a94bd61e4843125e9540e39487270c0a1a8274acd551cce06bc74a4f95820612fc1b484a10d823e529d4c58727515406249810121f553fe1c284a0a9fb434c85754fb8e06425a361c6c30e8524660a08918a9f3156c80654f7988650c45de5471938e0aac52a41818a9206027c8d07528e23e4439254f5a2e62db2a79ca9d160a1b6c97654f188064936022924ca9df066c03152ed85be0cd28d5d2ed22d6134c8d554ed85be2cb2784c2fb1e1153ae23491dd21a1102e1bd889f0ffa1f742054a83822e2a0a9d2d3a509414a1694287baa9d3010c0c6433d867a27ca153c2a705522662a65c4af2995539e07e830102c152ce26480ef2965532e3d987bb21324314a6554e5822e2d529fac30927e9538e5918f812147428c53e54e185f60c245e954df822e2842a6ecfdd20fd536e699900ca9b3010ca2154d796461aa458f514f8e06453a8b1c05b034d450e07e8317228509c607e831722c6065c13847558c561d523f3c7e70f1a056a3f4c7e908b553561888bc0a9a70c3487546a586f61a92a68c0f71f42056aa67c2e30e3140fe02e903ea1d713ec875540389f6500a8e4cbb52392307a1c7c689071d533607b80fd13d5532e96a91fea4db49b41ff41999e1a40dc0cc54c9a32e057aa63c4ff0d1242caa62c4af0f8e20243de829f29870c0419b50598eee4162a60c4af297f1f1c40487bd05f60b8419a529981b64a62a5ec2e5066952ee2a78186a973024c1ea54b780b602e2a59c3671f0e11346798048a14342840ae53db895e0c2435580f727b632cca56c7fd21b244c2a4fc4af0f8d1fbe27f87eea923) (ReplayFast.packedGroup 6 0x3f7418e8faf0811531635d86f2a9831ff428854b1a63a42ac28854ad817e37b2a2fc01b001603ca06ac0d528bd29ee0378a7aa94f167437954a58ab21a8aa49c351069a100aa40c6f90e31369618e8da4a8bb01bc53f544d8e6a1cdc26f848108fa0ab2a25c29b066d5086196816a9b4b1be46d291ef10be11d4a02d0c50f8d47be8f78da4a4af495c20653d58eee04629d7c62d22a9209615088248f570f243d550898eca134c8445333aa0a05828ffc4fb09ee3232898c06d23fd32ce862906b0a16134c8c948e9896203dc18d86b511d232cc2699130a5931ad48985221897a4342900c4fb0a221ff484c8ff2a3ff0a8408c492981ee20243b6880121ca1ff47ee8929023147ee2af83fca3ef2e1446389d4a3d70c7458c51b5802600641a780b9084946ce2d186ec93c33f748d588b313c146ae3ee8fdd119705840af847f2365231e18e88b289b712c43e340a78a26144425884fb148d000699980670e1e136c25780a709f2143c3fe8fdd25b612bc27c850f10121db43de87fd1fba232c4638000814f12bc7428b1e80030c14064833502be058405480ab014e0ba409e80fb000145d6a2589c6a2772d748128b2ca25b13dc5a950a389f2428c287511f90121db40644e838552272a634c4db1662501459f4a9b996603dc25786ab0f9a52b22d2c5770d9116662d28598942f00fca55406789b612bc7418a9b00ce285c076911f18d1285e2578a171022143a033ca9b00ce2cf2634c50f1f0213e46344a9b9d06036c25784fb0f8e1ffc7d9912d2276530454d80ed164544ee0338e8309f612bc06d87c70ffe3ecc896850902d603b459a513785ba51025c4c31117113a0e26d80670a1205ac2578e8316b613e4287911faa322caa812c4f923d64b6a741ce83095e1f1ca6088090f7a44ec081830522ea0cdc58f8a53053228aca528b1d23f62c8a741c4af21ea3a0a2ccc5990a753a0e3e3850f09f23072711c10102712a6e25789c505520c148d54a178ffa3f7450b44db895e144c99988ad09b51dd6a49880889b712bc28984db15361c0c3ba850900ce05ac99984af0ffe20244018fb30f7a1db441590251c46036c07681551d06185c395868325922c8a741ce83095e2c9ca718a9f1646032496482132901388e99988090f7a1db43fe8fdd1d060b748fb8e2302b1409638186c529f60b743a182f506693e561e680a2953712bc74284af1536144a784c0b50c2a10042018361088d2a6e3ff8fb30a12019c0b58a9b01b603b459187ef16552a6e40487bd26662a6c78481591e3f0b747414f098ffa3f74711c13b15730c140af4a9b816a0c1454f833505ca2caa53ec4bf04dd248e30b823a915b050417d8ab890cb114445646d7840e3aa2173c63905cd136e99984db095e2cb42fdc14105f6388a26dc4db26660c2436b85fb1f011b5e2578b231246480226dc775204a4ccc25784db0a2652445c9868302061b5c5a7830b06a620044328b808daf0c2c1a98b930d0603b425f84af14fa144c18486d694fb12bc28994910ffa42649d78b1c89b712bc28987752666409426d8a7d0c160c2c1a9834d1726157c341949101da113c3fe88011fba1f745a78a9b16d214141e48431116a10040a488ff24412a6e3e987f7097e040c257837b072a019409c82991e3e46d253ec4af0a260c242fdd3d50ff9136e257851326664094076949117260c2c1a68775226e47fc1b584bf089e1b2ca0b84db153614141e48431080217eca2e84f5028a050c1378539003a0e1c7ca44db90021f4c185835317261a0c07684bf095e0dec26d8a7d072a0b742c6806502b2519c09d8f091c452a6e5f494c1190d136e40087d30ffa12fc257837b14fa0e542c6806528ce2a6c26d911ea82f20243b691f6a3ff318ca608bd2a26f0c2c1a98b930d0603b425f8103095e0c2489b85130daf12bc35587fd10023f7484c87f70fa647fc36b84df0532057409c847f00ca0e5289bc4af0d560c2489b94911699503617894f0a66712bc999851298230c2c1af8c10a80315e432151a38e061d0431c86350a0e113c25f91a3094200441c5533380ce43d687a87fca30f121422a918700394a9620184050792111a94cccf909e949fe29285370d41461e03a9466a2b713ec83050f59fba4b6c58d50ed90260562812c06715bf14240b54a7d8fa61fdc25f927e908701dc7dc4775895e144c87687748fb30a7c25780fd22b51dd694c90f515be1424033816b095e1dd406d80ed028e144c40487bd0fb2210c53e47d98c2e0bc43ec881909de50023bad29921ea185c1788adf0a12019c0b58775095e222c81288130d060d4c28987ff10023ecc589918715ce210ca588b8ea5332b7c257851310121ef4a79518786162e4c35483530d06219458450f595be43d458b4ae789ee116a476c2571dfd20de37e85eb299d1dd603384af0a122b9c8c3929911da1dd441b82dd0d0653ec0b58b9326662dca94cc8a915ce461c2578b1929f60b7428988090f7a1b6c19a51cb82824dfa8c3c06715be23b4573850902d62cfca26849b25ea1abc58d950f16652b9e03384af15ce2cf458b80fd053e456e18090db066d2b9e573913ba98a2b9c87ad4c116093dfe1728e83860a0cd2573c4af0f8e1ff47ee8067160e494c58d4adf80ce2c1a56dc10b02d5248e42f8921a18a144a033c067115312bca0642e78792)) (q (ReplayFast.packedGroup 6 0x22405c801723f20d8486a47318962144c3988a6d8ffa25967ee8afe906f13ec41b484d816a547c30a8347080625942aa86ec8ebb1a5c42647318a12042c0b5806b01ee12c439882f5063e0cec536875d0a1d29b607b84d309f605745e88939a8221e2249bc0f709621d763fe880110123f74872876d23261d7409d92e88e631424085816b00d631e401b82e70d72141c3a1874709e61c24385863d0e6213ec27b893712722fbc41e90d5109b12f442649e1a1ae4d5a4c8c4a515cd24ae2578ae4924f176489046fb85461bea48ec4b72569239627d93aa918f14049cf47318a1620243b680f70a121cc4463891d0a7623942a891bd0aaa4a940ab80b504aa0d22472c8090eda1bb42ac855f163a2394952491da7462472463c299057e44649be8a6c8e634e8c48f42e78d724bd4173863924ee12241a783870e8e1c2405c833f002e41c4379403780d631e435c850902d612c407b80370e621e1c7ee90e50ffa231c263892712560c7c19f86f30b6a136c5459131175124ae26386b909621d1c3a187090e16190c28f859d0de61bac14c916b221e1a8a493c4c71fba1ff435c95052a22143c31284fb0e8e0cfc37985a90b3a18ac4c8899321a9231e3988fdd0ffa1e243b480370962231c28784fb27463142463cfdd0ffa548ca82850f09f618ac62e4731806e01ac63c850902d61cc426392db0d7232145f384fb0a161ff4401882b118e0bd418f931d13c1231e5f1892b124e1ae425885090e8e1d0c31284ef09e61c246608ac505d63c244458cd901b61bcc14c94028e6301ac6d28c78806f12c4284816b00d631e401b8fbb1fba1ff43c390e50a1e13ec46384bd0e622d9c7ee87fd0a1e13ec35c95232a0a257c4b0862520e21d1c19f92669f7714240b5806b18f200dc6d2c6b925b6369201bc6b9098e427c21d80370b5e0d1c19f86eb0ce21d0c2ac92e49b4b32145f38bc709f62aea642c0f702b6058426982f50a161d1c3fe862522d131e625880f718c6050486b815a98c700045944c59a48e1d1a4fbc315028227da626c59d0dd527de9ba888f2281231e7ee87fd118e548c7c08c78918f3e0462b4731897a12c434786b724421bbc06d938a814f12b4a91406b814e231c035873113ee2762398d2d9062a318427d84f70ffa54e47bb89cf26420d7c45c8a2e80d7231c053850902d601ac4fb8a1d0e62227a4fbc3e3118d01ae3ed92d918c213ec27b87fd113e01ac50a89dd143624a625e892880d7318403548c7918e029c6268b2d18c631644fb8c2f1f01318e990835f117231644fd89f513fe13ec92594c098b312c46178512989b2cb46d28c2f8ffa254e18e93fa92531a544e048c7814e14240b588c70ffa3e044948953006e144c23a84730962471c51c49539252231c3fe889f1f0214240b580a7185e285462c895312aa12c418a87c72a72315ca148c4c985f227c8c68c6325b2256e27d8b4c9253231c3fe8f81014e14240b58929006e2bcc5f889f711d22e3a494c89f185e27c48c684b10f8e2f42463cfdd25b6029c284816b118e10ec2d78aeb098e24a41e488b51f5a54547dd91910c660d841b19453134a0afc00b90df213d24a621d92f8918f47dc284816b12b630bc49482ef26e6231c4369428985f3e0444f8bc8925330bc284816b23ee256c21883c9118e055c58e83ff24da01bc01d8d56918f12c4463806f1251256e642895b05de425c37b94ce92b7256c3ee8fdd01ee2c749358b20a3ef3f7496d91f698c7227c50e84db18c500de25e843b0b5e0d7c35483b9076a126c02b86f3057e00da8fbc50902d6029c8c691f6918f3f744f888c717a547de8fb8c2f93fe30bc50051f7965a03dca22518d85de182c34a872c9b4b227c28984b113e132163ee8fdd14022f4c8c68be892b727d46d289fe814f1424053895b0ffa3e046448512814f0004053895b0ffa227c642932123ee54fc3c688611eee29245168a4323ff0c54313944ca3ef3ddc4fe4c859eee28624adcfdd25b6256a630c14121323f74380938292b700047ee89fd118e3002053c50902d6029c1778001212e182c396917902a61aa46428fdd0ffa227c4ae8c61179e256c18a94292a72313a642c0a7000247dc44f88090eda54fc284816b05de425c305872d22f2054c00089fd190a03dc95440a78002029c8ff93330ffa3e042858a34a6673f7496d8bff180230be37c94ce814f029c0009321185e3f743fe889f18be31849078bcea3ef318450c9243179d30be00091f6814f000461780a70ffa3f74a9f89fd26663002a9fc14126ea056c07b8a48990b2f3c03789fc985f2f94642920f190530263b287fd10523e0444f8c2f181203240528924a59303f4964553d860a4fee7ee93fb299d54eea488c4eaa73542428984d3099e11c49f1815eaa6f11d43f3553581da11aaa99cf81113e30c4a488c0e8fcf1f9c2075513aa26524463c553189f652c2a97c62524a154b63a182f52a2211d4238922509ba0ab2a95d1670ffa3e045b8552989a61442a93c0bf1bbd54968b394c0aa470dec8a0552180022e0aa8ec60f0805544e44f8c50aa135424288550f9f0254268d587fca9e705641fb8468a66712c407b831d0c5a4ccaa78c5b10de54e067ee90990e6a1cdc26f9380a9c7158435152d586121ecc3dd90db2132431496a8faea9af0ae437850138472404c11954cfa132) (q (ReplayFast.packedGroup 6 0x4e0e3199280855b0dec15650378cba4ada09ac135024612820b8c02502e240dc7b8422384464692163c2c703414dd62a482111c6d4db615a86bd05214cce081829090a35014428532185da50b298cc00f1fd14ba68d0865b20dd4b9667681a11d214b8637e82e3281542b637c90aca5ab22c430e52b9a57247b2030c06103494ae638186b90a3a42c439252b7a0e21c2493052b588a64a52956c52b0d4544ce3d992d5100a4264239913292431954490882ea5531c9c37686ef0ae24622952c7291c16301a847c6ab0552423a603cf3d1cb608147604af595ea301a93bc70320de1d143628320a3f7445c83750b5887a182c394872d216a13bc8fd525186124e048c5513da27a231a925cf87250d491e2a886ec86970d2c95c4a7b8d721d1a4d1c9a300da29ea4d1c9a3142948ae2aa8374a43f07fc30e4fc1891a09fc7e042c784fe0b1a90cc555289d47e616791f7965a0c2458d4fc19f82069c02f84a09af310ac2214d73801a00140424d6b9ae635e410982091ad5038606880e0a3671ba41d785be830b153401781848f3309b43cc5107896a441a8c8c4c92056007403b83b6911f0c140af888f27c5463618489532289037e06880dea2ff06bc74051699a920e44799514f87020eea8a0c019001602da36ec4c70986112234ec5530dba1a72890c3cf0855446600780150179443e002910e9c9b0f847265051a4b24142887c09b2025442e80190110aae0eea86fd11f1ef91e663cc879d02e2146412e50d9832e3a42696c19714bd2a365468d2d0b1a2d2286bc67904c53eee1e48431243d3eb604d81fc986b001405e4835906a30d2784c47508fe0e5a087c4b508fe043c1cb4e0b8bae07e26d2c0fd26d935de18f86c5097a4ab2124c1970491359e35d86b70a7641b48d94d618c72498a66cc423084e0e1c05c4cc189961bba642c6a326d61a7263cc039032500a66b380291ac200c46bb4029805200b4705483598f23654106883498f3083c1088d8e986b391c6b68213106930ce22c8b52982740f49154c118e061c9a3f6c32d0fda3dea604c5d703ed2fa6a20872897c71c0c3924be1a632289a5d9c44f08a61a8a571c307136d216e97082c88e931b143a444118822103c23e921889bb1b140fe85d70e810306060873310b6217c241906b09b2058a060c4df09ae03040b144cf98ba1ff4a9484ce882705840af847f0902137426f841322161ce24d8c7fd18ed2496010853f07c2241e1c8835890df087ca04484d8d7249ca398c05503960692173c14105f6057a035c00106d60b9c035886f02ca227c7c08907124a31843ed873117d254d44268c08924b304ca488c34920f2ecca488bb890df0594a9942e78ffa3f7496d82e6909b4dcca144731920e143608186bd18650b9e173816516350b9e3fe8fdd25b601ac284816b100620ac404876d0ffa3f741b583c9006e00044fe886f10da0b9c35c89fb263a03244ed80a5063e46fc3a3874313fe189495b8cc1124a26c4175884c86d71cc4286836b17c630445f08c79158a3e0417d851308ea41fc7ee87b325da544c381953515c6185c178872898f354646084c5386424702619c2bb27852f866088be30e62059428695170ffa3e045f04c21a162453a608cb2117c730445f18bef85f6290a5f1ca430a1a0dac39882f523822f8c7c08511113e13ec5e8949117dd3046521850d06d61cc40b282f523822f8c5f4cf810a22227c27d8c1118652f8e286836b0d7218443fe4bc78b52167486a436b8e620594286836b17c62fa47c08bc7180e31eca9a9491190e229c6294c0782821c048bf851297c33084a9a94911852229c6034bc797c2524444f8bc697d30dac3fe8be918c22da25f4c36b16412f8e5f1831505f630aa5f1cbb706122fa2572cbc30c4e2ef21b5c73102ca14345f18f8115ca54e418a82fb061a30d41b58b9c95cb2f8c7c0873102ca1434572953906d62fc41848bb895cb0594572953898ef05840af847521b12f8e3fe8fdd25b61cc40b287fd17c646aa62ec7dd1fba49425f1c30512a62f0a1b5c2bb0d7a0bd408182950522132c227830b17265244076836b0d1e099c09c800f010a067496193a495cb4fd42548bc28e63143403586b90a1205ac572870323820bbc84b9261067e0d0439485c90e612b9601b850d15ca27d45178ba989f654642884ae580d61ae4572870324c21894a964ae580d61ae430887fd006e54e41888ae495cf1e24a8287e308e21042267c5110a26133ca9b4ae593fe2b1627d85108c233f743ee91ab05ea54bc3a3450d8c220004572850d1f022b12286d5190a192b9652183110a1b18440b28001177e2f9418291ab0ffa3e045f69491179e143405384d302bd2b1663b889f2a752a2e1848a43a35624de3fe95388c2300dc000850902d601ac43e887f145a24dc38182ef0c221ca484b85ff1486445c315952c926f00dc0008a2d006e000452384fb13fa0c44a8440378a12042c0b5806b18f21ae401b870323820bbc393909724c21ca419f83410b921cc431e893707923eb421691b520da28ee0088017017124de25890d7021631e4035850902d600dc8df82ef23820bd425891931476134c49b850e8e63142405f86430ade1bcc26384471bb900de085806b18f21ae407b84b1006e0f243988fad2a2a10b4263863d236a2a2c3a182f521ae0582545c50709d6) (ReplayFast.packedGroup 6 0x4dc4860878d10c2050417d80f702161c049fb87db0e6a4a9423e862727b2485c44c88f327ca54cca788aef1125226617d80f7132653c4a978898a6e30d3445c88faa54b1a9c35e891705fa1cca90bc6cb26e225f2078c0f122bb03dc17d954881e31ae4283810b0036004c078810927b23f9425e88c505ee45744c48da512f9457617b850706a2114438184f511de04ec99a88e681e3141c1a6800b06a214cc22880190a5a149447d870324c622e427a864328c63fec07888ef11ce3e048a9c7fd1fba4302078d46324c647b4078865902960b7c952511f869a0d441fe4aef887a2bba881d081285d3f9628184c3279531e60ec8c789b3b13ac27284a09b0717142a485f51fca39626b8cd711b0608146ce500ba23e143a5fec2fb17f917f607b900a8a8318242fe40318a820e44018505f89861baa7fec21527193e460ea94429e13000c61a440d86f60d541e1905f1ffa1032412c825069a22e2561c7c708e6478a412c4bd104926f614e94c2908303e442049b5853a0a7c4de477f82d21dfc4da4aab8d2a1c9a4dac167154226d454e49bb866e454c88349b5935a26ce14e9468908301bc25a829d2912046241fc0f722ce0a74ac4477f955e2aac558912f05ea1c0c91c91bf15421dfc41f94832a4e196c39482dd066a1ecc7ee82e7153d20fe0b38aa104ae20fca4289ba907f059c41f88410982145c8928dde908326cca458ac2907f1c0c365838d0b0e3e4477b477f95622ab4078c703247247b4892912f05ea46fc0b380f104ae377a2e0c06f0b0e440c41f88410b821dfc78440f1a21a05a455091ed29e210f421b8a4d01e245744da4ed5835a3b5256ac4f507de485a555caab15a954fe7cb953e95ab059c4d64aabab1e4f84ac7810b065a0c1c55691ed2b222aaca78825315a95646397864b04ae0c9c774558f82d22a82a78c6bd057253c2ac6c6bd0b620ae4379558b85524d929c0c31f0d8a0ad493e8742a1274e0484955898eee441a85bc355216d45161819167053a4512a78c4c329e1561e630918aab0b0c24208c6270822104a891d1230e69560e26a848309b2056a3f4c6830fd1560626c8482a47f0dec700493986f603dc91f910682c703dc49c8162a91b1724a469248aaff33cc97e500b896a01bc91e4c13a016304aabec3b3089155ee200809119b126c608188230525029e05391ab1361550635d85970de54bce1338290a1df4bcc96d4907897a1a548774027804e241a653c257017e329c7de53d98026006c08493caa56f0c7c14a477b8ef6441a93ec6b9098e2f1c37945e58d7229ec2f28742a2af1ae495b8e7695ab10dc05f93d887cb0d541f24ad38a0e49f4aa081a0936b29348ab89b513662b4c56a80f7235612ac9ea49b59c3a26d48d587651595387607b8e1caaf304b437a83baa29b12c4898c0f92261209645c86951a6645323d0c0f9104a1e842045143a2861e8498e5577886a4a02abad17b200a1cb2865d0cb0661317662e9226aae701b4a68c14129a14556258806d01961d943b487dd100645529ecca4d221a021c8ab8d16a4134f6454f40f1917248242ad80f09c3b01bc70e9106917f1c0c45f5277a4ee0c9aab8c5c90cb6187204cc0992adf336405f556d87ee209aab5c4250c9155a625f90c6a04f00fc0ff818c806300c4813556783fe3efa3ccc0d10f3155960ff91a4824b014c0928080a1fb073487e504f8cc6413a9c6c0392719558e01d9292aac3126c375555f8a621a8aaaec1cf22f5556e2988620906720cc97e86a3190a1184679468b871a020a339c45900620344339868a8fab03dc25b82a90b0e01bc3ea9106aab30aa419b4f099e12441a033c70f00cd1bee07c86faa7030c249c05557a7920dc2208c78d10c21e243f18627082143fea9f8f9721fd555642c87850e023ebc83f48cb8fbe1e144655553898e1af415c92aaaaa3153c1ad929b02dd553e2398118aa9b0bb498f476781961d943b38fdd0fa63c240b0554b86123184170918aaa93050417090a0aa8f254c91355458d7245b438192630d1a1bcc39485c92379550e07684bf027150a607e86b5063650a2aa0c4eb24c14c6e1788252a41b13dc27d8b7099b70a7ca65833698b333243898cda87e31aac5714115889e11ac34a88b90e4a01141f8929282274c6c62c410fa41a036c08981150da2043aa9fc31d02bd54ee96785baaa73447c28855378ba60f52a44d0e5291154ce07b952f854a3e82970c4750f8d1ea63d492e0aa5b050487555298aaa1baa8cfc4c7233d49a630b92689d2b0c4418e8a729c4f05ec0bb828c920f150c483417d82fa389c0db8e9482fb05f40de8e949c030c2407b88389a4b34943308df59be637e2692ce011bea0e446924df39a3e0e446f955238002045aa89c35f07f9542695b8668aa0b3cfc760950184823a323f5c4ff0d121faaa67c0b522f125369d0894c81e311ac45c80f106e5530617c92eca89f0b845c1513f828244faa26c45304cd50a626a816292db25b447b54118032062c86a4ee59dc23b943268ee29fd73fac05651818a0e460242bc10110ad162e2c58b4aa817026405d5405841638aa9e6d3cd167550062508fbd2801500e0818320a7f703fca8053e39f7a10541ea53ab886e095a981cc09254e1d0271fce3f26063a829d2c65f256d3e8603684ab1f424d5a9cfcf410da23ce29c5c1d31fed)))) (q (q (ReplayFast.packedGroup 6 0x1d943b48fdd100631da4b3c14109f60b8494f495983ae510a4aac54f265205ba4a6c5491ee124de4a689371c7a06d4722494d9c4239ec0dd8e7e926f06c476a492b8a42557a48bc5491cb10d8e200844706c6100a489cdb71ebe0844735490f860e42b246fc31d23dd2216442898891ab3d747af864d1ec1218e4318954915b02ac6da489789f25492449c4ad265503c607888cc8b7703dc573950681e316ec0784891861a4cd2446c6f708ed22163448976910303dc7d045bb800216ec477458d9102161c2c68896910325642c4889090eb21d4344888090e725e4344899290c71a244b045bb82d216ea31fc5370a4a1a8489a45bb8c7e03c42dd88d111de059c08b948b1f5221ca31fc8d117de237a313c45123e117ee264918085ef0bdc6d240f181e24e422ddc8d101e2218c2fd85bb130a257425689670c4e21fa2ddc5fb12ce234431f85ba90f7045c4b5463f895e144c3fe8fdd218221aa313d1530a2517ee4688863110a16ec49585fa8b7721ec43180f10b7646149a486270a0e1c0c43280132816111c6fc46278a6614b44c088df131a18fc3138f66910b03c44c2897b115a3e0243dc0f111ee14dc292886301e223442dd887b0d364614442934913124e6c4bb48858a6e149443180f111a216ec43d88850d36461444689610b0e25b47b4488d91a216ec431887b125652fa442c98f1302264c4bc8f810d12440c3ff487b91e603c41a6835110f626144ae8995114e1bf417084fb0ffe4204463871912de177422383fc90f721ec078939910d521ee15488ef21522352431c8d50b76059c00980f1003202ec00580130106461432e887b270e380a32ec06f1a5116ee46880f111be0d442288019002616ec28188d51126059c05d88630e1e2bbca3187030efe13d409d888d10e60bec32e486382ce14dc29281a90d36218c440887f10ea1a24704486383524e4c005801302ce020c1a6888510c601bc07b843d1be648f2449c503069a0d44228889315de10f41ff814923e1224e078889302ce1424439811710fd224e07888df111b218c442c2a9127121c61bd815a90c70dec0ad896e8dcf0bec0a0865d815653222ddc8d511de12b47424459896e0aacab942ad8d122502136d3b125fe4e720d4c4b9272d069e1a68351016a54720adc14101ee4f92078c0f111a2069c442834d001614cc00c852d00260ab4041815b10e206a4431807103fa02f40d28d1f1a2a344c68b84470482199c69241a98b76069c0058013055a020c44988850a66006429681fd0cba06a422c415b910a069c449815b055a16ec13686b90016004c04185330a6e006c00c852d03fa197413281a9268a111c321874706764ee232ec2bf0d7214dc00d831f25e5116600c8013017a14cc2969345088e190c6eb8dcf048237f2136c6b90a0e4f2c25e800b0026020c46f834d003600644a680bd04da1b9c0798d0f1a3a349c22c88e684db14b400981a50a6600640fe853700364adc1328d151a36344c68c826d0482455444645bb834e002c00982ad0106224c35c852d0a4a123448789130de6245c49b85bb0cbe19746a0894d80de01b44484937834e224c35c890f1226123437985330a5a24da48bc5330a5a245c49bc5b10c85245e438800b0026020c29685250b76218c32e80711aad244e0d3801300360ad408442ad91261ae428381a7098e4f2c156890f8036004ca868108855b224c35c8507098e4f2c1568ae8899b131c266415b9126069c44280f111be056c4a144cd857e4aaa156c4c7069a002c1a7909f0b5e0afc09283ba82b721e435c85070282056c312950d0e8e4f6417a84c702c6255a0adc87901ee05040ad878910561f8c15682b51582255c2638af30de613344c042ad90f203dc0a0891327b20c3426382ad12ad242e2528fb4919722040378960912722144818893241e23ba449c88511de240c47d88df034e0d3445c889310ea129446548938962237c0a0831501ee542c44948cb89ee27da237d37b1ad5069e0b281a7110a03c446f8943061a290a0d3c4cb110a03c446f8451069e069c4a18909020646049b4894d26761c04237806b127d069e44280190026069c465890b26d21af493980bb121e111c654490f80fe16d49c2490b85ea237c52189129197237c44288cb22ee244a465c2c10a6e006c48541a7858214dc00d88cb034e242e08186bd25e5069e2968013111a069c46f8019002602ec1888de31b9a46ac0d99226919724dc160888511be0bd44d889131196127c84f80a71215232e49b89b1110a244c17a88df0016004c9d089170e022bd40428aeb0876243c237c4f907860504465950b08de1d3a57ac0a7121616bc9c249b18582132c005852d0026040c35e8af3138202140d289b1027124de265888511be11441a789371302244c8c08af5131a0bd4208493791be24dc57a91779486133c18a862514f6245a57ac2c10a6614dc296852502061af48bb8294926f237c17a8a42910b03c40b488d088ef03dc23b40f181e221ac0b388ef05f6237c442897f12064e8407a907f1fba24da4bfc2fb15e92216442897189f622b4288488581e20bec46f834d110222e457a8875110a129435c87032a21259e1a6830a91270d3445c836b12fe259a078c89301e2552c481489989861f42449d0c11fba1ff49b8889312e2144c477489391be03c448184c30a06) (ReplayFast.packedGroup 6 0xd549028cf123022e6a1b4c167099612fc1998c3918623e043fe8fdd25b62efa199c001166d097605f825d0912122ca13842284bb0d04014856d02ce0b3457493eb017e0ccc1e8825d0a36108c66c906f0e820e1400b809121aa121c1b4839380022eec61d92db20ee0e4a1b4c3ff06d249b21c9d3c9182e0e4c6164487987231145df84fb21dd09761a0825c87a3302c0008c0e86670ccc94042cd80520d0405f849d090e51f40b582cd25021324199d08307a22692166c3411ece0d04014849d090e15b4574876727d602fc837874109de1c247d283212806108c66c8385002e024486a83330cd215042ad855904a60bcc15b9441024e0b32199c259056e0a4c0e59543066515b68f6816b22fa0c82243c49d00520d0405f86390e7e0964243816b0e6215b41618e768e63132403f90828adb0d04243816b017e1274210856d089e12fc32fd181064115b61a0848702d602fc24e863904b21cfc39e841f27d614141909403056e4f0c398926d017e14149f5841f093a1cf41a0863904b2121c0b58321056e500c39f93c30e62108431e856d1d7e095c01495570cbe17743ce848515de04e40e0815504751e7627a814b27121a7c16647318122054c0a48af509e9197e1a0848702d6127405f84210c7a1cf4190863904b20adc2b68257083e00a42828f5f044e079c02d934f253115b6099873115de4602243c0bf093a1cf420f876727d61414284921502ce47b40798517090e121426089a509ea04ec0a4926d0ada3c946ab8e1b022240522b6c2f50532449a28dc49b0e7e108a28cc2c31d1e1bca24ec341064d0a9e1538f50866749b434f9557059b3d441a983b91e4a355c7b18f5d07221b445a542a79ebe0f846db4029817e15b432f86670052145c244842307a2269425193eb0682198c6b792151f620dc4a4191ed02ce160c3b382f5186634ec07982cd054e2cc45ae8b5913960aa47e542cd939e2dbc59a89a31f450a9e1538e1506aa2d3c5a58b2f27c22722153c2cd1aae2b6415383331e4500a61a0856d0cbe00a412ec4ef1f210266a918b76805302fc2b6865f0cce108c247850501320d040b584f519b2026c0488017093a12243318d6f27d655dcaab93c9116a042c6958ae90c961d9c20382f5186634ec0c982531ae608ec16e815506420c9c09c82690e5e4e9486a8fa5053214f401493cd01a242949468b7681a32dac0008b6e805300a40ff8e191e26037c068876f0ee21e743fa879304ba061c28d85190c5e39c26b7c3c92af534ee05f83410ada199c6958ae90aa61a7c3518539274a0c9a695c3271ece41ea619cae906420c9c91c84ef27a2005c66c4767801e005405c456d8682095c2b68229045609640ee81df20824fac05f8321064e3b546b78767090a3ed23b3c0bf06824fac820825704b2077c0ee856d045608a476a8d6f0a120c9c10b85830a0a0bd40a582f102aa059c27a873d0e161c247e3805d1f62145c99e80b929d6209c00b8019237a4a2c3b390151a7638446868d5d1a56354c6af83e1186538467088e8904823caa708c2a902224f3470f4d3b9c2234ec0888eb89adf0c9c190850502d6052c0aa925f280628acaa18aef245613d4201873d1add3b561a08327064202fc277841f247115b61a0825903a6077412b9041017e15b40a98ed506420c9c7d0823b1f3a13bc91c4f9d8aa23d9c1938321028e14147dc816b1f8e3e7427592389f3b141499e8f9c9f73051c095811d15de4ddc9e184f5259e43527d0c1470a0a026c0fe89270bae2bbc27a405d80b201747e3873a9f37190480b90429dab449457480bf083e15b40a38153068209640e981dd04ae141419083271ece3afc7d0873d04764f0c27a8551256915b61a0825903ba077c2b68485092613ac09c816b06423e6c193456d86823b547dc856d064d3ee61a0825903be05aca01925a8adb0d0476a816b04b207740ef856d28063ee2818cb5b16aa019c5ac456da0624fac1a08ed51ece02fc7e0856d04ae222c224942719b140c61a08257017e14142b78ebf0e7a20ec05a814923f93b561a0825727d602fc7e090310a2a130c26083271f8e191c20f856f1daa20ea818d3eb1f8202e402c805d068202fc2828f6709411d9e56c8767169540564e5811713a91cee39d84170a2d3f060068017003202447f7417f804a05fc9aa80729f6b13ac7cdcf9b24713e8624681030a2e05aa7cec4f520021c0c193456d868213cc7c841718ada05c27cdd1250a2d3b560a48ed49f230c8491c83269ecf3e741904ed58a0a33642b784f51f7a4052747c6bd0d720ca2742c6c1206139fe115825690a70dbc42995289cf74a549314e5989f612bc84d92129c8b03c4403c43723d90e4e34483928ff314fc2b388070ff2164a71ec6612649388618491329be7127c7e049558122443a339c03312a9152e2a586729bc713e47cd4dcd806655426dac4b9249535ae36293029843343c610490b89f2242a577c45515dd2bae00c8aea9a871ae482f4d27879e4e0a34ec6750d392ba61a88ae89a4b41240784d1d80723e4268dc22526dd34661188e8e9a2f350c0784d15a32a03c2687d37301e11d2e259874a995312d49034bef8baa512257ac451230d2bbe24993c095d7005c9594ae9a36a03c2573c4b122d50a9e153947089530c242544ac182824b6c3d4c3110f5127de28481169363)) (q (ReplayFast.packedGroup 6 0x18414943bf8af20efa88dc42f22350186250903d00c1407e8ef86548f471bbc80f86f2855f18a4183912280d301a43d182ae911f0f0c44747f18c4a1fc2781c6151e05481e17f944a8b4f147c2d381eaa3fb10bc8d451a7849a469a8fdd06f0c02445a0c9c235032608e28f9c235286608e266cc35119b147c645891ef8d261c928e2c52b238947a686a9260a3cf4a5405f51cf8536297a8e3d07509d64b3a23ac47529b934b66968b10a38b14c432151b58bd252528d3c6090b4e19c24dbc31d136d1d561bd8754a32b0f3c2ed518f88fa48ea645cc2f1ef931d6645862d0c5231d2645d3171915461e35c88b124b946162778726a2ef10c484e8d33116945ae2b786f2936f54fc4db46c3a1ca50ea1bec37d0d85454e76f83411e6144de6049260a267120440650b1895e42c2450c8a10a25449e63087fd0a2611d423991c6a1d70c548754cc185761af466047758eea144288ec2ed222b185c9a6510f95ae07ec7235103885603c21f3cafd09020f9a877c3f70479431e2689284a163445428950af8c52494242ac29f10a92b0e4a987fd15861f1c42f847520d61022856d095053a463a75bd35f1069321e314862b190d064e01f81929ca3352472d81bd1e7138be836872c9ae338bc75b8d7104063942432c0f10a0a2192854d4fd23f54296a0492fd0e593636244848b0b01358e6b18d050222363236bcedf0dae365a84dc0d70211391e76f92c51c9138fe1a78351084603c2715ce3f2136391c1048e2aa13738fc10793cea0bf075c9ae5049812a07ec821ce0b0e5119262ea8648a05b40b4211503189125582816c6231fc61092199c4fd066540660029442867b0cf44f84ff78ff630243944d018e0a1a4439348b589de22d48c446c194ce266452f8a9b14c51a062ab855d1a01097e29c86c1003a097c3404d67899655048368d6719813f2e25f8fb49f8f43843774fc195621f6c54f4fb59f7e3ed20cac1f703ea14840ca4fb99fee1bb27dad57f218d3dc67da8f71051a3f846bf4fb58d7a1bb43798fe1091a4db26bfc6bd22a20a526b6cfb51c912e265c48d6d042250126b6cd6d040a35fa2ded2cf0b793ed675482031b2d3e8677d82111b2d165e2cb906c9f3b47140fc4f738ac24b5a7b8c1c71fed3cae7cb84089e47433c2df4ea782823a9a789c4f3264d3b762958f729dab1e3443083189d4f1c0487f4d3b9a76473a421c10110853a86277873d085526468588ea08da720043fb87ff1f6612b44c883910da536567ba80f723cd2e267238ea70406365255ec6db062e2e224dac9b5157a38cc1058d74957b08441028d86936b36ac72f82031d85197e32f89b5157938be6b8820b042238ba750c4c70d72469a73fc2bf237a1bb2738d39d205a51fa70fd475023117de32685f69c37151c01683589c3315140de8f709c2b1d7c3c890189c23147c9a94d8f8d1a1a026b9c4bd094135be13d84a09913322496984a5095628f269dc7090d8a0414a86857b034a003c08392f285b33cc416c8f0686fb1c2438590af06f90b6616c8ec095b3536456c4d2b833a0a52678c10318260a5a2a9c4bd0aa533661a780f1051618e42154c8d870204d22a9c5530d2e1baa622c14129a51f963f2871497370ad45cd89c08aa715542a990c69867001c0424c318622058a605c2a913ad2eee35c84c310162e6e2a986f29603072476c4af5897209ba56cd0030ac232124d7c0430325268e22a944c926f10bc1e4921b23511e7609880868e770ea48f9465f855226d44d745fb88a61144580456d83c624dc526454d8cb236020c3c54d030d15a60eb81928a8300eca7c45198a8a06c42b58592893b13b40ac44878cb610862e48642883f199c37943d183be09621c9c39307a235fc1048d8e87a3084c1058ea08727365475382071db9097607b856881a3147c29086408133108460b402986820c841a0825d224a00a47c8405d889e13d2014c341017e09740148259086e10c402e86cb224a49dc8188001013100a63b380d1039e0704014848b091a3e94149402981a205d4014825d224a02fc20d923509d60a2c1a08327230243540b5818b27550a2e00980190171034605f825d083600a420f80d1059a079c144828b1b39034620f802904ba449405f805d0d96105c9f5834105ea14540b582b7099212fc09581e7296e49dc0488fc105ba0e4c2188e7f08060d4c06883d1066a1ed43dd9081218a2afc5bc928d164a13fc18743d1967a47a459b439382d61b2c243839307a1121e19a87bb218a2afca91842198da4fcc5eb441f84ba4fac1a080bf00a2107c09980bf06824fac12e8051083e13ac20d9181064d107e0b584330105017605f825d0836449401493eb06820bd424e84210e8241bc27584f30642107c21b81670866145439d805d04ae096416682890172020c91a81e7002e504220fc4eb02d645f48c085fb097e04ac20f8487181d107e20f8c9527e62fd220fc9b1083e20243de80c9066a029489b442186823d9a20fcac51f0232321b4c4a524090cce253911c859b09ec13e8d9c84bb0d0412e816b0a2e130424282cd017e141417a849d28fa107c39e84f50276271c0af87890ed24e8c597425d86820c9c166802927d602fc1a0816704ba107c31c842104b21cc41b485190666059c1e882f5187226c406480a50a82113c32f4541895a30c493695571836) (q (ReplayFast.packedGroup 6 0x369c04c85091e7a3cdc333866108823ce479f85c50be6396c108858f1e6600ecaab91dd010e48a4918824d04a2076c0cd8aa11e364a5c32f45f383a200e4043808500ae014421584f1024e05622c7cda71c9a06ec0d5879d1e350d2e6d38bb710e2192c04c85091e6e199c3308f3f0696101c220434b8b8a3ce42b3853f1a9202641a58f331ff2396c7288211122e360c725878f0f2e229c3fa87b10ffa18bc2c8909927fd0d2e2e285670a7e00841f08391124a253c3e087c906961fd441088170c5e17cc2c9858f0d5613ec0df868523b52ede04c850926f52a462ad924095070f8479b83a91e6529060488dec90e33cf438bc6651e6d0e1e9fc8b4a833709a40d5804b020e066c1c38e8d00c6077c0e88f390332396a262c6290c5631fa04cc099098a1c5c5208a9120ca21c2505c0f7022e0aa47f68b5c933b537c50c4871a21a059c43894f1010e2a0c6a48a0300e22672438d10d02ce282c07b91c9177e21c421b8f3695231c5ca4194ac90e3306c6078871184d2a0e0438a751a911c5e38b8bb702d633a4520850d26d245f49d28ede94432a0c54849fb98de045c64b49699742045c5d544c582d24db404c84c5295a18e44b48a7a905b0d1c76f44c582d202640b2925517ae20b42629385175520b6a8686392959131608b92c8813302642628a2102d642bc41689fb20c9437607b928aa0cb0c149c349fba1ba130c4fd8b2720ca0a6415288f114c223ccaa249fba39627ea86ed263269a189486e91c0905b2c6c8c083271059460695291c0a1bb0bd48c050af898a28848cc920321ba49745be80f7251642bc600528b82824a2a92ed0dd13fa489c52450dd822e2d74355925d01ee0aa486e525da44e27ca901ca0b01ee2cec8e4c1172391466604c8a2114824a948974a0b940a045c5055181866a1ee4415920297af2f5c08b8bf4944305a4510936ca2a71f6c5894c37924e027c0fe4a21813205344b4c2f522a513160b384c502ca2eda262c16501321c0c51084c50a2e1ca46738a41247246042bc896894832af498b4a2182ca026451084cb24c6470435c870319ce33a4394872711621a34924940306424e84250850d0af23e3a510c1650e2f1c5ca918c1723962f5a38bcc3923962fd204cc09902ca1c5a04cca410e2e059c04c8117144230dc5f993f31921288651091991e7a497464a8bf505f644f292ec4cb230d46662f491cb17ed288661d8a211871290638b8167176d25a62e493288e2f1c5c4b48a40944317a4510496982d225a44c3898918da045c64a8f370d72112436e9381099a2eb45498ad3233125a64b48bf30622454a4b4c96917ae045c2f48bf51443288479e496992d24c54a8b884894431ae492e88b10dba3cda4b4ca2126f625a4635938925934b245d05389863e20b24b4c96b12d24e045d09385861a454a9bdc4491e6d4b2618682a325913e6e4638ac7958e430238bca410e2e0c149bd471782d63e6c08b938514122ef46208c3f01ee050437e850123da130c23b8c250866303425a806f15fe1e143c3908121ca1c5c08c8683053245b29c2d37b29aa0bd42f48f3d270a0c445df538589861ae44589310a70705040b1537b9e624a966f680291dbd3e6e5da8311140a05040b58f9b02c630127cdcfb1295929069bd8a411dbd310e28094808fbf0f0c3ef4a4198863cf430f9259045a515c5208ec1064e3e6c79882431e7d310e952938717fb4e245fe8c42a54b0c9c79893830bd24a949c28c48a7074e0c60f82fb17bd4e26184831517794e1e1938f30a70b0c541848bc0a7070c2418a8bb4a6f705a49b68bb6a6ef0a6483252559442045c51e4bb7864e2eda8ffc701276e21648ff47df8e9e1e143ef9254a6e707fc12b4c9b993601829b8c5232ab54dbe9b785eb0bda30729b7cc410be2306222fc45f16614db6a1f9152a5933c6c19f8f308cf312fc33c90d086370c6c964535d8fb62caa5dbd43f1e6129d6037806d14e92b965728bb6a6ab0f24a8953538c5218b45b14b038b622c0a9a2c5e9140934ae3638d2a8b4f062c2d34f0d8f223c3299dc3251e394cd6949823c9e471a0c79150b1853e42c2999c04d02fd4ca620c8642a62f0c847984d999b32079a3aac5870ea94c0e037807113554bce037807113351fe632687f8a5d3183ca6752e589d24f8a2fbc53f0bed2e6e35e8b9a9be7124c6f94e19804a386270dc3e11c35363e35b8d8ea5a7089caae4aeb801a2baa2f7c4bf0bdd3586020956c9a4f10d469346358c6a18c431c80f10a7512ce93186310c6a3584078906c821f12cc0874cef99de4b92097c12f2af14b1671f950899b70c1c66d52b789324fea1ccc10b07311e660d9879890671584419417d80ca05f295ac3152aa929f617d95328cf319e453e52b3949644ac4ff52ab85f62802952c30705f2300a136cfbf04d94646305843b2322544a94fc5050d8e53fa94cc41b094146461e686a906be10ec07391908cdb18943364d17a5d2199468b5103869e0d44881528b85f64282942c27b2a7517be07785eea5030c1494f50ad860642b293bc06d054a0462928c63924c148f621d923ca0c70c6483194c2a4971094078523d8b5e51ca91dcb05032e294a915cfff0c351036253840ca44f0c24ac351cfa39e2c4290dc3070669451e152914687d31a0c1f4521785721bba909c7db17e5477e35e9332a247) (ReplayFast.packedGroup 6 0x5247de86868ad715ac2c846c98cf61b2238bd2fb0c8d1c4660c8bbd184a0504a3646cd95d607f226ac4d5116519de0a98bb3190a19dc0c24687a9720612342c9a70b762a220f5cebf0baa249cab541e383c615ec0f5462f807e02d40a48ad48c470ae491945498e5a50cc2a445f7908e0a4a2e3d11b09124cf22e2c03f008e100a1aec0bb06ba403a2c7c49109d61d022a4c72d29b22fa22a3c58125990e8636c83a72429021604280870996215a1aec05901750d661c6844283370e341b94185829213d206fc11101bd00c6101819a804f009c6f691251e6d00be0ee834704b1009e76f802f004e37b47279504804f3b7c0178027044e07041ac4027805e3b7c0188e5b004e37b4727818486b33cdc3328254830b3b0410181851b4d009e72d802f00620f5c1ac8f390a8a0d7476080271d1a06c40c28da7026f066c9868e36804f00bc0138d491e7e04dc76f81cb149a06ec78d8ded04860e8466a402780620f5c70c87950ec21f240cd80270a8d0d7672d8359026e0d7401745479e660fec6d3435d9cb63ce401883d703f6046c6d3808b0056385405643599cb604dc0178edf0cc60d641ae81ab04a90d7652681cd2a090d660178edf1c9e37b20c2c3f91e6d04de0178f3f1dbe00c41eb81ff045a086c3078da71d82066c3af87912a0a090c6f68f3120823ce42a28e37035606ec8178f1a805f3b7c79e802f03fe04dc0c28ec1040a50da0c2c1ff234a07fc79e8e5b04224d7c6d34137805e07fc79f8f3d1dbe00c41eb818506b23b041058da7007e346c79c853f06ba18bc09b435d9fce0704a8043599bda171476f41859cb63cf401782051d8208446d3816f83fe4d7a09bcd49026e3cca017cf3f1e7a3b7c01883d7030a3ce42fb881f0f8a00bc0b78d4906b254140e88ffd042a15842b18f411e660d74a748e1286b300e40e88ce719d201546f6900728a6021495d8103099240f20b7c02f1e7e00c41eb85f710421d8440f87c51dbe009c799816f2a0a17146f6416f9dbe00c41eb81c11fea3f9c76082251b4e023401080ac805f3cfc01883d70bee20843b0881f0f223b7c72d8e191a9200bc7608ded0336369c0b79500833700ac814416f839601440869515277500be01883d70bee207c3c88e5b1c32352440a864d02f2066c74681b10a324dd44a6816f071a369c0178ded1e6602547098051069a421c918419b9cb638646a48edf039641543df901b1b4d061679f819b030a3a320cdcedf048a37b40148f30830b163c76f4137a2d2009c34385f281330e9c7fc40318132066c09b8edf045a00c401a854680633b7c11680311a3215740e09571007e52aca8240319e6e396c76f822d0a1219941ac844520ba384401885c92ae2156439387030c8100f6328816d208900c66a4905d0b8e3ce411685490ab234cc7a087271e6613bca0a8091016e00f47098185253600c22a4c22d19ce33a42a4861c8b8f08b46738ce9209e15260a48ffe8763196492443a184f23cc209bc19b01320ec476f89b90a12396c2a48f37035600d46738ce90b8e3ce40dd81b11e363a3409289bf00aa04dc042933107420a0614084a08a933cf42848f37006a514476082050a92171c79c8685071a0ea4799862302de3cfc3cb87b10be51a162248685277637b2342c035049a151a2e3c6672af90ec60cd83b10b8e3b7a317c1ab0319171e112803f0a8f290405b43b18336026476f8e5b1e7a0ec40ff820526be3b021d8ce5b0a9235242848f3706b2245c2a3878f0f2e358402087f50ea61ec479c94511d82171c1c683b08b8f171c79b850923ba11242208f410c9619842038f931e7e13ec38885670be6164431784ad04861b3488243599cb635246738ce9035639440d781b90cce3a3478d8445089215d48d98df306fe0d6425043b1876217ce3268f0a8a8f3ccc79b85091a9215240b787970f62151c224838d1b9a505c7c045478c96199c3308f391e7e0e447854359850206820cdc19b0be63b7a0cdc3591e66066c2a383a91e6d151e79e8edf06b23ccc6d3819b0a8e02642848f371bda38f479f85c51d82090474681c12005171610a93b28a8f3b7c72d8211071a02642848f37074e3ce47288ded1c7a3cfc3268e4a86b33b7c1ac85470b8a3cf432fc55d044e4e322e2c3590a8e066c1c68da715063cdc1d98f392aca386c3e48821013214242fb83b18c463cfa1accedf1b4e066c2a385c51e7a02642848f3707620d6476086231e7e37b46738ce904823a3412181cb200e335479882892079188e71e8dec86b3086c3fd402d805a3fac1ac45c59cb600b41c68a831c3608443e58763015a022c4d28dec8a8f3b7c6a48da7005a066c04c850919ce33a42e28547044e1574ab886230cca515c30e85cb0b9a3ffc3938445028a051c9698fe1282a384ca5b8f1b1e0e3a3408887990ede037a311c2270d09151e2e28d491b4e00b40cd838d1e7a151c1f08e1b0f921f2c40b87630cbe07fc1058ec11fea3a3434287171e7206dc2b585931bda19343118f3e8e2f199c0e982548d0b0d4c9c583b88cbf026428480ad1bda023479b8ec11c7a00a47fa8f3f1e62091474645c59b4e066c1c685c51e7a17ce79b80990a1237b471e8e4f1e7e3b0401482431e61171672d8d4907c208443398e51035e3a342c7d0411bd9066e0cd8ede869707fca04419b976e1c5c5db864b0696)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c6094a0b8216021c6a8806d00de295a4facd531a1a0f846ae49b5864a36c2438c3e11dd921b60d88d348eab082c3aa874f16b921760b389ca8d4b1a945c0439982d2059c1cc45fd86f647d441c87e3090221748f143998bfa2cec2fe89c70bfa0e643aa45fd8bfa1d3c5c248598a12303a3aac20b166117f610582dd0bfa142472546a5886e2da22fec5091415082e0b3816904150f065c18b4d0d9e2d9a105c20b0782271a2b7c6a524464b6a105c3c105ba21c442c870f05e217f43bf875510da470493182f50c4a082c4fa82478282091a105d2630c4a470417a86b909861c3c178877f0bfa192c16e86110f661d94414833101920a6493385830c9e082c108856f0022005c0ba8179017637022b7d2630986499c2b786b90e0647c40a585fd01e20bc42818ca712491d564388fa9078221642fe870f05e21dfc16e8ae5139a1d549e989fc90db26d49e989f490b321641e08871150647b421782dd15464fcc19cc6b901e227d443686110f660ce419a829905ea332a572d1cb13e12a0e8f6842f05ba26d4518922713e926d6ac292ab227e280242cc3c113aa3ea41e088711e16272416e8aa30eaa2162438c3c113a63c2c3904859a7e627d2390c43d25f117f62818720878317f41e08fa910b247b4261842f165e21c40378b330c962b92438c6b910bf2ff459948598a06217c42c872187924cf4242815702961c848fe48598bfa21640378bbf0d9e2cca42fc5fd1f5221640378a8310be26d434f93cd1abe21c47578e0895073ea421783c9242a355c0ab83ff007649b242fc3c10bfa217a42ccfa9165d17f654183c10bfa300c35c91ed085e0b7486e88591641300e8f6842f0c960b7486e8c431c992a0e2fe83c105ba2a0c86e8b28936b26d40aa870915e92a0e03784b505523af24dac503242a12e40a5815500ba0fac23445fd85ba3ea486e8b1c87833ea41e089b5150630347858c2512721b3c2fe8299187e160c2619266950726d41e08a8323da10bc35c84c31f522d245b18bfd927242e42fe4a83936a3ea416e8b4900de2a0c5be49b5887a0f04a418fa9136a2cbc0378bfc936b3ea41e088990fa2122ca4182dd136a0e1ca344bfd9aae37fc4388eae936b01bc86e8a8317ca21663088f3287830f0444c8b81078222645fe8b3905ba32148c543c187822e041e08c5d0fd74f845be43c187820c9c4da43c1887a485416e83c1167e302c5c243c185ba0f0459d903310b10f0638782dd0fd60f025ced3f5173926d64da8b3f02ae10f416e8b8518060bc479a49b582ae26d47bd82f116793dee21e82f31e6b1dfc30584051f7e244a4dac15705ba26d41788c03170526d621e82f30efe182c18489b49e671d949d14f0ba67a12241d5842f242a0f247d493eb02ae49b2367c37b096e03dc49c85fd0fc21b3cac14f0780de355a75ec3390b82161c8c787b69d7748c49084e8d80ae0eaa38cd477167e1c644248c611635306627f8c18977f3a345df4c5da9ee30fa572ce8d15ca3172746caff1fbe032a613cc27148d395e5ae8117170911d623a88489c9b276486e8b2c936b10042028fe3136934665948b5908f62d92157c2af16fd344616e8d189887344459347eb8df20c243f54c2b84ae0b4a60fc14123fd27be4f78a0f1886283242fcb3f2066217c7264bc3a8ee307c5e18c2b0a02393e0a0847690bf51dc31490330e6a217c835947a9c9b31242088c289c97045c4e54e37a2ea3dea621cc61140a21246214c0f981e2cea70fc11716a5386e07b93f700da318423993d49c2b2cd458d8b07165e2ccc25381412851384e9a28a0c973b12a48748b9c9be70c544f74ad5a1022b52425c5eb297a4284269884a9bcf03dc6e9c501060a46d426f90a09b9b0aec8cd4da78d122d4a6d1c06f04ae35026b9d423163d35be5ac8f9b1651348650092ab2279310e2f48c429a330c2419a87b31fba42648f1848102c1344e294852b0e191ed619a85e90f6a42046214d11ab0a2c82674d54b164d32167ee8c7f93a6490c5934c6f82ea2e22157cb2b0e020aba4dacfbf136909f613e8d6e915b17b44564c27822e2892551d1cb13fd0f9627e83e48e9f0b7455143c1a4ca0f045b786f9089613fc59492b502821d3a3f5c7eb211e273a60cc50116a5302e9f38b2c9807302c9598c1927ce300a60cd12b165521668f286f910b2420456a8b34981f045c5984bb7a7ee2f0256ac4ff28dd2a8e4a987b324352a0e25b82a901ee387a520cd211a2606c468849bfa8ba269a4dcc0bf296e02742114585815e3edc0a98584934b147c4d2428188ca510213fc27f0501269629486208937122424d88b0929f114c3848743129b141c39e8bee81af035c1304925a0da3f1a48bc0392021229e1a78351249521c60068aa290435104393451b8846146c1c292cc8a8f445c2a3481fa34241ba40bc559248d205672a8ebb0406368a3fac61323f51f2e1088da68f8719d4a0d46e183fe07e224fc49f0f850e8e1a0934a824b0e3422440858dc21ba409283a30109063e91b8728831b063c0c6852124391f262ab9008847f29dc037899e821b016c086411f9bce372c11f8dd281a7034c08f80f2840b081479a47c18422368a3cec44f097a0b1c379478f98121d12044c08902191d8e2278d72840b3af41028e568ebf1754922462f807e02d4317873d1996417c97e8d428b23) (ReplayFast.packedGroup 6 0x9be5ac948b163d08de105826f046e0ce4261833d16620b3406f9187167a2ce42f486b90986214c59a845f1ea508de137820b23da0b3419c84430986037c8c3815702aa1ae42a9846928fe4a1c1a68ff90d1e0024179929524c229ec8f484ef0e160e142158fad005208da19ec54b041611ec60c80df04de1ae419c84c310a60b348c3815702ce1c6c3aa85e91b7a3d4c1ed833d118e4e9c424475582ce274a38dc54b041621722a5c47b06720b3416e854b1bce2d2438cc06f0d4b0c14315c0cb1fbe22ca2a5c20b0e3111ee137820b0672037c0b382dd08f628dc50d8a25060a27fc0a092db21961e1414c8fb30d4a202a23dc339169a2cac17d938286730b7410580df02ce09bc26191ed059a3ec419c847b02aa1ae4281871b08d251fc1cd86830ec603d43158a051412281c2808e130a9518ae06f826f02aa0b74105816723da0b347d88339098611ec38d947f0d7211a4281839b0ec603d434187550a021dec2f4862a8ef70b7410580df02ce09bc26191ed059a3ec419c847b0eaa140435c871b0a060554234839b0ec603d461283c3244a2ef437b8e4e8eab082c19c8b308e37306459889c701e21ae407b8b390bd21c6c59983c3244a1bdc5e3891908ed1c6e07b86b91a861a0c315cb330a9718441e18849244a1bdc38d447b983a28346208c2901ee0f0c5e081410c561f9a19cc54b1f62082c13780df0d72059c16e847b0eaa527419c4755943e1844182918a88f7152c7d8820b059a0b7438c80f71ba611ea38cc2dd0e3111ee593847b16c51c6607b928b163d152e7d880df04de05548f684c30d72059c16e854b08d20e9c37982990e320c1419887bb20d622cc517454b82ce275c7d880df04de1ae4105854b16b51c6630887b3060a0cc22a5c0f716e22d9c59584fd078605044469224859b037c1378167221a0b342619483138e1ae41aec85f165d0b3606f948301e24434137815509861ae40b3820b0a060b742a5844f0aa611a4a3f92871b6a0d4c7fc868f00060014004800720e2503c1ae837d0de642fc17a829915060b143ce82cd06f21c6488680df29061ae4261816704160b743aa87810f1e1fa43bd89a08fd311ec9798a4113351e06508899f0ef701c452047558de60a6407b877b10721d5425a806f0f02441a3aac75514f11dee07b86f305321dec53b875580da290238cd0cb066205043d9861117cd152e88680df23da059c105854b18321d5438c478fa21a037ca418167142611ec4f84719a90603c435c89cd139221a44e58719139d1d5606f8167221a152c06f86b923da520c886820b09861d543c780f105ba2ff446e90370de64ddc590478f968611ec58e475596822ff45a8454ba9061ae4261854a8e330d5425390370c221fa46a1454b969a2d9c5fe89d684df152c06f820b0a06113c90a84b902960554137852b0a621afc384874109ea10549728005275a53aa2a5c7190a96059c1058b7d17062cec6b789d48a9714241058167022e152a38cc0df04164434a4181670a12152c0ad81171a322e0a2a5cb5916622d6c6b989ca87d3147c98043e59b2e21c477d4399a54e1e3a157c659254e2e2206fc1690eaa0abc06f8b3f02ce0b741cc89d927ea2cb458c90c1053a419a1ccc39902ce0554235870f05e21dfc5b980ab02ae052c8f6820b07ca0e6435e877f0156059c261820b0a06152c52285ed0f6a096caa982b9143a0fa4377454b87321af43bf80ab0986082c281854b04b6554c15c8853169e1bcc037835526a2341a2a5c7b517010f9635e91ed0986443421b94f110a61c6498180871a0e2f841aa8bfd18f5037e157870f05e21dfc1cc815702aa052c0b387550416140c05580df07ca192c2f689b509520c946528d651b561c8c7c28fff1b5e098c30e8d9b0ab6152c6d449b58e1e1dfc32584c30416140c35e82570f6b192c05582d319423ffc96a43e588d647b459c910d086e056e4e38b2f02b62cca06fc2af0e1e0bc43bf8755015605540ab816707ca4fd44da40238046037a1f2c70f0efe02ac1cc84c30d7a0f9432585ed1b2e36f412d8723242d0f96387877f08d647b43da83e5139e2db45a28437247e2d7a1f2c0ab07ca2d244e98c7f1fbe2ada1f2c43729e227bc4cc89cd07ca27224f7c4fd13de1c0453e814108ee296a4f7cb21247e2c723dac46b23da4434219955316da274c6218a7d14c11d3e8d5876527ad17f6899883887cb129c03883e4855f0abc3aa85fd02ce0b743da874f14963484522474f8bfa1ed4688874e8f6b059c10582dd13de28223a7c16713ad17f61cc91ed086e059c2fe8a0f149628c423d8a008bfb47b421b910d02ce1d3c3da8a03140e37cc2fe47b5a3da10dc8868167139a0c2423d85fd13e11d3e5068a1b145e0c248d5837b0eca20e456594cd29e226a2206c3251e89056e037837b02b610345dc471997a653840a094c88d4b1a0c19942af8eaa1a9416e82af167a140459c85e90e310abe08582dd1c9a1a9416e82af06121ed467446a58e9e0e648f6843704161a945e18c488d4b0e648f6864b170e2cb423d86a48e9f1d3c1cc91ed086e4434261815702aa082c16e8aa30a02282ca3f868320c2212453acfdd28f5282e551850120661c642ee8a0b2b1a3852505c10b14ea021c50589f5064a1af44294aa3976e30a45e0847d02b52a0e7fc958d0b6209340f281091c62)) (q (ReplayFast.packedGroup 6 0x9c64ff8bf7140e2e5a0cbc0dd0b12065c0b482c1056a093c14c82710dfa0b2c03680f70b76116479493570f0e1e345aa8b1116f6439443084770d6a441c39c8b61168e1894267445981ee283c22c831516b916ee19f8169056a093c01b8f291dd10b2e4e889d9062a0b2a138c16905820ad414c827114122fe43d08b90899f16bc96e447781ee46ac41c877708e20462138c27113a1065e19f824f034e29ec31c80bf067e29ec312816905820ad414c81970622376a0cbc477099e065c5c844cf81ee16ec5078bd488ef276c0cbc317032d116627d92a3059713ec13886fd0282429c4ec427189f62804a9289da81bb0a6406e816502d209c45238c9501ee00dc50e427181ba05a40b2800117ee116451f40dd82d205944f685890532037413882cb08ee325c70d925488ef13ec96c92a314810b2e0b4816500022a0a138c1ab02270bac307824f016a08e411e81650596400c2018813079a1b5444540dd8b1227b455b81a7067e05a40b286fd0356093c14c814104e22614635898324aa14041be84770a3e31f431c811301ba54343409163010e29da138c2712a1a189431c84cf18ca36545164ab7834e05a40b2800108b249520d3c33f049e0bac05a81a70c1e3cb411c837d124e547a138c1ab156e28c44f4827108e6481255bcba31416288a23dc47b192d2a0e92a8a8313f5283600089fc93db27b40b48b2509621f1c40090e5280e2ca24f6c9ed056627124f6cb0505322ca435791428b1327b42c482bf14ca0afc0b48a5f056a0b0415f8999141a31145284a0d89621f1c3fe8fdd249d281e6f1803717b927b62c4816905820ad414c834713da28345038bad299a2472503c29901f2281c48e8bf6941b27ac4ff8a07861a28324f6c347067e05a415a829913da281c5888a9781ee2472547c0f91239281e18b8ee893db0b0415a89c305824b7ca9889f8909f27944f6912713b516260b4858926720ac4159884f192a291c54b80f705322476258806d235d213e2c493390562298c2c4933905660a644ea8b7709f64a8c5bb46d5856240ec62a458982d21b5499c884f0562000407b811716aa297c5ba8589140e3c8c48e49e793ce2f62427d339056600044e846d5a6720ac415982990daa275c547928d1922213c5494a8f81ee2a3c3ab806d14c92a3e5478afd21ce3dda36ad33905621b54000928d01ee297c48e8b748dab0ac415982990daa0acc4e846d593a626644e785890d121b547c04aa393b629a49608b8e952347cc0fe90190cad227644e8f0e951b12bc2c491830a25065e0d581969507490c07b9438941b0cfc7744197832e283242fc04510bd0e161c08385088529e63969443047929de6a2917f1c91296e1fa90ee92ab255405c4a4598da045c64a4a418002292251bc0b51116404c0218232946303dc5074a1d98e2283e27c937c857b12c415e4a0d9cfa33546ed46d5a0d21b52505c4b1263a3e7c8984a0989f64a8a503c3471ded28161458d248b172a34531858b16f9280e18b8ba693df40945d2499f90463fa44cf8138936b232494a8b20934f1a0c83949a197b648145ca499f801e30ca138c9a704e227a24a2c2c31acd24667a382d11d91231e1ab94330e59223e3268ef2837f34346d081bf1b712236723904915ad0f9e5c08b8507ce299a438c4c721f91fce22787f290bf3fe499a485d8c124de242ccdb91b421b446df4851a73e3c6a3a5cd0f0e951c6e38d90968e77473439d484981be3c6a3f6c7ed1c6d17ce29f85f287430e847fc47f7820e53ba1b6c69906d91fa615d91de8f6b037c85a47a981be4c7a3cec3fb15211e3e3828d8e8f03037c608477b856a3dc23a5c5ef23211c9627c888e8e37343c8bb47118d7645ba373c31f1a751b3e06f8f308cdf130c8f8425f8a6e097a0b8c1af02e1152e6438c81193111b66b5832107310db61b6846c867b0c2419e430f86120c3a150c2a11d1111ee3ed8baa88eb0004623445f83fe35b43fd83b19f42392219ec335061f1ecc7108fdd2132134c2689078859b42cc23a8236855f41f441b423789f608da137d2a7226d091e25e86ea846f2144187420b89f202ac80541e383c619ba0fbc1410f522bfa087c06f0fee1f4c872810f0e95056e2f88dba81bf05a40b380df0a0608dc387870305e21dfc0fb815b242a12e47e98fb50296055c391869500ba3f8c5c482af059238dc6b8415b83ee08dc38782f10efe037c0b3820b0a06056c42c84c30d72052c0ab8257048e09bc3da8a0884df1c3c3bf885904ae1c0c93184c30d7247c492487250d1a21943128503048e03dc3da89451cf61c42123d2630c4a470417a82471769056e0fb823705e2037c105816729064434078826f138e056c60d8c050d9e3052157d2390cc2095a0fbc1f7046e1c3c178877f0416059c4e586e7138909be8f68157055d07de11b870f05e21dfc06f870304160b74166826f09861ae48f6926323e2052c0ab83b110ca1c9434682af088618ec73d81f704ae31ba157d2630e1e1dfc95c866102ea0aba137c1670a1209bc055833905f643043c48fdd0ed21ecc55b838706610ce608b8b28859b08dc38782f10efe037c381820b098244347d88157059a1ae48e0926323e20bd492483390e9e1c3c3bf8c2b16c50ce6931862523820bd4387877f048e2c7a166c2370e1e0bc43bf820b0a1209bc08b86e71651) (ReplayFast.packedGroup 6 0x1f3c3c6886108b22fd464793f70e02093c306954d08e611f446f873509de31f4312866b2aee07c462d447b818a065c8df82bd08f600dc240447b865a01ac23d42bd800205940628197237e0bb415e860d2a9a1cb497489fb24aa50c45eb42bd96f61aac40689f9057a2fca23bc4bf200633cca219568863333cc226823c83e3160c87c41978632065c0b280c501ba11dc1959321162605a45d781f113ca4a7415e44778632065c062911d02d225a21caca490fb627f218cc19706320e540b481f0872b03f40b480c5029a0bd4176898513060584a318789269a323c41585dd17161fd218cc197018a037423b832b264205a41ca931d0f1a218418c8b7a88ef065c0b280c5223a05a492a9135115e2f5a0cbc1650002065c4f4803717463df43fe8fdd15fe2e520cbc1650002031423b911d032e494c7ee87fd1efa2d620cbc001032e283223bc001065a01ac23d84b111d211da255c4d1063511e6216935488b33a9c5fa4395a426324a1b9ced526390bae51d828b23cd0af67cc84df136d03160b480c4855742ac45940c5818a11645bc410f8166521a062c2ab06e603dc22c810f05d6037415e84ab15e650b417a81610f0e1e243c687d30ed221845bd86f923c611cc23e84790b122c945a38b55028201bc28084e1072a0f6c0624589849e3eeca9344ab85d6043c15e837301ee1164a1f81610f1a21845bd8ff316e9116e18e8df086e711641b942ab88b20aac5bb44598956116422d8037224e16ea22dc4ab08b62e1a22cc4ab0b121cbc22c85c125b216ea2e0c4f902ca28922ddcc8b17b91626255810f05d60af40b28a4a8957116c27d84ab0a161ff44a984fb1039133e4d880ca895712ac266cc2f158912ae22d816513b112065c28c8b16b111ee0b28a411916288a22dc10f05d60af606e831f0692092c37342ab855600045bc42ab85560004a7242ab855600040b28aec8557116c08782ab01ba0c7c7138001016a1b2c15e8b25028230c45a342bda19e506415e445b80020dce0b289d0857b113c3628507219e0d7c3548fd5028e0f3494484f50e12178a155c10f00020dcc07b81650d963224175831f016a116c12593090dee510415e80db15fe2fac53882ab0ef10af63c28787057a1b0a22dc6cb251a1a7c773437382ca1b2c64482eb016a27e451986fd057a1e1496d42bd8d1213fc7d990810fde116c38a80db06a61774876410f82d20af41b9810f175a11645d28c8b17611166196806a86e70af458882bd021e0dcc22c82eb01ba0caca164459a4022c4a1b9c2bd021e2c6215ec2bd16f20dcc37c909086e7043c5bd82bd821e54c49ae8b86854705944eb42a1806e2d6a087c2a31622043c06e8165054627442ef86b9057a12f4592814102c62d1c2668a5f1a5a2b4c15042bd821e0a8c0b289d10bbe1ae45928b6b02824d5c255878721ca44c452f84cd02c62d1a151c16501ba043c35c8507054612f42a993d90de60af44e184b106e612c43e387fd1fba2bfc4828afb0bc90af622c84b1057a2284595445982ca54c44eb42a382ca0a8c4e184b108b20dce01b837288b312c4a1587c687cf112477a42a3a41a52c20f8c47b17e9043e0878b77021e2e0c0b2810f13aa12c43e387fd1fba11640b2810f13aa3114594410f80022c44000811702ca0f9c4e880f905460bac06e810f049e0d2417a81610f0e379487286fb017e441c25d8fbb1681043e0b283e70002274407c82a30d5e120492981f116ea1e1c25d810f168d12065eb8bf3251e17045e54477a40a31ca22cd2db17290f9e0b283e716ee4a345928b111e0227421f3cc8900022c544508b2886e727bc5cb43638b3e5312160c34f069a0ed215fc07911c10ac607380d8851f1aec26394a680c3333c6668060822739b479381b91ab5037604782eb01ba044caa6860d0e5a1c1c1278a90834f13e4896411385620afc14780dd02d20ad40d3816505d60a6408984bd0d2a22e42358d010e5a0d34699804506e6036c16582c1112a21dc48887a113150b0616091271136220c48a8de312e50b2e3008f8f21c23132160c2c115ce43944008f7514de2a3c5c6411382263ca459289d116d6220452f41138226449c08982cb01ee0d8c5358a0f174d0d8e25892530f0e3f7487287fd229a411454342cb828228e4448884e82270b0408988e91545044e539811317310b064ed89f3112e2802158c08f02d20a3c0d3816505620b045108165034e0a3c15882c105320b2c64b8e1b14790b2e0b281a7051e0ac454182c1851e0a6416082cb224e2a62165c29905822afc8938801150e26ac87284f907cd0b06a8d9127149228c463942b185320cb45eb8a5305622a5c4fe42b193ce2a3424086ab123a2802147c16901ba0bac05a8617068e4c9ca068a7909de0d8a0d3c28f01b90466a728b76822728045ef80f9141d037606e8113056a0b0415f8169034e29944cc811914be050462290eb14d5046608c8a70834f044c0b482bf05820ad406e8589034e266452f84b10562409452c42b194d248145374113811e044c06e8a64823329a44cd88e914e5044e0b480dd26720ac42c482cb0232044c51042cb85620acca868169034e189431c8a2100021a12138c521031621720cbc4b11341046627d8a5325b2299a06ec29901ba0ad41608169032e533413881410622275c03691930f0e439408c84b116f1))) (q (q (ReplayFast.packedGroup 6 0x39c306825281cf139498d87288127113c25f8103000e46dc27280610a52024c07387270456119a073c093000e0184391844f097e040c8db84e701da0564a48822d1c21024e22784bf0206001c8db84e500c21ca417880ed1456096a003c52b000e039c096809304ce003c0be419f9ab606bc74c409380c205940498252825b0594049931b00c1039e0b2809300c212fc2278103253e1b1c297852d000e039c678829709c6139c0cf80bf0562094c00e812d0452085c051412d812601840b281030d8e039c14b8253033e001c0be40e782ca024c03081030d8e14bc29685290a3e096419391a32151024e0308103056e34ac1a080070126039c03a82f102f9039e15b81032a85024e0308257056e1b1c081819d1a5614b4049911123460c9a070ccbb19fe06f464f40938d8e14ac957829280c32e4c081844f097e1b1c66f84a10af24b3c8db806101be4a7c391866b088e3bd2030c6c70a5614a40038103097e113c0708fcb00c2024c149812d236e4b3c250856d07123e74297852d097e113c9828e2b0f3a55a4234871d01ce43ea096c103089e12fc049929f0a0632f46518a4d0ada166c2d0844719f5024e363903d033a326c6518a4c80c31b1c08184bf089e0acc15b8093207a09e496180608127337c15b80e11f961b1c297852d000e040c25f844f259e12841c48093050a20d45268af9025a3fba142c09301c20aec15b844f097e040c8db92cf0d8e12842bc8fcb209219ac7158a4f1ded024e003844f097e040c8db86c709420e245c9852f0a5a1c74142879d012644e42344285800e038415b844f097e040c96786c709420e247e5852f0a5a3fbc0968af915ae2932070c28501c213943944285800e113c25f8103236e1b1c250838902fb14bc29680ed27923edc44540ef9dde223c77840e18c2e001c08184bf089e337c8db93c8800f040c25f80ef296609ac2268cf308d60adc1e78441058e001c9838284800f001c081844f097e116436384a10af20b1c13580ef06da0acc15b844108d652cc2de82590c1a19a2003c2c7089e12fc08180050012002c2f7844d19e603bc1b691110d220f3c22083d508b2000c29d91891f1e13d411d85d5000e4d3c2134007801203bc88886910016110425f83cf1f1e0c64081826b056e0acc12c844f097e000ca59800701de4444220800906da1a44005853b19e60f3c2268f8f04763fa42ea85c3058e05f4081826b056e116400281ff08d616f47c3801f0216115c387864b017a03846aa8f591cce360c7ad40e19aae371c2a28e190f261e5c3b887530bea3c440708e16858f11041e780ef22221a441b6800b001207c422784bf0206113467983cf088252cc2f780050ae905f622784bf02060024005826b089a33cc077836d05660adc888869108b20f3c22082c708d652cc2de8f870bde00140be81f10aeb4a7c221860d0a5207f411d417d82fa355a1eac3d50a763e3c2ec823a88830f3c077836d08d652cc2278103097e09ac15b84590b7a44443488cf31f0e17bc005800926263f5c2ba8a4d08820adc1598e5104a62be413c857f1a7e47e469e457f8afe3b448fc8ee08aff06f472091f91c7515d61e784bf089a040c13582b7056633cc0028253261d13861878b8489a3000460d448185be294a220c6910e061b143a08635252a523439443cf85e203bc88887230e3e037c1b6846b2966113c08184bf04d60adc22c85bd0d220acc2f7800b001200140a5805d07aa14ec2e983cf088219a412d8ef488b352cc2f785050a06110467d43d58a524a7c1ea4449879610021f3c20d040e38e2176c2131df50af64a98ab084d712fc135428f9d6e38aa142c5bf0b163d72108ce751eda08446df426b81de528a127d0d721ee098a125c6bb22d5065e05a8617264e3c4c44592370e5a1c14699904c820b1ed425c87d081bb29443ed8a52818b0a1412780c506820534502819702d20bb406e824b0d7a389c135868d0d2604140f8857b0afe0a3c2ba8449137237fa135c6ed1afe2704433887084970a1412780c506820534502824b02ca065c0b482ed01ba0af434686950d26435c26881f1051e15d42248f151e8e3c9413591ea857b2814376872d0e4e219c9ad861704361c1413182bd0dba3a5c9dc923a857b454437686ef08f61a9c47f886927ee2322142c197018a0bb406e834909021af48df892905ea05a4142848d2786138437183e70c1a553497486710dee1c1c22c937911de240c15e88e687cf065c14280c5098e0bb40b483e70aeb02d430b9327281a111c3a844e1832e0a1426380c505da05a4396860d0c2e0f9a142c0c5032e0bb406e834909022704142860d2b1a5504aa691f30e0e05e40fe80191c5d0a160cb80c505da03741a4848113821a345cd86bd0de646fc4948169140a0a1426881f106c615d4149810712aa377a268c8ff11d6238c8b988c8850b1a3466f8284890305940cb8169018a0bb406e832b254244749319463226a4d3434686950d260bac24084d10dba37fa268c6b90e06499c9ec90751f1d120647588c111c60da446c428582f60a144d1871103e111ee27584e5259e462222cc6930e0e46242cb828f0cd618dc22043c78516440a15ec72d0d063e0440c87fd01b642645f487351606231a0cbc169032d07c68c483c6832f0af423d8165147a03dc0628197237e325c18e89530812) (ReplayFast.packedGroup 6 0xadc455815b8a6e013c29280810d3625b47b64151856e03140638537009e1494040869b01e2002c299801b069e0064009815b25ea02dc310936302a209440c8896d0421056e06280c70a6e013c29280810d3603c400585330032056c21a81f9045202dc310828502a225bc5a982510d120644108415b8452056c06280c70102002c29980190a4a02dc31082f30297013c1a6897b029625ba179c0c50032002c05b804f272613ec06385370a4a020434d80130a1e1ffc84082f316a625d434486f90d56456c36987150426342c0b2808285e7031404080c7009e25b4067415b818a031c29b804f0a4a020434d800b0a6600644ae8863045202dc31089510156056a15bc08111f50a161a682a6845308a4078414b815636ca040c0f10102052c12bc43715d1052e0a58a048103052c0278081132e2634a8d893a8103095c0408941123645cc4a14081850a020406382b7125a0bae16f9226856f25fc46642858516069c12b92d91236099ca9e87fc84af052c005801b0032004c06282ef26c608dc084c0c5001614cc00c8525016e095c084861c84af0314005852504720adc179819082bb095c9fe414b8e0603c4282845106a213d40ae834d0016006c00c8013050a4274a0680c726c6095c078850506a211440a581850dad0a16142828b05d6013c4b7897b126a129481242eb850a000414542c185ea1d0c3628abc8517013c43d8984850b013c93f8780847703c429b834f0a4a446c17583aa82bb013c31f410981e20d441a7823a809f04244778e45009d042628482f68103185c18c404f809e0a14435404f850a03c41a8801b069e004c17b80df098623cc50286b91fca03d4084828b08561894027934d23821c0c2ee82f504f62194933813b0b06193c4148fdd02b9013e17b8a0501e20a1414584c3267a23cc1a6808128f2013c8c382c1127a252c49f806f0bd2348a160c2c10692232c35243498bd23812160c71912a10206261828501e2002c0098081010610cc2da82c0863302d4a4942f981e20d341a880b5258d0bde142804f02d50af61078e4884772ba4145823b08550a46332865b1c7d08ee32c866102a1013e06280c7001614cc00d80190a4a004c148804f26c60d1411d8cd90c363fec030423b868a03140788505069a002c1a885330a6e1144292870d05e606140c882b7057a1882027c0c5001614cc00c823b009e02dc0fc8151818a031c00585251ff62e22027c23b29260a4406280c701e21414005801b003214940099363009e189c0a88ffb1c55013e1a8823b00260064a4980f10a0a11441a780b9009e3a840c2404f80260d3411d80190036031400593632926031c292815302ae4dac7158349009e064211dc291018a03c4299834f0032149400986210c364bd405c823a85230314005801b0032004c177936305220bdc17c80c505de031c1ab888c85f30314063872d1ee638aa17bc0c50522450417b83f915d10bde17b82ef269a0bca17bc34d01e203141489141213a0952148c2ef069a22e406280c7050a002c00c85250026517c7fd8be9261e0d048e0829105e6020448188e7119a21ac44483151a5e2202179c25114090a460628533046e413a142c16501e214149b48abd069a059c18580f10a0a4da41488284859b0bc406342bd87fe10c430d42b78a6600640fc817c84730e4c11c80c685633b7c75482091df50a4646288e711de0bdc4664285928624244a08da51235099e0d38510847703c46928431114d08de0788a05045310c4574417d847611bc063c17d04ce0a140638229155e2a7c0a082ef15420b740be9535154e13dc9404229850a031c387816505e5031e142817d135a2a7c25880c715420bbc17c40c7850a26b40638aad153e0b749f340c7850a0b744d68a9f21ba05f44d684b104522ac455080c7050a0bbc557817d0f8e1ff47ee82dd0d720a44341823720e6228c45284df0dee35dc3a18ab305ea3de2148c4bd050a0d0c8b64285953e0a140be951b15590a1615889ad05220a1415b8a9f02fa0af455382c717262abc904868309f60b3215ec2fb02fa369454e42b79542059415889ac850b0a441588027050a0aec4d64285850a2a84283920924c64d3440b85c9135a14349b484cb04962492158c2b1056e2a8415e8a9f02fa12c48df82f9955e29b43e342bd84522b441f1817c856f0a4454f82b705790b1e3818aaa857b05f407b952d20fe522c5578fdd155a1ff47c0917118210ade17c8a9e85670b240f442b182fa12c41588ab3006e409455a42b182fa12c428992d10ff90a461148ab0850b05944d6422982fa00041428aaf04520a44550897f15990a460be8001050a2abc114872f065a01ac148422984522a9c397817d0a1254d40b589291f822a72142c28502fa1cbc0358c8b15490a466458ae0850b05f43878229154e1424196816b17261a0c904908a84cf0004556425b8c1611e2114c17d094a13dc397850f057a1ff210bc30911661e34430890e835f482c3be417d9552059c4d6817d15422aa43bf870f2412437454f417d82d22aa2097c6830e26407a096cf970825039e879902b2041024e05a892280c3301c0308e6f041238e2030c201041e3b32003c165000e0e0422784bf020646dc363852f0a5a14ac29480930b321d2c5c98061255e04bc7ed829080c3024c003844f097e040c8db80611456)) (q (ReplayFast.packedGroup 6 0x2ce40408b810fd6013c59c801916ea02045c0830901e22d247d88fa916c62d5c1e188b30f121f8c9a9840e81e3042400c8b750986013c59c80f701022e0418484b501e22d5c99e84d516c503c603780f116fe00645ba80f701be23c4a0987850f0e3ecc3e990e51952441c5b6829906661a0c009410981e22dfc00c8b75098603dc0408b810d4e11cc23e810916922ff45b1933d16ae511403787cf0eee42dc6548b6c81e302045c080f108fa04245a4811580de551a084c04f167203dc00c8b7501022e041848fb11f522d8c41c8b5681e3020412e8b80810300645ba816702d2274c59c800b00322dd406f88f128d2521414c82a516fa29842619545164e4fcc5bf404f803205a45ba402d896226f486390ac803300b44e980811672013ca428b2717022df49f98018805b03c45b6808116722c9c9f9802d16fd006600c8b7e81e33e043fe8fdd25b62c9a05bc51f0f4902362838703089e0b1c34a8be3022a3ffc1788466810305944e98081164e2c4c9298fdd0ffa3dd401b8b5681032c9c06280c7009e2e048df8ac116fd013e593804f12fe2ce2027cb27062a013c5be8a9b02ca274a027cb2722a6013c593892929e9013e593920f16fd00b6a9a800116f9006e3d987bb1fba431497081608033002c07b88f1218243749ef8fdd05ba0a6415287fd058e29845b695451f02130c5ba401380161cb440b84c32551002e027800b00360064009802d018a0bbc9b18081011a343c084408d940a0206292804f001600b40628ffb05de031c0a68341111900b646888cd0102522c016834d061621aa027c02d011a013c9cc81a902d5023604680c5005a013c1a6800b0a6614b4292801306164e5c0d482f310f212ec14589570452020c30d85b7269201bc6ac408d8002020602788f6805b03c401681670016004c7d880830a4a14b40a8804f0b6e020404682110296056c03780b71ab60a144ca415b81e200b47d88081009e218c4ae40b7811a052c03780b6829700b40b38081009e21d443f40b7811a03c401681670016004c7d8808302a2037c04085330a4a355c6a4842f0e2618646ae408d81e200b40b3800b00263ec404185250a5a054402785b7011a037c29b80810d360d347b48d5f1eae3d041c8896105c2247a046c081011a252c06280c7005a037c078800b06a214cc1a78525029610dc05b902d0c42450411c846f04a206420a5c08d0102252c062802d0a66149430d8d15117a056a046c08d03be054401680c50a661494040861b1a2a0abc10880c7009e03c48a081f9029622b4219895c83f327dc01641df811a013c156894882a300b412b80f0816f03c4a418236811b00b429b804f0a4a020434d80f1011a02dc21b8e3f02a2345432d8efe82a300b406f8537009e1494040869b0a66006449f80c5018e07e43108f411d9e08247b640b7811a02dc0a8802d01e214cc1a7852d0c82446a05bc0b7011a054629b804f0a4a020434d8533127e186406288ab1ed902de11d802c811b149404083d70a66023430c802d0a6e013c34d80f1069a02dc4a381510bd251e43cf92e303be3be205bc525010214cc30c802d01be14dc027869b0016006406280c7115607e479d8ecb040e02dc6dd4151809e25244a0893d071e251a046c0f1005a10dc29b804f0a4a020434d8f62805b020402780f106a20544115802d011a252c4a48941127e1a24485893d056e060cabb862505210ade0408151011a252c027894912821a24016893f0a6e149434d85330c32438c4a342af809e369c4b74291805a08ac02780810a6e149434d80f1069a3d5c7b18e59086a258a046c2b70456019c016822b009e02044bd899512de1294046898f208a200c41591e10c4a0f1a046c22b009e25ec252802d12de02044ca80f106a21f1c3fe9099011a55dc4ae896d1215023602780f10c4a18e44cb86f9060e1cd2016c0f1005a10c488f8081009e25b4148402d8a66149404082f70c360f5c02780b505f20abc47b8537009e1494040869b0a5a16dc0a88f691b7e08ac18c84af0b1a143c0d587ff210200b44a3899312f2531c497402d869a3d5c2a181ff0b0e00b4339808d1cea3bfc10a8ece8633020427b84fb12f90bde027808112da013c0a880810a6e149434d831911d908ae02780810a6e149434d89851312221417b8349130208ac18c8f6d0bd6031a115c04f01020d244c288850a6e149434d8eff05ee14cc296861b045a086c11582f910764d247b4434985ee013c4c28081110a03c41a682911f4d0bde027808112ee261444285370a4a1a6c4b582f701e20d347ab83551ec610d44ab4291809e020429b85250d360a4477f42f792d6013c4c28081110a262429b85250d3614cc4c0861921c50546040815105e6013c4c28885018a14dc292869b01e214cc29682f70452186c88f842d1ec90bde0a8808105e6013c4c28885018a031c29b85250d36002c299801912d602dc31080ab1b750bce4c480c5018e17ac2f88981045225aa157c081009e25b2142c0810b0e218a108c081009e21cc4c74151818a14cc292808102a2186c15b80c7009e03c4108911f085a0a142f5898f12f224bc7c086fd05c62b543ff428589f602040278285131e25e449788731f021bf43f24285809e0a144bd82af12690a1627d84af0a1e1ffc84088372752247a108c151018a14cc29280810c36) (q (ReplayFast.packedGroup 6 0x117c06286211dd20c3418a8b18856b1bbc58d82b502ca271215ac4b10dde2c6c1778b2b09f6142c3fe8fdd12a62cb415a931d16090ad600882dd056a4c2437386f70e121c2c4d383e281b3036400e46ef860a0b749bf84d30ee918c65948b6516b2050439245fb894a12c44e7434d8d8a141c0818011109a132c15d834d24ce18c4660909f0bf6267c89146e38aba1622297ced90a5e3b8a36ec4070ec51b562e984048da7559c1fe401b860a006a35bc0b508ce47f21d8c6b70d760abc11d872a82ab45f415d81031982132c166872302ae055409c8c7926e60ec229cd33d2a4d07fe0ff8538818f07fc9b8400b8016031a292c525018d065e0cb80c68d87217c063427184e2031a2d3c5a7018d1abe7e680c68d5328dc06346a594b6031a062c0c5018d1a6e0ff89a488db07fc236426f83fe09ba1ccc1ff07311a260ff8da28a37146c063418d83fe0632342c1ff1b111a0688a80c684db07fc136445988b2031a338c1ff2455114622880c6823707fc08d41938326031a334d1a7018d193e99380c68c8307fc852463f83fe412231ac1ff1fed18be0ff8e108c4f07fc7b9462183fe1dea30fc1ff1f6918760ff90c88c3707fcab84617a5d2031a30ad269018d184e0ff938a8c1f07fc802460d83fe4b5a304c1ff1c15180e0ff8c088c033eec06345f783fe3f8a2fac7a9018d17c685d80c68bdf07fc7e745e583fe1fea2efc1ff2615176644580c68ba707fc8bd45d183fe4eca2e1c1ff25fd17060ff90568b7f07fc7f0423b8476031a2dec603018d16ee30080c6846308c40634227844e031a0c4c189018d08be11780c6843b08740634225844a031a116c22d018d088611080c6816b02d406340b38166031a10fc21f018d085610a80c68437086c06342198432031a0f9c1f3018d02be05780c6832307fc0c8425383fe094a12ac1ff04a9093612680c68b6f07fc30f459983fe188211ec23d018d165e30a80c68b1b184c063418b8316031a2c5c609018d08ce11980c68b1307fc30d41f583fe07d2233c617018d0b2e90a84b901be11ac34a88b91a02161400c872d008a1c1c1fa92930596119a0f8c1f1018d161606f8d330d324e722bfc0df0d2a22e46998e708aeb3f743d992068adb0b7c94540938126031a0a8c4cb0576040c09c86b90a0e113c5c9826b02a2215c34b836b04ae4a7c14287f28a8f101c3784543998a33241008cb08a774b9c6c881fb268114de52f800114c514ce2998d63040e14da29cc11b208514de74f81111c1914ce68282071a6d14be1048ea28a5b0bbc0629574821f271417189d68017002c087447b801611ea292c00b20a507c600581f08597002c165451d8016251228dc00b0b091436005854689ab002c28d44878016207a23cc00b0c5d11ce00590c288df002c2fb4469801647a222cc00b1e05114600587f48883002c71744278016165a209c00b1169103e0058d66880f002c87043e3801639fa1eac00b13210df6005837c879f002c74243c7801639ea1c9c00b0fad0e3e005927c86db002c4834351801617921a7c00b117d0d3600591568693002c95b4343801640da18cc00b178d0bf6005943c85f7002ca1242f980164f7217bc00b108d0bce00591bc85e3002c66540e38016038a163c00b25950ade0059294855f002c8c442ad8016421a148c00b20d90a3e005883c8517002c88b42858016435212ec00b1fdd095e0058fb68477002c7c74237801614ea00ec00b003906ee1718a528227044c11b81bb037a351a11bd1651ca508d6062828f018d08ae26586f0845333448ce8cae842315ec24341f98a0a111467d41ef83de396c6bd82131cdd07be0f787cb1e7907be107820d1b790656062819483bf14c4a2c936b0d45057600582ef06860cec00880c5229229ec2e88709106639fc7dc4151897a4daca75839f0ec5053e5fd8bd90bd62f72078ccb5196e13d200cc0df0e4d005e30680c68023004446780171192006447f814125b2239427b88f911c603c44349535000223d2078c8c9003223fc17e8017061e050447288f9066e0a6496c84f711c650c49fb88f50d4e46e201ed2ef018d00664648017003225c447c4019807a232400c94632982031a01ec8c905f6002c00b87bb218a3e0447187b31fba232400c8141196641fc866880510d203d446084f909f62e4c18586c511b223e41af91a28037006c19a40199192005c17d896711f2232400c8017224e23fa00cc0190002005a00cc8f5001614e429a852f0a4e498c3218407136a498c29785350c8618940088179011a03c49a685dd029e031ca0680170032238c46c84a50079053e0f782df1d8103c60bc82f102ba031a046c46b058e053c046401791d603c400b801101be059c0a88703269a177443488c905f643043c48fdd10561eccaac88f50d72130c8f691c124c60b1c28e862511c6013c53e88870c9e160c93381a985720c820adc2b904b105460b380f110d223e48ae88c882973c4c06340178022005c46741098cca05f2078c011119d005e47588ff01e223d49f0801681e303c48f6850d10d20424027958511ba10cc08a88d28213226440391ed02ce10fc46c88dd10d248fc46940f19182451400b4081846a38ac063401782ce21a2008c0c5018e05e400b8011017202041a08dd103de2322040c179119207bc1888dd4809f00645ba8755009e) (ReplayFast.packedGroup 6 0x1bf421192610e122b6421882530cca0cc43d987a703da37ac6e1817d03d6012c0cc8dca83db07b40a082da886305546ec44238cc23762138c6b906fa29ec29088b10ac219841c9411f823e059c426801b1622297c2ba931c84df27449f88b24823f0cb40aa8011060a0c8453d8639017e047c178816a823f00441be832d058a09c413782e51602047a20fc2e505be2caa17dc4b1095e2752155c70309661c9a0c2c54306ae06120a8c4b3226903060aa8726814f03b40a8401b860a290c00d832d0182029c190806727e62ca4590863914f5060e07e84b121b626f200dc0c1014e006c1708067060a2ca41a689c50556136a00dc0c10036029a060c01102aa53ec38182fb0e4e12cc0008630814f029c5b395210022060c5a68b2b095a03042188413a04a2d6a060d25109de18e4962842309360302053c3d516b60c140008b832a1e029c4d880cb16e22d34032923c87ab0f0c18283d502c231dc23f9256840703dc184833722521ecc3db84df21324394aa78732826f080c09b440d8022151a0efc52103bd09c61268270875709342d343958d0a03121c9c6570101024e1668092867703148ec40e38022038a18dc033297502460bb809084674c14119431384ae13d2164c17508f10a5e0088844847f0b9442541eb8166146a0f0c6bf129d02160f0808481831354239408787260abc394403d852e44340b381050a1200f423e8c2727c2045462f403d807a07ac20f8087007a0304184910d020a037c11f93e117ca1d3c5ed423f802e1cb43418f1717ca2f6c91f8bce810f0304184808701be1c04a188c6124861ecc3c692ed10c217d400b824d0e6a1c1438386250cd6219c2d8859b1f1107ae0608309010e443408280df0a1248548f68313047e1c0463092430f661e349768861002e09343368734807b030407b8087221a041406f8509086e07ac40394a1062600f42b6823e807b10dc06f85f5049a19a401e8175082508fe11f8bcf022e2f1211fc06f047e2f6ca0e8bec847f03dc18487cd20b103060608087221a059c08280df0a120b2411f8437100e5284189831b0676288a18dc117283a28d2164c1050a122674a7889dc847f0c248868167020a0b2418d85851ce21a0c11f83ab144508fe0b38509022e28b411f837b0bf90c6e164910d02ce041406f850906260c6c70f8a34863704140b3831b1446287c355812c86370d5421e42c981820c24043910d02ce1cbc196810501be130cac6857f13be0c4c4f18355081908fe0b389fc81830c2414b910d02ce041407e80c1094611c428b8437047e0b245128839145d0b2641f8c4b1c02314211fc0c10946145c21b8269061244340b3872f065a041411f857f05921fb499d423f88e203f41849145047e129c5a98839145108fe5088839142503063ed80fd221a059c060823f100e45144f8837b139908fe39791452936059c1ca40c18182136426b831a81831ad42419112810f03040b38999018244340b3808700e22722043c30902ce44340438d511a8a00a469440c1861222cc7ee87b301820a9419b40c18612122c244910d02ce0414284823f0986030452b423f861208fc7d18a7f247e2a12245c167221a021c0828509086e201c245823f1aad122e152918c891344340828509091a1224152848a891b47b420fc4c3083d122e18480f727c226ec62744899512045c54040c1896a03dc5fe837b0d4e030214bc29708fb47b42618807083f02fc183832d231a37c46ef82991d1e107a21ecf51086e02fc6fb429782ce04142848297022e3a0c9f74297a21a0a5c0b3811513a908f641a823c87573c5c19dd43513e50a5e08281671696201c4e4830901ee2d0c0b087890f1a1f8c4308b4123ae11f48f14185998a33241048cd6820b05a43908fa9079210f428192150a2e121424483ab27d628ec3b3926d030a024421e85170b8e18cc246848b242a3ea431b8105064e4cb419d8937052e196c5ce8ee8835f01bc0d79106825b0c74316812d0e6d19fe037862a8c6f10f46ff9483017d1886031801c89ef400c81386d4833306c40cc41eb924e10dc0f5809b1d7e55ba214c0b3031208f20f5c4372906145c21484890c6e07aa22bcef1041e390a11fc23f022e26fa214c4290912145a048c09100b60072205c4152a6d020e1c6810b079210bc344840b1d76020a205c0511d190f8e06587651fba1f7493543d59fba1ff43c487e3208a11c48eb43458c8e137219dc67f0e190c56283827304f6434c8e38458861b115ca5242ef8a0a331a14ac1030d7a1fa415d82950d7a33048be9273263249ea0aed3f31649055617787b31fba055406f815d166e0b9c59242ef82aa037c0ae8f1f166d060e0c184ef24a105760aa80df164a037c0aa80c505de2de40b281f713a105560ae815518c505760ae80c505de05540008ac117050ad6ab3840282bb1bbc0aa80011675055637782b502ba055419d8b350dde2cfc186920f16790c3618a86ef2a6a0c344e3433b89ee1bbc0ae8155167e4b6415a430d896227820aac15d061a0cec8e0832102ba0ad4377808d02aa2cd497b89c686770ad40ae86ef17522cf2186c2b50dde057418882dd167a54b44e384cb109a0d345698a55160e0c8486c42dd8d720044931907b18420f543128b331662102c597415d818a0b741378157068a05746b642dd856a031419d8157068a))))) (q (q (q (ReplayFast.packedGroup 6 0x29d43fe40fd802e041459b80fd05ba2cf427d80dd0a16271a06ec0fd002e0374426834d0d722954583931d062e1e243cd82490c4a047e190874681bb005c06e8b3d020a2cdc2668b3e81bb005c06e8b31020a2cdc0aa94fb00d5037600b801101fa037459a8087023e0d34190837c823f005c0828b3719162cfa06ec017020a2cdc25280dc820b005c0828b3101fa130c4038167221a2ccc4e38b2f01ee0dec25a8bfd0fc24f94353958081fb005c07e8b37020a303a07ec0171676005c6348017095e0374598815529f62cf487a949e81bb005c8128b1a81530ac41ab86d680d32e1c4eb878b170500f63059097220245e431f862700c100b60de8cb880370aec0964017802e00f400d81e50036005c01e830514862da40348155002220945b9871b094a44ea00bc069002e00f41848a8b231a322c4a982990ffa227c7c08199015205cc0168b648153254c3fe949722c101a606e803d003603f45c3825316ba0574054803d0036094c5ae81ed10121db43de87fd1fba240447e86cb002e09a418280cb00d2047c0328b4f09964212054c03d0036094c5ae81ed10121db43de87fd1fba240447e86cb002e09a412d8435169e0c14034cab90192032c19b88b3159604f409f80a900d1096e00d8b5d02ba00f2129c01b007a07b440487bd06d63dfc30041ed9efa227c7c084db16ba2d3c5b9949113b103f600b80dd0d7a00f40088a8b01fa2d9c2828c2f1efa227c7c08b5b169a2dc421d82fc81fb0c24561803c81bb00f400d80fd170a13845c18309151652f406e41e580022e120d8cb6705c22c820ccc0110d7a0db484f8b4482e700445ac836d16a500b65a5825b16dd005e00b802d162a03f6000803c805b00b400d803d002e03f41818173299613820b9c303066e4bb414f8b2881fb1f645c2402d803600f40168b1915162c343008c8b161500b600b801b007a00b45458cdb01bb2d94645860116b100b6a4d8b84802f00f400d802d002e2c3c7c087fd12a62c6200bc01b007a00b407e80dd002e12b42528b73168a2a2c0cc85af08762d7c3988a5c802f00f400b802d241a143c40487bd0ffa426407e801b007a005c01681b106024ed4a5e860103d903f600d803d005a03f45b98f810ffa3f74a7340fd802e05ca06ec0dd007900b601e802d01bb1424a10402d807a006c00b8155005a037458c8b87169e07b407e84ad113e0c043fe90db1fba52f41298f8281bb00f40aa8309061e2a2c06e81e5162e2394a5e82538276180498941e58fb6459c3fe889f163903765868b6711262d0a016c02d007a006c00b8011292207940f6817301b907b658c8b690602290a0f2c5af097a14141bf84352106349c09086dc82e700f4408952481bb2a2c586402d807a006c00b802d0b1615642ad88b702e500b601e801b002e055401680dd02e705cc0d8cb172a562e1a0b9c2e512e20cf459640f9812a1b8206ec4bd0c3e1d7403081ef089a177a016c5a3065a055401680dd245e1a5c3ae9221116e1bb4162824d02a61b0a06ec02d0b4600f400b920d0bf6143c3fe88011012426487287bd01ba03e44e18b170df20c1439a8faf0c4a49dc335824d14a103e6181932b217a275a06ec017007a483400d802d0bf6143c40090e50b46055458c8b7313b20a7407c9131220e1d5c5338b4f00ca09340c584c720b607943358eb1010100b601680878d2e2e4a016c4cb0b4614f4291801b002e1b2c196864b060a0ca47a48f4b005a538c2af8e631e8a0c6c3cb87b1010e33bc16183aa810f06c42b5402d82aa3cc426580171e9e1bac376926f0e261a9c14c8a6522862c5a00bc1550022005c28f85210c0a110200bc01102aa2094196803d003600b400b872d0e520c8c38386170db6109c043851d025a15240b980dd02624f120b9cb1916e60da45ae408780220554412803d065a00b400b872d0e52185c0d38707084e1b6c15786f70d06006c191824f0e1e17ec0438b1916e62d744ec8de312160a7407c91ad14ce2d3c032824d0852131c806914e810f3c3c7a48f4b0a1e05cc3fe90990e6a425439988c30d62206a016c1550022093c3c780870a5200b400d832d02aa004428e832527ea3cc4a7682df09020664582402d807a006c196815506461b6c79894ed05be2c1401689c4825b132c20795410a4214c4043403d807a07b4588801b025a0cb4193829502d507b601e801b16f61ad4a5a41998612459c3d9944a825b006c01e8b7b16ee1aac0cc812d16c1066600d803d16f6046430082eb164900f600d8105007a395c00d803d02ce130c40391ed13b22da421f8b4f12722ff414e86bd163105761ea8b68823f3f74a9e88b313b1006e0cc801b02aa047c08c94fb02ba2de20ccc11f0036059c0829015023e059ca41910d03da066408294851a3107b6a418105023e141c196815500221c0c2f8934d069e17e4a81846d1a2e114c34386d683330f044eb411f80360554008811f05562de40b39483221a06644eb8b67169a0a6449c411f8036004408f8299033207b42d88a5f239e0a941a689d083db047c008829903321ae400d8e7724ce1bb44e884bd0d062dac5928ac7285d066635c84c323da0d0c379411f8036047c1a6826f221a06644e28e1d1639066600d811f069a09bc261801123da0d0c93381551a8609c413d827904e60c14a789483017e09a4387832d05c2) (ReplayFast.packedGroup 6 0x1c2c27984eb03da02144058d430f02004400b80df0a0e0cfc105833f0a0e461c2a88671062a0c82106c01701be4984804901d0f9214841c9420b87260c842ab928483ef29ec80e87c9072507b64058d43005f005c01741c7816a100a042c80b1a86004400b85a90b6a0d4481780171a8616a42ce801108d2071c26187811f52461c06f80850471071e7e1864701363eaa042c0171a86004418c85b5101616a41a8833f04b2167423484c30f023ea48c380df0a0e071c04083a1007e043c04294790b21071e04a8646837f055476f419982aa1272087c155021e559c0878199008e113c36c84ed08aa40e42ec41999346043cab38cdd021e03142488493200607041498abd064233b20c8c0af00390616051801c82b305540ac410f99ba113c22a810f008603cc093810f0086123c24283bb03a6442a087c48f090a043c1dd83b70cce055e30981d3018a0962087c10f09da088c0ac410f891e12140a9810f1a360894ab283ba821f0d5c01f817509d613a4229848f090a055c1dd83b72216155c16381c70c1a08742ed9125015e043a0abc191090a31e40ab822f02ea0d5c01f8455015e0074a2d9433045213ac395844f19ae31645b84157942e055c0c2419182ea11542428191033200fc813860d0aae516c0f64199832213a4247848508060d2c01c83bb0c2633720c8c17509da13a405a840302aa087c2de82270bb2010c27685d908a6113c22a848f090a1aa407982c71f1504460e986f2820b0414719820d03ed031e06285e51b0901a603485e5018901a603480c702aa1b5c062406982aa01a2082c815040e07da034c0c7018a0d1c1a08069020a1a6c2db82511b0a1994331865b02ea157432f819106fa000c9f581a51bae04440df8e94822336b41208d7c820b01a4063802706820d1c0b280c5029a06642e585c90e4e081432f85c31b1636c418e82d1048628046848d6902220412102cd85018906660638205018901a606380c500d206643938707040b3614062855d0a5a094490f4199804e031410385b70cca3b22034c0c50ab2009c103819904aa1994034819127d6375a0ccc0c50682031c0138347033216fc6c241998ab2186c10282071b0a197c2e181c1051a008c18e80ab1405008e0cc8e0f1d6a34e475687990ede008a102d1d308e614d42cc41f7902a361c1008d7483cb0d1c4288859041a394c73a86d11cd9077e56b80c481fb3b6c1068e4281e3023c29640c7818e0d1c0fd8357018a055c72340c786ae031c0fd81551c8e0312063c341018e031400b85b7226a18bc00881550e4e0abc0b48817023207941ca845a818f031c38e8155018a052400b863f06ae03f407884f519ce33141008cb881e3139c271934719ca03c41008cc2818f054c2ac80c50b32172c2db80c70bc61a8c5d981df097a1134920909f092e52a206bc6e9094209d406b41ef86961b4a0f6c0b10039078e72f8dab041a3cba0ccce8b040e39e20b9c5f702360ad20aec5210c19043e249848f08aa1882084c205021208241078e3482133b1c1008e68820b3c641038d9e81fb16dc2e691850ab2487a054c0df01b9027e084823280d30f9c062403d8bee180c04f81f4802f05cc00b401b8152391a00bc155004e07b400d832b03de05740348017018a05540088507007a121c68b860b0bf21c0c31c8233030a1a1a01ec01703de01a400d80c5007a066408780fd09620414171920505410416258801b002e04145059205163a294c58f85b304a2023c21d81e283df05540348017018a05742e98251015107b60ae8017018a05540f68acf0ba507b60aa81ef03da3cc20f7c01b037507b60348017018a05549a08251002e01a40aa80c52682057432d801b03de08340f641ef82ba01a400d8017018a055429d865b03da080476241ed9c6639841208dc519aa38920aec0690036005c062815503da05740dd852f04a2409c79881ef0412080472f41ef9c66083c761415d80d2005c062815502ba0ac20f6c0690036005c062815504720e8c0ddc311062e2c1208dc11b000a21ba0c6c0c50bca08d2034c017018a1794034416f82aa443a034c069002e03140b7818d04a2005c06281551dbe0bb46cb416f80d2005c062815182aa07ba06ec6030e5101a600b816f018900f60aa92b1164a2de41718ec0803705cc01e8151002e059401e801b002e03140aa82fb00d20a64047882d03764bc4a8680dd021e1894036915529a22c820ddc1bb1d2a1b02034c01b05f600f400b815503da01a43e387fd12a607920f6c31f15ba1b9a0ddc2fb00d21f1c3fe880112a643944ec9407170900f600b91bf0036059400b80c5007a06ec17d820b16b222a45ae41bb802e03145aa89d116f602ac07b9197081100f600b80c502aa00f200dc017018a055400d803d0036005c0b48af302ca054400b80c5037604144eb8ac1138906ee01b89c88037005c0b48af3003605940dd8017018a02ac86f815196f2005c0628ac11649006e0aa801702d22bcc00881511252006c0dd81ed16f6274418e867f168d07b600b80c50bf6082a0ddcb4116aa04144e5419982ca005a0b9c169002d05761a08016820b03dc55d9089274503f658b81f7160903760dd8a64802f005c0828b3701ba271c2588155002203dc07e8b3f08121e247ee87e30ffa41143e393af16622cf438d8b3281fb005c06e89c701fa)) (q (ReplayFast.packedGroup 6 0x55443340f182aa08ca06ec15515d5033e0aa8fd8818f055412e40c582aa1cb2055c1551bd1023e0aa8f3e810305540be406b82aa0202034c1551db501860aa8f368073055479c403782aa37b2013c1551e61008e0aa80c5006e009c04780231dbd009e0aa80610072009a030c15500460634055403982aa031401c803f0c8100e60aa80c5006e008c078816513a21904002804302aa19040ff80390a65008e0aa8037018a0184ab28195004e023c078852d0c82070401f804310420d042df814d287e008c9588d8680c3055401b80c500c2023c013406182aa01ac06280c702aa031403485ff15d61b8403040c782b62fa2047cb2505c62de2035c155006e0044062834102a601ac08f8105287e09cc034406b82aa054c102815502a60d1c01b80c500d605442e7828f0c3a1bb40ef8b7680d705540a9808e806f055406280370c6a01aa047c0c701b901ae0aa803700d6024c034828080d705540478037018a0cb4320803f00862fa41a08069029a01aa047c0c5011e006e0aa801a81570554040809300d1023e0aa8037018a07fc31f80050c822b5a01bc1550546031401b82e3004d00de0628165011e2714529803700da02ac58f408f8546059400084fb018a005c12189c51652023c0a784b10a1600dc3ff8b1f124243c406742a385462cac25880370825053e0a7804f0bd600dc4ff40ab9eea02ac8af403d89ce00f206ec15501ba03120a8c0c502a6054208fc15502fa047c1cc943e85f7131402742ed82aa08cc1fc8080812705540498061002e4dcc723406182aa024c03082ed07f2080404942f182aa1ca2176c155018d0b7e0a28f9485bb0e24250805f0b010b6e14e9062859b055440985d885930554013408582aa08f40408085012a1372162c15526990ae601591d4856b0e3492640fd82aa03f2158c1551c8d0aae0088236840305547358f3704023b22150c15505610a560aa872a807b13b401e4293897e11341a442918c7646520eac1d5122d07b60f68ef6841f0fbc20541ed9df6193477e41058bca041206fc5270a6a18640f6401381be0ae40c988670025081e0b481670a12395c10783370f6631844e293e11651064e15c81928153081c05485e5040f005c0b493730521008e10380228523037c00d428f8ab20792140c061018909e61b1829083cb173c2c441df818a07940ef427581de013a139c60706f909c658d82e3167909be3488699046d082676d82091d4909b675282071b25096e25e94d684a7141494c4251aa4a134c25542498aaa0e72121c017009d08d60aa8f3c800f1a643488007046d08be3278467246d004e26180df06c6004c34681f08453004434786970dba0e2411b422385ea1d2455e42138e26152a082c1051029083e60783091cad08366a787f91a9907b60ba81790101078e22b8eda81fb03f46c941e18b920a2a0dbd34d0b920a420d7c2cd0d0106a62688c1683271af426186f282b718fc030411f83c6047c109820f1ae9047e3e08e5481eb03343b488031ef9035e7368e29036e34c205bc475187900560b480148113005c05b40158112005400880170d72130c06f850701ae154c34780f5046e11a414782590c7610847e18149022205f207ac0170986022407a91ed0112005c12c82b9023e44941908abd1be1047e00b808904b20ae435c811e81eb0d8c12c40d781ea005449580d681eb130c04480150022005c35c80df0e0619bc8e0926326e61a340f882590352092a06bc01501ae147c95640d781ea059c35c815b035e0a640c984c3167a2cd406b8b1b1666112c27f8fa90dfa05043ef8b30835f004419082f083271b6c07a81670d7207b407b83370f6618449ef8b2082b703d40448011002e096432182b9177611a207ad1ed0986022400b86b9267a03d43a380290326056c19040f58d72130c99e8fb110a6083411491ed02ce022400a8011002e037c20a841904b204440f08bbb05320ae41118d9d045e07b407a80a528d206bc597422f82fa1c5ca204223864245220f0c5070cee0adc0f0817c8223073c08840898446037c04480850446037c0448081047a0254930870b03f9064e93084ef0022005c35c84c317761bcc1c784690ae635e2044c4c30a2e088c11480150022005c35c80df0ac2064c379808924c211a427784f30e121c2c3518ad904da070c2868385038e1194a794089802a130c2b08517044608a400880df0a0e022499e8433056e10547fc81e10cee08e2044c01509861ae40c986f319ba145c111822902d2005c06f8507045e110c11a823928660ae404485910e7a2af46ed42358d721bcc68e85610baa285c8e28643129a1a8c8a78281229108be2618538832700542b08cdd0986145c11182290022005c06f850706a2064c2cf85b508d2253411c8d61045e0b24221422f882a19da0c9c0150ac2004437284c3044608a400b86b901be2b6430781930a5611a43d18fb10ebd08a606f934c8447549c106c4c30d7222c400a8011002e4cf48c3868d078d082e05f8dda83ef0b8458e41ed938a275c4e3908d1385035e1ae89c6810b08341c940159016350c3c08011002e1ae426180df0a0e02140f681f703ae167c2d582b908d20834179845321a6098406b800f002a0e2c323933d041508362ea85c90101082e8c3808083ef07b40428d43041a07b40428d43002e037c38581f70986) (q (ReplayFast.packedGroup 6 0x6c11380e30dea0312071c01b044a089c0c6404f8db23fe40238175003611dc136804f044a073c42180c6809f00ec023810f0db23fe42b1826d04764afc348846b08ee12ec0ba801b009e04e4421849901fe0074071819103bd038e00d8fd103e6038c16381e90af60e42027c03b008e043c36c8ff90ac609b402781230387139c0ac4123807605d40238563021e1b647fc847704da4afc11d804f058a077c34884bb28ce11ac0e185d50b4a048a0e1c03b008e043c36c8ff904da4afc11d89590721048e646826e809f11dc95f8959047605d409181670036070c027828f03f207b41c085770269070e1e280be8247048c23b81c3257e1a4425d946702ea4efc00d826303d508ee95f869102ea006c11d838108ee16ec163871d043e089c25d817519be3aa4171831920790b8e66f81e91d0204d412085771df909b607686d8807709b4093803b0606006c136803b2aae00445c9914b0d220b8c29481f085c709b45c986910076555c008801b00ee031c09081eb000e098a136c03b06060b8c2af84610e7609b2171c2e3018909de13b948e85c7558c1d4854104db4854198416f8a060cc2034c26d00d1006e00d841502dd07fe274810f07f9006e171801b012a07fa00dc2e3002e105400d83f305e20ee4304401b882a006a171c415047200fc17143b98136377a107c3b9011a083c6a044298db21dcc1fa8ff0884f0fd4a7c43f787ee4032104c2091de1108e219808c8447088c1ce411b8236087a20fc4c901190e76188839c872307b4121420f9dd60e447774097812e083a20ac017067d104e00b833f037d0eee1dd808c83df138c0f7440f83ea01aa205c43b01190fc67d8808c87df400c0be42b7856e10aa1a4c255071611ba138c41f04e103be0778242841b08346a542078a12081c1d543198202095c1a483188713132c1c484a087cf31e44d7813887ab02d4233817c81e305f4a3280f080f301e404643d1844e10121bfc37f01190f1e8cf808c8783130404643b7858a17743c086831f920cdc35387b90fe241ba17dc2fb08ba31d21d8d1fd017d078616287810ab244240f091d28047008c7ed4271804609c2111c02304450eae0118c0e8353008c0d440b7804602da041c02301050e8e01183d08743008c9ac42c180460b021cec02323ed0e6601184a8872b008c3f6439380464dba1c7c0231f210e2e0118f668713008ca01438780464f321c2c02326450966011825886fb008c598437b8046305a1b6c02316650da60118c2286c7008c616435d804630a21abc02318750d460118b1a869f008c59e43478046271a193c023064d0d0e0118b3e867b008c61c42b38046014c02f81010565097e34f825e82b7056c7b14323aace05f2187c73d06f9043e227810f0ee50bae0a18fe885cf0ee4046429589de0bc2054cef51e8e00a46ff407f80fe0232053c1b7063d023612180a7068e02a40468295168e059c00a949b14310a56046829512b652c214ac347011a0c045218b432162029c1258b4a811b023458440a9868e02a45a38f770ffa3f740fbc305116502a61a39485014e00541a3808d13662e7a046c08d014f02a45a7408d868e029ca42808d014e019c1a78b46814f029c00a8b4a814f02341a38b4712e22c72046c023169a029c56d8b4d011a029e00a8b4b014e52141a340a7802a059c2848347133a27c49e981ae811b1b145a3864b011a0d1c5a3800103ee029c7c087fd1fba0b9c5e841f7968e00040db8b4a811b286c0008703143207dc0468b43142a1294a8841f79436092c50c40a792be315c0538c5e836f0aec0db416b80460c8a096c5dd052902a61a18347015204b4a9a8b1d2a962d32096c3470152059c5a3830f067a04b40fb8bd122e6315a096c167168e04b48938bc8825b0d0c0088299025a013c1a38167168e18a484940a9815205ac58e423f9e56243a0b5c3472a960c241a187db18c21ecc19b816b168e0d1c00889c916122d34152801314ad05ae0118ade8153005c011834702d60bac5e689f1061203dc11f80a917a10bae17583468687090c1a38b4b0686059c1a3838726ca0d1a1a7c16713910d36204862d28d50d1e0118b2e8687090c5a384af0a261ff484c83f0868313bc14a41918166064219fc02326e50cc6011816a865b008c59d43298022065206cc25701b10c960118b36861f0c24187432180462c1a18fc02318a50c3e18783368037117c0b9801a863304740ac43178a0e163c3a08fff0515092e9318703058a03042ac868d00220ada0dbc0110e06030493184cb049606da18ac011001a001497d80c6857b0abc060425580460c8211acfc3010105be0b7818f837e0af477d4169802e0952047c7bf021100e611a80390c9a023a0aec09502ba1b82011c169004505560aa818e813f055404f420982aa082206fc15501bd07fe0aa81fe86070554a6d422f82aa08ba0dbc155036d04260aa8108825b0554096414b82aa052a17ec1550bb1065e0aa819685c7055432041e382aa078a16cc15507610a8e0aa8614849f0554127428f82aa14920f8c15503e10a060aa86ae84e70554352425d82aa208211ec1550d9908e60aa86d684670554680420582aa0b620efc155047106560aa8824831b05545f4417d82aa08f20b2c1552881056e0aa91ba82a305549dc414f82aa4cfa0a6c1551a65047e0aa8392820b) (ReplayFast.packedGroup 6 0xed4138855f00aa052c23282b5008a09bc0694055803602d41d4818d04e20ad4205825880870ea400d80930086015410983410b8a08ac0c58375038d08ae1d4809304260d0400d822a8427024c1d4801b0426536480182cc8427024c2b080550086006c0c48375032f006c1d48295038d01561d480c50d2a065a021c04300aa065a021c3a9018a010c1098093002215841f482af05e1010e0a58093008609c42b094d901a70bc400887070e0a0abc3508279046a1aec069427187520312115d003038d034e0698d9c8297006c0a582fc843f192c12c42178a2e3c1c1e0421182020c7a101c223071e37c20f2c24d0842084482540ff820203fa0c8d27924b603fe07f8190833b00041d582e1289e52144eb4163846a023209dc55d03ca087a036c01704b1019e00b83ae80471af481f87f68003008c033800100da294a000c06714a6008c0858331004600041a882a5002a080c59640678046020c03380010986188c00081af004601bc00080152a8e2cb2033c067160904b62f48242819b108c1c44067804626cc1a8400186a2019c0008b0480cf26cc01140019652090c0008067019a44bc17a835100460aa425b83b680cf0d440338023055212dc0968bdd2146045a096c001033a090c0338bff06a2521401140cd8046020e085833080030d440418001025a058c4988933164a008c121813b061210445f282cb17b6254c0fb87b30eca20a43c693a310c203320b1c12d27c2008a01dc3a50076023209dc2430046562c5ff412d804652146004001825a0004600412d96524f6c011408384860d4459680832b16008a041cc01042e008a033c70f00ce020c1a88023025a52145ed412d8a120ce2041c70f0106019e0338b248107008c07b83510c96049c03787d507c62f9421783c9010602d48d483ff0ab604b417e813b060a058a096c42f008a48541ba41278782027428b40cd8c520c1c39a91470dfe562c57186530ca21acc29f85e10b29008e4e2802302ce2c9203dc255017e06ec6f7405586be22e2011c335138a04b463186bd057601ec02a805715ee2bbc011407b938a04b4008807b019a049c01a8257014a0194115816904e108ae00880cd024e00d412b80a500ca08ac138c2fd01ea2c7a115c271037d033663186bd020600442658065024e0564063819909ce01f425084ad113e0de440087d3072e160c8be407b80fe227c404876d0022019406680a500eb01ec03a81bc830703b40ac40679652019c595412d98c62714265818307ae0cd408182bb06a61af4aa1815301b604b4151927110321a0c1158329058e06bc1f3825901e10a8e08182bb2a862c8a096c0db0d7a0aec0818011036e04b46458bf0825b090c7be88031056132c93888190d0608ac2c182c708f604b432a4183938a060c15182431656480459642a3aa6a0cd41a9815301b62c7c1518b22866b14241fb83508307271405389c50306036c07681291656090c35c84cb06a22b14401882b10121ef45918819060a04bc19a41838a1227141a8818306a62c121fbc18316090d4e2658dcc863f08ec250426984e2104a0c1c18318c62c920c1c353030609a4a9a8b2a84d30d4c1348b2516562c8c18f8af116590d4ea988b248547206422e868306a60a8a0c1c18313890fce05a819a87ab01d492f87f683072c9417f818287130dfc046402380460e221dfc495077d00f601e85ee856737d41734107820e0aca0d8c1b106d9096e35e825a832f006c0cb42c185820e72147c01b051d0f1600d845082ab052c0aa43bd80820fda1dac01b07a90a46385829085bf02c416f40138036004a0f2c01b03c908be00d822e8597006c35b4195832a0b2a1d9c01b0dc50a8e00d82a28727006c1c94271803609c20a5c01b02950bc61d482f0875f006c2db43ad803616ea1d4c01b08cd0e9e00d858c871b0e34223436f871a0dba1bac38d06e90dc61c68370811b0ef404643a5876a02321b3c36701190e7e216808c873710d40464391874e02321c1c3a901190d7e1af808c87030e7c0464365873602321b0c5b301190ca62d7808c86271684046430386ca0232172c36101190b8e2d6808c85b3167404642c78b52023215fc3af011909ee1d6808c84eb0ecc046426f874a023203bc077011901f603e808c84db12ec046423b8706023211ac3810119084e263808c83e3006c0f841f985ca104a0aac01b016a119c0aa8fa905fa493406241f38036114416241bd824e031a0cfce751ce6084c73740d781ae067c0de886c83d7123c9ca41af8b6a0232009c0110025067600d81ae824710fc04640e7884208d2071c01b08ce2f8a04ec4390119013e36c809d02ea0ca4165804f06610276027833101ce140c07186d9008e158c80181cf0ad23fe425d810f02ea00ec0919035057e377415780c7013a0be2091c5030db23fe425d80e30036013c42d810f073600ec02385630ad24fa4886900302ea0a3c91a86c7236e09ec884864481cf00ec2b186d91ff2011c02780e30ad2400c0e78123003608c416293e9221a140c42d84bb021e05d400580af01ce12840a1839b077e09d2091c01b10b605d4363828e81c7038c2b18ff90db205d400d90030b420a3a04ec09d0625038e7fc85630db205d400d828f0976048c071804f0076400c0f4819d0afa15ec1ca906f02d606ec78e412380361a5416c86f081c7)))) (q (q (ReplayFast.packedGroup 6 0x5c00e80230486003411282310ac6011c01e819b0db2014c00a80570846024a02bc26d0a2d014e01e86d90ac6011c0cd826d00a638b428b40538a06008c0068225046200f436c8563008e066c136810f02ea014c0778285011a0dfc2c84053821e158c0278047007a1b640cd800d0462089412180230846140c0f681530b224a0c95f4023801a158c023803d03360e441128ef4801b003400ec0c30661003e12b8184801b0034113804f007a05d402385630db2066c801810f0a06003c00b850304da511c6c0900109e6095c0a38223047601e457a808d0046108c12a820a801f158c023819b0db2013c801810f245a0d84a2a9001028e4afa006c0c30662400c02b81d300a600f436c8563008e066c136800d019a02fa006c03d008e158c0ba900301861b640cd805300ae08540e781d3001e007400680c70dea0514136804f01460f4c20680598a12067401b400f801e03a4063401d84da007411d808d084602fc3fb800104c20954102405780a600f436c8563008e066c13680c32006077c02b823b00b2090c198808f1bba026421181ed2386018c08380150c89023e01e86d90ac6011c0cd826d017e108c28b405986c20234091833080af077c01e86d9008e05d406383b905f1014e01e86d90ac6011c0cd826d0186013c801810f02ea07440ec81c503aa38b403c838103be03bc06385d50dea0be4074816f081a028404d8fd11f4a109476982470c8a0e5439e828c807b030c0279003008e158c0ba80b5007a0034121808f00b207440ec807900ae014c19883751f8a51fc3e184070b7a07b432381de80b3016406c822707ea377206cc563008e023c17e80b501860cc4115805909e2005c01e800f009e400c200809d06ea43447f480d9001a02d40b28175058208f40ef81cf03820d246f840d9a3fa516400a812702220362093c243093e1a740e080938c8a07b202cc08f016a070c01e8563008e030c027810f00b20cc4115903f024e0dd48688675283608a42de83b0811f00f406191b108c60cc428b80c3066205bc0a3803d008e400c08783eb085e13d4007800d02ea549c10a81cf03823e940008349040900f602380b50ac605d4063803d06ea118c0618093011d03ce0f1800081ab00042b781b0812705d402380b50ac6031c01e837505f20fd4061809301a903661ce83271bb503560ba8047016a158c063803d06ea0be41dc81de812702d410a82df07620cc201ec0c3012600f41138ef4807b011c05a856302ea031c1af801701860c540279003007a46a43a880f301b2074c0d7856904be035206cc243238a44640c540c38ac6011c0a5804f2006043c0ba80c30db2066c0768b9300fe519c0eb821d015e03fc0c882c90cf21f0c06c8109067608420ebc1750386031c10892790f85030e2b180470296013c801810f02ea02d403a80c306ea03b45c981c3018e04e493c81cf0f8640fc6ef40c382ea400c05a80750ac6011c0a5835f0186089c10a81cf03a6070409c80e503d20ab414b81d705bd07a611d93c7011a075e1cf80be8273388c06340c386be05d480180b500ea090c2b180470296030c0638101047604e40eb8ddf08520a8c0ef40c382ea400c03a81291bbe3bd41fa8391073e077c06181e8807b00f420083cb05550a967de8577046d0a162798163011a03bc142837f077d0a8e10a8ebf03d90a5605f820284f309646ef404f8086013a138c01103e1091e0bc830f1a2619220ffc1ff0591084e0008205821208120cfc259033e0e340d5867305f63d520ffcdf1059e3782084c1090001078e1a382e113ad065e00b94468213042444e417b8a8a04da07cc17b02f2000410280f902130b441678eb281f305ec0bc8001113a081206ac3951da502c678e82d11d71023e28b833080ab513c196403d8a56147c021803d0d46015493a840508ca056202ac5290a3e02d4306808f03c500f602a8405266e147c05a83fd0c1a13a4271803d0211015602a80b1016a02044938400816314a408480f91225015602a852b032e004429482f30626147cab381ff03a6075c0c48ed306ea02d45c9927508020e5417e84e3079a118c17b92ce80ab0154ab38197031207fc28f80b524ea10048d482fd09c602c42bb85790426118c0a580f301aa091c88c8ddc848f08540a880008427145c250815b823a0cc2058c055032e07fcab38189016a49d420084e3079a0bf428f801101de07040e88d8d02c6084c1ba8b930161015602a8041008a49d40ac40558086147c02a8375172602c412182471592056c5c1418f82fa063c05a40b18a52147c00884070d8e216c1ca8f2480ab02c40cb851f04e20154198427182960cc2058c51f016202d493a8159008a145c115c3c109720dd2058c017045602c420a840e84570cfc0be4197802e08ac12c81968427011428f858105ba084a115c0b509ee02c40b4840e842708d417c8374832f0fbc202418b9bfa37e43268dfa8087010c1d4801b016a0a54200405580fe058a021c04300aa024e04e833080ab065c138801b016a0ea415a818c808709c402a8561032e011c0a580430125052e20f84bf06e9010e00d8055008608541dc40938022006c05a8055032e400c03a8047008608541d4809302ca519c18c813903ae034e12182550376191c772409380aa065c801804704e2158423282b501a5015600d80b5045e) (ReplayFast.packedGroup 6 0x367418b4059802e0e34198803f00120f2420180110086165c2de828b02ca066402c812102660bbc3a04059807e059400b838d066200241e484030022010c2cb85bd0516016420c874080b300fc0cc816500120f242018597002216f41458505026a016420e827900ba031c1ea838480bb06240244059807e00241e484030b2e00442de828b02ca1d02021c017007e00241c683c908060ea41648001073a0504000815f1fba1ff444f804316f100fe20a805900ba016401f823900b200fc0b9405980b20fe422f405985da05f404a805880bb01740ae817280bb0d2c150405983ea0bb202bc321064a09441a14053801a0f42025c0fd027601a2021c2e1064900f620385710b7100b61918404804f02d42de8448803f017c143909a8013002400f8423017e32ac0168027003e0024091850307220d941c1826f001a0c9c12a838b010a09f4250805704b100b60138009003e108c05f8123013a140c1b2838304de00346558ddf04b200b4193825507161c0c13e81e50e8100b62ad803d003a4002013c009003e108c05f8027024602741c8802d0ab637c40dd839d0d8a4424988402d808602fc016801500b100b60168242808f02fc703404384860b14016c39d0c8a011a013c167003f009c00f800906ce113c0168365070609bc00883311726010c29b86df026a01166568505017d010e076954301fe04e2013c009003e0034021826f07060d941c8802d06060d9c198810b172603b4a3380270102060c0bc814504ae07f432382550376090c025927928b21c3c106817f1cbe39843268e5c804f009c00880ff2a85009e07694671726113c0088027043209343568505026a19d40228291051501160b582c904c60422013c0ed28ce02bc069806a803f007c1de80270a42010c006801704b2047a013c01f077a149c05a80a500120e0c1988153032204640d39538803f010c004839106ca0e0c137800d02fa0204029801f04b2009c0318505073e4bac80680450006001419880b928ce10ac9c785d503ce017409a86bf1db9018e029801f017e018c2728f8d0405018e029801f088a0fac0048043001a009c040836504de018c0ac84f502b6175c6ce867b00b9018e2798bef0529014e00b800905ca1484006804301021114282805302ca066461b4053801a010c0be8259010200241c8838300a6026c05c805b066204a40f340538a4600241728445001a010c0be8259255e014a02ec00d0086020402e900d000a07f202ec0090086007c0068027010205e41c8826f073e08f405f82431c0638143268cad1c0e051c0ad82a52801009e013839f017e32aa02bc28903cd014e000839f07220d941c1826f0102249c2158647000a403406881ff0a0a0e2c12a8ea119560bbc13e8d98803f00241cd840b0c96010c0168391001a0ef4806817d0006001400f8661049a02f47018dc923aa1e5c3d8851900a615142c985671ed5014e29f85930be615940d28e9c8087002402b839b07ea0e0c137804306ee109ca0f8003000a02e46ef825902ca0cc4160946704aa37c2021c05d008608b402b800906ca0fd42ad805309e213cc21582c1007a37c4119832700220ada02ec043045a002402b839b04b2086c1b3844f07060b2428283f507220d94137800d1c7a01740f38053028a00740a180b9021240fc33e827704c90176116805b02ee095c029c1830661010e0048367089e015c1cd850507ea156c1b2826f001a018c1108043082e014c03a8091028603a4800805d0e3a4342021c221089e14140a48153101e4004868871d0022017404b804300eb3aa474082411df9010e22780430661018e00682811bbd015e1fa84450cca549a02ac0ff0661014e9928e3d0cb201aa023cf491e9a19347a5404589e24bac1de81588087060c5c98293207a128433a8236807b156c2a6402d80120e441c1800d01ae00241c88365070609bc00681ab0226038401e8cfd005a327201ec27f0341009e22792eb0331002600b8008803b13cc1c74009801200341c6812507ea09cc12c801d064e0e740138003000a02e46f84027801a02d4040803d003a05e42828331004e06640b2823d018e2fbc29092790f560dd40a5903f1726519c0c681a2804f03b4021802706e900f60bc80b500ea0cc200ec00d016a020400e8045056a038c013837501da0cc2013c2b50002090c29085551f5a0cc409486ed0592380c2c38054803b03740234009801a00742ad83f5007a066c1b78003000a0024022816528c202e404f8359004e01046c0838f0e890106147863d03e5009e0b282c1064e37c200ec01d056a157c01e818d02b205140b28199001a02042818bef04460e3c01380030172080a013c55f033610bc12180d5004d00f602083f2803b059c006801d0072020418a80c5007a011c2178327073a090c06a86ce808f05e4323834503fa09542908472807b0dc41b78005207500e602080b506e1007600e842f016a010c12183b10047035401b401d8046005c12184b921a201140088167001a066c413851f007a00540ca801d0102405c12c825b0dda00e47b7816b0392014c38980471ed6091474d405393ae0d3c5c382db162d011e3898f4a803b12e400e403d897243440a9800d010212e48688045033614840a681670a1206747d6803680470034139817d00820dc425c819b0abe00760a990d0801b)) (q (ReplayFast.packedGroup 6 0x9e013802b0d5612bc27c839d265d005e00d803902060aec00b830b04d6021c07e4017800e006c397816700d200c4041801706aa02341ce8f42811b1cbc19340398e5e006c0b3806906560e647a340178072005a00dc01b068d020e0b38001224e0d8a024c3a723dd010e03483c700c500fe0718714806b030c0104017801a03cc28f85550ab6020400b80748063019c0218f5e8043023400483ba8037020c00d80650041006e08a80f70182001c10b842301ee006c1a6835c8037025c261801b23da00240088021005b0194037803080430c743154007806a001c016808f013e027401a8ac510121db43fe8fdd03f20c142678ab901920584010813f027a02b407d874c805b059c04c803f002a00d407b80ed005900fe01f8049290a00d2061c583018903062048f9701850286000809baa323df204bc50901d5015602a84a0812b051c01e409183a201b2018c09100620b1c16c82bc81230eec81882350d261a34138407d9dea39ac6ab81cd02e23a5a025c37f00c500ee16281f30bba18940494007800e024401d82ff216200fa01dc07d012200ec003804b04a200b2048c03b011d012e125806325f101260b380988077059c01d80070092026401d800706020a744209145066e1ecc8f691ab08460282024c02d10aa451404d403b800e00540b39499053a0a7c04d4007807601f400380490096025404886c5058a000483785dd0c4a4b6c3c18092812b0004029c7010282035a025c167011d012604a8167012d001e024803b0132000400391270059001e03e87030d8a0044162906f018217741d68625000e024c0b680e68077020c025803b00a6012203cc079048501de03b824280eb23541214003800601d412140ff80064862035c06b048503f6001819a80d3000c034824280c7090c001806281e7000c1b7405f80be090a078c003277903be001820680bb090c001805c81db08fc121405b80b6090a028c24300060142075c003075503a61b9824280cf000c03340e78006099a072c0031489038e097824281c3000c08c40df85a6090a06ecc1f0485010e12180030085036e6438242807b090c001803c81b3561412140d7a1fe090a01bc243000600da06aca95048500a612180030051008e12180030045034e001819681a34fb412140cd8486000c78240c7a62a090a062c8bb0485030e7f98242802f005c121400f801e090a05dceab048502e62f38242816f17b412140b58006408c12140a380064032050c00318cd027e00188da813b000c46b409b8006288a04cc0031395025e00189de812b000c5d040938ca2090a048c003144d023e0018b548117194c12140858caa090a03ec00316b5014e182862b00de108c05f8053035e064a029c243043e377a025d485007f000c5ac403b82160cc40018243007e00ec5ae804b174a24345d181e1055212dc029404ba90a012a029c2f5076d012e0018c71225e145c00082f527060f0201dc243000600fc04193e118e25614632954712a601bc41483c106fe22ec2c1803a8093000c585403f821647b4198403580060df2018c1050d1a0b640f8402d80062d72015c00306f6045c19e4027867a000c0d49361016d000e1218003043e01f2001c02b035600c4016802700060f5c77a88d51b6e3d74029821b1cd605ec764402b80063bd400180271eba00c46db802d07ae014c10f8e6b035600ac2a282b9026e1e547648761015a022c3234031816a00b620a8243000600c410480310006009c07785c1005900c601681fb056200b4001802707f6083c01a804903de334c823402d8006012c001802c804f090c013807d03ba087a013c07d00063c946ff8003007e39ac1eb90411d2e06b404280b5004e36dc0158e870f2a1d8401880ad1d92022c0fe40858ba2080203ec0031de900fe0018d1b03a605a40294003807e02d400140798c961d7a03bc64b01cd012e325804a80eb192c992406b8c96055a034c64b0249018e325844480bf192c1d1405d8c9603c202dc64b0491014632580de8093192c1d940438c960e4a01ec64b200100de32590508053192c92c40238c96515a00bc64b202d003e32591c28007003c001809d02ce10bc01480170046090a014c051186a1a2a007c00f002f0554001400f8006059c217809d017e00dc32e80f280070cc4008800f002e010c01f839f0012000c00280eb009202ec16682271bbd003e00b8043083e00fc004830b073e102c007823b02020eec11782c90052071c27484e30796128434e805b007a4d0c8ac805d03a6549a02ec03f00120b3406d83d7033e063a02dc55705c609640c74059858e101a014c017083e010c007803f001208ec1dd83d70b2e16f40148407035e0b64808845908a608440e18c9f19ea32ec09486730372338a014c017083e010c080803f001208ec1dd82c9045e0c2c121839f0d3e01640a3812900b60174681838719be32b4014814e80b7114c6558c9d19c2116402d8313197e06cc29b405d807e16f42cb84a107da4b3c1e793430d9101662de85970332070c25081b126860daca1f841116f5003e01f8009018e0ab494483cd01ca005c1cf8059043602fc0074059802e0e7ca93404380ee01f400881bc802f005c1c683310022010c02c8147025603ac072811d007e00241e484030b2e16f4145805d1bbe32ac10d82ef0f56003a02ec41b083a) (q (ReplayFast.packedGroup 6 0x16000800704d2005400780450006000400280f900261b3c7a38ceb19da002428a81531e8a002c6d8808500ba019c1d3821b04263b1403c88231d22006400f903d055d004e001801501f207841ce400580020014003c3111dd1001600282690006086c116821302b20bac12e400584d2000c00a80f903c2001414c818d0432084c12780ef002601b2002c01504d200040028ed710923c940588009043608640034005802a000c008800503c2003402c8053170900161348003002a00348f684c3001200b400240158662003e085800d801a015c3fe8fdd00b50036006800f002a005c001824b01c1005e0018015002e023c96d80630f1201ec3f181b7011a31f200bc063017e000c025804f00bd00565bd826900fe009c03489532a8e107c41480650069003e198800d800614240b3808f001a1e0400a82c50d0621f41d383ad078a0a2c00780010006189443e8703005628b40208a3525b641dc04a400f8006003416281670a12023c00a887d078a18941d683a705161c0c1f88a2d00560002006c1670002014c4ec400380060034034807e801b000c006806f000900360b385090006023c01084c3002a00e44a9954701d220a4038801b018a00dc2c18622800b032c3b28fdd002d000e001800d000a00c405d8046800b001400a8509011e000c01f801724460232006c00502ce14240018029011e024401080150071001600e802304d202640018063001a0014136800f1d2e3d7c0218e6b00da06ac0c087950eb200cc7b0807504f600bc03e8d571e4a0154012804d00e500ce03681ab19f202ec0198219129a01dc0ed8086806702ec0308e6b1ebe06043c987af00a233e467d80811bfe246405780bd0e7e40fa007c01d04d202640018063001a003c040810d1bfd003e031800f00ea0734036400580c600cc01e80890c8e0014051403d80ea03c47848dfe8067020405980ff0146022403a401d8046000c0318cf919f6156c06680b51ec214d40188473003a00f2011c00300c609a404c806119ee3d4402485dd045a086c6db8ec900ba019c01987ad00a2054448c82d705aa01e43ad8e97105201ac01140338092034c001806304d202640068e6b1ea200cc2a787910f8a061c1ad830d1ec501e616b82d50eb620a412080928093000c0318269013200347358f5100c233dc7af8097010a020c02482191d920c6c3c987af00a2054448c82d705aa1d6c3b2882926ce008e17385830506022c1208e96801b0894011800d012d01de040807700f2058a04cc00300c63bd200bc1f7002d001e7908006806300c406d4097854e001a04ac333000d024606c8016811f045c003408d81a2001a043c0cf002d02161f0800681070f64003406787b6001a02ec3df000d0166154801680ab0a7400b405180620ba2024c3dd000d010e05c8006807f00c464140398062292a01bc031135100a60188a2e804300c4523401b806227aa005c0071e9636c41f08f44800700dc001807f08460dfc02480390052002c00b803100923bdc0df83310036107c010806502624af476b8e81065e06d42678a928073001c03f8423006e0124004800307ca00fc1984037800601fc211837f014a00dc01c8007002e00c4198801b083e008403283a101ea3b5c0728a93053645f45d64039800e00dc03380b71df500de20a807f0006108c1bf800b808601b2001c00700fe108c1988037058e0b6413a83910016012401c80510a0a01b46ef83e500ba3374001811b012a3bf4754835322c609047404037800e01fc1c8842304ea002c024803900a200dc03683e480a300c40038583035606bc07284f90a22200c41580850bba0f841f289f5039a074c1988e931cca042c999403980fe108c01c800b00da365a01cc0310072001a005c007006201fc2c184230016035441790c51efa2de2005c0070062029403f8423001600e60d790df01c9002e03680a50b06002c312808b105e1dac064400b801601fc15f842306fe14140f59121007200c402880e500b20152005c017000e00c4052807f057e160c21180c921be1d943b680e5130e3f7441894e7035e03545d6800b0d7a094c0368cdc80d7072c036405f9bba01ac04882b28097377420a80311bba01b46e380ab00960ba402f81cb0f5a37e47868dce80ff005c18280a8809700c40558ddd1b8e347c174806d004a1eb40d591d0806300c4164403f80da006e0138069003500c600b82e10001005e003808302ce000400b807f0062026c1ab40318062005c35c8083009601b4161805b000e000437e8501025a020c01884cb007d020e0188331002a005a03fc0a7006100fe3c28789210220ac01f80c680b74b6c000404b800e028402540579efa001a025c05700960c9a02bcee906220002024c00700ce0122025c031002a0c92024c41501bd010e00d83308073001c05290de8063001ca91832c802f005c1a1402b800e0f0c0a087e708fe4a42013c0690095006e20f807f0041005e00d872f02ce015c00d801702ce040c01386bd005600c48be8cc1035e01241e3804319f6016c185808300720db2024c2c7176500c6003801b002e009c01586bd0206004420f9535010613f401c80310a0a0dfca578d9d009207c201cc00701ba0002018c01b02ce000496c836880570b648be4027800e006c0b380010e5e009a00bc0070036059c000872f002e) (ReplayFast.packedGroup 0 0x2000c006800500220c9c01d89651051)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33432 : (runProg 6 (evenMask 217) (s33432,get4 s33432 0) p33432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h23 h24 h26 h40 h64 h78 h79 h80 h87 h90 h93 h110 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u23 (R u15 (R u8 Z308 8) 15) 23)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33432 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1100,(R Z5011 u93 93),Z1100,Z1100⟩,⟨(R Z1993 u110 110),(R Z5751 u93 93),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2769,(R Z7164 u7 7),Z2769,Z2769⟩⟩,⟨⟨(R Z188 u72 72),Z4116,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1395,Z5390,Z1395,Z1395⟩,⟨(R u43 Z2224 43),Z5848,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2942,(R (R (R Z7511 u24 24) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4467 u26 26) u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u15 Z1578 15),Z5507,(R u15 Z1578 15),(R u15 Z1578 15)⟩,⟨(R u45 Z2337 45),(R (R Z6697 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3121 45),(R (R Z7696 u64 64) u128 128),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z905 u26 26),Z4696,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u107 Z1818 107),(R (R Z5649 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,Z6960,Z2626,Z2626⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1131,Z5031,Z1131,Z1131⟩,⟨Z2041,Z5768,Z2041,Z2041⟩,⟨Z2785,(R Z7399 u24 24),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z239 65),Z4324,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1421,(R (R Z5433 u26 26) u90 90),Z1421,Z1421⟩,⟨(R u107 Z2241 107),(R Z6054 u24 24),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2996 u90 90),(R Z7569 u24 24),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4522 u93 93),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z5601 u26 26) u90 90) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R u113 Z2507 113),(R Z6743 u7 7),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3193,(R (R Z7753 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨(R Z983 u87 87),Z4945,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1870,Z5682,Z1870,Z1870⟩,⟨Z2664,(R (R Z7000 u64 64) u128 128),Z2664,Z2664⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1161 23),Z5050,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R Z2097 u72 72),Z5784,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2835 u87 87),(R Z7426 u24 24),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R Z4422 u26 26) u90 90),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1458,Z5453,Z1458,Z1458⟩,⟨(R u107 Z2273 107),(R Z6404 u24 24),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3041 107),(R (R Z7604 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 (R u15 Z634 15) 45),Z4568,(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨(R u80 Z1659 80),(R (R Z5617 u26 26) u90 90),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2524 49),(R (R Z6823 u24 24) u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3258 u128 128),(R (R Z7796 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1016,Z4965,Z1016,Z1016⟩,⟨Z1890,(R Z5715 u93 93),Z1890,Z1890⟩,⟨Z2680,(R Z7069 u7 7),Z2680,Z2680⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z5348 u26 26) u90 90),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2195,Z5815,Z2195,Z2195⟩,⟨Z2876,Z7465,Z2876,Z2876⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4445 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1523,Z5485,Z1523,Z1523⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z6566 u64 64) u128 128),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3087,(R Z7662 u24 24),Z3087,Z3087⟩⟩,⟨⟨(R (R (R u15 (R Z749 u7 7) 15) u16 16) u47 47),Z4616,(R (R (R u15 (R Z749 u7 7) 15) u16 16) u47 47),(R (R (R u15 (R Z749 u7 7) 15) u16 16) u47 47)⟩,⟨Z1769,(R (R Z5633 u26 26) u90 90),Z1769,Z1769⟩,⟨(R u113 Z2557 113),Z6902,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3378,(R (R (R Z7841 u40 40) u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z1035,Z4995,Z1035,Z1035⟩,⟨Z1962,(R Z5732 u93 93),Z1962,Z1962⟩,⟨Z2737,(R (R (R Z7127 u7 7) u64 64) u128 128),Z2737,Z2737⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1104,Z5017,Z1104,Z1104⟩,⟨Z2008,Z5755,Z2008,Z2008⟩,⟨Z2773,(R (R (R Z7172 u7 7) u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4264 u26 26) u90 90),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1403,Z5400,Z1403,Z1403⟩,⟨(R u107 Z2228 107),Z5854,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2958,(R (R Z7530 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R Z559 u79 79),Z4476,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u15 Z1582 15),(R (R Z5589 u26 26) u90 90),(R u15 Z1582 15),(R u15 Z1582 15)⟩,⟨Z2435,Z6728,Z2435,Z2435⟩,⟨(R u109 Z3143 109),Z7705,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z921,Z4704,Z921,Z921⟩,⟨(R u107 Z1830 107),(R Z5653 u93 93),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2646,Z6967,Z2646,Z2646⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1135,Z5036,Z1135,Z1135⟩,⟨Z2047,Z5772,Z2047,Z2047⟩,⟨(R u23 Z2796 23),(R (R Z7410 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u8 Z260 8),Z4338,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1432,(R (R Z5438 u26 26) u90 90),Z1432,Z1432⟩,⟨(R u43 Z2245 43),(R (R Z6148 u7 7) u40 40),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3002 43),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u80 Z603 80),(R Z4527 u93 93),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R (R Z1623 u79 79) u87 87),(R (R (R Z5605 u26 26) u90 90) u93 93),(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u113 Z2511 113),(R (R (R Z6747 u7 7) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7765 u64 64) u128 128),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R Z988 u87 87),Z4950,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1876,Z5691,Z1876,Z1876⟩,⟨Z2668,Z7009,Z2668,Z2668⟩,Z3591⟩⟩,⟨⟨⟨Z87,Z3873,Z87,Z87⟩,⟨(R (R u23 (R Z1173 u7 7) 23) u24 24),Z5055,(R (R u23 (R Z1173 u7 7) 23) u24 24),(R (R u23 (R Z1173 u7 7) 23) u24 24)⟩,⟨(R Z2101 u72 72),Z5788,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2839 u87 87),(R (R (R Z7433 u24 24) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24) u40 40),(R (R (R Z4426 u26 26) u90 90) u93 93),(R (R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24) u40 40),(R (R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24) u40 40)⟩,⟨(R Z1462 u90 90),(R Z5459 u93 93),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u107 Z2277 107),(R Z6458 u24 24),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3047,(R (R (R Z7622 u40 40) u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4580,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R Z1673 u128 128),(R (R Z5621 u26 26) u90 90),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2529 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3263,(R (R Z7811 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z1020,(R (R Z4982 u26 26) u90 90),Z1020,Z1020⟩,⟨(R u109 Z1918 109),(R Z5719 u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2708 113),(R (R (R Z7081 u7 7) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R Z4070 u26 26) u90 90),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1360,(R Z5352 u93 93),Z1360,Z1360⟩,⟨(R Z2203 u110 110),Z5826,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z2887 u128 128),(R Z7475 u40 40),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4449 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5495,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2322 109),(R (R Z6600 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3098,(R (R (R Z7666 u24 24) u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4630,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1774,(R (R Z5637 u26 26) u90 90),Z1774,Z1774⟩,⟨(R u49 Z2578 49),Z6914,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3395,(R (R Z7848 u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨Z1040,Z4999,Z1040,Z1040⟩,⟨(R Z1969 u40 40),(R Z5737 u93 93),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2748,(R (R Z7139 u7 7) u40 40),Z2748,Z2748⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,Z5021,Z1114,Z1114⟩,⟨(R (R (R Z2021 u7 7) u40 40) u47 47),Z5759,(R (R (R Z2021 u7 7) u40 40) u47 47),(R (R (R Z2021 u7 7) u40 40) u47 47)⟩,⟨Z2777,(R (R Z7226 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z221 65),Z4280,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1409,Z5409,Z1409,Z1409⟩,⟨(R u107 Z2233 107),Z5864,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2978,(R (R Z7545 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z579,Z4494,Z579,Z579⟩,⟨(R u23 (R u15 Z1586 15) 23),(R (R Z5593 u26 26) u90 90),(R u23 (R u15 Z1586 15) 23),(R u23 (R u15 Z1586 15) 23)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R Z6733 u7 7),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3163,(R Z7719 u40 40),Z3163,Z3163⟩⟩,⟨⟨Z932,Z4714,Z932,Z932⟩,⟨Z1853,(R Z5658 u93 93),Z1853,Z1853⟩,⟨Z2650,(R Z6974 u24 24),Z2650,Z2650⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,Z5041,Z1140,Z1140⟩,⟨Z2078,Z5776,Z2078,Z2078⟩,⟨Z2815,Z7414,Z2815,Z2815⟩⟩,⟨⟨(R u78 Z282 78),Z4350,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1444,(R (R Z5442 u26 26) u90 90),Z1444,Z1444⟩,⟨(R u43 Z2249 43),(R Z6302 u24 24),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3011 43),Z7584,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4541 u93 93),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R (R Z1646 u16 16) u24 24),(R (R Z5609 u26 26) u90 90),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2515 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7775 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z993,(R Z4955 u93 93),Z993,Z993⟩,⟨Z1881,Z5707,Z1881,Z1881⟩,⟨Z2672,(R (R Z7015 u64 64) u128 128),Z2672,Z2672⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1245,(R (R Z5340 u26 26) u90 90),Z1245,Z1245⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5800,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z7449,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4432 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1468,(R Z5463 u93 93),Z1468,Z1468⟩,⟨(R u45 Z2300 45),(R Z6466 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3067,(R Z7638 u24 24),Z3067,Z3067⟩⟩,⟨⟨(R u78 Z705 78),Z4592,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5625 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3326,(R (R (R Z7822 u40 40) u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨Z1027,(R (R Z4986 u26 26) u90 90),Z1027,Z1027⟩,⟨(R u109 Z1931 109),(R Z5723 u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),(R (R Z7095 u7 7) u24 24),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4088,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1385,(R Z5368 u93 93),Z1385,Z1385⟩,⟨(R u43 Z2212 43),Z5835,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2892 u128 128),Z7486,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4454 u26 26) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u78 Z1565 78),Z5499,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u109 Z2326 109),(R Z6630 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3102,(R (R Z7674 u24 24) u40 40),Z3102,Z3102⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4644,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1779,(R (R Z5641 u26 26) u90 90),Z1779,Z1779⟩,⟨(R u113 Z2603 113),Z6936,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3417⟩,⟨⟨(R u23 Z1056 23),(R Z5003 u93 93),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1975,(R Z5742 u93 93),Z1975,Z1975⟩,⟨Z2754,(R (R (R Z7151 u7 7) u64 64) u128 128),Z2754,Z2754⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3800,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1124,Z5026,Z1124,Z1124⟩,⟨Z2028,Z5764,Z2028,Z2028⟩,⟨Z2781,(R Z7281 u40 40),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z231 65),Z4308,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1413,Z5416,Z1413,Z1413⟩,⟨(R u107 Z2237 107),Z5871,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2989,(R (R Z7560 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R Z590 u16 16),(R Z4514 u93 93),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u23 Z1590 23),(R (R Z5597 u26 26) u90 90),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2496 49),(R Z6737 u7 7),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3182 u64 64),Z7738,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z960,(R (R Z4939 u26 26) u90 90),Z960,Z960⟩,⟨(R Z1863 u40 40),(R Z5662 u93 93),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2660,Z6983,Z2660,Z2660⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1145,Z5046,Z1145,Z1145⟩,⟨Z2086,Z5780,Z2086,Z2086⟩,⟨Z2821,(R (R Z7422 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z4358,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1448,Z5449,Z1448,Z1448⟩,⟨(R u107 Z2269 107),(R (R Z6346 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3031 107),(R (R Z7596 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z615,(R Z4548 u93 93),Z615,Z615⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R Z5613 u26 26) u90 90),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2519 113),Z6810,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3237 u47 47),(R (R Z7790 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z1003,Z4961,Z1003,Z1003⟩,⟨Z1886,(R Z5711 u93 93),Z1886,Z1886⟩,⟨Z2676,(R (R Z7030 u64 64) u128 128),Z2676,Z2676⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3882,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5344 u26 26) u90 90),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2175,Z5806,Z2175,Z2175⟩,⟨Z2869,Z7457,Z2869,Z2869⟩⟩,⟨⟨Z455,(R (R Z4438 u26 26) u90 90),Z455,Z455⟩,⟨Z1477,Z5478,Z1477,Z1477⟩,⟨(R u45 Z2308 45),(R Z6480 u24 24),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3077 u64 64),(R Z7652 u24 24),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),Z4608,(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1754,(R (R Z5629 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u113 Z2553 113),Z6874,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3357,(R Z7833 u40 40),Z3357,Z3357⟩⟩,⟨⟨Z1031,(R (R Z4990 u26 26) u90 90),Z1031,Z1031⟩,⟨Z1949,(R Z5728 u93 93),Z1949,Z1949⟩,⟨(R u113 Z2726 113),(R (R Z7109 u7 7) u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3672⟩⟩,⟨⟨⟨Z177,Z4104,Z177,Z177⟩,⟨Z1391,Z5383,Z1391,Z1391⟩,⟨(R u43 Z2217 43),Z5841,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2928 113),Z7493,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4462 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u23 Z1574 23),Z5503,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2331 45),(R (R (R Z6670 u40 40) u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3108 45),(R Z7683 u24 24),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4680,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1784,(R (R Z5645 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2613 113),Z6942,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3433⟩,⟨⟨(R Z1091 u87 87),(R Z5007 u93 93),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1985,(R Z5746 u93 93),Z1985,Z1985⟩,⟨Z2762,(R (R Z7158 u7 7) u40 40),Z2762,Z2762⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1101,Z5012,Z1101,Z1101⟩,⟨(R Z1994 u110 110),(R Z5752 u93 93),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2770,(R (R (R Z7166 u7 7) u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R Z189 u72 72),Z4118,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1397,Z5392,Z1397,Z1397⟩,⟨(R (R u43 Z2225 43) u47 47),Z5850,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2946,Z7513,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4468 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1579,Z5508,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6712 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3134 109),Z7697,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z906,Z4698,Z906,Z906⟩,⟨(R u107 Z1819 107),(R (R Z5650 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,Z6961,Z2628,Z2628⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1132,Z5033,Z1132,Z1132⟩,⟨Z2043,Z5769,Z2043,Z2043⟩,⟨Z2786,Z7400,Z2786,Z2786⟩⟩,⟨⟨Z244,(R Z4326 u93 93),Z244,Z244⟩,⟨Z1423,(R (R Z5434 u26 26) u90 90),Z1423,Z1423⟩,⟨Z2242,(R Z6056 u24 24),Z2242,Z2242⟩,⟨(R Z2997 u90 90),(R Z7570 u24 24),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u80 Z597 80),(R Z4524 u93 93),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R (R Z5602 u26 26) u90 90) u93 93),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2508 113),(R Z6744 u7 7),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3202,(R Z7757 u40 40),Z3202,Z3202⟩⟩,⟨⟨(R Z984 u87 87),Z4946,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1873,Z5684,Z1873,Z1873⟩,⟨Z2665,Z7001,Z2665,Z2665⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1163 23),Z5051,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R Z2098 u72 72),Z5785,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2836 u87 87),(R (R Z7428 u24 24) u40 40),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4423 u26 26) u90 90),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1459,(R Z5455 u93 93),Z1459,Z1459⟩,⟨(R u107 Z2274 107),(R Z6428 u40 40),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3042 107),Z7608,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4572,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u80 Z1663 80),(R (R Z5618 u26 26) u90 90),(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u49 Z2525 49),(R Z6824 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3260 u128 128),(R Z7797 u40 40),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1017,(R (R Z4979 u26 26) u90 90),Z1017,Z1017⟩,⟨(R u45 Z1892 45),(R Z5716 u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,(R Z7073 u7 7),Z2681,Z2681⟩,Z3633⟩⟩,⟨⟨⟨Z139,Z4060,Z139,Z139⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R Z5349 u26 26) u90 90),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2196,Z5816,Z2196,Z2196⟩,⟨Z2879,(R (R Z7467 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4446 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1528,Z5488,Z1528,Z1528⟩,⟨(R u109 Z2319 109),(R (R Z6568 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3092,(R Z7663 u24 24),Z3092,Z3092⟩⟩,⟨⟨(R (R u15 (R Z750 u7 7) 15) u47 47),Z4620,(R (R u15 (R Z750 u7 7) 15) u47 47),(R (R u15 (R Z750 u7 7) 15) u47 47)⟩,⟨Z1770,(R (R Z5634 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u113 Z2558 113),(R Z6905 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3380,(R (R (R Z7842 u40 40) u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z1037,Z4996,Z1037,Z1037⟩,⟨(R Z1964 u40 40),(R Z5734 u93 93),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2742,(R Z7129 u7 7),Z2742,Z2742⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,Z5018,Z1105,Z1105⟩,⟨(R (R Z2017 u40 40) u47 47),Z5756,(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨Z2774,Z7195,Z2774,Z2774⟩⟩,⟨⟨Z194,Z4266,Z194,Z194⟩,⟨Z1404,Z5401,Z1404,Z1404⟩,⟨(R u107 Z2229 107),Z5859,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2971 u26 26),Z7531,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z565,Z4480,Z565,Z565⟩,⟨(R u23 Z1583 23),(R (R Z5590 u26 26) u90 90),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),Z6729,(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,⟨(R u109 Z3145 109),Z7707,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z922,Z4706,Z922,Z922⟩,⟨Z1833,(R Z5654 u93 93),Z1833,Z1833⟩,⟨Z2647,(R (R Z6970 u64 64) u128 128),Z2647,Z2647⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1136,Z5038,Z1136,Z1136⟩,⟨Z2048,Z5773,Z2048,Z2048⟩,⟨(R u23 Z2797 23),(R Z7411 u24 24),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u8 Z263 8),Z4340,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1433,(R (R Z5439 u26 26) u90 90),Z1433,Z1433⟩,⟨(R u43 Z2246 43),(R (R (R Z6166 u7 7) u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3005 43),Z7579,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u80 Z604 80),(R Z4528 u93 93),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z5606 u26 26) u90 90) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨(R u113 Z2512 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3209 u110 110),(R (R Z7767 u64 64) u128 128),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z989,Z4951,Z989,Z989⟩,⟨Z1877,Z5699,Z1877,Z1877⟩,⟨Z2669,Z7012,Z2669,Z2669⟩,Z3596⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨Z1238,Z5056,Z1238,Z1238⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5794,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,Z7435,Z2840,Z2840⟩⟩,⟨⟨(R (R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24) u40 40),(R (R (R Z4427 u26 26) u90 90) u93 93),(R (R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24) u40 40),(R (R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24) u40 40)⟩,⟨(R Z1463 u90 90),(R Z5460 u93 93),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u107 Z2278 107),(R Z6460 u24 24),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3052,Z7628,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4584,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5622 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),Z6858,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3317,(R (R Z7814 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z1021,(R (R Z4983 u26 26) u90 90),Z1021,Z1021⟩,⟨(R u109 Z1924 109),(R Z5720 u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2712 113),(R Z7086 u7 7),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z4072 u26 26) u90 90),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1361,Z5362,Z1361,Z1361⟩,⟨(R Z2204 u110 110),Z5829,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z2888 u128 128),(R (R (R Z7478 u40 40) u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4450 u26 26) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u78 Z1559 78),Z5496,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2323 109),(R (R Z6625 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3099 u128 128),(R (R Z7667 u24 24) u40 40),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u79 79) 80),Z4632,(R u80 (R (R Z828 u72 72) u79 79) 80),(R u80 (R (R Z828 u72 72) u79 79) 80)⟩,⟨Z1775,(R (R Z5638 u26 26) u90 90),Z1775,Z1775⟩,⟨(R u49 Z2579 49),Z6933,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3397,(R (R Z7850 u64 64) u128 128),Z3397,Z3397⟩⟩,⟨⟨Z1041,Z5000,Z1041,Z1041⟩,⟨Z1970,(R Z5738 u93 93),Z1970,Z1970⟩,⟨Z2749,(R Z7140 u7 7),Z2749,Z2749⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1115,Z5022,Z1115,Z1115⟩,⟨(R (R Z2022 u7 7) u47 47),Z5760,(R (R Z2022 u7 7) u47 47),(R (R Z2022 u7 7) u47 47)⟩,⟨Z2778,(R (R Z7264 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z225 65),Z4284,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1410,Z5410,Z1410,Z1410⟩,⟨(R u107 Z2234 107),Z5865,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2983,(R (R Z7551 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R Z586 u16 16),Z4496,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u23 Z1587 23),(R (R Z5594 u26 26) u90 90),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R Z6734 u7 7),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3176,(R Z7721 u40 40),Z3176,Z3176⟩⟩,⟨⟨(R Z933 u90 90),Z4716,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1858 u40 40),(R Z5659 u93 93),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2651,(R (R Z6976 u24 24) u40 40),Z2651,Z2651⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3848,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1142,Z5042,Z1142,Z1142⟩,⟨Z2080,Z5777,Z2080,Z2080⟩,⟨Z2816,Z7415,Z2816,Z2816⟩⟩,⟨⟨(R u78 Z290 78),Z4352,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1445,(R Z5443 u93 93),Z1445,Z1445⟩,⟨(R u43 Z2250 43),(R Z6304 u24 24),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3016 43),(R (R Z7587 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u80 Z609 80),(R Z4543 u93 93),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5610 u26 26) u90 90),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6794 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7781 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z997,Z4957,Z997,Z997⟩,⟨Z1882,(R Z5708 u93 93),Z1882,Z1882⟩,⟨Z2673,Z7018,Z2673,Z2673⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R (R Z5341 u26 26) u90 90) u93 93),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5801,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z7452 u64 64) u128 128),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4434 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,Z5474,Z1471,Z1471⟩,⟨(R u45 Z2301 45),(R (R Z6470 u24 24) u40 40),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3073 u64 64),(R (R Z7646 u24 24) u40 40),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4598,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1731,(R (R Z5626 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u113 Z2550 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3328,(R (R Z7829 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨Z1028,(R (R Z4987 u26 26) u90 90),Z1028,Z1028⟩,⟨(R u109 Z1936 109),(R Z5724 u93 93),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2719 113),(R Z7098 u7 7),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3654⟩⟩,⟨⟨⟨Z165,Z4092,Z165,Z165⟩,⟨Z1387,(R Z5372 u93 93),Z1387,Z1387⟩,⟨(R u43 Z2213 43),Z5836,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),(R (R Z7487 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4456 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R Z1567 u90 90) u93 93),Z5500,(R (R Z1567 u90 90) u93 93),(R (R Z1567 u90 90) u93 93)⟩,⟨(R u109 Z2327 109),(R (R Z6649 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3103 u128 128),(R (R Z7675 u24 24) u40 40),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4646,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1780,(R (R Z5642 u26 26) u90 90),Z1780,Z1780⟩,⟨(R u113 Z2604 113),Z6937,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3418⟩,⟨⟨Z1078,(R Z5004 u93 93),Z1078,Z1078⟩,⟨Z1979,(R Z5743 u93 93),Z1979,Z1979⟩,⟨Z2755,(R (R Z7152 u7 7) u40 40),Z2755,Z2755⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,Z5027,Z1125,Z1125⟩,⟨Z2029,Z5765,Z2029,Z2029⟩,⟨Z2782,(R (R (R Z7282 u40 40) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z232 65),Z4310,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1418,Z5417,Z1418,Z1418⟩,⟨(R u107 Z2238 107),(R Z5984 u24 24),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2993,(R (R Z7563 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R Z591 u16 16),(R Z4516 u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u15 Z1591 15),(R (R (R Z5598 u26 26) u90 90) u93 93),(R u15 Z1591 15),(R u15 Z1591 15)⟩,⟨(R u49 Z2499 49),(R Z6738 u7 7),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3183,(R (R Z7740 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z970,(R Z4941 u93 93),Z970,Z970⟩,⟨Z1864,Z5669,Z1864,Z1864⟩,⟨Z2661,Z6984,Z2661,Z2661⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1146,Z5047,Z1146,Z1146⟩,⟨Z2087,Z5781,Z2087,Z2087⟩,⟨Z2827,(R Z7423 u24 24),Z2827,Z2827⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z4360,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1449,Z5450,Z1449,Z1449⟩,⟨(R u107 Z2270 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3033 107),Z7597,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z618,(R Z4552 u93 93),Z618,Z618⟩,⟨(R u80 Z1654 80),(R (R Z5614 u26 26) u90 90),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u113 Z2521 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3250,Z7792,Z3250,Z3250⟩⟩,⟨⟨Z1004,Z4962,Z1004,Z1004⟩,⟨Z1887,(R Z5712 u93 93),Z1887,Z1887⟩,⟨Z2677,Z7032,Z2677,Z2677⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1253 u72 72),(R (R Z5345 u26 26) u90 90),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2176,Z5808,Z2176,Z2176⟩,⟨Z2870,(R (R Z7460 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z459,(R (R Z4439 u26 26) u90 90),Z459,Z459⟩,⟨Z1490,Z5479,Z1490,Z1490⟩,⟨(R u45 Z2309 45),(R Z6486 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3078 u64 64),(R (R Z7654 u24 24) u40 40),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),Z4610,(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47)⟩,⟨Z1755,(R (R Z5630 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u113 Z2554 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3363,(R Z7834 u40 40),Z3363,Z3363⟩⟩,⟨⟨Z1032,(R Z4991 u93 93),Z1032,Z1032⟩,⟨Z1950,(R Z5729 u93 93),Z1950,Z1950⟩,⟨Z2731,(R (R Z7110 u7 7) u24 24),Z2731,Z2731⟩,Z3675⟩⟩,⟨⟨⟨Z181,Z4108,Z181,Z181⟩,⟨Z1392,Z5384,Z1392,Z1392⟩,⟨(R u43 Z2218 43),Z5842,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2930 113),(R Z7502 u24 24),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u43 (R u15 Z530 15) 43),(R (R Z4464 u26 26) u90 90),(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨(R u15 Z1575 15),Z5504,(R u15 Z1575 15),(R u15 Z1575 15)⟩,⟨(R u45 Z2332 45),(R (R (R Z6672 u40 40) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3113 45),(R (R (R Z7684 u24 24) u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4684,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1789 43),(R (R Z5646 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3434⟩,⟨⟨(R Z1093 u93 93),(R Z5008 u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1988,(R Z5748 u93 93),Z1988,Z1988⟩,⟨Z2763,(R (R Z7159 u7 7) u40 40),Z2763,Z2763⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1102,Z5013,Z1102,Z1102⟩,⟨(R Z1995 u110 110),Z5753,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2771,(R (R (R Z7169 u7 7) u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R Z190 u72 72),Z4120,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1398,Z5394,Z1398,Z1398⟩,⟨(R u107 Z2226 107),Z5851,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2947,Z7514,Z2947,Z2947⟩⟩,⟨⟨(R u107 Z554 107),(R Z4470 u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u23 (R u15 Z1580 15) 23),(R (R (R Z5587 u26 26) u90 90) u93 93),(R u23 (R u15 Z1580 15) 23),(R u23 (R u15 Z1580 15) 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6719 u24 24),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3137 109),Z7700,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z907 u26 26),Z4700,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 Z1827 107),(R (R Z5651 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2633,Z6962,Z2633,Z2633⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1133,Z5034,Z1133,Z1133⟩,⟨Z2044,Z5770,Z2044,Z2044⟩,⟨Z2787,Z7403,Z2787,Z2787⟩⟩,⟨⟨Z247,(R Z4328 u93 93),Z247,Z247⟩,⟨Z1430,(R (R Z5435 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u43 Z2243 43),Z6070,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2998 u90 90),(R (R Z7572 u24 24) u40 40),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z599,(R Z4525 u93 93),Z599,Z599⟩,⟨(R (R Z1621 u79 79) u93 93),(R (R (R Z5603 u26 26) u90 90) u93 93),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u113 Z2509 113),(R Z6745 u7 7),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R (R Z7758 u40 40) u64 64) u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R Z985 u87 87),Z4947,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1874,Z5685,Z1874,Z1874⟩,⟨Z2666,Z7005,Z2666,Z2666⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1166 23),Z5053,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z2099 u72 72),Z5786,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2837 u87 87),(R Z7429 u24 24),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R (R u8 (R Z374 u7 7) 8) u16 16) u24 24),(R (R Z4424 u26 26) u90 90),(R (R (R u8 (R Z374 u7 7) 8) u16 16) u24 24),(R (R (R u8 (R Z374 u7 7) 8) u16 16) u24 24)⟩,⟨(R Z1460 u90 90),(R Z5457 u93 93),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2275 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3044 107),(R (R Z7611 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4574,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u80 Z1665 80),(R (R Z5619 u26 26) u90 90),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u49 Z2526 49),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3261 u128 128),(R (R Z7802 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1018,(R (R (R Z4980 u26 26) u90 90) u93 93),Z1018,Z1018⟩,⟨(R u45 Z1898 45),(R Z5717 u93 93),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2682 49),(R Z7074 u7 7),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3635⟩⟩,⟨⟨⟨Z141,Z4062,Z141,Z141⟩,⟨(R Z1304 u90 90),(R (R Z5350 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2201,Z5820,Z2201,Z2201⟩,⟨Z2882,(R (R Z7473 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4447 u26 26) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1534,Z5489,Z1534,Z1534⟩,⟨(R u109 Z2320 109),(R Z6580 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3093,(R Z7664 u24 24),Z3093,Z3093⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4624,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1771,(R (R Z5635 u26 26) u90 90),Z1771,Z1771⟩,⟨Z2575,Z6909,Z2575,Z2575⟩,⟨Z3392,Z7844,Z3392,Z3392⟩⟩,⟨⟨Z1038,Z4997,Z1038,Z1038⟩,⟨(R Z1965 u40 40),(R Z5735 u93 93),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2745,(R (R (R Z7136 u7 7) u64 64) u128 128),Z2745,Z2745⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1112,Z5019,Z1112,Z1112⟩,⟨(R (R (R Z2018 u7 7) u40 40) u47 47),Z5757,(R (R (R Z2018 u7 7) u40 40) u47 47),(R (R (R Z2018 u7 7) u40 40) u47 47)⟩,⟨Z2775,(R Z7215 u24 24),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z200 1),Z4268,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1407,Z5403,Z1407,Z1407⟩,⟨(R u107 Z2230 107),Z5860,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2973,(R (R Z7538 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z567,Z4482,Z567,Z567⟩,⟨(R u15 Z1584 15),(R (R Z5591 u26 26) u90 90),(R u15 Z1584 15),(R u15 Z1584 15)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R Z6730 u64 64) u128 128),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,⟨(R Z3153 u93 93),Z7708,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R Z930 u90 90),Z4708,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1837,(R Z5655 u93 93),Z1837,Z1837⟩,⟨Z2648,(R Z6972 u24 24),Z2648,Z2648⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1137,Z5039,Z1137,Z1137⟩,⟨Z2076,Z5774,Z2076,Z2076⟩,⟨(R u23 Z2807 23),Z7412,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z272 u14 14),Z4346,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1435 u26 26),(R (R Z5440 u26 26) u90 90),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2247 43),(R (R (R Z6168 u7 7) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3007 43),Z7580,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z605,(R Z4536 u93 93),Z605,Z605⟩,⟨Z1625,(R (R (R Z5607 u26 26) u90 90) u93 93),Z1625,Z1625⟩,⟨(R u113 Z2513 113),(R Z6781 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7768 u64 64) u128 128),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨Z991,(R (R Z4953 u26 26) u90 90),Z991,Z991⟩,⟨Z1879,Z5700,Z1879,Z1879⟩,⟨Z2670,Z7013,Z2670,Z2670⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1240,(R (R Z5314 u26 26) u90 90),Z1240,Z1240⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5796,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2841,Z7436,Z2841,Z2841⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R Z4428 u26 26) u90 90) u93 93),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R Z1465 u90 90),(R Z5461 u93 93),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨Z2294,(R Z6462 u24 24),Z2294,Z2294⟩,⟨Z3054,(R (R Z7629 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R u78 Z702 78),Z4588,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5623 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2531 49),Z6859,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3321,(R (R Z7816 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z1022,(R (R Z4984 u26 26) u90 90),Z1022,Z1022⟩,⟨(R u109 Z1925 109),(R Z5721 u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2713 113),(R Z7087 u7 7),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4078 u93 93),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1362,(R Z5364 u93 93),Z1362,Z1362⟩,⟨(R Z2206 u110 110),Z5830,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z2890 u128 128),(R (R Z7482 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4451 u26 26) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1560,Z5497,Z1560,Z1560⟩,⟨(R u109 Z2324 109),(R (R Z6626 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3100 u128 128),(R (R (R Z7672 u24 24) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z830,Z4636,Z830,Z830⟩,⟨Z1777,(R (R Z5639 u26 26) u90 90),Z1777,Z1777⟩,⟨(R u49 Z2588 49),(R Z6934 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3399,(R (R Z7851 u64 64) u128 128),Z3399,Z3399⟩⟩,⟨⟨Z1042,Z5001,Z1042,Z1042⟩,⟨Z1972,(R Z5740 u93 93),Z1972,Z1972⟩,⟨Z2750,(R (R (R Z7144 u7 7) u64 64) u128 128),Z2750,Z2750⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3795,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1122,Z5023,Z1122,Z1122⟩,⟨Z2025,Z5761,Z2025,Z2025⟩,⟨Z2779,(R (R Z7277 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z226 65),Z4294,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1411,Z5411,Z1411,Z1411⟩,⟨(R u107 Z2235 107),Z5866,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2984,(R Z7552 u40 40),Z2984,Z2984⟩⟩,⟨⟨(R Z587 u16 16),Z4510,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u15 Z1588 15),(R (R Z5595 u26 26) u90 90),(R u15 Z1588 15),(R u15 Z1588 15)⟩,⟨(R u80 Z2479 80),(R Z6735 u7 7),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3179 u64 64),(R (R (R Z7722 u40 40) u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z934 u90 90),Z4724,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1859 u40 40),(R Z5660 u93 93),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2652,(R Z6978 u24 24),Z2652,Z2652⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1143,Z5044,Z1143,Z1143⟩,⟨Z2081,Z5778,Z2081,Z2081⟩,⟨Z2818,(R Z7417 u40 40),Z2818,Z2818⟩⟩,⟨⟨(R u78 Z293 78),Z4354,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1446,Z5446,Z1446,Z1446⟩,⟨(R u43 Z2251 43),(R Z6326 u40 40),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3018 43),Z7589,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u80 Z610 80),(R Z4544 u93 93),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R Z5611 u26 26) u90 90),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7783 u40 40),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z998,Z4959,Z998,Z998⟩,⟨Z1884,(R Z5709 u93 93),Z1884,Z1884⟩,⟨Z2674,(R Z7023 u40 40),Z2674,Z2674⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z5342 u26 26) u90 90),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5802,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),Z7453,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4436 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1474,Z5475,Z1474,Z1474⟩,⟨(R u45 Z2306 45),(R Z6476 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3074 u64 64),(R Z7647 u24 24),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4600,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1742,(R (R Z5627 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u113 Z2551 113),(R Z6869 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3337,(R (R Z7831 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z1029,(R (R Z4988 u26 26) u90 90),Z1029,Z1029⟩,⟨Z1939,(R Z5725 u93 93),Z1939,Z1939⟩,⟨(R u113 Z2720 113),(R Z7099 u7 7),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3656⟩⟩,⟨⟨⟨Z175,Z4100,Z175,Z175⟩,⟨Z1389,Z5373,Z1389,Z1389⟩,⟨(R u43 Z2214 43),Z5839,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2921 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,(R (R Z4458 u26 26) u90 90),Z512,Z512⟩,⟨Z1572,Z5501,Z1572,Z1572⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z6652 u64 64) u128 128),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R Z3104 u128 128),(R (R (R (R Z7677 u24 24) u40 40) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4648,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1781,(R (R Z5643 u26 26) u90 90),Z1781,Z1781⟩,⟨(R u113 Z2605 113),Z6938,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3420⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R Z5005 u93 93),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1981,(R Z5744 u93 93),Z1981,Z1981⟩,⟨Z2756,(R Z7155 u7 7),Z2756,Z2756⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3811,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,Z5028,Z1127,Z1127⟩,⟨Z2032,Z5766,Z2032,Z2032⟩,⟨Z2783,(R (R Z7289 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4318 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1419,(R (R Z5431 u26 26) u90 90),Z1419,Z1419⟩,⟨(R u107 Z2239 107),(R (R Z6026 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2994 u90 90),(R (R Z7565 u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4518 u93 93),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u23 (R u15 Z1592 15) 23),(R (R (R Z5599 u26 26) u90 90) u93 93),(R u23 (R u15 Z1592 15) 23),(R u23 (R u15 Z1592 15) 23)⟩,⟨(R u49 Z2505 49),(R Z6741 u7 7),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3189,(R (R Z7747 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨Z971,Z4942,Z971,Z971⟩,⟨Z1866,Z5671,Z1866,Z1866⟩,⟨Z2662,Z6997,Z2662,Z2662⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1147,Z5048,Z1147,Z1147⟩,⟨Z2089,Z5782,Z2089,Z2089⟩,⟨Z2830,(R Z7424 u24 24),Z2830,Z2830⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4364,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1456,Z5451,Z1456,Z1456⟩,⟨(R u107 Z2271 107),(R Z6356 u24 24),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3035 107),(R Z7599 u40 40),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u45 (R u15 Z631 15) 45),Z4556,(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨Z1656,(R (R Z5615 u26 26) u90 90),Z1656,Z1656⟩,⟨Z2522,(R Z6818 u24 24),Z2522,Z2522⟩,⟨Z3252,(R (R Z7793 u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨Z1005,Z4963,Z1005,Z1005⟩,⟨Z1888,(R Z5713 u93 93),Z1888,Z1888⟩,⟨Z2678,(R (R Z7033 u64 64) u128 128),Z2678,Z2678⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1278 u26 26),(R (R Z5346 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2177,Z5812,Z2177,Z2177⟩,⟨Z2872,Z7463,Z2872,Z2872⟩⟩,⟨⟨Z474,(R (R Z4442 u26 26) u90 90),Z474,Z474⟩,⟨Z1519,Z5480,Z1519,Z1519⟩,⟨(R u45 Z2310 45),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3080,(R Z7656 u24 24),Z3080,Z3080⟩⟩,⟨⟨(R (R (R u15 Z747 15) u16 16) u47 47),Z4612,(R (R (R u15 Z747 15) u16 16) u47 47),(R (R (R u15 Z747 15) u16 16) u47 47)⟩,⟨Z1756,(R (R Z5631 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u113 Z2555 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3372,(R (R (R Z7836 u40 40) u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z1033,Z4993,Z1033,Z1033⟩,⟨Z1960,(R Z5730 u93 93),Z1960,Z1960⟩,⟨Z2734,(R (R (R Z7112 u7 7) u24 24) u40 40),Z2734,Z2734⟩,Z3680⟩⟩,⟨⟨⟨Z182,Z4110,Z182,Z182⟩,⟨Z1393,Z5385,Z1393,Z1393⟩,⟨(R u43 Z2222 43),Z5844,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2934 113),(R Z7504 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),(R (R Z4465 u26 26) u90 90),(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨Z1576,Z5505,Z1576,Z1576⟩,⟨(R u45 Z2334 45),(R (R Z6686 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3115 45),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z883,Z4688,Z883,Z883⟩,⟨Z1807,(R (R Z5647 u26 26) u90 90),Z1807,Z1807⟩,⟨(R u113 Z2616 113),Z6951,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3436⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R Z5009 u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R Z1990 u110 110),(R Z5749 u93 93),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2764,(R (R Z7160 u7 7) u40 40),Z2764,Z2764⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,Z5014,Z1103,Z1103⟩,⟨Z1996,Z5754,Z1996,Z1996⟩,⟨Z2772,(R (R (R Z7171 u7 7) u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4262 u26 26) u90 90),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1400,Z5396,Z1400,Z1400⟩,⟨(R u107 Z2227 107),Z5852,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2957,Z7517,Z2957,Z2957⟩⟩,⟨⟨(R u107 Z558 107),Z4474,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u23 Z1581 23),(R (R Z5588 u26 26) u90 90),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6724,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3139 109),(R (R Z7704 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z908 u26 26),Z4702,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u107 Z1828 107),(R (R Z5652 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2645,Z6963,Z2645,Z2645⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1134,Z5035,Z1134,Z1134⟩,⟨Z2046,Z5771,Z2046,Z2046⟩,⟨Z2795,(R Z7405 u40 40),Z2795,Z2795⟩⟩,⟨⟨(R u8 Z251 8),Z4334,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1431,(R (R Z5437 u26 26) u90 90),Z1431,Z1431⟩,⟨(R u43 Z2244 43),(R (R Z6122 u7 7) u24 24),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2999,(R Z7574 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z602 80),(R Z4526 u93 93),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z5604 u26 26) u90 90) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨(R u113 Z2510 113),(R Z6746 u7 7),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7762 u64 64) u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z986,Z4949,Z986,Z986⟩,⟨Z1875,Z5686,Z1875,Z1875⟩,⟨Z2667,(R (R Z7008 u64 64) u128 128),Z2667,Z2667⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u23 (R Z1172 u7 7) 23) u24 24),Z5054,(R (R u23 (R Z1172 u7 7) 23) u24 24),(R (R u23 (R Z1172 u7 7) 23) u24 24)⟩,⟨(R Z2100 u72 72),Z5787,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2838 u87 87),(R Z7430 u24 24),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40),(R (R (R Z4425 u26 26) u90 90) u93 93),(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40),(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40)⟩,⟨(R Z1461 u90 90),(R Z5458 u93 93),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2276 107),(R Z6456 u24 24),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3045 107),(R Z7619 u40 40),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4576,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u80 Z1668 80),(R (R Z5620 u26 26) u90 90),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u49 Z2528 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3262 u128 128),(R (R (R Z7807 u40 40) u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z1019,(R (R Z4981 u26 26) u90 90),Z1019,Z1019⟩,⟨(R u45 Z1899 45),(R Z5718 u93 93),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2688 49),(R (R Z7076 u7 7) u40 40),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4064,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5351 u26 26) u90 90),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R Z2202 u110 110),Z5822,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2885,(R Z7474 u40 40),Z2885,Z2885⟩⟩,⟨⟨Z489,(R (R Z4448 u26 26) u90 90),Z489,Z489⟩,⟨(R (R Z1540 u14 14) u26 26),Z5494,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2321 109),(R (R Z6598 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3094,(R Z7665 u24 24),Z3094,Z3094⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4628,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1772,(R (R Z5636 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u49 Z2576 49),Z6910,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3394,(R (R Z7847 u64 64) u128 128),Z3394,Z3394⟩⟩,⟨⟨Z1039,Z4998,Z1039,Z1039⟩,⟨(R Z1967 u40 40),(R Z5736 u93 93),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2746,(R Z7137 u7 7),Z2746,Z2746⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1113,Z5020,Z1113,Z1113⟩,⟨(R (R (R Z2020 u7 7) u40 40) u47 47),Z5758,(R (R (R Z2020 u7 7) u40 40) u47 47),(R (R (R Z2020 u7 7) u40 40) u47 47)⟩,⟨Z2776,Z7219,Z2776,Z2776⟩⟩,⟨⟨(R Z218 u7 7),(R Z4270 u93 93),(R Z218 u7 7),(R Z218 u7 7)⟩,⟨Z1408,Z5406,Z1408,Z1408⟩,⟨(R u107 Z2232 107),Z5863,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2975,Z7541,Z2975,Z2975⟩⟩,⟨⟨Z573,Z4484,Z573,Z573⟩,⟨Z1585,(R (R Z5592 u26 26) u90 90),Z1585,Z1585⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6731 u7 7),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3158,(R (R Z7711 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z931 u90 90),Z4712,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1840,(R Z5657 u93 93),Z1840,Z1840⟩,⟨Z2649,(R Z6973 u24 24),Z2649,Z2649⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1138,Z5040,Z1138,Z1138⟩,⟨Z2077,Z5775,Z2077,Z2077⟩,⟨Z2808,Z7413,Z2808,Z2808⟩⟩,⟨⟨(R u78 Z281 78),Z4348,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1437 u26 26),(R (R Z5441 u26 26) u90 90),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2248 43),(R Z6186 u24 24),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3009 43),Z7583,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z607,(R Z4540 u93 93),Z607,Z607⟩,⟨Z1626,(R (R Z5608 u26 26) u90 90),Z1626,Z1626⟩,⟨(R u113 Z2514 113),Z6785,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3211,Z7772,Z3211,Z3211⟩⟩,⟨⟨Z992,Z4954,Z992,Z992⟩,⟨Z1880,Z5701,Z1880,Z1880⟩,⟨Z2671,Z7014,Z2671,Z2671⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1242,Z5324,Z1242,Z1242⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5799,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2863 u24 24) u40 40),Z7439,(R (R Z2863 u24 24) u40 40),(R (R Z2863 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4430 u26 26) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1467,(R Z5462 u93 93),Z1467,Z1467⟩,⟨(R u45 Z2299 45),(R Z6464 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3061,(R (R Z7632 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u78 Z703 78),Z4589,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5624 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2532 49),Z6860,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3323,(R (R Z7817 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z1026,(R (R Z4985 u26 26) u90 90),Z1026,Z1026⟩,⟨(R u109 Z1930 109),(R Z5722 u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),(R (R Z7089 u7 7) u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4080 u93 93),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1383,(R Z5365 u93 93),Z1383,Z1383⟩,⟨(R u43 Z2210 43),Z5831,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2891 u128 128),(R (R Z7485 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z500,(R (R Z4452 u26 26) u90 90),Z500,Z500⟩,⟨(R u78 Z1561 78),Z5498,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 Z2325 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3101 u128 128),(R (R Z7673 u24 24) u40 40),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4640,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1778,(R (R Z5640 u26 26) u90 90),Z1778,Z1778⟩,⟨(R u113 Z2602 113),Z6935,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3412,(R (R Z7852 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u23 Z1044 23),(R Z5002 u93 93),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1973,(R Z5741 u93 93),Z1973,Z1973⟩,⟨Z2751,(R (R Z7146 u7 7) u40 40),Z2751,Z2751⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3799,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1123,Z5025,Z1123,Z1123⟩,⟨Z2026,Z5763,Z2026,Z2026⟩,⟨Z2780,(R Z7279 u40 40),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z227 65),Z4300,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1412,Z5415,Z1412,Z1412⟩,⟨(R u107 Z2236 107),Z5867,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2986,(R (R (R Z7556 u40 40) u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R Z588 u16 16),Z4512,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u23 (R u15 Z1589 15) 23),(R (R Z5596 u26 26) u90 90),(R u23 (R u15 Z1589 15) 23),(R u23 (R u15 Z1589 15) 23)⟩,⟨(R (R Z2482 u110 110) u128 128),(R (R Z6736 u7 7) u24 24),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,⟨(R Z3181 u64 64),(R (R Z7729 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u23 Z941 23),Z4728,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R Z1862 u40 40),(R Z5661 u93 93),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2659,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2659,Z2659⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1144,Z5045,Z1144,Z1144⟩,⟨Z2083,Z5779,Z2083,Z2083⟩,⟨Z2819,Z7419,Z2819,Z2819⟩⟩,⟨⟨(R Z296 u72 72),Z4356,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1447,Z5448,Z1447,Z1447⟩,⟨(R u43 Z2252 43),(R Z6328 u40 40),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3028 107),Z7593,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z611,(R Z4546 u93 93),Z611,Z611⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z5612 u26 26) u90 90),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6806 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3236 u47 47) u64 64),(R (R (R Z7786 u40 40) u64 64) u128 128),(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨Z999,Z4960,Z999,Z999⟩,⟨Z1885,(R Z5710 u93 93),Z1885,Z1885⟩,⟨Z2675,(R (R (R Z7026 u40 40) u64 64) u128 128),Z2675,Z2675⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5343 u26 26) u90 90),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2155,Z5805,Z2155,Z2155⟩,⟨Z2867,(R Z7455 u40 40),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4437 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1475,Z5477,Z1475,Z1475⟩,⟨(R u45 Z2307 45),(R Z6478 u24 24),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3075 u64 64),(R (R (R Z7651 u24 24) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4604,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1753,(R (R Z5628 u26 26) u90 90),Z1753,Z1753⟩,⟨(R u113 Z2552 113),(R (R (R Z6873 u40 40) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3339,(R (R Z7832 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z1030,(R (R Z4989 u26 26) u90 90),Z1030,Z1030⟩,⟨Z1943,(R Z5727 u93 93),Z1943,Z1943⟩,⟨(R u113 Z2725 113),(R (R Z7101 u7 7) u40 40),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3660⟩⟩,⟨⟨⟨Z176,Z4102,Z176,Z176⟩,⟨Z1390,Z5382,Z1390,Z1390⟩,⟨(R u43 Z2216 43),Z5840,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2924 113),Z7490,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R (R Z4460 u26 26) u90 90),(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨Z1573,Z5502,Z1573,Z1573⟩,⟨(R u45 Z2330 45),(R (R (R Z6669 u40 40) u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3105,(R (R (R Z7681 u24 24) u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4676,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1782,(R (R Z5644 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2612 113),Z6939,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3432⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R Z5006 u93 93),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1982,(R Z5745 u93 93),Z1982,Z1982⟩,⟨Z2757,(R (R (R Z7157 u7 7) u64 64) u128 128),Z2757,Z2757⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨Z1128,Z5029,Z1128,Z1128⟩,⟨Z2038,Z5767,Z2038,Z2038⟩,⟨Z2784,(R (R Z7292 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z237 65),Z4322,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1420,(R (R (R Z5432 u26 26) u90 90) u93 93),Z1420,Z1420⟩,⟨(R u107 Z2240 107),(R (R Z6028 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2995 u90 90),(R Z7568 u24 24),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨Z594,(R Z4520 u93 93),Z594,Z594⟩,⟨Z1605,(R (R (R Z5600 u26 26) u90 90) u93 93),Z1605,Z1605⟩,⟨(R u113 Z2506 113),(R (R Z6742 u7 7) u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3191,(R Z7748 u40 40),Z3191,Z3191⟩⟩,⟨⟨Z982,Z4944,Z982,Z982⟩,⟨Z1867,Z5677,Z1867,Z1867⟩,⟨Z2663,Z6998,Z2663,Z2663⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1159 23),Z5049,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2092,Z5783,Z2092,Z2092⟩,⟨Z2834,(R Z7425 u24 24),Z2834,Z2834⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (R Z4421 u26 26) u90 90),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1457,Z5452,Z1457,Z1457⟩,⟨(R u107 Z2272 107),(R (R Z6398 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3037 107),Z7601,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 (R u15 Z633 15) 45),Z4560,(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨(R u80 Z1657 80),(R (R Z5616 u26 26) u90 90),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2523 49),(R Z6821 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3255,(R (R Z7795 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z1009,Z4964,Z1009,Z1009⟩,⟨Z1889,(R Z5714 u93 93),Z1889,Z1889⟩,⟨Z2679,(R (R Z7036 u64 64) u128 128),Z2679,Z2679⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1296,(R (R Z5347 u26 26) u90 90),Z1296,Z1296⟩,⟨Z2178,Z5814,Z2178,Z2178⟩,⟨Z2873,Z7464,Z2873,Z2873⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4444 u26 26) u90 90),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1521,Z5482,Z1521,Z1521⟩,⟨(R u45 Z2311 45),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3082,(R (R (R Z7659 u24 24) u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R (R (R u15 (R Z748 u7 7) 15) u16 16) u47 47),Z4614,(R (R (R u15 (R Z748 u7 7) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u7 7) 15) u16 16) u47 47)⟩,⟨Z1768,(R (R Z5632 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u113 Z2556 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3375,(R (R (R Z7839 u40 40) u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z1034,Z4994,Z1034,Z1034⟩,⟨Z1961,(R Z5731 u93 93),Z1961,Z1961⟩,⟨Z2736,(R (R (R (R Z7117 u7 7) u24 24) u64 64) u128 128),Z2736,Z2736⟩,Z3682⟩⟩,⟨⟨⟨Z187,Z4112,Z187,Z187⟩,⟨Z1394,Z5387,Z1394,Z1394⟩,⟨(R u43 Z2223 43),Z5846,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2937 113),(R Z7507 u24 24),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4466 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u23 Z1577 23),Z5506,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2335 45),(R (R Z6688 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3117 45),(R (R (R Z7687 u24 24) u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z904 u26 26),Z4692,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u107 Z1815 107),(R (R Z5648 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),(R Z6959 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3437⟩,⟨⟨Z1095,(R Z5010 u93 93),Z1095,Z1095⟩,⟨(R Z1991 u110 110),(R Z5750 u93 93),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2768,(R (R (R (R Z7162 u7 7) u40 40) u64 64) u128 128),Z2768,Z2768⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33432 ok33432)
