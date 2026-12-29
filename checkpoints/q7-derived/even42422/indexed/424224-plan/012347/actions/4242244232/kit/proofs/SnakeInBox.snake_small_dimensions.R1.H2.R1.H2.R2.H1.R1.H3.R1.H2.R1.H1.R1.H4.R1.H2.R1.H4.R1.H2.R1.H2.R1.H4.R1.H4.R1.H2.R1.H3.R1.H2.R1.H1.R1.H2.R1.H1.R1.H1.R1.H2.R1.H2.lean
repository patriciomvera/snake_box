import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34880 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 216393) (lf 31972683824) (lf 3589)) (node (lf 42283665) (lf 33323806736) (lf 42283665) (lf 42283665)) (node (lf 33324599) (lf 17070110579784) (lf 33324599) (lf 33324599)) (node (lf 61196965) (lf 8174475453420556) (lf 61196965) (lf 61196965))) (node (node (lf 20573393543) (lf 210303) (lf 20573393543) (lf 20573393543)) (node (lf 5335924988247821320) (lf 7895888303269912) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 10354461197) (lf 29967806478) (lf 10354461197) (lf 10354461197)) (node (lf 66969323) (lf 8386956345506830) (lf 66969323) (lf 66969323))) (node (node (lf 7258857692533894) (lf 12528863702046) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 29123111) (lf 24200636446) (lf 29123111) (lf 29123111)) (node (lf 8600134121530516) (lf 58486832) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 31773241) (lf 16240118650918) (lf 31773241) (lf 31773241))) (node (node (lf 48050839) (lf 58820192) (lf 48050839) (lf 48050839)) (node (lf 12943601780884) (lf 17065547166764) (lf 12943601780884) (lf 12943601780884)) (node (lf 128715) (lf 11700585649160) (lf 128715) (lf 128715)) (node (lf 211229) (lf 15964957601828) (lf 211229) (lf 211229)))) (node (node (node (lf 83603) (lf 221525) (lf 16243057784888) (lf 83603)) (node (lf 5263725831013024772) (lf 7188490004479000) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 35395) (lf 8953900622737486) (lf 35395) (lf 35395)) (node (lf 62770855) (lf 15961736376332) (lf 62770855) (lf 62770855))) (node (node (lf 11278859) (lf 13424763366416) (lf 11278859) (lf 11278859)) (node (lf 31452124834) (lf 12392604915740) (lf 31452124834) (lf 31452124834)) (node (lf 16247378252940) (lf 16247765915668) (lf 16247378252940) (lf 16247378252940)) (node (lf 30729779) (lf 11289879398420) (lf 30729779) (lf 30729779))) (node (node (lf 9575649051678728) (lf 44123688) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 12866065) (lf 27421874206) (lf 12866065) (lf 12866065)) (node (lf 126675) (lf 31197024312) (lf 126675) (lf 126675)) (node (lf 34157225194) (lf 25543343152) (lf 34157225194) (lf 34157225194))) (node (node (lf 9857679021582344) (lf 12526286288912) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 33201942195) (lf 28499290156) (lf 33201942195) (lf 33201942195)) (node (lf 48719) (lf 13074975194120) (lf 48719) (lf 48719)) (node (lf 207141) (lf 16377544466470) (lf 207141) (lf 207141)))) (node (node (node (lf 43324037) (lf 217441) (lf 43324037) (lf 43324037)) (node (lf 85543) (lf 11840169990168) (lf 85543) (lf 85543)) (node (lf 15695472854148) (lf 29966229512) (lf 15695472854148) (lf 15695472854148)) (node (lf 33481411241) (lf 11428945218574) (lf 33481411241) (lf 33481411241))) (node (node (lf 10342375949) (lf 14178129583128) (lf 10342375949) (lf 10342375949)) (node (lf 6588484109) (lf 29724) (lf 6588484109) (lf 6588484109)) (node (lf 16385086166158) (lf 29973585956) (lf 16385086166158) (lf 16385086166158)) (node (lf 33484557013) (lf 12251945788436) (lf 33484557013) (lf 33484557013))) (node (node (lf 47000211) (lf 14044993460278) (lf 47000211) (lf 47000211)) (node (lf 16654588003474) (lf 14178781262888) (lf 16654588003474) (lf 16654588003474)) (node (lf 25473561) (lf 11014210853896) (lf 25473561) (lf 25473561)) (node (lf 100724832) (lf 16243071440956) (lf 100724832) (lf 100724832))) (node (node (lf 15481371) (lf 8737288508952592) (lf 15481371) (lf 15481371)) (node (lf 16255314473) (lf 8740316997789748) (lf 16255314473) (lf 16255314473)) (node (lf 54885) (lf 8313701114325004) (lf 54885) (lf 54885)) (node (lf 212277) (lf 12254897004586) (lf 212277) (lf 212277)))) (node (node (node (lf 39657095) (lf 209261) (lf 39657095) (lf 39657095)) (node (lf 7663276583) (lf 20419998744) (lf 7663276583) (lf 7663276583)) (node (lf 5912387943877872708) (lf 15348370793484) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 8812479994762410) (lf 19073622030) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 14041896524426) (lf 51147804) (lf 14041896524426) (lf 14041896524426)) (node (lf 25412586125) (lf 7259546749259806) (lf 25412586125) (lf 25412586125)) (node (lf 109267) (lf 28364533802) (lf 109267) (lf 109267)) (node (lf 65400563) (lf 16787446997012) (lf 65400563) (lf 65400563))) (node (node (lf 28628560517) (lf 28496930888) (lf 28628560517) (lf 28628560517)) (node (lf 15718443541) (lf 27692932136) (lf 15718443541) (lf 15718443541)) (node (lf 63059) (lf 13490527963144) (lf 63059) (lf 63059)) (node (lf 203021) (lf 8174478674646052) (lf 203021) (lf 203021))) (node (node (lf 10069198377856014) (lf 14038120566800) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8202775069) (lf 28501911606) (lf 8202775069) (lf 8202775069)) (node (lf 124579) (lf 6696319497816076) (lf 124579) (lf 124579)) (node (lf 219451) (lf 8175716430542890) (lf 219451) (lf 219451))))) (node (node (node (node (lf 69253) (lf 212301) (lf 16243057784880) (lf 69253)) (node (lf 15414813339792) (lf 11565283686424) (lf 15414813339792) (lf 15414813339792)) (node (lf 66944695) (lf 65073224) (lf 66944695) (lf 66944695)) (node (lf 64342725) (lf 12250870472716) (lf 64342725) (lf 64342725))) (node (node (lf 22720877189) (lf 217471) (lf 22720877189) (lf 22720877189)) (node (lf 31317117577) (lf 30104666136) (lf 31317117577) (lf 31317117577)) (node (lf 14649952781) (lf 15972886433806) (lf 14649952781) (lf 14649952781)) (node (lf 66969295) (lf 11703824700436) (lf 66969295) (lf 66969295))) (node (node (lf 14177456166022) (lf 26213912606) (lf 14177456166022) (lf 14177456166022)) (node (lf 16537127) (lf 7471615056047134) (lf 16537127) (lf 16537127)) (node (lf 61017) (lf 28371355696) (lf 61017) (lf 61017)) (node (lf 33484559065) (lf 22858985514) (lf 33484559065) (lf 33484559065))) (node (node (lf 48053911) (lf 65111672) (lf 48053911) (lf 48053911)) (node (lf 16792832788628) (lf 17065547173932) (lf 16792832788628) (lf 16792832788628)) (node (lf 113245) (lf 13487288901640) (lf 113245) (lf 113245)) (node (lf 218397) (lf 12941294336036) (lf 218397) (lf 218397)))) (node (node (node (lf 3412485) (lf 217431) (lf 16243326221368) (lf 3412485)) (node (lf 23264053893) (lf 8947708622027800) (lf 23264053893) (lf 23264053893)) (node (lf 100933) (lf 33341632596) (lf 100933) (lf 100933)) (node (lf 16267907625) (lf 8316449893414924) (lf 16267907625) (lf 16267907625))) (node (node (lf 40704651) (lf 42803216) (lf 40704651) (lf 40704651)) (node (lf 88621) (lf 14179318126620) (lf 88621) (lf 88621)) (node (lf 14919441995) (lf 28364587050) (lf 14919441995) (lf 14919441995)) (node (lf 64874163) (lf 6274245542300692) (lf 64874163) (lf 64874163))) (node (node (lf 19499129481) (lf 14591657289772) (lf 19499129481) (lf 19499129481)) (node (lf 7932765715) (lf 8741138678726686) (lf 7932765715) (lf 7932765715)) (node (lf 114327) (lf 16247776401468) (lf 114327) (lf 114327)) (node (lf 6885977045520137278) (lf 31717382192) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 21649238665) (lf 37763088) (lf 21649238665) (lf 21649238665)) (node (lf 13081309170838) (lf 7471618008837172) (lf 13081309170838) (lf 13081309170838)) (node (lf 114383) (lf 16373517950984) (lf 114383) (lf 114383)) (node (lf 214313) (lf 12941557526566) (lf 214313) (lf 214313)))) (node (node (node (lf 51714693) (lf 197987) (lf 51714693) (lf 51714693)) (node (lf 31052354215) (lf 8737564460603416) (lf 31052354215) (lf 31052354215)) (node (lf 20746823) (lf 29966245896) (lf 20746823) (lf 20746823)) (node (lf 29153899) (lf 16376747580430) (lf 29153899) (lf 29153899))) (node (node (lf 4830535838627795972) (lf 51195928) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 14642600461) (lf 17069842143260) (lf 14642600461) (lf 14642600461)) (node (lf 13040393805) (lf 15347303863334) (lf 13040393805) (lf 13040393805)) (node (lf 17075377129684) (lf 12939141607444) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 3898878469) (lf 15419383005238) (lf 3898878469) (lf 3898878469)) (node (lf 7664330261) (lf 14178781270056) (lf 7664330261) (lf 7664330261)) (node (lf 59093717) (lf 9776431897608) (lf 59093717) (lf 59093717)) (node (lf 203659) (lf 16798732839016) (lf 203659) (lf 203659))) (node (node (lf 21247108234) (lf 11839092578320) (lf 21247108234) (lf 21247108234)) (node (lf 10985778093516840) (lf 33333243956) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 6381115388755739682) (lf 21511561228) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 214327) (lf 13491852304426) (lf 214327) (lf 214327)))) (node (node (node (lf 52252295) (lf 200053) (lf 52252295) (lf 52252295)) (node (lf 14107824679) (lf 39875608) (lf 14107824679) (lf 14107824679)) (node (lf 104011) (lf 29967294476) (lf 104011) (lf 104011)) (node (lf 25028547090476) (lf 12251140482062) (lf 25028547090476) (lf 25028547090476))) (node (node (lf 4165213707) (lf 27431573532) (lf 4165213707) (lf 4165213707)) (node (lf 12942525941900) (lf 6415396690745374) (lf 12942525941900) (lf 12942525941900)) (node (lf 109141) (lf 14526160865322) (lf 109141) (lf 109141)) (node (lf 66973427) (lf 12254120535076) (lf 66973427) (lf 66973427))) (node (node (lf 14588969297028) (lf 34142485576) (lf 14588969297028) (lf 14588969297028)) (node (lf 15717386773) (lf 8952246255009832) (lf 15717386773) (lf 15717386773)) (node (lf 63003) (lf 11288260397064) (lf 63003) (lf 63003)) (node (lf 216337) (lf 12941289087012) (lf 216337) (lf 216337))) (node (node (lf 25677872783) (lf 37785616) (lf 25677872783) (lf 25677872783)) (node (lf 21723557161004) (lf 34139077686) (lf 21723557161004) (lf 21723557161004)) (node (lf 30724709) (lf 8314800625960972) (lf 30724709) (lf 30724709)) (node (lf 207165) (lf 8175853869497386) (lf 207165) (lf 207165))))) (node (node (node (node (lf 99973) (lf 216399) (lf 16244131530800) (lf 99973)) (node (lf 26147) (lf 20416313368) (lf 26147) (lf 26147)) (node (lf 50166433) (lf 28507678796) (lf 50166433) (lf 50166433)) (node (lf 29151847) (lf 13487825772556) (lf 29151847) (lf 29151847))) (node (node (lf 10464723799172) (lf 203137) (lf 10464723799172) (lf 10464723799172)) (node (lf 31182900360) (lf 21221620764) (lf 31182900360) (lf 31182900360)) (node (lf 31863445133) (lf 15346762271764) (lf 31863445133) (lf 31863445133)) (node (lf 62773993) (lf 13078214245396) (lf 62773993) (lf 62773993))) (node (node (lf 10876100109) (lf 15419376713758) (lf 10876100109) (lf 10876100109)) (node (lf 29120015) (lf 15414394385438) (lf 29120015) (lf 29120015)) (node (lf 36375) (lf 31733897264) (lf 36375) (lf 36375)) (node (lf 17144231350488) (lf 22858997802) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 7656975893) (lf 6062176698642448) (lf 7656975893) (lf 7656975893)) (node (lf 15986353703) (lf 8739766168229932) (lf 15986353703) (lf 15986353703)) (node (lf 24422989) (lf 13074970472456) (lf 24422989) (lf 24422989)) (node (lf 215327) (lf 8601226628356132) (lf 215327) (lf 215327)))) (node (node (node (lf 5511685) (lf 212315) (lf 32779575352) (lf 5511685)) (node (lf 24338844293) (lf 11565292081176) (lf 24338844293) (lf 24338844293)) (node (lf 5840188786643076100) (lf 34156379256) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 6489412817325690920) (lf 13487828928524) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 44899979) (lf 13421544225816) (lf 44899979) (lf 44899979)) (node (lf 14642600491) (lf 12531118139420) (lf 14642600491) (lf 14642600491)) (node (lf 6020121941324106766) (lf 41985616) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 16271059509) (lf 11702189970452) (lf 16271059509) (lf 16271059509))) (node (node (lf 11014615144584) (lf 13424772803636) (lf 11014615144584) (lf 11014615144584)) (node (lf 5516420680164066322) (lf 23129511976) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 8670640303869078) (lf 16386432490600) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 34290392767) (lf 12943194355762) (lf 34290392767) (lf 34290392767))) (node (node (lf 11015690987656) (lf 10877023566864) (lf 11015690987656) (lf 11015690987656)) (node (lf 16930540702870) (lf 47215668) (lf 16930540702870) (lf 16930540702870)) (node (lf 12391577405141072) (lf 6624438924614668) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 216367) (lf 6909078489036838) (lf 216367) (lf 216367)))) (node (node (node (lf 69127) (lf 204137) (lf 69127) (lf 69127)) (node (lf 15828072088710) (lf 7190001832978456) (lf 15828072088710) (lf 15828072088710)) (node (lf 10890808901) (lf 15343538936844) (lf 10890808901) (lf 10890808901)) (node (lf 65919723) (lf 6626088460504078) (lf 65919723) (lf 65919723))) (node (node (lf 27560057483) (lf 26216517660) (lf 27560057483) (lf 27560057483)) (node (lf 14645746189) (lf 55617564) (lf 14645746189) (lf 14645746189)) (node (lf 13040393745) (lf 15349719791654) (lf 13040393745) (lf 13040393745)) (node (lf 16868812368052) (lf 16787446984724) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 11422415381) (lf 42766394) (lf 11422415381) (lf 11422415381)) (node (lf 7126927893) (lf 17477328736296) (lf 7126927893) (lf 7126927893)) (node (lf 59093657) (lf 9776440286216) (lf 59093657) (lf 59093657)) (node (lf 208131) (lf 6626091413294116) (lf 208131) (lf 208131))) (node (node (lf 9998691925767188) (lf 6415944567515152) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8202774059) (lf 47739958) (lf 8202774059) (lf 8202774059)) (node (lf 117443) (lf 13490529011724) (lf 117443) (lf 117443)) (node (lf 202041) (lf 16378081337386) (lf 202041) (lf 202041)))) (node (node (node (lf 9808650761) (lf 209269) (lf 9808650761) (lf 9808650761)) (node (lf 14105727525) (lf 17062862819352) (lf 14105727525) (lf 14105727525)) (node (lf 5948486421909898250) (lf 15344344770574) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 31871310509) (lf 13075775778830) (lf 31871310509) (lf 31871310509))) (node (node (lf 20718095) (lf 30115938332) (lf 20718095) (lf 20718095)) (node (lf 8316454338906252) (lf 23126890526) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 6128983214411523092) (lf 15971283161130) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64868023) (lf 16239850215460) (lf 64868023) (lf 64868023))) (node (node (lf 77335) (lf 54085198) (lf 77335) (lf 77335)) (node (lf 32932981427) (lf 24204306476) (lf 32932981427) (lf 32932981427)) (node (lf 113355) (lf 11425699351560) (lf 113355) (lf 113355)) (node (lf 205077) (lf 16239836553252) (lf 205077) (lf 205077))) (node (node (lf 7824008820896910) (lf 27418204176) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 97855) (lf 53516346) (lf 97855) (lf 97855)) (node (lf 28625477) (lf 6626088192068620) (lf 28625477) (lf 28625477)) (node (lf 200005) (lf 8601227433662506) (lf 200005) (lf 200005))))) (node (node (node (node (lf 99975) (lf 212309) (lf 16791473516594) (lf 99975)) (node (lf 91811) (lf 6062590089247768) (lf 91811) (lf 91811)) (node (lf 49903776) (lf 34144844876) (lf 49903776) (lf 49903776)) (node (lf 64869095) (lf 16374054805516) (lf 64869095) (lf 64869095))) (node (node (lf 11565311005316) (lf 13421542128656) (lf 11565311005316) (lf 11565311005316)) (node (lf 28079659) (lf 12529507520540) (lf 28079659) (lf 28079659)) (node (lf 31867640461) (lf 15348372890644) (lf 31867640461) (lf 31867640461)) (node (lf 122092) (lf 11289871009812) (lf 122092) (lf 122092))) (node (node (lf 6581131785) (lf 13424769657896) (lf 6581131785) (lf 6581131785)) (node (lf 10633247847371814) (lf 17063668125726) (lf 10633247847371814) (lf 10633247847371814)) (node (lf 114393) (lf 28369254456) (lf 114393) (lf 114393)) (node (lf 33355323) (lf 16790411339818) (lf 33355323) (lf 33355323))) (node (node (lf 9855475836790792) (lf 20438855696) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 5588619561984085014) (lf 8739903607184428) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 59095757) (lf 6909074462504968) (lf 59095757) (lf 59095757)) (node (lf 198949) (lf 22294847526) (lf 198949) (lf 198949)))) (node (node (node (lf 18098693) (lf 207763) (lf 8317006091683900) (lf 18098693)) (node (lf 8034429471640226) (lf 22588444696) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 28642216581) (lf 15346490689544) (lf 28642216581) (lf 28642216581)) (node (lf 61197993) (lf 6273007786403854) (lf 61197993) (lf 61197993))) (node (node (lf 7118946179815563) (lf 21917365272) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 8199099917) (lf 17066889341980) (lf 8199099917) (lf 8199099917)) (node (lf 32132404879) (lf 14522669618212) (lf 32132404879) (lf 32132404879)) (node (lf 13096848483985460) (lf 19878928404) (lf 13096848483985460) (lf 13096848483985460))) (node (node (lf 21512919176) (lf 51210292) (lf 21512919176) (lf 21512919176)) (node (lf 12531150963858) (lf 8738116363905064) (lf 12531150963858) (lf 12531150963858)) (node (lf 31765077) (lf 5990982246471688) (lf 31765077) (lf 31765077)) (node (lf 17556546632894) (lf 31180509240) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 14864921996424) (lf 11564218339344) (lf 14864921996424) (lf 14864921996424)) (node (lf 7664849433) (lf 8739767241971764) (lf 7664849433) (lf 7664849433)) (node (lf 15491736383648) (lf 5991532539160588) (lf 15491736383648) (lf 15491736383648)) (node (lf 207153) (lf 8386822127777830) (lf 207153) (lf 207153)))) (node (node (node (lf 37556871) (lf 200045) (lf 37556871) (lf 37556871)) (node (lf 6587436581) (lf 24199063576) (lf 6587436581) (lf 6587436581)) (node (lf 10890807817) (lf 15346760174604) (lf 10890807817) (lf 10890807817)) (node (lf 62772939) (lf 11701384664078) (lf 62772939) (lf 62772939))) (node (node (lf 27560057477) (lf 26219669532) (lf 27560057477) (lf 27560057477)) (node (lf 23264578189) (lf 17488066179100) (lf 23264578189) (lf 23264578189)) (node (lf 13040390673) (lf 28364529706) (lf 13040390673) (lf 13040390673)) (node (lf 31780407) (lf 8316450967156756) (lf 31780407) (lf 31780407))) (node (node (lf 24333593235) (lf 30107549754) (lf 24333593235) (lf 24333593235)) (node (lf 8202250773) (lf 27424495656) (lf 8202250773) (lf 8202250773)) (node (lf 47691) (lf 10188757149704) (lf 47691) (lf 47691)) (node (lf 198921) (lf 11704337454116) (lf 198921) (lf 198921))) (node (node (lf 81439) (lf 12526291020816) (lf 81439) (lf 81439)) (node (lf 5660817894048289818) (lf 27428165686) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 118467) (lf 16789063919628) (lf 118467) (lf 118467)) (node (lf 210235) (lf 16240641863722) (lf 210235) (lf 210235)))) (node (node (node (lf 4758337232222555140) (lf 215971) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 7663276553) (lf 27420301336) (lf 7663276553) (lf 7663276553)) (node (lf 54367883) (lf 14522663851022) (lf 54367883) (lf 54367883)) (node (lf 31869737645) (lf 12938341545998) (lf 31869737645) (lf 31869737645))) (node (node (lf 21378702983) (lf 13422887981086) (lf 21378702983) (lf 21378702983)) (node (lf 12867087) (lf 7190002638284830) (lf 12867087) (lf 12867087)) (node (lf 32941386389) (lf 16795916888106) (lf 32941386389) (lf 32941386389)) (node (lf 16271594041) (lf 12254388970534) (lf 16271594041) (lf 16271594041))) (node (node (lf 14433815) (lf 55658068) (lf 14433815) (lf 14433815)) (node (lf 25414683285) (lf 7260510700989484) (lf 25414683285) (lf 25414683285)) (node (lf 128735) (lf 8174200038640648) (lf 128735) (lf 128735)) (node (lf 213273) (lf 6697284791723044) (lf 213273) (lf 213273))) (node (node (lf 42286745) (lf 27686640656) (lf 42286745) (lf 42286745)) (node (lf 16545311) (lf 58769466) (lf 16545311) (lf 16545311)) (node (lf 26511909) (lf 6626363069977612) (lf 26511909) (lf 26511909)) (node (lf 209221) (lf 25517649968) (lf 209221) (lf 209221)))))) (node (node (node (node (node (lf 5639) (lf 221513) (lf 13494268229680) (lf 5639)) (node (lf 30241272465) (lf 8953892301238288) (lf 30241272465) (lf 30241272465)) (node (lf 17062194719) (lf 54041672) (lf 17062194719) (lf 17062194719)) (node (lf 64346853) (lf 8315212942824460) (lf 64346853) (lf 64346853))) (node (node (lf 22720877191) (lf 211867) (lf 22720877191) (lf 22720877191)) (node (lf 22726658697) (lf 8740313239693336) (lf 22726658697) (lf 22726658697)) (node (lf 14651005509) (lf 14525079779342) (lf 14651005509) (lf 14651005509)) (node (lf 62772943) (lf 8598062579612686) (lf 62772943) (lf 62772943))) (node (node (lf 14175577117830) (lf 13424767036446) (lf 14175577117830) (lf 14175577117830)) (node (lf 16540175) (lf 8949221255833630) (lf 16540175) (lf 16540175)) (node (lf 8599858840176788) (lf 28369254448) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 31765049) (lf 16377557605414) (lf 31765049) (lf 31765049))) (node (node (lf 41758355) (lf 65073187) (lf 41758355) (lf 41758355)) (node (lf 16792832795812) (lf 45118508) (lf 16792832795812) (lf 16792832795812)) (node (lf 104091) (lf 18268315656) (lf 104091) (lf 104091)) (node (lf 212253) (lf 16239836557348) (lf 212253) (lf 212253)))) (node (node (node (lf 99987) (lf 210263) (lf 16380497262648) (lf 99987)) (node (lf 5263726380768838660) (lf 7258858749180952) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 101059) (lf 34145369166) (lf 101059) (lf 101059)) (node (lf 64868007) (lf 6909074999375884) (lf 64868007) (lf 64868007))) (node (node (lf 19667467) (lf 21915268112) (lf 19667467) (lf 19667467)) (node (lf 16103487915146) (lf 12530044393500) (lf 16103487915146) (lf 16103487915146)) (node (lf 8318657665534092) (lf 16797521733652) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 64875251) (lf 8314801699702804) (lf 64875251) (lf 64875251))) (node (node (lf 9575653213215756) (lf 51204136) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 20897309151248) (lf 8739901728136222) (lf 20897309151248) (lf 20897309151248)) (node (lf 108183) (lf 32002333752) (lf 108183) (lf 108183)) (node (lf 130687) (lf 26348652592) (lf 130687) (lf 130687))) (node (node (lf 21649239701) (lf 19342571536) (lf 21649239701) (lf 21649239701)) (node (lf 24608853655) (lf 30109909036) (lf 24608853655) (lf 24608853655)) (node (lf 65119) (lf 13487292057608) (lf 65119) (lf 65119)) (node (lf 208165) (lf 12254361707558) (lf 208165) (lf 208165)))) (node (node (node (lf 51712645) (lf 218465) (lf 51712645) (lf 51712645)) (node (lf 14438951) (lf 7259820821862424) (lf 14438951) (lf 14438951)) (node (lf 15696546595972) (lf 29966233608) (lf 15696546595972) (lf 15696546595972)) (node (lf 65393321) (lf 11703823127566) (lf 65393321) (lf 65393321))) (node (node (lf 10346570253) (lf 14594741413912) (lf 10346570253) (lf 10346570253)) (node (lf 14642600485) (lf 34124362780) (lf 14642600485) (lf 14642600485)) (node (lf 16385086164110) (lf 15972892200996) (lf 16385086164110) (lf 16385086164110)) (node (lf 33484556981) (lf 6697282644239380) (lf 33484556981) (lf 33484556981))) (node (node (lf 76309) (lf 14592999467062) (lf 76309) (lf 76309)) (node (lf 92725) (lf 15415736562728) (lf 92725) (lf 92725)) (node (lf 31765065) (lf 5780013451320328) (lf 31765065) (lf 31765065)) (node (lf 199555) (lf 16380510395452) (lf 199555) (lf 199555))) (node (node (lf 15482395) (lf 22586347536) (lf 15482395) (lf 15482395)) (node (lf 16255314457) (lf 28501387316) (lf 16255314457) (lf 16255314457)) (node (lf 54887) (lf 11291505739788) (lf 54887) (lf 54887)) (node (lf 219445) (lf 22831718442) (lf 219445) (lf 219445)))) (node (node (node (lf 43851399) (lf 205711) (lf 43851399) (lf 43851399)) (node (lf 6587436553) (lf 14039194301464) (lf 6587436553) (lf 6587436553)) (node (lf 5911824443228325896) (lf 29967282188) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 121453) (lf 12938336296974) (lf 121453) (lf 121453))) (node (node (lf 14041895736452) (lf 42766364) (lf 14041895736452) (lf 14041895736452)) (node (lf 31859235493) (lf 7892865451577374) (lf 31859235493) (lf 31859235493)) (node (lf 108227) (lf 29975146538) (lf 108227) (lf 108227)) (node (lf 66974455) (lf 11429486808100) (lf 66974455) (lf 66974455))) (node (node (lf 28635902613) (lf 28505319496) (lf 28635902613) (lf 28635902613)) (node (lf 8201194005) (lf 8951009304419368) (lf 8201194005) (lf 8201194005)) (node (lf 42523) (lf 21510529032) (lf 42523) (lf 42523)) (node (lf 206093) (lf 8315216164049956) (lf 206093) (lf 206093))) (node (node (lf 5155429569463331854) (lf 14175560044560) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8202770973) (lf 8741141899952182) (lf 8202770973) (lf 8202770973)) (node (lf 8530729332999330) (lf 6907425731921932) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 198973) (lf 8316453919946794) (lf 198973) (lf 198973))))) (node (node (node (node (lf 71301) (lf 216397) (lf 16380497262640) (lf 71301)) (node (lf 18979) (lf 11840162641944) (lf 18979) (lf 18979)) (node (lf 66944671) (lf 17488066179144) (lf 66944671) (lf 66944671)) (node (lf 64342693) (lf 18805186572) (lf 64342693) (lf 64342693))) (node (node (lf 22722974341) (lf 219519) (lf 22722974341) (lf 22722974341)) (node (lf 22726396040) (lf 33325903896) (lf 22726396040) (lf 22726396040)) (node (lf 5984586550283113540) (lf 16247764342798) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 34288293583) (lf 21513658388) (lf 34288293583) (lf 34288293583))) (node (node (lf 74257) (lf 14044987168798) (lf 74257) (lf 74257)) (node (lf 11292175) (lf 24469072926) (lf 11292175) (lf 11292175)) (node (lf 45591) (lf 29981968432) (lf 45591) (lf 45591)) (node (lf 17144231350488) (lf 12942120613930) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 48049799) (lf 66668158) (lf 48049799) (lf 48049799)) (node (lf 93751) (lf 45125676) (lf 93751) (lf 93751)) (node (lf 25475669) (lf 18274607112) (lf 25475669) (lf 25475669)) (node (lf 220445) (lf 8175715625236516) (lf 220445) (lf 220445)))) (node (node (node (lf 5509637) (lf 218455) (lf 16793084132408) (lf 5509637)) (node (lf 30781297317) (lf 6344752262828056) (lf 30781297317) (lf 30781297317)) (node (lf 11428729413) (lf 34146942036) (lf 11428729413) (lf 11428729413)) (node (lf 12674634408839240) (lf 8386818638116876) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 44898955) (lf 51191824) (lf 44898955) (lf 44898955)) (node (lf 6588487205) (lf 17065547159580) (lf 6588487205) (lf 6588487205)) (node (lf 10892383759) (lf 29975199786) (lf 10892383759) (lf 10892383759)) (node (lf 65922739) (lf 6626089265810452) (lf 65922739) (lf 65922739))) (node (node (lf 21647138445) (lf 14594746656812) (lf 21647138445) (lf 21647138445)) (node (lf 7933290003) (lf 30106239006) (lf 7933290003) (lf 7933290003)) (node (lf 126663) (lf 16795921606716) (lf 126663) (lf 126663)) (node (lf 34291445487) (lf 31985818672) (lf 34291445487) (lf 34291445487))) (node (node (lf 29167530645) (lf 5921851526102032) (lf 29167530645) (lf 29167530645)) (node (lf 16930540709030) (lf 7893830477048884) (lf 16930540709030) (lf 16930540709030)) (node (lf 130783) (lf 16785836384264) (lf 130783) (lf 130783)) (node (lf 197931) (lf 13078997004326) (lf 197931) (lf 197931)))) (node (node (node (lf 43330181) (lf 207203) (lf 43330181) (lf 43330181)) (node (lf 31048683143) (lf 23125317656) (lf 31048683143) (lf 31048683143)) (node (lf 60661447) (lf 15972884860936) (lf 60661447) (lf 60661447)) (node (lf 28628523) (lf 6625951021549582) (lf 28628523) (lf 28628523))) (node (node (lf 4830535840238408708) (lf 17480959458328) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 8199096845) (lf 53516316) (lf 8199096845) (lf 8199096845)) (node (lf 10892384785) (lf 29974093862) (lf 10892384785) (lf 10892384785)) (node (lf 17075377129652) (lf 13076581085204) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 7121154581) (lf 47793718) (lf 7121154581) (lf 7121154581)) (node (lf 15718443571) (lf 15415736569896) (lf 15718443571) (lf 15718443571)) (node (lf 65385173) (lf 6272594664233992) (lf 65385173) (lf 65385173)) (node (lf 205711) (lf 5992772710976548) (lf 205711) (lf 205711))) (node (node (lf 8194894349) (lf 7259819748120592) (lf 8194894349) (lf 8194894349)) (node (lf 10985778093516824) (lf 34138553396) (lf 10985778093516824) (lf 10985778093516824)) (node (lf 118501) (lf 12253578421260) (lf 118501) (lf 118501)) (node (lf 219447) (lf 22838009898) (lf 219447) (lf 219447)))) (node (node (node (lf 70153) (lf 202101) (lf 70153) (lf 70153)) (node (lf 14103629321) (lf 17475181245464) (lf 14103629321) (lf 14103629321)) (node (lf 20748875) (lf 15972885909516) (lf 20748875) (lf 20748875)) (node (lf 25028545517612) (lf 6626913094231054) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 4165213703) (lf 27691621404) (lf 4165213703) (lf 4165213703)) (node (lf 16243074880676) (lf 11840971626526) (lf 16243074880676) (lf 16243074880676)) (node (lf 15725791765) (lf 15350794586154) (lf 15725791765) (lf 15725791765)) (node (lf 64874167) (lf 22053679140) (lf 64874167) (lf 64874167))) (node (node (lf 14592728181394) (lf 14595960645708) (lf 14592728181394) (lf 14592728181394)) (node (lf 5552520258781471764) (lf 33330098216) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 6237280849675981850) (lf 6625950216243208) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 220433) (lf 13078728564772) (lf 220433) (lf 220433))) (node (node (lf 25677344399) (lf 17474107510800) (lf 25677344399) (lf 25677344399)) (node (lf 21723555584028) (lf 33317490746) (lf 21723555584028) (lf 21723555584028)) (node (lf 27576901) (lf 8596275604768780) (lf 27576901) (lf 27576901)) (node (lf 209815) (lf 8316591358901290) (lf 209815) (lf 209815))))) (node (node (node (node (lf 71303) (lf 221519) (lf 16799258171440) (lf 71303)) (node (lf 84643) (lf 20419983384) (lf 84643) (lf 84643)) (node (lf 49903776) (lf 30118297676) (lf 49903776) (lf 49903776)) (node (lf 27577895) (lf 18811478028) (lf 27577895) (lf 27577895))) (node (node (lf 11564235426948) (lf 13420736819216) (lf 11564235426948) (lf 11564235426948)) (node (lf 31182899336) (lf 41434140) (lf 31182899336) (lf 31182899336)) (node (lf 31867640517) (lf 14522665423892) (lf 31867640517) (lf 31867640517)) (node (lf 62511336) (lf 13490531108884) (lf 62511336) (lf 62511336))) (node (node (lf 6581132809) (lf 42810398) (lf 6581132809) (lf 6581132809)) (node (lf 29130279) (lf 17063668118558) (lf 29130279) (lf 29130279)) (node (lf 60951) (lf 32002333744) (lf 60951) (lf 60951)) (node (lf 33484820696) (lf 15965777612842) (lf 33484820696) (lf 33484820696))) (node (node (lf 7656975881) (lf 10464703033360) (lf 7656975881) (lf 7656975881)) (node (lf 5586648824694721558) (lf 27425544236) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 24422941) (lf 18274611208) (lf 24422941) (lf 24422941)) (node (lf 217375) (lf 11704603792422) (lf 217375) (lf 217375)))) (node (node (node (lf 9705989) (lf 215387) (lf 16248963387448) (lf 9705989)) (node (lf 30783396517) (lf 7189177199251480) (lf 30783396517) (lf 30783396517)) (node (lf 5840189336398889988) (lf 28364553770) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 12674634408824872) (lf 8316999649232908) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 53288587) (lf 13422886408216) (lf 53288587) (lf 53288587)) (node (lf 8199099941) (lf 17066620905500) (lf 8199099941) (lf 8199099941)) (node (lf 6020685853485732878) (lf 31197053032) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 13096848487663668) (lf 6696732888421396) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 19498866824) (lf 26219679796) (lf 19498866824) (lf 19498866824)) (node (lf 24609384083) (lf 12392073291816) (lf 24609384083) (lf 24609384083)) (node (lf 111193) (lf 16799286225004) (lf 111193) (lf 111193)) (node (lf 17557085609182) (lf 13080633310258) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 7610840062175368) (lf 8736601314180112) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 7664855593) (lf 15417347182644) (lf 7664855593) (lf 7664855593)) (node (lf 30257033889) (lf 9776977157132) (lf 30257033889) (lf 30257033889)) (node (lf 201009) (lf 12941562771494) (lf 201009) (lf 201009)))) (node (node (node (lf 3936775) (lf 207209) (lf 3936775) (lf 3936775)) (node (lf 8104935117636742) (lf 7471476811786264) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 14112034373) (lf 15344344246284) (lf 14112034373) (lf 14112034373)) (node (lf 62248651) (lf 6696457205206030) (lf 62248651) (lf 62248651))) (node (node (lf 23257750149) (lf 23128201244) (lf 23257750149) (lf 23257750149)) (node (lf 5408123594653062156) (lf 17072526508060) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 13040392777) (lf 15349988228134) (lf 13040392777) (lf 13040392777)) (node (lf 17075373451444) (lf 6909076073117716) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 4973805503337735172) (lf 27423184954) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 15717393957) (lf 7262021992618024) (lf 15717393957) (lf 15717393957)) (node (lf 65385113) (lf 10188750858248) (lf 65385113) (lf 65385113)) (node (lf 209815) (lf 11429465836580) (lf 209815) (lf 209815))) (node (node (lf 9998691925767180) (lf 12388852066320) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 5658706694147429402) (lf 14592978751542) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 117411) (lf 21511577612) (lf 117411) (lf 117411)) (node (lf 205113) (lf 16790399770666) (lf 205113) (lf 205113)))) (node (node (node (lf 9808654857) (lf 203659) (lf 9808654857) (lf 9808654857)) (node (lf 7661177353) (lf 39882776) (lf 7661177353) (lf 7661177353)) (node (lf 54368971) (lf 29972569102) (lf 54368971) (lf 54368971)) (node (lf 62245581) (lf 19079917582) (lf 62245581) (lf 62245581))) (node (node (lf 20725263) (lf 83484) (lf 20725263) (lf 20725263)) (node (lf 16243074877580) (lf 8948671500015646) (lf 16243074877580) (lf 16243074877580)) (node (lf 32941388501) (lf 16246161070122) (lf 32941388501) (lf 32941388501)) (node (lf 8953906156129462) (lf 16377289169956) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 8139287) (lf 54101582) (lf 8139287) (lf 8139287)) (node (lf 24340417173) (lf 12530045447212) (lf 24340417173) (lf 24340417173)) (node (lf 128733) (lf 6626087655197704) (lf 128733) (lf 128733)) (node (lf 206101) (lf 16377276031012) (lf 206101) (lf 206101))) (node (node (lf 7824008820894862) (lf 8950868644239376) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 16545335) (lf 54041658) (lf 16545335) (lf 16545335)) (node (lf 28625445) (lf 11701114131468) (lf 28625445) (lf 28625445)) (node (lf 202053) (lf 23905461296) (lf 202053) (lf 202053))))) (node (node (node (node (lf 75403) (lf 214357) (lf 13494268229688) (lf 75403)) (node (lf 84517) (lf 6344065068055576) (lf 84517) (lf 84517)) (node (lf 97440) (lf 28508203086) (lf 97440) (lf 97440)) (node (lf 61198023) (lf 16786373238796) (lf 61198023) (lf 61198023))) (node (node (lf 71179) (lf 13422884311056) (lf 71179) (lf 71179)) (node (lf 5372024290913567754) (lf 14591099686940) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 16247378252996) (lf 29969379348) (lf 16247378252996) (lf 16247378252996)) (node (lf 122088) (lf 6274108103346196) (lf 122088) (lf 122088))) (node (node (lf 10876099081) (lf 26216534056) (lf 10876099081) (lf 10876099081)) (node (lf 10633247847371790) (lf 41455646) (lf 10633247847371790) (lf 10633247847371790)) (node (lf 111303) (lf 29979867192) (lf 111303) (lf 111303)) (node (lf 32302651) (lf 23932724272) (lf 32302651) (lf 32302651))) (node (node (lf 9857674860046344) (lf 8947295231422480) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 5588619561848556566) (lf 27693980716) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 58043085) (lf 12937536239624) (lf 58043085) (lf 58043085)) (node (lf 199973) (lf 12941557522470) (lf 199973) (lf 199973)))) (node (node (node (lf 18106885) (lf 211297) (lf 15968178839612) (lf 18106885)) (node (lf 8033879178167428) (lf 6345027140737048) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 30791797381) (lf 15346759126024) (lf 30791797381) (lf 30791797381)) (node (lf 33481412265) (lf 6624851509913614) (lf 33481412265) (lf 33481412265))) (node (node (lf 72205) (lf 21917372440) (lf 72205) (lf 72205)) (node (lf 14645746219) (lf 47737884) (lf 14645746219) (lf 14645746219)) (node (lf 32132402831) (lf 15347303339044) (lf 32132402831) (lf 32132402831)) (node (lf 33484564181) (lf 12939141603348) (lf 33484564181) (lf 33484564181))) (node (node (lf 13380115) (lf 17480966798388) (lf 13380115) (lf 13380115)) (node (lf 16654588274338) (lf 24203257896) (lf 16654588274338) (lf 16654588274338)) (node (lf 23374361) (lf 9638992943112) (lf 23374361) (lf 23374361)) (node (lf 8989227831901374) (lf 31985818680) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 14864921995400) (lf 7189176125509648) (lf 14864921995400) (lf 14864921995400)) (node (lf 16255315497) (lf 27427641396) (lf 16255315497) (lf 16255315497)) (node (lf 30257297568) (lf 10189285632012) (lf 30257297568) (lf 30257297568)) (node (lf 197939) (lf 8597928361883686) (lf 197939) (lf 197939)))) (node (node (node (lf 39654023) (lf 203117) (lf 39654023) (lf 39654023)) (node (lf 7661178405) (lf 12527361092632) (lf 7661178405) (lf 7661178405)) (node (lf 11964549641) (lf 14522663326732) (lf 11964549641) (lf 11964549641)) (node (lf 62772907) (lf 6626363338413070) (lf 62772907) (lf 62772907))) (node (node (lf 11839114384516) (lf 24470383644) (lf 11839114384516) (lf 11839114384516)) (node (lf 31855040165) (lf 66649116) (lf 31855040165) (lf 31855040165)) (node (lf 11827525788405776) (lf 29975142442) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 31254071) (lf 8597925945964564) (lf 31254071) (lf 31254071))) (node (node (lf 28628560531) (lf 83514) (lf 28628560531) (lf 28628560531)) (node (lf 15719494197) (lf 7473265665678376) (lf 15719494197) (lf 15719494197)) (node (lf 63069) (lf 11703821554696) (lf 63069) (lf 63069)) (node (lf 206089) (lf 6626366291203108) (lf 206089) (lf 206089))) (node (node (lf 10069194215795726) (lf 24465402896) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 5660817893911712794) (lf 7473267544726582) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 124651) (lf 5992632050796556) (lf 124651) (lf 124651)) (node (lf 212283) (lf 16378081341482) (lf 212283) (lf 212283)))) (node (node (node (lf 4758337233296296964) (lf 199555) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14107828777) (lf 8950869717981208) (lf 14107828777) (lf 14107828777)) (node (lf 8247326714725514) (lf 15347297571854) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16317982808236) (lf 8175712672446478) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 27821153927) (lf 11841668929566) (lf 27821153927) (lf 27821153927)) (node (lf 29123115) (lf 7471477617092638) (lf 29123115) (lf 29123115)) (node (lf 32939281045) (lf 16797527500842) (lf 32939281045) (lf 32939281045)) (node (lf 31779433) (lf 22322114598) (lf 31779433) (lf 31779433))) (node (node (lf 40185491) (lf 55617603) (lf 40185491) (lf 40185491)) (node (lf 32932981413) (lf 7471616935095340) (lf 32932981413) (lf 32932981413)) (node (lf 108235) (lf 11700577260552) (lf 108235) (lf 108235)) (node (lf 214297) (lf 8597240898675748) (lf 214297) (lf 214297))) (node (node (lf 42286737) (lf 28491950096) (lf 42286737) (lf 42286737)) (node (lf 33324603) (lf 65073210) (lf 33324603) (lf 33324603)) (node (lf 62247653) (lf 6696731814679564) (lf 62247653) (lf 62247653)) (node (lf 211273) (lf 21000240) (lf 211273) (lf 211273)))))) (node (node (node (node (node (lf 9735) (lf 209227) (lf 25253935152) (lf 9735)) (node (lf 59064985) (lf 34129116176) (lf 59064985) (lf 59064985)) (node (lf 33324575) (lf 55617608) (lf 33324575) (lf 33324575)) (node (lf 62245573) (lf 8385581687526412) (lf 62245573) (lf 62245573))) (node (node (lf 22722974343) (lf 213375) (lf 22722974343) (lf 22722974343)) (node (lf 31317118629) (lf 28494047256) (lf 31317118629) (lf 31317118629)) (node (lf 10891856397) (lf 15349713500174) (lf 10891856397) (lf 10891856397)) (node (lf 66969319) (lf 8600948797657102) (lf 66969319) (lf 66969319))) (node (node (lf 14177456430730) (lf 21918938142) (lf 14177456430730) (lf 14177456430730)) (node (lf 29130289) (lf 12528166399006) (lf 29130289) (lf 29130289)) (node (lf 8600133718083732) (lf 29979867184) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 6777679273082794040) (lf 22858981418) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 48049811) (lf 65095288) (lf 48049811) (lf 48049811)) (node (lf 16792832795796) (lf 14041878663212) (lf 16792832795796) (lf 16792832795796)) (node (lf 128667) (lf 12937530990600) (lf 128667) (lf 128667)) (node (lf 215325) (lf 16789594468388) (lf 215325) (lf 215325)))) (node (node (node (lf 6836920372497540) (lf 213335) (lf 16792815695928) (lf 6836920372497540)) (node (lf 5263726381305709572) (lf 8736602387921944) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 102083) (lf 8741145926484052) (lf 102083) (lf 102083)) (node (lf 60657319) (lf 12938073110540) (lf 60657319) (lf 60657319))) (node (node (lf 19682827) (lf 26210242576) (lf 19682827) (lf 19682827)) (node (lf 16103487915146) (lf 23104346140) (lf 16103487915146) (lf 16103487915146)) (node (lf 16247378249868) (lf 29973626916) (lf 16247378249868) (lf 16247378249868)) (node (lf 65923827) (lf 8596276678510612) (lf 65923827) (lf 65923827))) (node (node (lf 9575653213215752) (lf 17480963652648) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 91699) (lf 27690310686) (lf 91699) (lf 91699)) (node (lf 114375) (lf 14526165583932) (lf 114375) (lf 114375)) (node (lf 33353327) (lf 41984048) (lf 33353327) (lf 33353327))) (node (node (lf 20574972553) (lf 14175560022032) (lf 20574972553) (lf 20574972553)) (node (lf 25683644055) (lf 33331146796) (lf 25683644055) (lf 25683644055)) (node (lf 48671) (lf 15961199517704) (lf 48671) (lf 48671)) (node (lf 197927) (lf 6626916315456550) (lf 197927) (lf 197927)))) (node (node (node (lf 39131781) (lf 220075) (lf 39131781) (lf 39131781)) (node (lf 5299825683971458054) (lf 7470927055968280) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8036632797480068) (lf 15349711927304) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 17073763371176) (lf 21512085518) (lf 17073763371176) (lf 17073763371176))) (node (node (lf 10346576397) (lf 15419375140888) (lf 10346576397) (lf 10346576397)) (node (lf 8200149517) (lf 33317490716) (lf 8200149517) (lf 8200149517)) (node (lf 8389164117101710) (lf 16385209064484) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 33484548789) (lf 12251952079892) (lf 33484548789) (lf 33484548789))) (node (node (lf 3898878483) (lf 14594749278262) (lf 3898878483) (lf 3898878483)) (node (lf 8202250803) (lf 44069928) (lf 8202250803) (lf 8202250803)) (node (lf 23368217) (lf 5850382196022280) (lf 23368217) (lf 23368217)) (node (lf 201607) (lf 16380778830910) (lf 201607) (lf 201607))) (node (node (lf 41760403) (lf 8948394743058448) (lf 41760403) (lf 41760403)) (node (lf 16255308313) (lf 8741141631516724) (lf 16255308313) (lf 16255308313)) (node (lf 58983) (lf 11428944694284) (lf 58983) (lf 58983)) (node (lf 210231) (lf 12942094393386) (lf 210231) (lf 210231)))) (node (node (node (lf 52240007) (lf 218023) (lf 52240007) (lf 52240007)) (node (lf 14105727527) (lf 14176633779224) (lf 14105727527) (lf 14105727527)) (node (lf 5912387943877872648) (lf 15349712975884) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 25028547102764) (lf 19079913486) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 14041896524420) (lf 51154972) (lf 14041896524420) (lf 14041896524420)) (node (lf 31855037069) (lf 22590017566) (lf 31855037069) (lf 31855037069)) (node (lf 124627) (lf 14525087119402) (lf 124627) (lf 124627)) (node (lf 65400551) (lf 11704364717092) (lf 65400551) (lf 65400551))) (node (node (lf 28635900549) (lf 83528) (lf 28635900549) (lf 28635900549)) (node (lf 15719492133) (lf 28498241576) (lf 15719492133) (lf 15719492133)) (node (lf 63051) (lf 5851894024521736) (lf 63051) (lf 63051)) (node (lf 211217) (lf 8596691142857764) (lf 211217) (lf 211217))) (node (node (lf 21650812559) (lf 15412515344400) (lf 21650812559) (lf 21650812559)) (node (lf 8201198109) (lf 30112530486) (lf 8201198109) (lf 8201198109)) (node (lf 117349) (lf 11288805656588) (lf 117349) (lf 117349)) (node (lf 199997) (lf 8386822664648746) (lf 199997) (lf 199997))))) (node (node (node (node (lf 75397) (lf 210255) (lf 16792815695920) (lf 75397)) (node (lf 20003) (lf 12389920552984) (lf 20003) (lf 20003)) (node (lf 34275683999) (lf 66649160) (lf 34275683999) (lf 34275683999)) (node (lf 60132005) (lf 12938067861516) (lf 60132005) (lf 60132005))) (node (node (lf 22722978441) (lf 221567) (lf 22722978441) (lf 22722978441)) (node (lf 31182900388) (lf 34131213336) (lf 31182900388) (lf 31182900388)) (node (lf 5984022775292528652) (lf 16385203297294) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 34288291535) (lf 12253580518420) (lf 34288291535) (lf 34288291535))) (node (node (lf 2285640201) (lf 14178131155998) (lf 2285640201) (lf 2285640201)) (node (lf 29120039) (lf 8949358694788126) (lf 29120039) (lf 29120039)) (node (lf 42567) (lf 58499120) (lf 42567) (lf 42567)) (node (lf 33484826856) (lf 13079559568426) (lf 33484826856) (lf 33484826856))) (node (node (lf 6414433838244998) (lf 66684542) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 7664854567) (lf 7473128763594796) (lf 7664854567) (lf 7664854567)) (node (lf 25475661) (lf 12250341467144) (lf 25475661) (lf 25475661)) (node (lf 210207) (lf 8316453114640420) (lf 210207) (lf 210207)))) (node (node (node (lf 9703941) (lf 221527) (lf 15969252575288) (lf 9703941)) (node (lf 24337795717) (lf 6415121007530008) (lf 24337795717) (lf 24337795717)) (node (lf 13578310213) (lf 33344778336) (lf 13578310213) (lf 13578310213)) (node (lf 12674634408839208) (lf 8597924872222732) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 53287563) (lf 26212317208) (lf 53287563) (lf 53287563)) (node (lf 8200149547) (lf 45111324) (lf 8200149547) (lf 8200149547)) (node (lf 14919441935) (lf 58540080) (lf 14919441935) (lf 14919441935)) (node (lf 8813030826419378) (lf 11702187873300) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 21647138441) (lf 45172268) (lf 21647138441) (lf 21647138441)) (node (lf 5514450355327091730) (lf 33327476766) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 102039) (lf 16247778498628) (lf 102039) (lf 102039)) (node (lf 34291445439) (lf 32791128112) (lf 34291445439) (lf 34291445439))) (node (node (lf 29165431433) (lf 6344063994313744) (lf 29165431433) (lf 29165431433)) (node (lf 16930540709014) (lf 24474840116) (lf 16930540709014) (lf 16930540709014)) (node (lf 114335) (lf 11014211902476) (lf 114335) (lf 114335)) (node (lf 203051) (lf 22301143078) (lf 203051) (lf 203051)))) (node (node (node (lf 51718789) (lf 201065) (lf 51718789) (lf 51718789)) (node (lf 12529537205382) (lf 6415945641256984) (lf 12529537205382) (lf 12529537205382)) (node (lf 54365831) (lf 16247762769928) (lf 54365831) (lf 54365831)) (node (lf 28087851) (lf 11426504657934) (lf 28087851) (lf 28087851))) (node (node (lf 23257750155) (lf 26213891100) (lf 23257750155) (lf 23257750155)) (node (lf 14645746213) (lf 17070110579740) (lf 14645746213) (lf 14645746213)) (node (lf 13040393801) (lf 29974097958) (lf 13040393801) (lf 13040393801)) (node (lf 17075377121460) (lf 19885223956) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 11416121877) (lf 51211318) (lf 11416121877) (lf 11416121877)) (node (lf 8201201173) (lf 17065010303016) (lf 8201201173) (lf 8201201173)) (node (lf 56994457) (lf 9776433994760) (lf 56994457) (lf 56994457)) (node (lf 206083) (lf 11429457447972) (lf 206083) (lf 206083))) (node (node (lf 9996488740972556) (lf 8737563386861584) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 5624718383880622104) (lf 24446530614) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 120549) (lf 21511565324) (lf 120549) (lf 120549)) (node (lf 198969) (lf 15965762904106) (lf 198969) (lf 198969)))) (node (node (node (lf 5509489161) (lf 205173) (lf 5509489161) (lf 5509489161)) (node (lf 7663276581) (lf 14588952219672) (lf 7663276581) (lf 7663276581)) (node (lf 28089931) (lf 16385202773004) (lf 28089931) (lf 28089931)) (node (lf 62248653) (lf 8386131711779854) (lf 62248653) (lf 62248653))) (node (node (lf 8135183) (lf 28496930844) (lf 8135183) (lf 8135183)) (node (lf 16241060825228) (lf 7259821627168798) (lf 16241060825228) (lf 16241060825228)) (node (lf 6128983214411523140) (lf 28364546090) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66973415) (lf 12941315307556) (lf 66973415) (lf 66973415))) (node (node (lf 14592727393412) (lf 53560908) (lf 14592727393412) (lf 14592727393412)) (node (lf 25414690469) (lf 34135407656) (lf 25414690469) (lf 25414690469)) (node (lf 114397) (lf 8174062599686152) (lf 114397) (lf 114397)) (node (lf 198933) (lf 22032703524) (lf 198933) (lf 198933))) (node (node (lf 7821947101064334) (lf 7895337473710096) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 49638061) (lf 36922) (lf 49638061) (lf 49638061)) (node (lf 27576869) (lf 5992769489751052) (lf 27576869) (lf 27576869)) (node (lf 222127) (lf 8386960103603242) (lf 222127) (lf 222127))))) (node (node (node (node (lf 75399) (lf 206161) (lf 13080607617074) (lf 75399)) (node (lf 85667) (lf 17062862796824) (lf 85667) (lf 85667)) (node (lf 97468) (lf 33339535436) (lf 97468) (lf 97468)) (node (lf 29150759) (lf 15961736372236) (lf 29150759) (lf 29150759))) (node (node (lf 11565309168772) (lf 21915252752) (lf 11565309168772) (lf 11565309168772)) (node (lf 87595) (lf 17475986537500) (lf 87595) (lf 87595)) (node (lf 29715958413) (lf 15347299144724) (lf 29715958413) (lf 29715958413)) (node (lf 62511336) (lf 21513674772) (lf 62511336) (lf 62511336))) (node (node (lf 10876100105) (lf 51199006) (lf 10876100105) (lf 10876100105)) (node (lf 29117967) (lf 41448478) (lf 29117967) (lf 29117967)) (node (lf 6165082517612825622) (lf 32807643184) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33484296408) (lf 16240655521834) (lf 33484296408) (lf 33484296408))) (node (node (lf 7656974857) (lf 10464706703376) (lf 7656974857) (lf 7656974857)) (node (lf 5588619561984091174) (lf 8950872402335788) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 24418845) (lf 15961199505416) (lf 24418845) (lf 24418845)) (node (lf 218399) (lf 11704605889574) (lf 218399) (lf 218399)))) (node (node (node (lf 18094597) (lf 218459) (lf 13494271379516) (lf 18094597)) (node (lf 30781295237) (lf 7470652178059288) (lf 30781295237) (lf 30781295237)) (node (lf 5840189336935760900) (lf 15343269451784) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 12674634408300584) (lf 16236615344140) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 44906123) (lf 13424497027096) (lf 44906123) (lf 44906123)) (node (lf 6051088909) (lf 47212572) (lf 6051088909) (lf 6051088909)) (node (lf 6020685853485730830) (lf 32002359406) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 6705586425683814452) (lf 8315214016566292) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 21512920204) (lf 14594748753972) (lf 21512920204) (lf 21512920204)) (node (lf 32662973107) (lf 7471478959269928) (lf 32662973107) (lf 32662973107)) (node (lf 25473621) (lf 5005819820644360) (lf 25473621) (lf 25473621)) (node (lf 17557085600958) (lf 16379168218162) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 14864921996436) (lf 21244165136) (lf 14864921996436) (lf 14864921996436)) (node (lf 7664855577) (lf 47222836) (lf 7664855577) (lf 7664855577)) (node (lf 30257297624) (lf 11015017211916) (lf 30257297624) (lf 30257297624)) (node (lf 203057) (lf 8175715893671974) (lf 203057) (lf 203057)))) (node (node (node (lf 10228231) (lf 209257) (lf 10228231) (lf 10228231)) (node (lf 15829951136902) (lf 7893689279997976) (lf 15829951136902) (lf 15829951136902)) (node (lf 10890808841) (lf 29972568076) (lf 10890808841) (lf 10890808841)) (node (lf 62248619) (lf 8314938333350926) (lf 62248619) (lf 62248619))) (node (node (lf 27552717445) (lf 26217568284) (lf 27552717445) (lf 27552717445)) (node (lf 5408123594249619468) (lf 58769436) (lf 5408123594249619468) (lf 5408123594249619468)) (node (lf 10891858449) (lf 15972892725286) (lf 10891858449) (lf 10891858449)) (node (lf 126583) (lf 12939146852372) (lf 126583) (lf 126583))) (node (node (lf 4974933052512019460) (lf 27691621434) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 15717393941) (lf 7895340694935592) (lf 15717393941) (lf 15717393941)) (node (lf 17072551995544) (lf 6624850704607240) (lf 17072551995544) (lf 17072551995544)) (node (lf 222127) (lf 8174203796737060) (lf 222127) (lf 222127))) (node (node (lf 5119330265992800268) (lf 7260369503938576) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 5660817894048293930) (lf 47747126) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 120551) (lf 16239308101644) (lf 120551) (lf 120551)) (node (lf 207161) (lf 12942094397482) (lf 207161) (lf 207161)))) (node (node (node (lf 4757210232804084740) (lf 213369) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14107824677) (lf 17475181252632) (lf 14107824677) (lf 14107824677)) (node (lf 53843595) (lf 15346492262414) (lf 53843595) (lf 53843595)) (node (lf 62245549) (lf 16374323245070) (lf 62245549) (lf 62245549))) (node (node (lf 21378702987) (lf 99868) (lf 21378702987) (lf 21378702987)) (node (lf 12867111) (lf 6415946446563358) (lf 12867111) (lf 12867111)) (node (lf 32940337861) (lf 16383600024618) (lf 32940337861) (lf 32940337861)) (node (lf 127609) (lf 11704633152550) (lf 127609) (lf 127609))) (node (node (lf 14430743) (lf 15421668114516) (lf 14430743) (lf 14430743)) (node (lf 32930883237) (lf 12530049117228) (lf 32930883237) (lf 32930883237)) (node (lf 113307) (lf 6696456399899656) (lf 113307) (lf 113307)) (node (lf 208149) (lf 16789594464292) (lf 208149) (lf 208149))) (node (node (lf 7824008685366414) (lf 7895474912664592) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8471211551) (lf 55617594) (lf 8471211551) (lf 8471211551)) (node (lf 30722629) (lf 6274519346467852) (lf 30722629) (lf 30722629)) (node (lf 204101) (lf 12943168136240) (lf 204101) (lf 204101))))) (node (node (node (node (lf 83595) (lf 217429) (lf 25253935160) (lf 83595)) (node (lf 5262036981152760836) (lf 10878093638680) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 96416) (lf 30118821966) (lf 96416) (lf 96416)) (node (lf 61197991) (lf 12938067865612) (lf 61197991) (lf 61197991))) (node (node (lf 3938827) (lf 11841665259536) (lf 3938827) (lf 3938827)) (node (lf 31586604683) (lf 17065010286620) (lf 31586604683) (lf 31586604683)) (node (lf 15145852569740) (lf 14525081352212) (lf 15145852569740) (lf 15145852569740)) (node (lf 121064) (lf 11289873106964) (lf 121064) (lf 121064))) (node (node (lf 10884489741) (lf 15415754145832) (lf 10884489741) (lf 10884489741)) (node (lf 12868137) (lf 17475986559006) (lf 12868137) (lf 12868137)) (node (lf 126681) (lf 25523158072) (lf 126681) (lf 126681)) (node (lf 66975475) (lf 41971760) (lf 66975475) (lf 66975475))) (node (node (lf 9857679021583380) (lf 10877012555792) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 25683650215) (lf 7895890987624492) (lf 25683650215) (lf 25683650215)) (node (lf 30122813644) (lf 8175711867140104) (lf 30122813644) (lf 30122813644)) (node (lf 202021) (lf 22301138982) (lf 202021) (lf 202021)))) (node (node (node (lf 37032581) (lf 213345) (lf 16243057795132) (lf 37032581)) (node (lf 8034428933981316) (lf 6415395885439000) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 15696548432578) (lf 14522662278152) (lf 15696548432578) (lf 15696548432578)) (node (lf 65393381) (lf 6695220254615566) (lf 65393381) (lf 65393381))) (node (node (lf 3896777221) (lf 26212339736) (lf 3896777221) (lf 3896777221)) (node (lf 14641550861) (lf 30089966620) (lf 14641550861) (lf 14641550861)) (node (lf 16385086166214) (lf 29973569572) (lf 16385086166214) (lf 16385086166214)) (node (lf 33484564149) (lf 15962810114068) (lf 33484564149) (lf 33484564149))) (node (node (lf 39660179) (lf 24470385718) (lf 39660179) (lf 39660179)) (node (lf 8527149196461202) (lf 24471694376) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 25473609) (lf 6624300948789256) (lf 25473609) (lf 25473609)) (node (lf 33354337) (lf 32791128120) (lf 33354337) (lf 33354337))) (node (node (lf 79387) (lf 7259544870211600) (lf 79387) (lf 79387)) (node (lf 16255315481) (lf 7473267276291124) (lf 16255315481) (lf 16255315481)) (node (lf 30257295520) (lf 6624851241478156) (lf 30257295520) (lf 30257295520)) (node (lf 199987) (lf 8386959566732326) (lf 199987) (lf 199987)))) (node (node (node (lf 43848327) (lf 204141) (lf 43848327) (lf 43848327)) (node (lf 5513169417) (lf 7471614250740760) (lf 5513169417) (lf 5513169417)) (node (lf 14112033289) (lf 15347297047564) (lf 14112033289) (lf 14112033289)) (node (lf 65918635) (lf 6696732083115022) (lf 65918635) (lf 65918635))) (node (node (lf 14038137640068) (lf 26220194844) (lf 14038137640068) (lf 14038137640068)) (node (lf 25412589197) (lf 11566093717534) (lf 25412589197) (lf 25412589197)) (node (lf 108115) (lf 14523744937002) (lf 108115) (lf 108115)) (node (lf 33353271) (lf 13488902670356) (lf 33353271) (lf 33353271))) (node (node (lf 28635900563) (lf 99898) (lf 28635900563) (lf 28635900563)) (node (lf 7664323093) (lf 7895478133890088) (lf 7664323093) (lf 7664323093)) (node (lf 47643) (lf 21510512648) (lf 47643) (lf 47643)) (node (lf 208137) (lf 6696735035905060) (lf 208137) (lf 208137))) (node (node (lf 10069198377858070) (lf 17061789070352) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 96829) (lf 8739904949361718) (lf 96829) (lf 96829)) (node (lf 120515) (lf 11288797267980) (lf 120515) (lf 120515)) (node (lf 215355) (lf 6909079025907754) (lf 215355) (lf 215355)))) (node (node (node (lf 4758337233298133510) (lf 201607) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 14105727497) (lf 8739900922829848) (lf 14105727497) (lf 14105727497)) (node (lf 105037) (lf 28357189646) (lf 105037) (lf 105037)) (node (lf 122479) (lf 8316450161850382) (lf 122479) (lf 122479))) (node (node (lf 27824824975) (lf 13423424854046) (lf 27824824975) (lf 27824824975)) (node (lf 16540199) (lf 7893690085304350) (lf 16540199) (lf 16540199)) (node (lf 8600134121530564) (lf 29977240624) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 31779385) (lf 12941583743014) (lf 31779385) (lf 31779385))) (node (node (lf 41759383) (lf 55674452) (lf 41759383) (lf 41759383)) (node (lf 32932981397) (lf 8738254339730476) (lf 32932981397) (lf 32932981397)) (node (lf 128723) (lf 6626362533106696) (lf 128723) (lf 128723)) (node (lf 217369) (lf 12941289091108) (lf 217369) (lf 217369))) (node (node (lf 30241275537) (lf 8741136799678480) (lf 30241275537) (lf 30241275537)) (node (lf 17062196767) (lf 66649146) (lf 17062196767) (lf 17062196767)) (node (lf 64344805) (lf 6907838048785420) (lf 64344805) (lf 64344805)) (node (lf 213321) (lf 31165804592) (lf 213321) (lf 213321)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 211277) (lf 15968178829360) (lf 4650039322884967428)) (node (lf 59064977) (lf 10878086297624) (lf 59064977) (lf 59064977)) (node (lf 50163359) (lf 58769480) (lf 50163359) (lf 50163359)) (node (lf 62245541) (lf 8596687921632268) (lf 62245541) (lf 62245541))) (node (node (lf 20573393541) (lf 215423) (lf 20573393541) (lf 20573393541)) (node (lf 31317118601) (lf 8741137873420312) (lf 31317118601) (lf 31317118601)) (node (lf 14651005453) (lf 29967818766) (lf 14651005453) (lf 14651005453)) (node (lf 62770895) (lf 8390117441460238) (lf 62770895) (lf 62770895))) (node (node (lf 14177456430726) (lf 21918945310) (lf 14177456430726) (lf 14177456430726)) (node (lf 29123087) (lf 12528170069022) (lf 29123087) (lf 29123087)) (node (lf 45639) (lf 29980392496) (lf 45639) (lf 45639)) (node (lf 33485089513) (lf 12254925841450) (lf 33485089513) (lf 33485089513))) (node (node (lf 41758343) (lf 65073219) (lf 41758343) (lf 41758343)) (node (lf 16791892478100) (lf 15416273440812) (lf 16791892478100) (lf 16791892478100)) (node (lf 8811378329097370) (lf 13074970468360) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 217373) (lf 6909078220601380) (lf 217373) (lf 217373)))) (node (node (node (lf 68101) (lf 214359) (lf 15968447265848) (lf 68101)) (node (lf 24338846373) (lf 21246262296) (lf 24338846373) (lf 24338846373)) (node (lf 104131) (lf 30120394836) (lf 104131) (lf 104131)) (node (lf 119401) (lf 8175712404011020) (lf 119401) (lf 119401))) (node (node (lf 37558923) (lf 14044983498768) (lf 37558923) (lf 37558923)) (node (lf 31451858058) (lf 14041878648860) (lf 31451858058) (lf 31451858058)) (node (lf 106063) (lf 29974151206) (lf 106063) (lf 106063)) (node (lf 64349875) (lf 5992770563492884) (lf 64349875) (lf 64349875))) (node (node (lf 9575653213214728) (lf 26217575468) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 7933291059) (lf 28495620126) (lf 7933291059) (lf 7933291059)) (node (lf 126687) (lf 15972898492476) (lf 126687) (lf 126687)) (node (lf 33349183) (lf 31180509232) (lf 33349183) (lf 33349183))) (node (node (lf 21649239689) (lf 17061789054992) (lf 21649239689) (lf 21649239689)) (node (lf 33201942183) (lf 34136456236) (lf 33201942183) (lf 33201942183)) (node (lf 115423) (lf 16236078473224) (lf 115423) (lf 115423)) (node (lf 204071) (lf 6697285060158502) (lf 204071) (lf 204071)))) (node (node (node (lf 43326085) (lf 221537) (lf 43326085) (lf 43326085)) (node (lf 24606232199) (lf 7893139524179992) (lf 24606232199) (lf 24606232199)) (node (lf 101959) (lf 28355633160) (lf 101959) (lf 101959)) (node (lf 120427) (lf 21512089614) (lf 120427) (lf 120427))) (node (node (lf 4829408839209325572) (lf 42807320) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 14645748269) (lf 36892) (lf 14645748269) (lf 14645748269)) (node (lf 10892384841) (lf 14522670142502) (lf 10892384841) (lf 10892384841)) (node (lf 32943483573) (lf 8597238751192084) (lf 32943483573) (lf 32943483573))) (node (node (lf 11415071251) (lf 15417633194038) (lf 11415071251) (lf 11415071251)) (node (lf 7664330277) (lf 14041341792296) (lf 7664330277) (lf 7664330277)) (node (lf 31765017) (lf 5991119685426184) (lf 31765017) (lf 31765017)) (node (lf 201987) (lf 26348658756) (lf 201987) (lf 201987))) (node (node (lf 41760395) (lf 6415394811697168) (lf 41760395) (lf 41760395)) (node (lf 10981448363298840) (lf 30112006196) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 58987) (lf 11703822603276) (lf 58987) (lf 58987)) (node (lf 213303) (lf 13079533871146) (lf 213303) (lf 213303)))) (node (node (node (lf 43855495) (lf 199029) (lf 43855495) (lf 43855495)) (node (lf 7661178377) (lf 15413589079064) (lf 7661178377) (lf 7661178377)) (node (lf 5912387943877871624) (lf 15350786721804) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 12814616116631596) (lf 16374323240974) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 73231) (lf 27423184924) (lf 73231) (lf 73231)) (node (lf 31859235469) (lf 8948396622106654) (lf 31859235469) (lf 31859235469)) (node (lf 108179) (lf 14525355555882) (lf 108179) (lf 108179)) (node (lf 65400503) (lf 22053675044) (lf 65400503) (lf 65400503))) (node (node (lf 12389946041476) (lf 99912) (lf 12389946041476) (lf 12389946041476)) (node (lf 15719492117) (lf 30108860456) (lf 15719492117) (lf 15719492117)) (node (lf 38427) (lf 5992631513925640) (lf 38427) (lf 38427)) (node (lf 213265) (lf 22026412068) (lf 213265) (lf 213265))) (node (node (lf 25677872791) (lf 17061789077520) (lf 25677872791) (lf 25677872791)) (node (lf 11122461266434076) (lf 33333768246) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 28627557) (lf 8174063136557068) (lf 28627557) (lf 28627557)) (node (lf 205117) (lf 8597928898754602) (lf 205117) (lf 205117))))) (node (node (node (node (lf 83589) (lf 215375) (lf 26327681072) (lf 83589)) (node (lf 22051) (lf 12527360030744) (lf 22051) (lf 22051)) (node (lf 34141465758) (lf 27702369356) (lf 34141465758) (lf 34141465758)) (node (lf 118375) (lf 13075507339276) (lf 118375) (lf 118375))) (node (node (lf 5921439234722948) (lf 201089) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 15965644998792) (lf 12528165338140) (lf 15965644998792) (lf 15965644998792)) (node (lf 5984586550283113484) (lf 16797520160782) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 17486886587598) (lf 21513662484) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 6581132813) (lf 14594742986782) (lf 6581132813) (lf 6581132813)) (node (lf 16537103) (lf 14589757518878) (lf 16537103) (lf 16537103)) (node (lf 60999) (lf 31197024304) (lf 60999) (lf 60999)) (node (lf 33484826840) (lf 13491876431914) (lf 33484826840) (lf 33484826840))) (node (node (lf 78361) (lf 5569595485728784) (lf 78361) (lf 78361)) (node (lf 15986880051) (lf 7895341231806508) (lf 15986880051) (lf 15986880051)) (node (lf 25475613) (lf 12937530994696) (lf 25475613) (lf 25475613)) (node (lf 213279) (lf 8597928093448228) (lf 213279) (lf 213279)))) (node (node (node (lf 18092549) (lf 210267) (lf 16793889441848) (lf 18092549)) (node (lf 30783394469) (lf 11565288411160) (lf 30783394469) (lf 30783394469)) (node (lf 11427678725) (lf 34150087776) (lf 11427678725) (lf 11427678725)) (node (lf 12673603213496360) (lf 6909212438330380) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 40705675) (lf 11222520970264) (lf 40705675) (lf 40705675)) (node (lf 6588487181) (lf 17477865592860) (lf 6588487181) (lf 6588487181)) (node (lf 6020685853485732934) (lf 58540088) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 125557) (lf 6274520420209684) (lf 125557) (lf 125557))) (node (node (lf 21647137417) (lf 51206188) (lf 21647137417) (lf 21647137417)) (node (lf 5516420955310679586) (lf 34132786206) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 126615) (lf 16248993536104) (lf 126615) (lf 126615)) (node (lf 34291441343) (lf 23932727346) (lf 34291441343) (lf 34291441343))) (node (node (lf 29167530633) (lf 6414432739015696) (lf 29167530633) (lf 29167530633)) (node (lf 16929599868054) (lf 8949361647578164) (lf 16929599868054) (lf 16929599868054)) (node (lf 115297) (lf 9776968768524) (lf 115297) (lf 115297)) (node (lf 216365) (lf 15965226037286) (lf 216365) (lf 216365)))) (node (node (node (lf 51726981) (lf 202089) (lf 51726981) (lf 51726981)) (node (lf 15829951401634) (lf 12389925808152) (lf 15829951401634) (lf 15829951401634)) (node (lf 15833180767366) (lf 16385201724424) (lf 15833180767366) (lf 15833180767366)) (node (lf 62773995) (lf 11426506755086) (lf 62773995) (lf 62773995))) (node (node (lf 27552717451) (lf 22591328284) (lf 27552717451) (lf 27552717451)) (node (lf 14641547789) (lf 54041628) (lf 14641547789) (lf 14641547789)) (node (lf 10892382737) (lf 14525086070822) (lf 10892382737) (lf 10892382737)) (node (lf 8742593090398388) (lf 15962810118164) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 11422413333) (lf 17480967322678) (lf 11422413333) (lf 11422413333)) (node (lf 15719492147) (lf 44077096) (lf 15719492147) (lf 15719492147)) (node (lf 65389273) (lf 6624438387743752) (lf 65389273) (lf 65389273)) (node (lf 207763) (lf 11429459545124) (lf 207763) (lf 207763))) (node (node (lf 9998687764228108) (lf 23123220496) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 10985778092986392) (lf 15417615610934) (lf 10985778092986392) (lf 10985778092986392)) (node (lf 124645) (lf 12940773193740) (lf 124645) (lf 124645)) (node (lf 201017) (lf 16240641859626) (lf 201017) (lf 201017)))) (node (node (node (lf 9804456457) (lf 207221) (lf 9804456457) (lf 9804456457)) (node (lf 6587435529) (lf 15413589086232) (lf 6587435529) (lf 6587435529)) (node (lf 20747787) (lf 16797519636492) (lf 20747787) (lf 20747787)) (node (lf 62248621) (lf 12938336301070) (lf 62248621) (lf 62248621))) (node (node (lf 10611335695) (lf 28505319452) (lf 10611335695) (lf 10611335695)) (node (lf 16243074880652) (lf 8737565265909790) (lf 16243074880652) (lf 16243074880652)) (node (lf 6128138514200037396) (lf 29975158826) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66973367) (lf 15964972306468) (lf 66973367) (lf 66973367))) (node (node (lf 14592728181380) (lf 53577292) (lf 14592728181380) (lf 14592728181380)) (node (lf 25414690453) (lf 12392606492716) (lf 25414690453) (lf 25414690453)) (node (lf 113363) (lf 5992768952880136) (lf 113363) (lf 113363)) (node (lf 199957) (lf 15964957597732) (lf 199957) (lf 199957))) (node (node (lf 7824008820896918) (lf 8739762410133520) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 49637548) (lf 34124369978) (lf 49637548) (lf 49637548)) (node (lf 30726757) (lf 11426236222476) (lf 30726757) (lf 30726757)) (node (lf 198981) (lf 8598066337709098) (lf 198981) (lf 198981))))) (node (node (node (node (lf 83591) (lf 211285) (lf 16379155083314) (lf 83591)) (node (lf 87715) (lf 39860248) (lf 87715) (lf 87715)) (node (lf 49903776) (lf 8953900354302028) (lf 49903776) (lf 49903776)) (node (lf 62771943) (lf 16236615327756) (lf 62771943) (lf 62771943))) (node (node (lf 11565311005318) (lf 26210220048) (lf 11565311005318) (lf 11565311005318)) (node (lf 15489579) (lf 12392068042780) (lf 15489579) (lf 15489579)) (node (lf 31863442061) (lf 29969375252) (lf 31863442061) (lf 31863442061)) (node (lf 62511336) (lf 5992633124538388) (lf 62511336) (lf 62511336))) (node (node (lf 10884489743) (lf 17480961031198) (lf 10884489743) (lf 10884489743)) (node (lf 10629947431865358) (lf 17475986551838) (lf 10629947431865358) (lf 10629947431865358)) (node (lf 111315) (lf 29977243698) (lf 111315) (lf 111315)) (node (lf 128635) (lf 16378094476330) (lf 128635) (lf 128635))) (node (node (lf 11960332821) (lf 7188076613873680) (lf 11960332821) (lf 11960332821)) (node (lf 5588619561984091158) (lf 7473266202549292) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 59095765) (lf 16785836371976) (lf 59095765) (lf 59095765)) (node (lf 220447) (lf 6626366559638566) (lf 220447) (lf 220447)))) (node (node (node (lf 9710085) (lf 221531) (lf 8176268602279996) (lf 9710085)) (node (lf 6345029317903492) (lf 7892864646271000) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 30791801541) (lf 15343537888264) (lf 30791801541) (lf 30791801541)) (node (lf 65393383) (lf 8601223407130636) (lf 65393383) (lf 65393383))) (node (node (lf 53302923) (lf 13424765463576) (lf 53302923) (lf 53302923)) (node (lf 14641550885) (lf 15417615608860) (lf 14641550885) (lf 14641550885)) (node (lf 6020685853350202382) (lf 15346766466084) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 13096641922902068) (lf 12251944214548) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 21512920200) (lf 47269428) (lf 21512920200) (lf 21512920200)) (node (lf 32662972051) (lf 7893691427481640) (lf 32662972051) (lf 32662972051)) (node (lf 23374409) (lf 11013942417416) (lf 23374409) (lf 23374409)) (node (lf 17557083503806) (lf 25543343160) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 14863981684872) (lf 11564214669328) (lf 14863981684872) (lf 14863981684872)) (node (lf 16255315509) (lf 7473129837336628) (lf 16255315509) (lf 16255315509)) (node (lf 15491736383648) (lf 5780426305054732) (lf 15491736383648) (lf 15491736383648)) (node (lf 204081) (lf 8316453383075878) (lf 204081) (lf 204081)))) (node (node (node (lf 4722237929827078151) (lf 199021) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 86569) (lf 8738114216421400) (lf 86569) (lf 86569)) (node (lf 14114132549) (lf 15346491738124) (lf 14114132549) (lf 14114132549)) (node (lf 65920747) (lf 8385307078052878) (lf 65920747) (lf 65920747))) (node (node (lf 27560059533) (lf 24201947164) (lf 27560059533) (lf 27560059533)) (node (lf 25412589221) (lf 65073180) (lf 25412589221) (lf 25412589221)) (node (lf 13040392721) (lf 16385209588774) (lf 13040392721) (lf 13040392721)) (node (lf 33354359) (lf 8175713477752852) (lf 33354359) (lf 33354359))) (node (node (lf 4974933053048890372) (lf 28505319482) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8202250789) (lf 8739765631359016) (lf 8202250789) (lf 8202250789)) (node (lf 47699) (lf 6695219449309192) (lf 47699) (lf 47699)) (node (lf 220423) (lf 11704335356964) (lf 220423) (lf 220423))) (node (node (lf 9998691925764108) (lf 24196966416) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 5660817894048293914) (lf 17479207784502) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 124647) (lf 16376747056140) (lf 124647) (lf 124647)) (node (lf 208185) (lf 13079533875242) (lf 208185) (lf 208185)))) (node (node (node (lf 4758336132710927364) (lf 214393) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 14103628297) (lf 8739763483875352) (lf 14103628297) (lf 14103628297)) (node (lf 61710027) (lf 15346760698894) (lf 61710027) (lf 61710027)) (node (lf 62233261) (lf 6909075267811342) (lf 62233261) (lf 62233261))) (node (node (lf 27821153931) (lf 34142485532) (lf 27821153931) (lf 27821153931)) (node (lf 16540203) (lf 12390727444510) (lf 16540203) (lf 16540203)) (node (lf 32940337813) (lf 16385210637354) (lf 32940337813) (lf 32940337813)) (node (lf 31780409) (lf 22322110502) (lf 31780409) (lf 31780409))) (node (node (lf 8138247) (lf 55617571) (lf 8138247) (lf 8138247)) (node (lf 32930883221) (lf 7190141956287532) (lf 32930883221) (lf 32930883221)) (node (lf 114379) (lf 11425707740168) (lf 114379) (lf 114379)) (node (lf 211225) (lf 12254093272100) (lf 211225) (lf 211225))) (node (node (lf 21650813585) (lf 8739899849088016) (lf 21650813585) (lf 21650813585)) (node (lf 17062196791) (lf 17072526508090) (lf 17062196791) (lf 17062196791)) (node (lf 30722597) (lf 11701116228620) (lf 30722597) (lf 30722597)) (node (lf 206149) (lf 25248690224) (lf 206149) (lf 206149))))) (node (node (node (node (lf 99979) (lf 218453) (lf 15968178829368) (lf 99979)) (node (lf 5263726381306497570) (lf 10878097308696) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 99907) (lf 33340059726) (lf 99907) (lf 99907)) (node (lf 62770887) (lf 13075507343372) (lf 62770887) (lf 62770887))) (node (node (lf 7084555) (lf 13423421184016) (lf 7084555) (lf 7084555)) (node (lf 23130358922) (lf 44060700) (lf 23130358922) (lf 23130358922)) (node (lf 16245364197516) (lf 15349715073044) (lf 16245364197516) (lf 16245364197516)) (node (lf 124531) (lf 6625951826855956) (lf 124531) (lf 124531))) (node (node (lf 10884489737) (lf 15419379335208) (lf 10884489737) (lf 10884489737)) (node (lf 12868113) (lf 8739764289181726) (lf 12868113) (lf 12868113)) (node (lf 111255) (lf 29980392504) (lf 111255) (lf 111255)) (node (lf 66975467) (lf 25274906672) (lf 66975467) (lf 66975467))) (node (node (lf 9857679021583368) (lf 11564209944592) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 25683650199) (lf 8740315924047916) (lf 25683650199) (lf 25683650199)) (node (lf 49759) (lf 8386818101245960) (lf 49759) (lf 49759)) (node (lf 204069) (lf 15965226033190) (lf 204069) (lf 204069)))) (node (node (node (lf 39129733) (lf 215393) (lf 8601229849581628) (lf 39129733)) (node (lf 8034429470852228) (lf 11840166320152) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 14595961226372) (lf 15347295998984) (lf 14595961226372) (lf 14595961226372)) (node (lf 61196969) (lf 8595176361568270) (lf 61196969) (lf 61196969))) (node (node (lf 6047408653) (lf 14044985595928) (lf 6047408653) (lf 6047408653)) (node (lf 8200149541) (lf 33317483548) (lf 8200149541) (lf 8200149541)) (node (lf 15283559959694) (lf 29973573668) (lf 15283559959694) (lf 15283559959694)) (node (lf 32947153589) (lf 16237689069588) (lf 32947153589) (lf 32947153589))) (node (node (lf 40708755) (lf 26220204086) (lf 40708755) (lf 40708755)) (node (lf 16654319568018) (lf 14041341785128) (lf 16654319568018) (lf 16654319568018)) (node (lf 31769177) (lf 9639001331720) (lf 31769177) (lf 31769177)) (node (lf 100727928) (lf 15968193531964) (lf 100727928) (lf 100727928))) (node (node (lf 8141339) (lf 7892863572529168) (lf 8141339) (lf 8141339)) (node (lf 7664325145) (lf 27696077876) (lf 7664325145) (lf 7664325145)) (node (lf 52837) (lf 10189294020620) (lf 52837) (lf 52837)) (node (lf 202035) (lf 8390120662685734) (lf 202035) (lf 202035)))) (node (node (node (lf 52236935) (lf 207213) (lf 52236935) (lf 52236935)) (node (lf 14103629349) (lf 24467500056) (lf 14103629349) (lf 14103629349)) (node (lf 14114132489) (lf 29967278092) (lf 14114132489) (lf 14114132489)) (node (lf 61707947) (lf 8385581955961870) (lf 61707947) (lf 61707947))) (node (node (lf 7189451020506244) (lf 42759196) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 31855040141) (lf 11566097387550) (lf 31855040141) (lf 31855040141)) (node (lf 43603) (lf 15348378657834) (lf 43603) (lf 43603)) (node (lf 31247927) (lf 8598475701782548) (lf 31247927) (lf 31247927))) (node (node (lf 24333593221) (lf 27431573576) (lf 24333593221) (lf 24333593221)) (node (lf 15718443557) (lf 8739903070313512) (lf 15718443557) (lf 15718443557)) (node (lf 42571) (lf 21510516744) (lf 42571) (lf 42571)) (node (lf 198925) (lf 11704343745572) (lf 198925) (lf 198925))) (node (node (lf 10069198377858062) (lf 37778448) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8202775085) (lf 27696602166) (lf 8202775085) (lf 8202775085)) (node (lf 124611) (lf 6625950753114124) (lf 124611) (lf 124611)) (node (lf 217403) (lf 12942099642410) (lf 217403) (lf 217403)))) (node (node (node (lf 4758337233298133508) (lf 213919) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14107824649) (lf 27688737816) (lf 14107824649) (lf 14107824649)) (node (lf 10891859525) (lf 29967802382) (lf 10891859525) (lf 10891859525)) (node (lf 33349199) (lf 8386818906552334) (lf 33349199) (lf 33349199))) (node (node (lf 10877042234502) (lf 13424498599966) (lf 10877042234502) (lf 10877042234502)) (node (lf 12865039) (lf 8738115021727774) (lf 12865039) (lf 12865039)) (node (lf 7755433910044820) (lf 55341104) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 16271069753) (lf 13079022697510) (lf 16271069753) (lf 16271069753))) (node (node (lf 40185479) (lf 58803808) (lf 40185479) (lf 40185479)) (node (lf 32930876053) (lf 24472742956) (lf 32930876053) (lf 32930876053)) (node (lf 108187) (lf 6696731277808648) (lf 108187) (lf 108187)) (node (lf 220441) (lf 22032707620) (lf 220441) (lf 220441))) (node (node (lf 59064991) (lf 30102568976) (lf 59064991) (lf 59064991)) (node (lf 16543263) (lf 53516360) (lf 16543263) (lf 16543263)) (node (lf 61196997) (lf 11701122520076) (lf 61196997) (lf 61196997)) (node (lf 214345) (lf 31703724080) (lf 214345) (lf 214345)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6d1c5526c584266d19b36162855a1639a7e6c09b4e055a12d6d1c5526c5a15a6aca156018807269f9b4685c9b4e158a17985cc92e85c61571549b168559b4e164856269fa17b6c081563af6177435a16f43990b5855c5528569ab211a84268559a7e023847e1bd86da6d59b1a6c9a16e85c88fa24b9b462fa8e9685a617302381c6055814e6c0a1726a850d343490fa426617317c9b1585bc9d22759b46222c84624b888985ac8422fa89d621a615b10980961bc847d855c5526c5855e6c08caa10985413bfd0f63dd4eab3aa8efd437cee64376153211888984fc0d2298612b37e8d65436cfea3f7d0c64364e9709d8d421088fde3fa8e863a58f763b890da1988d6a1de82a9844c42602385c211b610703184a142bd0fa3d94e9f3a79b16109a1066bb90ae1288026031a0b26a8860e6d461076c5842618085fe42fdb526a8816282c50af6c584262ea8c421539b52058860e6a84ec7126849e0098baa1534ebf109853d3a7db026c5a0f217c8e9e0319aa13a7db026c5842683c85f61288c426d4446b10986868448ebe42ba106154846a11e801a3b19b563a7a11e16d85c66c69b021e89b353b1c68642b842611a847a0259ab2006a1061aa86ce6c69b3619c85ae858446b8418c166d5846a69f85c2855446b841855242b8c0e3b19b4e3059b5642f846a2f28b961a1a14a6d18842109806a2448cce42d8e923f9886a83c89d227584a26ac802a0b6610742b86866c5842611c846e303808e6d3a12a84f50af1a184268419b2685b9b1a8439b561b090ad841db268549b1a8418686109a15a6d586c26ac82828588671856e1068549b1a1a18426353a16219d6153844a1063af9b021e89b36171a0f2853c50a34e610716b9b36841a1726c650c33a990c1841e14e0a0a105853c686109a1593d2d0f63d261131a1842610784226c09b1a6c9a11216b9b361ac86b66ac9b560a0a11d844c4226c68686109a11242bdab2025828285a4ec73a7a13e3b19b553afc6866c5842642b8ebe154847211b8c0e0239b4e84ac59269f4ebf1a190ae1098ebe303847211e85c60259b36841e14e6ac4ebf1a190ae8529b4621084266d38e9e6d58bde42fa13e3b19b02841847a013808e0259a7e6ac81422448ebe84a8535841d0ae3a79b5684f8ec66c090be6d38bde1a1a14a6d184262e7a10669f85c26cd869e1b39b1a6aca162822610705089128418535852c4260278c1a11e613f3a79b561a1842611b80968529ab142fce9e6d59b4e1a184263238c966c08ec611b80161514ec716ba1553a7db4e1a18426305847211e804e023809e0259a7e6d19ab23a78c9684f4e9f6d38be2244884233390b642f8e923a78fe63b1886a0a88196050a13f8549b0142be13e6c690ae1549b2685bc68610986921a59ab285b9b5542be13e6c68686109a1726c0a0f21429b266d2868a1a486966cd9ab26d58096305847e17085c669f9b4e0508bce32585363d58e8642b8cce23e89128399b4585cdb261a184261a286921a59b366ac9b5616ba16f0258c1611f615f27b8a62032c84a032897630f889d84fc686109a13e6ac80960a0a15e85ac47e2e7867d855e1566cd61673288ca62c361636c0a1626c5615f8579b0284f9ab20a086866c5842619ca16383c85ee1ce9b41857e13e6ac82821a1842616b9b36856e11e6d5a1571ad9b2584fe13e6c0a112854c5ae6cda14f1ac9b25844c4261a1a111852c6c26c961471098c16353847e006867984fe13e6c9855214a86b26cd85c21719a7e6d3814232585363d58e8642ba0f21429b4a2f3a14333388fa244a1366d1613f6c986c26d58686843c426843613b09d865984dc8460278c1a2206133211809e306888584bccaa1524ee73a78ee584ad0f63d54f7b43e8f79252c026151493f2528ae224f48eb23a8941849d0723b161234398fe5847cd4e19f611b109809e3068475845ce026c94f3b4398f39844db261a486c26c69b56843cc16353867e006847d3afcebe3f781960a88869842ccb615161073338f5643d90ad817cb2e2a48b6d6cbceca6c3d1063c6420f28a8f2243c904d082c20a009820d6bfcd4e1ba8d9d6badb2e22e8e028175adf6ba9ade6bd85fa6bf5aeb6c39aea17b9ae16c3c61217a9b0d840cd4e2fe8d916cbce0237d9b2d83fc16232a854d83ecc423278d1d83dcb4e3998b0225e5003432900183cdaee6c585ea6c060c32d38a9e2dc5a172d3a0c1684da166848a6183bc38e01260eb1a2878d839c84627d8c1222260e332c8cae2c360df0789445836d07a31ad0fe40c4c6731a8b7e31960d72c989de0e7a0d340d90f23c260cf2c7839e2d8a0cb3c190fe41e60c72358919396cb562988e5a2c360c3239897d82fcb4e2cc8b6982ec8e624d60b7355867d82cccb615360af0cfa0ab3c691063bb60a72a98371828cf2a42291150ddc3821f087ad0d8c37628f8361827cc96332609b0c1838a0fa6097193872d824c2f20ee608f054815a2c3608b0a08679821c416110608302281b9) (ReplayFast.packedGroup 6 0xa6a17175edd7a70a839680362c722488c98b0d01a3b2625f2caa25d855cb2685562bf2a98e1d8aec4261c162b70a8a1558accdc638762af0a883a18a6c7068a687098aacf223e487313a6c00e41c8e998a9c2e60ce62a3036833d824cb4a201a0918a7c9be0a189e18a6c09611d62972d287fe8244ecf3c18ecd40fd08a40f4ed73f68ed58a4ceee406d106406612f01e81b50d0c42e84b43330d08a160cc628f200a2718a2cad22ad83a18a1c9be29c82a23588b2627862833148a86038889226788c989fca3e2978e1d385cdca31b8e157d0df2672686227d0621b29da21989edf6e2439be189dc2fa2d683ee0f683720da81ea0aca24989cc4861cc4f634328f6189bc29a0e8626b35f8bc5280c9c2280626787283390b2c2ca1c28d7e3638bc50b2c2ca0ae8049898c3821f082960e8625f060839d896cf020e947570a88b26358a1551d4c7522978755895c302894ca9a0da4b732d38b71865caea2b6a195893cb4e2dd50eb31a90e9892c10e0408049891c386890c72e88fc7ae88ecf8e88dd0fe3ed623326f88562764f8b4418f8988bc64e80a4b732a88b71411d1064118a2988acdd23768bc5889c64a1cb622344490234329021887c0de0cf621b0a68339825cdb21dba095885c64e0dd4a030b18a01884cdce387620f2888335882c0de0cd62073008471880ca7a26c8b613a7c9c23a74f2f3f68f2d87fcf221cb8f9343c8f9187ed07e3bdd0f23bd61f73728dc22f150d743990d5868cb5620583de2c28e69867cb3e0e18b6241d91060b987f28674f1b8688f1987cca822cf838604c83b987bce3e38e8bc587ac9ca38e8d59879cb3e2698b61878c62280561df2708b3628061db2708a01875c1760e949fb27089f9421d08a42161d30a08671873c3a2872cf063bc61c70df82e66d583b904ce0aa0ce412f04b801204c610b31ea109870cd7a3618bc586fc29a855c9be85561bb3898bfa36861b7205882d86ccd0286bcd0a2f161ab2a98369869c76a1cb61a34419075867cf1a0ee619b2d6880e865c3120f761932a9a0f5863c38e07a83d985cca7626fa171440d106440618b086839d861c33e1ac833569bc1820379a6d40cd032860d0fe3fe61172a9a11540dd0f240d617f1b8875985ed0fe4426173278833a858d03243f8ef1857d03243f8f1d855c9e2850d03643c8f0a0e861170fc82fa0da610b3718b5631b8bc638f8d0239960f70c0836983cc9c2360a0e22f14f2b4228f29839e0ca0e84f0743f8f05817c30237787596d5c3a26d4cf1a4418f016d3cb4e8175b4b3719b473629b432a58e1d6c9ca822d85b1b0e383dd110c0761105ab3055a109624cc4a3118a61623cdde39a570302281c55b7c15606d50bf30489f6369454b10b815616e8549197c65e83c90be6a8865e6bb9b1610c816282c86026d450bf1979aee17f9b15197db1642f9b421ce865d493ccaa05585be15250bf6c590be17b9b0142bd0ae3cd50bf6c58432182860642f50e330ea1793fbce0231641cb05a8b0d070c1c200581c93f3c2d20c7879d3f1caa60db494b3108cb625284a93dfcd523874ea710c8ea53ddcc123654f5b07f80c22984f5728d8a3a83d4ebf4318fcd3a9c2821bba11d3a7cb2e280486b210891221a4e9341c8fed24cc1c624889322c34e8b21089d6219465f10c865e009803612a8bae1a0465f10c8e8a12a802a03186826a88bb617c865d3a2cbaa310854e6d485f66c04e871058bee1b2843d2e3cc9233247cf04e821e063465f1539b0114dc09a27d82d914cccde2f1446b026a0e5050d24e3a7a1721429b4a6c98ebe6c09b4612b846a5c087168589b1a05087a214c9b3617185c26d39a7e2f385361e48f9e3a290b285045373a7a172142a1166d241433af97028589b1a85c9b026c585ee6d0874e1d2871617c9aa217d9b523a7924e11384561429b4a6c9841e6d184ae11a988e62481422e38c961979b4e3dd85c61728e866cd9a7e3e68fc61e487ce37a8dfe0e59b566aca15e36941433af97028589b1a1c58e9e493844e115a1721429b4a6c99b021079b4612b846a3a985ca69f814214d8f563d68e863a48f9a3df87921978dea37f8d3e3659b553a9ce9e853a17138acea64384e1b3868a3a38a524f3af9b026c5a18a493a1566cd524f85c924e5b7a1826d0509f439909d5c0e1723af9b026c5842685f56df3af9b0217b9b15493d6de6c58ebe6c09b1a1e885ee6d08e9e85c850a3af9b026c5842617d85f26d49aa231080c612a874e34e9b46493a1723108e9e117850a6d29b261098c9e2f18e025c08d7a38656df3af9b026d1846a8619b1a1e896dd861db163af9b02861a18b17b9b41861e172860cebe6c09b16109873a85fc5f617c9b526a88c4285ec0c612a61733afa0f1855c8226b14ebf8559b161098ebe0589aa21839b5232d85413afcebe855ce9e16da172058a1568539aed85cc5b6109a0b234c61576c585fe6a843d70f581fd6d1db166d18c0e6d385626c08b9a15484261649a7e0558545)) (q (ReplayFast.packedGroup 6 0x468361919cdc639948e30468371003c8e200364633208bc5917cc1a854645b26b8b61840c7028408711915ca5e0dc64530be8371912e44a278644f277a44b31aa44741e8b61910ca22258643f1fa83868d6643b2b383b590dc0ba14664333c1839d90be1fa8ad498b295898990ac2ea1dea219909c81a0f764231fea2f9907cd5e278641b0b981de0cda4173bda3bd904ca5e0f7640f3218e19902c892077a40a8ef635f8d789e1902cffe23264073ff88c5883c8ce23289d6883640307383e98cde3360cc63ff0b9a3fb07790ed8fdc1228fcc02a0b363ef3628e1d8fad10e0ba8ead8f9ce6a39987e233e83c2259a3e34088f258a7cd5e8a763df021807a24f63db24d809222163d7053809206d63d3375866a3564a2b28a900223248ef23b8d0625e63cf01f81218f2c0360b363c72eb8d918f0c8ce40cd03227663bf3c8901e43b63bb214893d8ede0e225c88f58ecc88e25a63af0ba877a0cf63ab22489618e9c14214963a3021887d8e7cc06388639b05381c543dc31643d63972a78b698e4c2e60df83b58e3c6f6149638b888895d245c856277891640590398c2cb22215a30a27763870c180498e0cf464178c598dfcc12220619f31a8ffe3bd89e20cd8d5e288a19d8decd661e48e2a3eb4da72398979366cda62e78d998ddca9e2de637382190af42b86458dbcace258636b40c88c58d9cc4212a61bf3cea085416cb2a0a6a21a215a1bd3a6ce9a41663633778e698d7e1620cd634705581c58cecb2e2a48b698cdcdfa278632b0278c1a11f631f235895d8b5c6e6142875d8adcb1e8d5628f2958e25880c09a22061c73628e1986fe162277619f8d188c984eccc634a60f32ff8879835c7728cd60cf01f808627f51070c590ff02f8a6143ec86e27e50f70c2804943ccd7683c50ef2d0a339439ca9a8c750cb2a9a30d431cb268ad50b32d2a1c542acb2686f4e971a58e95425c9be83550932cfa0cd422ca6e8b5507336ea28d41bca8286746cf1b3a32941acb3e88044432fc84413b1c42e3b150672f38b8d21acbe221a494b10b89493f6c42284e43bf2d283bd198c422198465b1088659218c8422184867210886510fc41610f444b1058449258cb4225849e326f89e1276c9be27643c72d283c50edcb4a0ed43c32d283c1394cb46394496f2d0896d25acb4225a495f2d0895d259cb422594447105844510ec41610e40af3f680ad414d08a4144ea34228ea13c4d08a3c4448b43984893e8d0e63e84fe343e8fe13f2d0fa3f24edf43e8edd3cdd0fa3cd506343e90b1405d0ca4054f5f4328f5d3b4d0ca3b44eaf43c8ead3d4d0f23d4504f43c90ed412d0fe412501343f90113e0d0fe3e04fd7441904d3ecd1063ec48e33f588e1417cfd642a4ff33f58ff140ad07240a4eb741c8eb53e9d0c63e94ee34318ee12e4d0f64248b91416d0962e44ad741b8ad5415d0662b5505341a8ad5413d05e2b5504b4188ad528ad05228a500b4168a293abd04e28a4ea34158a293a3d04a28a48e340288e102bceae02b400f3a8800d122ce8e003441b10684898d6c2f20eecb4a0ee63572a08b632cf8b618d4caa68b95b1b2d69b198d3c40e89361d310ca1d185ac07285a50e310a90e1841c42a8415ab310b9ab183fc42e83f5aff3059afd847c432847610f1baa10d851c6ea85160b710ca0b582cc42e82c447f109847d11ec42611e487b2118879221c8462214d5b2728d5911cc42611c4477109847511bc42611b44a710a84a512ac42a12a453f10b853d2dbcb4e2db44a310a84a1127c42a127449b10a8499282c9c228249ff27089fd281c9c228148f721388f521fc84621f4883211888125fcb5225f4b7b2d38b79227c84a227454f10b854d150c42e150454710b8545260cb52260497b2d48979261cb52261498b2d4898939dcb5639d4e672d58e6539bcb5639b467f10c867d1a0c4321a0467b10c867919cc43219c467710c8675822c432822634b0c0a0a50f9cb5a0f943db2d683d90f7cb5a0f743e32d683e139acb5639a4e732d58e7187acdd287a524f10b924d826cb5a82662d726aa2d58d1cc4e386634338f8e3a342a10a8708e190facb5a0fa633f1f8a2f98cec3b62b389618cdc2ea6c9ca822cf833e87e9b258ccc8e625061f30b9a1f18cbc2ea1cc632b1b086d27be632735da1098c8e2363c7631f0da83720ada249863cb5a863631b0c4875985bcdc63894fe7333a16e3f963173578e19860c89283188c686090118c4c3020db630f3718e1e3898d7a842630b40c88c143ad0ea38241eb07a81f2012630787383318c0c8e62cc89358bfc2c689562fb2d282e60ee62f7266a2c5881c42688162f3039a0ad8bbc2860da4fff43c8ffd3c5cfda3c562eb3138d355c7c98e5c7617b3c28ef60cc4fb785e8fb58b9cdce38962e338c87ee88562df0609ba52ddcb4e0fe8b758b6c6421219ded8b5cc520388856233588f2d6881a62362d34068ff5277c9be27762cf06083a585cc2962c98d6285c4b6b2d38b698b2cb26) (ReplayFast.packedGroup 6 0x22488d68e28e5107ae5e607aa5e60f983e20c3a0ed981e22a39c6547023a545980c14e081642f90ba21997fcd122398d3625e8c7231f8a569405b2726c9b2597ecd125df65f7317a5f34178f4597bc7fe97141f722681f625f65eb2fe8d39979c38a0c183dd978e4d621865df1fa82f296383863e58f2a0f165db29a8b1e3c79b0e3c18c6a41d839e277890a2d84f878a182a21f0864e3e165d752f864e53465d33ad90a586fc6462f9a1be3da62670a58b1e899a261973e58e965a43d972cb0239b63870c3a385971c29a29d837e04c65c319387ea88fa58d536ca722a194d996fc2ea0b9951d96ee4122dba5b728e8a3e86864132ba8ae6205a41296cc81639a65af1f097a196aca3a39a65a72cca24d28acb422248a2943aca7243a89e1968c37e8be659f2a380de8eb658f0bca58d966c8f62c365973ca8f95964c1e6953e54e0f1658f1faa09504cc2f204ca359540c8925404f873e186d5962cf3a3b0658736c8dae5f465835fe8e7a5fc657795da5869609f8a1659be5961c556160857e6fc6583159856a706657795d9ed26ee85727ab657795d9bb61629eb595fc556161857e7f1657b159856e8046577157855a6ef657309e831995be01a70d85727e9656b025a567305847d582c80a1fd960958bc7fe1f9880258b4c3729f8c35906c2e604ca2f9854c09a8545b270379b25540c0de9064c3729c8a8e5404c3330d8c3229865632c589e1537ca6a29d8a6e537584b5418a82612491f404891d957e0fa34d654730385ca11f652f17a9df1907cb5a2d5881d8cfc8562775d070769d05579c1de579503f5028e7a4ff4f8740f8f8588ecd62542615f0ba9a8319387ee36ea2e288e872d579db5a6a08232722417b05e97414e4c7de20a51fb0a5a54505ec17a525513b3c183a505ec17a0ff840e44e955947dc2e69088f2237e8ef6886513b44e95e20b9837e29d829a4e7880a8be8f223bd8336037971544ed3928cf974a5b98d5e44e95e647d91fa857513b44f91398cfd5e24e4939e44f974e37788125c18e72344820a07687f237e9ce14e4e33e5d28a9e4e4974d8cfe33e57863436c3a43e5c1633f5bf82e690a8eee6c3a5064e7619f0e8973b3c48fc1574cf1a94842df1e280da0cc42d70b7801a0b5548f26b81824244e7f1de95d105ed55a05e9496523974694b97460a68b265c5a19e4e783f6578973a0df82e68cf87e235783ba3868f223218e7d867c0de41a89b2867573b0a68b26578837e0b9a33e20a8d5e1ee8e1a0e88c863c28e7f5988ef6039833505ec17a52548a33718e6a8d08e7105ed48e5568b260a6817a5d1925a497974e2cf8dde2048e6a39c97062b98e2e2c08e3a344a1b20e097362288b622669715228cb2626f907641e8fd63c18c6a235839e277972605d8852339894505ed55a0a6948e2c989be05e97465d296fe2cf8db290a82ea3bb8ef23bd904631a907e2778b62228971505ed746556948e37a829a2c9973a104925a4978e7e5d3939e4488dc6205a1225c18e7239a838233e8d0a344a1ee5cd8bca26881e2948909241d907a060817a4068c6a25a89de22488618d7cc3a12a573b08583f65ce95e20a68b265bf970690f8f1e3c89b0e31a8ef641d89de0cd8b6222c97158cfc37e0a68b2627890aa40b87ba6c3a1bb8cf8829862c016048615f377881239a8e3a2a7a1b95b9ca9e884513f0b9837e29d829a2c9a35e278902e4109b0e3c5a18a0ed513b4e682e60df8a760a68b262a78dce3878e263578bfa8d789e240b90426c38f168be83b65d3839e1f8821a39a8e7244e913e943491729b8915575c3ba85789e14e4ca760a68b2637193929078e1d4e4d02e6c39392578a43e5bf539357596e64e482e6941655b02381b5955ccb615165531ee8829953e3e225a654b2b88b69861c336861833e1a487ad867d07a867907d951c76a0ce62a31e2a2a1950cf8a3bb653f86c8e6594ec84e2c3653394c974594dcc1636465335d3a52f39e974994ac7e220a6527266906d948cb162d8651f3448979946cb1641a65176c3907641a61bb377a51286ea2b1944cdce8ac88123898e6a39c8d86943cc2e87b650b39a8e728ac8e2638f8e3a30b8bfa2f165071ff81da0f0650387b8e6593fc38693ec7f20ef64f7023847d93cdb0e90864ef301a4eb3278bc5346cdde346a4dd90ec1de90e8965939c1de09064e307783b5937c81287b8e69908c386908573b0ba82e64e383f6574548f523948a2a09739523ca7629a948d936c0da83564d73fc8f45345cd1a3458bc5934cc0a22064cf36c876e38264cb21582a242564c72a8a0bd824c37e82464c30df83b992fc89e29864bb3f5900d92dcf026c3901a910e4420ed64b3304887992bc2fe04964ab05381b5929c3020dc64a386390e5927c37e0e8649b3448e65925c8d63f56493024887d923ca5e0da648b2c18941921cc122216483224a31d91fcaa691ecc8638964772218c0a250647303184a98fec8928fe63a722b8c4e22ea3a591bcf1a2d8646b))) (q (q (ReplayFast.packedGroup 6 0x56eca1e56e96821f6997665e85d634885f6662568328795ba65d98ae2d48b5a5a0969208296955a4ca5228c84020dc997a09496915a5d97a5a4c5f263a56836528b4e2d69682104968f09785255a0d9862d48b4e2d6994a10481ae097998261c88be5a5968e5a455bb28798ae65e96824dd998a56e860265b56a718398e95a0c5be5a08d2e571cb522d595c55a0cb522d6967e63a820a095994959fd96e17f9979571ccb666f55bb9c198ea65e937618399894ddcb522d58cb630b8d1d287c44e9cc844e28785b24dd84262d48e7a5b092465b58cfe8fb8cb663653772d68b4e5718b525ae8b565b48cfe07998da628936f058a0b14d5c20a6284a1f287935662e98aa2d38b5a4db841209698be17c98a14dbc44e62a8a1e1f684026348b52177936e33b937626889ae5a953772d48b4e5ae89965aa536f33b93754d5c7da28798ba11398ca4d586e663087a25a25357631986a2948a329c698a5287d8aa1138b4e17093562879a0a4db95ba5af99fa1e8968556ecb5a2d395c62d496ba097937e07798fe053a71d4dbca1e170935662a844e2d48b5a65a936e5af825e572a7264e1536f6828b5267e87a256e96824db81ae686899259f56bf6208a5228c96bd9c6c36e4de596b28798aa2d48b5a63f825608256bf1b99a020db992e4dec32a51c4e4b41da521287d8aa9c68a1e392844e4de996a5af93762d48b5a082990d4decb524de81ae09596a664389a65a4596b06b93855afc25665a990d5a3c9925a34e4b11396bd287e71a4d5844e9cb8e4a9cc8a1e5af63ef2938a325add6b638956bf2d396cd5adce1e31ba1c1287c3861fe83be6c390763c990222d4a73636b8a1e5af96b626c96915adcb522938a32948a3ee5ad67370e187fa0ef8f2e4468e3217d8e519b1cd8a9b167332d596d9948ca6a9484e4b1139689287ca1e2688e4a25a672f113a72d9cae72a9cbcb5a572672b2d4a72707796c156ecb522d695ba07796819c6c5f24d559bf3108d1d4d5d8aa11398e69c6935661f99be63d8226100938566fcb522938a522d68a32095814e08080c666499c60db86e666f875e9c8c71a59e53571138b522d6825e9c881a24d5a71e63d59df17f99914d5cb522d699de4d581e64de59df08b99dd9c8c25e99498f6677822e4dd671f02c82014ddcb522d3937e4de89924dd671b1138b522d38b5a10481ae677a7175b396c265ac9925ac58e766d85b262f58ab11398aa16c995665685f665a995a17c85ea639994e9c4cc42841670f01984399c1cb522d6a7059c2cb522d685ee18199ee646a70705880c608466fb9be9a4268084e265f67032a98e259bfc6b21ae9f1d9bee6fa68784ea65e66fb13684f6661472b37d9a1d1c9c72a28987259bdc0d2031897d333c0668214b8784d888202185252dfcb7e2e18ccd9bcc0f29bbcff23ae615f1daa15d9baca5e3998e6a310874a12a665301e825299466e7343889625e66e32cd88e6339a6df21b89359b6cbfe02188859b1caa60b1a1de9b18a05939c996939639f2fda39d057c27e05780499b5ca0e2888b623c683b99b4c31220383f60f966cf7069ed2167a0119b2c542153815617966c73738302388836e6cac0862ff88816bcc5b202381c56b6daf27c09eaa1339ad96bcdb2a12d84e66bc5b2b6ca84ba7d76663007803a06d5acb99884e213284fa6b2666399884ee12f9ae1998e6626b466c37ba859670d5ec37b09fc27c585568035ec39b0855a15f9ec19b0dede1599f996f3dbce7c59c4e160a00d6f3e6c270a857e6f366c3165858a7b766bf1c4a6bb0a0868199fe6ba99f9bf215b9bbd99fc57a99f66bb7149f1a15a9fc59ade6b615c85967b166b770185666f466b300580360b466af004802a0b466ab12f84ca7b466a700f802207166a30d4811d9a7c0829a6cc0e11d52af4a292ae90f921d912ca6a91266973809c399a4ce027ea668f3b5908d9a2c3f20f755d329a95d19a1c7c24316683060824d11ccc1611c667f1679eb544ed13a3c7454b32d854999ee46e0ed5fd71649fd599dce027f4644783283a5899cf069115f2314ba2657b2deca7c885627ba667377f871a79b666f32d8541998c4d67a6658f1d9848677d626718e9ead80cc38696387ea9985ef70ba9d8f2a0a26574de0327639ef61b09d35763c6be1ae9d8d80ce03276086d27bb666b29c875543acd6243a66673038471998cf8e88d87a591ccb2a06283a90ebcc4291c439b0e68aba0eb665f259a65b2ac8b61995ce6e39c8dda87b4abf2af8ead994c14e06e664f05581b9992c09602789fd991cba60078bc20b38d968766643266a2b5247c91e41e663f3c990223c88b4a07788923ab8abe258643390c8f1d98ecf1e0608b2a90c66372a3833998ccc06365662727ea6268764d5719d8d563548e6998bcd9630489fd98ae1da27e8282989c09a0b3662362484a9987c18226a8241986ca5a0c3897e23c8049985c9862608a5a984cb060fa660f17c860e78b660b17f9e058e2c08a02489fd83bccfe) (ReplayFast.packedGroup 6 0x2d58b4e28c8e1e40f90ba0e595bb56b95b639e95a942ed0ba66698c6131825e62150bb13084f262c825e61d506764d84c2648503f2d58b4e3f4d03e5004ebf69884f66914b8f310849d1cada0a56e846a154868663f84de5b49a263f49a1e18899b663985b668890662f390b642e90d63af87d60e5992e1b986fe67e9a2a1ca8b8d3f4d6d2689846a13795ba63f96aa12b85521a18c3a12880ba6208622639813a014821a61b87d6063a1263f4586f5b49a26680846a1378b522938b5628c839664b86fe68a8e1e37e986261accfe60f56d356e98fe5aa846a12b8b522d695c631099b6127882a1ce99fa1e897e607996295b1ca4a62756ab56e846a63f9a0266584d2687862a1859a264dd99b556ec46a2d48b5a073820a54c999668084ce56e56a765384c2657567f0318499570c25a20e553312b8b522d6953263f820a8418c3a6879a0213f95bb620825a656553312b953256e991230e84a202e990213c986d56ec4f6640553312b8b522d6820a8418c3a54c825a65984f6657553356e953262555bb13e84f2690553313d84fa6214f3712b9a0e68f84c213c84f63cd99a542bc4de11a4a1f30e8a1d137e6fa54c84de42b9a0154ce6fa12b997a65f84c213c996e2929871137c4ae12c84da137999a292988542bc4b613984ae9be999629298813dbc0ba1284f37127849a30e80ba6254e8702e8499307da366828c1e13099a1307c4ae6829a3613c84f66229a4e292c0ba1f4cc3a128446b11a87da2928c1e1f48e862d48b5a5b081e657247d31f6883a11a87da2928c1e3cd938609690ae1f48ebe3db846a1f68a4a3078f361548a4e28c953e0e59532191992d42bc46a1f68a4a3078f361549a0a62286463da90ae3e895b942bca4a42b55bb68d86862938a3237a8e1e1e786fe0ca993d1f4ca4a54f8c1e2928a4e28c87d254cc6fe38790af2d3a7323fbd6d639e96cd1f4c46a0e58a4a2938a3264d87d238795ba65147d311a83963078c9215486862938a521ba95c21f487a2907992a9c1875d3cdcb522d682169ca820a3a1d90a3a186fe54c98e13a1d9022938a326478e1e56e4c1f1f6846a05d85e6174a0fe1f6846a05d85d21798caa29285521a18b522d58e8604e8fee42b93765718d1e59f8c1e019a70e3d08f463cda1264178f665af9a1a68782222f68c5e064898e5b050af6629a269c3821e42b4fef1548e863fb8b5233f96c13fbcb522d58b5a57381e65b14e8763a98fe9c38f363d9986a1914a4b1f6846a05d85521a1844e17985d22928e865a9a70e3d18f364178f665aa991a64098fe3fb991218096d214398ed61ac23a6434fef2f68c223fb56d363f986e08c86455aad6a69c38f363d996aa5afc21e19156bb02980f15aad6a69c38f423ad806605d8b4e2d69a2618a99965a4988208680a603a831e656826610456a765e96a66624e879c181623a185155a4c50e34d55c31ba86fe64c55bb37e96d554cc39654f533f468a24a4cf53571c69531324c7da20a4bcb0858411292cd222924b8f3508d65287c4a200c8bc511ac7da56e8a1e15486862d48b5611a8b8e2f2805a10e8f464178c924d585e66368caa34898d62f68d1e30795c26345357287846a2e38bca3248b522d681564d58216089820a82c99195a0c0aa10655c322f8c5d4d5c55211a8bca1a195ba01690ae10e4c9317585d22d48b5a4d5814e084820a031825665385ea6554bcb2e3846a2878b522d68bca17585d24d5814e324821261f80c617a98754d5cb522d5935683e95c263d85ea63b55c317c99dd4d5d9ee17c9919324cb522d696a92f2cb8e11a8bca16f98da61a8b522d58b5a83e98b217f98a20588c912f2cb8e11a95ba28785521a185e60558bca3cd8f664d5989e3a1991a17f99ae2d48b5a19181da07895c21438d294d5c15682c4e872d48b5a324c0b20844bcb10f8c922f99a512e3c55256e846a4d5969216f8b8e2f24c93105844210e843e3a1806e2f68be65a04bcb1a186021838bca6458be6324843e430cf464308cc92f2cb522d6820a9c1825261d4b8f16f86862f285522d48b5a1838b8e08282161914b8f016843a3d190c22e399155a4c46a5a493555a5cbda308a5f610f56932d48b5a17d8602183999263d80c605382112f2c4161548f6a3ce844210e843e016806e2f28bda2fb8be65a085be17d99d664a99f624b89f685456835a49a5d4d5c46a56e85521a196965a0843a3cd8f664d556832fb98de2f698d62fc98ce016806e61a968262953572d48b5a4d556971a18b522d6843e3cd8f664d5c64618382164d54b8f2f98b8d11ad5ba28785521a18b522d698be682969617599b611a8f4641796ba689862263f814e08480c618699955aecb522d58b5a3488c9e83e8d1e68799963078bda3179a1a18588be63f98825aac252082569762f95ba287855216f86866888be610f8f46430a6ca3238cc9292d5c6146446b1058a4a2938a5228c844210e8e86684806e68a892e11a992d5a4d89a6509a66696968327da6d9)) (q (ReplayFast.packedGroup 6 0x4081a609a67af26c824d9eacd8e9e9c86e28267a335f8d59505c64a1c35413505844e504679f05f83a5276c856276a4819e6e38a06e67973d58d122b88ae625ea7932958e659e3c1ce05d8269920c98e920678b06b82719e1c86e6506407901907d9d7c14e09c4f7727f8f7687664b707788d692d83a5276e75e276678321589db29c8b22276677b9de978d9dfcc0a21e677b358984d23dccbe23d6777265a0c59dce06a2449c499dbca423994e9f2a48e9d9dac9aa0935c373b282496cbc8565fa42476cb82453d5cd123d58b69286cb4a23581de2659c360ed8a1a9d9d04a3c7410711381051a6c712301996904cc2e604ca35a1a6a1fd9d8c52a174675f40890398c7c8d64068fd6286a31d9d6cd1226067572e98bc236567532e68cea15385d99d3c0e60cf674b023a4351b1e04a1b19f09819cba22ef8d95379cbb22ef8de6699592f2ef8bba213992d816c5164388525710e066710891281667471dd97559d0c01206f673f053a73b02c81fd9cdc7621d48dd619f6733027a45d9cbccaa153672b21f887a84d80862ff85259c9c6426a4671f3ab90559c6c7861de97599c2c09611e47333e287317eddfb6156a045107c41e10887b59c1c09691266ff07683b59bec44e1c466bf9af87059bac14e07f66a30a0867d9a6e136650668b126849e033989197dca923a7a37e27d65c705b854d041c1061238515970c42610b85d196edfee1a69fe595ec44e1796573303847995acd4a39065072e68bb6365566f204a36152acb9a2ed8d9151bd66e52a878251b64f31d487620c2867d927c2e6938648f1d0873e29864633778e71913ccaa150644b303847d90dcc1611e566f1e1878a59b64273018d918fbcf223bd99ed8edc9aa2249c358ebc63a78e613b313a139854e152149633f606a4225f6630b1fc90b988ee23a52c62cf20488298a8d8ae113a15390d812180cc0ba04960033058d957f8c77a8a95fd710987017eccd622785fa714b87b17b2c01200581fd70dc8d607783b68f889616bccc7231fa1ed6b6dee266d9f9d6b2c44e1455a6721289c629841a706681a60125a637b29a6216185567f85a63809856e7e95a5f70d89d66dd495b7fd9cc2256a001696ca2e2918369694ca3a9235a4f10c842a1d75a4729089ca19f875d690c55e7f55a3f801a01a2759d7568ae00680289068045a2701e812546dc9be2c8904940cd1da4778049230d1ba46d804903fd03223040fb03e800203f5a230c088e1481c7121c08d4e1a0520348092060125a1f489922a0125a1b2db8a3628f897e684cb060f65a0f2c8a33d287c42a28756971389695680c64e80c59fb0e1a5c167dcb2a8b351fb0ba91f967bca8e8a8596f2b8996d677ca6e8c259672a39965675c07e9a859c72c5a44966fc6c29bf59b7155a579612cc36612562f0bca505582d60a391962d66bca8e8eb59ab2c7a49d656cb5665647ab30487a9669c2fa9a2599b033a6e9665c1566bc54db2a394d9664ca9e8ac44430c4a425105c416110486b01a8869662c29e2a08b16278902e6c3a2f9661ca6a2c5a44d27dca9227d59830ffa5b965fc6fe95a597b3768dd287ba1b239b495f266889225759772c3996f059a3b565ac7121c08d4e364596736c877a382595f0fb82fa0dca18e892595b271884a2a98dc629859578109c3a244a035653ce7a49d594b2a08a764ba594749c8d624be59432a48b2e27e593f1f6883964dcdc69c059332118bbe2e88a9a27f89fa0b18d9564bce422c3434b0d28a6164add36768868e75259232aa8a61647daca6b6591b3218521645e4f240b591310da67e166a6b5643d90a7ec85867e1590b155856e7ff59033c583a963fe6ca17555d72c995d563dcb56271884a634cdde63458ef8019cee17c9fb963ac84e212a51d639cb16911a521638c38657458df0e090a9636ca9627f58d72a989c62128dce634c30229858cf0bea1a9632c7c20e083a1631e2b6832a261630c29e0a591dd574d5d20ee55d70a8837e57558bf0a79d8162ec3121d858b3204a05d62bc44e14958ab2a9a2b123cc1ee23c897d27dcb2e27f47ab27d88851e9c7aa2b487a5629e57209e80120b358a331da46142aca7642a4caf30b8cae2f1589f2a78dc6942589b07981da4e55897058a555222c0923028889622c0d609358870048016084586f14f8542005986d620c1e25924fef3fb96d9330ccc22f1587f2ea854561dc01e0715873023a69961bcb9a11d56d3055853d5b1cc0202384755aac51659856a730e849d571c6fa3875533491924289250bb0e1a2f942bcc02144906702084751cac50e1ca503f3d08eb603a4f373ad8f413afe5825fd4c1f4c68e7a4c04a531dca5c51cacc3a02e84a511ac7da294872a11a84ae3078f3618285fa17b8ebe66699ae66484f64dd99a93afc60a2e3a709307e41e294c72a11a8a5254c84ae18385f230795c631099c612884f202e987d307c4ae6918ebe13c96c5294c46a1ca90ae2948a4e1d786e641986ea19096a63078a4e) (ReplayFast.packedGroup 6 0x39c5c8f17a85f617c9df679da7127234cc327189ca2bd8afa33048872ff8885a74c90622c8861a73caa22de50db2758e8a4368d69a72ccee24f69c71219c81a70c37e8aa660ba709e569829c91a70e9c2183862a77b69c37228602720415306d81520f669bf009801604969bb78f84b277e6873a1c95159adc026005811d99fe67e9ad85a215d9bb5a6dcd421984f370178f3603c69b32f68445a5dc71aa5d69af12d8445a6acb0a0fa69a7344a22a94069a32ff8c89887ca8a887699f2c689ae8d5624b07ea249a66c38a0f66997747a1d279769931028b71910d01a6c3837e91064af0daa4ae0d850df17096c535bc2762758d420aa90de35b42a709d82a506fc03e00881bda63c02a00d8205640d902410698b1008835470c42610a851546ed1c246e87ea4664f373cd8415a61cb2a60969835658992567667b0df8a7e2c7a679a5fca7e2c7a26666a697b149851aa46c0ba12a5d3ba469d39a5dcf4a3bf96822e286619bbcbd622e80fa9bb886195ce572177846da5cc3f20be8dc6868696f868a96b28e83720da80b201f815da59c082a58cc0211e695f0fc8835a56c16214f695791a811a8568515a54c9ce27082d9a53ce7a5e5694b0fca941a51cd4e19d69432038835892c2fa86383da09b838a892693f0e182f21fa83c59c2c6fe9c2693b029805208680f1a2ec16215366cf8a182a24108f160e659179b3a8b9232ca1628888c9280ca9a28051f729d8b2647d991627858e30bc98e1a4dc64e1d99f45a4cc766121864e7d1482f203882d98bca9a2cda62e877650b2048dde2a5a509a4bce7a5e3692b00984a1a49cda26368d95a48c5ae14f691f1388ccd04ec13a0645ddf02e850604a5dd77b39f021329e9d74eddce77584f677746ab74e86aa7c266cfa47a6ce15f858271466cfa479c2e165a6cda47c59a167858670668bba47a8ba6ee85a29b368bb163a8b9a47dee26f4858a7c6691ba4684e21369e71a46de4e13a9e39a45d89292f4cbb32e8541a44c29642c690f27089ca368690b26ba46e58b5a1b36c877689c43fb07e9a1a0fe8ae22ba897ea41ca5a0f64ac72b183c52b4cad22b0820e0f16903268a8ca283a8ff41d83c1a3ec8ba21868f71ce83ada3cc5b691268ef19c867600a8bae12a46cb7649da21b29d399a1c3829a1627789d838a65768eb371a47d32fccbe15168e70a6a419688c402688653794d8709a38d8aa64d8e6a39c8d4e2fe8cada37e0b639a68db0c58759a1ac29a42c4abb0c08dce69343c30f083be2858ab9a14d01a6c3a869283cf26a149022283896990ec1de6c3901a8db87e239c8cfa90e50fb3608a9643e5a1b0fe9a1965bcb0665b656329aa561683ca6e68365c732fa5c5883ca8a883533f467933d97bc77a97b6647010a64554cc11a54c663f267a63d83bc98e83b661b0c1a6198fec99e8fe63c329ba3c1416ca7641664cb29ba4c9937cdde9376183263a181262c98a39c68d329e89b2077a8d1a35c6ea3538da18a3ca368a34e4b268a8ca39267eb077a7ea25968d3224a659a33cc7a38868cb268a36da31c99a60d68c30a799c543bc9a20778a7a41a889241da65a40690eda2fc5de95c85d1a2ec5926ef67a7959a7a611f5ccb32185256d9db6608c9cc9a2dc9ce272867941cc77241c68af036a8ada2cca9687760d7039a0d5a2bc7720cf68ab00c803e21281fe25f68a731e8e198dbd01a6c381de0f083be288a36d7ecca7e7ec68a323c804994ec9c694e469b1a685e1a27c99a539689b2669735a25cd12a1e653794d8701a24cba22ef8d9d042c10a8c4688f223a84d7f5c4327f5688b1448d397eccb167ec688727389ca1a06883a1397b5a1fccfa34d687b239898121cc87227f687707993f1a1cce7a54649232488979a1bcfe2426686b077a439a19e122219643b90e8a2225a64fb0e1a4f9a18c0d68c4665b3c99b0e4089076996896118dc1da18f852e1fc83be18d8f623c9645b2c6a4592aecaba2d8685f5e8a85b377881239c644323581de910685740690768d568533c99b0e4089076997684f239a51da12d3be26897e593ec1da93e6847224838696468432258a61828e0a20f1683f1ee99a9a0ee1ea86c68371928735915ca3a91549e30a689e185cc2e685c683305d827185cc78685c682f00780420b3682b82381c5a09c7c69ed682384d8a09a07d97a39a681b0168be6111681702582d9a04c0d6232680f06982611eac09a1ea680b1679e51a01cc1a2216803148a2d6145637f27fa37e87667ff26695d187fc64a87f67fb0df82969064d173458e759fdccee17967f3224898e23162730bc87fe89c4c0b3028c0627e62ab0bc87fe8a584868aa67ef02282d19fad0263cb83b59f9e1ca8a967e34a8899a4aa67df0a1a4699f6c81220d67d7046827182bc2e682b83b59f4e3221ec67cf02c80499f2c9825ef67c70b982f252f67c3568958e21595956cbd7da6cb97e19efd3f64f488564f8647791d89399eec1160af83619edcb2a06283a5091c2460ef67b3)))) (q (q (q (ReplayFast.packedGroup 6 0x1858c5e42690a63f88eb621888fa12b80f6158a5067739dee0ab850608596ba6ae4c5f12b8c5d3bac5527739b927228082aab4c5f2f88c5d3a2c0f6158857678f4c5701c8be23a290da3a48b8a4298c553aecdfe2f884fe35990d23194e8b01c8e8935ac276a5d492b3f8892903dde226ada5067728cc6154aaa6782aaa2163808e78580f6437a11a11b9e2678786f222e84fa7449e120d8832a51840f7154a5067728cc6aa9aaa20239e0a1639e16aaa9e322f79e226ad84ae03da15a1bc8c023069e2678788ba24a8e924299b96319492b01788ba219a8fa27488fa0b680365c040f712b85529419dca331aaa6aa8808e782858e785aaaa78c8bde7889ab6744805603d9e1e84da80624a89d29e986861b69e0e7848276350832a0aa8eda3baa97638a9dea35a850a6e940f701584ae154a5067728cc6aa9aaa20239e0a1639e16aaa9e322f789d6aae8ff23ae9e120ca8e9603d9e0e22e86da7898c0293d6abb01585529419dca331aaa6aa8808e782858e785aaaa78c8bde3a288ba7898c0211f9e121a186da0ca8d6e7835e239419dca331855202090ae7898bceaa99e0aaa8858e7859e221419dea17f9c86aabc25292a5e231548082aaa9e3242b9e26846846e78786861b686f27839d127848d4201c8dfe43688ae7886507161856e782645f0489e9300981b57a0c7161a040f703d80fa029821692a9c853facfea6e79b8e15d9ba921ac9d601a8e9621a5e73021a4d16ebc052242a8f94f0c90a08d93c14fad3ea05f81865645b9737f9e113facfea78a85727a04feb168857a7854ca73299e7a3809e91329cdfa37d9e71018eab20ab8ca63b880620208fea1579ab608c9b956e9cdfe7895b974d4976f06293e14fad3de062934d3faeab20ab8ee2154aaae3039b8e33d8c9e17d9bad3b8cee26e385566e14ee3160855e7724ca7329858a1579e15329db9e1569b8d018c552aaba44aaacaaaa018a1366ec86da6e58c0e154a15a6da9b9a6e880722758bea3a5a16a3a28cf66ec9ba26da89d63278ca63b889f62818a3625e9ba626a898e26993e93b8d3f626a9ba5018eaae154a44a303a15aaaa82ae1579e32744806227489d691740630ab855e78486da783aaae30385528569d1278c806284d9e1e2fa8e9685a890a78842afaacaaae7829b9215a9dce84d855215c9e3e15a9dce303a15a745806233da5067968baa79189d6aae93f605f818685a8fea3b882ae5db86c278e42af1a186da0ab827678d6abb7969e462fa856a773857278f8552303a15a74589d60188a062a5aaba91286da78d9e3a3a5a16a061818a37e934daaecbea303a15a74589d60209aba1f786da1169e3678e8c8a3a59e4e22e8e89941cbb61bd8472aaaa50636884ae027808237a8c862749e466ae9e4e2f588ba219a86fa1b8c65aadcbb633d6ab315481c1aabc552aa981c2aa86aab1bda565917e45e7876aa7aa9859215e9e09aa9de2a1579e51aa8db926ea85626e360a7046a0a5aa7c29a76464d72fc88669358415972e5ca6836a9b1108b0a6236a97037899e09063878e18a61aa4cdde1d86833a0ca0c5aa3c11a0986a8b224899e25a6a872bea465a92c63ea926a830a689dda9fc7f640765cb40b901a92064e72c989e185ec29685e8399262e5ca2626443060a4423b2a4e5a9ecd8aa2c48271f68825a9dc07a048aa7300981b9a9bcb3224e439f2c9829a0e76a6b2a783fe2de6a6733f8e519ddcb2a060a775a98caa689d4407101a9cda97c85626a9ba69249e8d045c1160db6a5b076aa51a95cd8a280595f2a9995da94c80a0ef64b70df8182265a4b5a93e4fa26ba46da92c17e09367af037a7ada91c29e9066a4338c87f63946a3f1fd8cfe38c8e5186ec37e86e670b305a709a8ec43210a8751a3ecbd6a3e6a37a798d2521dc6e21b686de2828bfe21da1512afc9a6948496f3c990223c88b4a22481e62af896da8cc21a0cd6a2f00b803a0816a2ba8996010f1cdb20bc87ea2a181de0e1a63e0f159476519311a89d65a358964d345e1ee34540ef3fc8eba03b58d32d598d143fc2fe43f6a1fa879dcda88c57a7ab6a1f782856a6e46a1b344a465a85cdce91f6a133739b457c6ccba99b8e6566ddf1a95f99b67e25f1b7b49f1a1589eb5a83ca760b9837e0a8a91290686b657566d307ea6d16afc17e44e46cf04b9abd1b2c80e1a046c71b286ce1b168df2048ddea37a05da82c9aa215a3c1a81e7022fe98a98abcb268ab6a030158bd222e89d6219a86e31869ff2a1899e3ff8ef68b18df288769fb2248a8e28a900a3808eaa88769f73738759a7ce1928d2807e0b669ef2e58c3a3688e21964c892964696f1fca30a8c8901d7e9c8160fc82fa669a96e0f9502737383028afa70291f87621d68c6e128802a847501f0e087c67e94ad32d288920798ad283b4ac72d2901e4098eae3cb8ac5034c0d212869eb2a7a16da79e10a38ea4650cec2ea1de8339a78cce62f1640729e8892266a4062d869df2cba0ce97d69db2fd8e19a75cdc6) (ReplayFast.packedGroup 6 0x20a50271da9ef53e1cbae3788e1319f8759382c3f620d4ddb01fa3f5352c7faa444ca7100883924acd621db8f85117d74624a845d317c29a556492b2c589d231796fe24a8ca6525817a35295e2205a5b65c1a2b21f9974a1de9e6d352cca65258d4a4e789d22c58c5e5bf82ea5c187ea0e1971626c95d1352c9d2329817a5258b1625b883a1f888161ee95e2a1a9559329c9d22c58c5e24a96fe496925e7e998aa578974a36c8ca64e7840220e970635281ce0799dca5cd4d4b1ee8402a4f8f1e3c88f063e4955a68699aa9f79661329d7060bc8a6a26f8b3e1fa838690f95d23c889a226b8eae5cda88e5c94c5f496925e37788125c18e7239a8cfa3448b0a5cd896e4e789a20788c5e7e995e21fca901317d49605e906e86695e125bc836a62817924ac92a301a5e924ad7065bf89d224a925a4978a6a317974a36494aa36c8bae3528dd2a69a5b239997365788cfa07982f2a4f896e5c54c5f496925e8c38d7a384a1b234d492b496925e5b88d9a37197065c5892a5bfa9461f98c5e3688bae2ed8d4aa69a5b291997365788cfa26682f2a114c5f5c1864e371aa06525817aa15492b204902621dc17a20d445f497925a5d0845e9d6887636387de8b3487711788123778e7249797424968d125cda75a39a8b022b98cfa5d188762ff8bf627e89365c58a9a5c98c5e24a949521dc45e204939211788123778e7249797424968d125cda75a39a8b0a2b997065d1955a2c78a025258876578906e2648d3a339972521dc81237784420c4875a1d883ea9c4887620a445f5d1955a5d0925a49796fe38295e22059fa651894966d2974a68e8a3a376997a3639e6232983f64e79702598845ea5e5e632ff8c7e27e966290497020fd939d68ed25a4979fa65259b4a5d2877a205a5b239c970638ea1b21f98d8e79ba0560fd8df64e7a04e5c08c7e59854635b896fe556925a4979fa6525876a7bd9705382d6fe5d08e0a51896e25bf955a5c187de1f0a5ce193974a7988dc66d08d7619d546355697460df82f22c797426d2974a51888361f8883a93087ba3c78f223c18ef63e483a20e99a1a0a18176598827291a80d666b9495518cb1e4e794628d09075382d55a5d1837e5bf8b1e38284024e7946241d9b0e8a54e0b5c197465258a8255682f22c79742496925e2cf87ea90f8f1e3c89b0e3c1904e3bd8f9241da2628ad96e26d2974a36c877a98d99ae1cb82863829a3a19288221c25a3b68e8eae22a9715382cd5e3638d7e382a1b28ba68571da9e5da01cb1aa4267db2c7837e91ba2959e9c05ea3e48e310088e17d5dff217a9f559e4dff22089e399d6c8129188d0a937665f27fa5d336282cd965c032011831a699653b2048761943ca9638962c30378892078899e092a2c225a65077d784e27cc64f71c584867d1c7661939f4e7d164db0ed90762858b6189cc4029f66247296a1a9890c99a7d6623f371a9d69438e69860cdc6a79a701844df3673186167e2608b215a1817d3cb562e3aa869a25ba71219ba524acb1a24a5e5b026887d793cb2e05e5e4b0df8a76a3941332018dba0ba8e32193813178cca8247e5e272a09e230baa8ad787e272965962d783e23e1c95dcb344a75a2618b029e44f973e58f2aa4f5d173caa43d744c3e60f88a5e2c2a5b16e9c7e67d35b9700f80460e4a5396adcdb2a70571f1f087555c3e2e20e087c23f08f128ab50a70a890a55c2c9ae93657032c782ea5aeca82a2b8ef641f946341a971543acb22a8250d3036a305429cb2643a509b2c782960e087c28c14ff30368fe30e1a0ad110c3f61104f7b2a080da19089a2078824a3b28ed240690829974eeb2c9a8693b6cb2a92d4ebb193a24504cc38604c4e8b0dfa419284ca128904d6f3d58d12318cae69194c5f317899a5c74c5f5c389925c24c572c68b6124ae856920413304ca2410aac0a622e80f29748c6503de50603d85620aa9dcd0abc97e34742ab0ab80f61589e463a280f61588552306809e846a15a11faaaa12b86861b69e3a7969d1678d8276792892a79385121429aba77b832a0158d6a3b682aa274a80524ac2763508bde12b8dfe24a9aba1419dee309871a31686623de909924acdfe22f832a31990a23e9879d0abc0f6158a5060ab9dcd03bc0a60178be222ca9d208a80ed1d1c01a19f42af0ab80f61589e4e1d18e8a03d857a1588cc6aa88552300a15a0178be2023a4f6aaa86861b69e3a7459e5a78d832a35b47470ab80f615887466ae855242b9e4d1d1e50603d856277342af0ab88ae03d856279242af3a280f615e856294185520ab9dce6e4808e844aaaa1a186f27969d1678e8dfe31542af03da5060ab805e15e85627739aba1418eea1859ded0abce8a03d857a158a50615482ae2e28c267739b9277b808e141aaaa78e9aba7968eba1a186c21a5a4f67459e362e7828282287460b682ce2a683710abc4ae3a28be203d857a158a50615482ae7739b923ba808e6aeaaaa78e9e5a37faa023189d1642686f224a42af2f880f6)) (q (ReplayFast.packedGroup 6 0x265a441117d71611788c62b1831e50c4ac7231845e1029495231ce062b18f56117955a23197362cc9b4e2dc939e0fe883620e87e21ee95e23ba97412dcc2160708b713d5d39a1174b7326aa2dd2b1e24e11749170378a860b9a40a3809059231c8923d58a862b1845e2dc8e06245899e03788c63fd9b0e406a3fe4e5a5a6078896a2588cfe23597294e5d396117538f9fc80d6a0c4917381845e556939e1039b4e4e397422638b2a23588920a6a5ca677891633ea139381ce065254b73117a33a2dc53970ff95e12dcd3962dc88565d04b73117840a1178b724e6cb325c953975d0885605e938f117a5a65c94eab0a68b262a18eaa8b18e0237d833285889e13aacffa4018c6a3aaa3354c8cb262a2a36aaa0525b69fa3a271851ab36e880283b4f575d2845e3d5840a8dd4f57117a33a05ea37537bcdce91e4d6f2a2a2092b1c45e5c58ac63448f56102972d2b1c45e66095e2117925e46a925a1178ac6103939d2b1d25a4e7845e9699b4e35b8a8637ba34e2de88362b98a3a1f8881239981e633e94964c895465538db22b153230df88920b99e4a953898e5c651ab496845e66093961038b7a20d9b4e20e95522a887e21ee91a9496cd6e37b845e66082163818f565c58a860829322626925a52180de82b837e554525b0858e063d5845e6608dee5c5820a4969323576899e0789ce5496ce065c58dee525905b077899e22482e6905a21d381d25e1174d6f117925e3918d6e381939a11799825778dee52497120b9a21e3bb9b0e406a3fa5cc8f573448f55381c45e6608e4635b95de37b840e9698b7a6d397225c495562a8973e381949139fde5a8e88361381c2e64164def3918d6e5d2925a117925e3818deea16845e6608e4635b8e7e2d28f564e3955e0bc877a079948251fa93e2248f2298f8eae4c889be1039b4e522538f1178e0637e8e0251e96ea5bc938e103a5a68d39b4e5bb8b1203f96f53d5c45e3d59e4e5cbcf562b98b7a28e8e65557d6f21de94852b1c1e60bc97162248ac692054338ce8179496c45e496925f102a9cd496c45e66094323918d6e49689d205e883620e87e220487ba4978e7d552ce0237e9d09496c45e496a33a522525b1178e4635b925a8ce973d496c45e6608d123918d6e3808e061de938e59b8ae6496538f39f96ea5bc938e0b980de267a40950cc45e6608e4635b840e6d3883620e87e220487ba2de8aa239f925e5cf948a1de96f5497d4963ba95561de9545496c45e8ce817a8934e7f5778e7e50c525310a842614651ab52195da3ba972d469cb2689b4d6f494925a11799922a78dc63898bfa2d391aa469a0be35b8c86842a30e553954a554966211c89ca2639ef5496d25255752570f48209494d2521178a9e82f9725494d74e1178d6e1178a9e3718e2666497367bb9716263925a6d28d7a4959252842525b1178a9e3718e2632196626648bfa2d3a90e11c925e4969ef77728dc687b997a666a13ea455eef5cd845e6648a9e3718e263138d5e2ca971603fca6e215898e22480fd7a9c37e42a5e6f01180220b3a5f5798deee12c9fe5723c7c20e0a19e8b857470df99aa6d483b95c1e0ca67d56ff36e8e328b88fb73ed8e51292c50e292445f11797455aec302385cea61d748770c08f6e0dc445f117887694c96ba3854f8f077a8d2a32a8fd385caa6772971659896fe4e784023e3883a3859c8e5c19979772cdca31b8e25723c4021278f6e8d257071bd84713e3d6625c58402385883a496925e26697363e386fa1f74e1720e925a4978aa68af8e1a8848e162958dc2694a45631e8bc6856872a23ba89a65e56ff5c596622a989b203897063868e165bf5707496925e5c1909a9c05707598971603889b231b96ff5bf970568ed08e3b5a61d65ed97a7fd9f5a12c9efd65ed97a7b684c27a9597b12d84da7ce570759886426c59ff67b68f6e12d9f395bfd0ae05056e33728dc241c8e195aed25a497845e94c8876505e47e9038c86426cdca370907334ea4ee34d4f8f100a1aa0d88a5a0bd82fe043a8a1317e47e9038c86372997ea5e48771179746525a532426974e5b888765bf8c5e57894163e3a40e20e8d5e362955a1ee974263797053e3c8020ba96621dc90723e3a23620e87ba5c1955a38c838278e9c8e1ec54170ba817a0fd8d8a556939e9038b1e5ae9661317c8765bf8dba0ba925a2018c5e20e817a3628e1a903955a31e9662824a29a1dca1fd317c8061ee955a5c18b1e0dfa0923ba90b238c8f1e5d0828688d8a963628a061eba40e846941521dca823739b465c5974205e887668e95e2317997968ec0d603996629038c868e3883921dcdce6d1817a203831220ba17e21d597b0b983363bb9b0e9089705518e1ca0cd509b1179746525a53251896625c580e61df955a42697055c0c2ea41c54635258a829038c86357955a51896fe3738e262a597429a19705518d25a4978d5e0ba876a8b297422a58d763608e263728d3a93a8d3504cc76a04c4877373880e6d088754e4c80e) (ReplayFast.packedGroup 6 0x36a8e463a698c21aa8db64a44e9b1a180462ef867e00882ce36a8e462ee803e2ec803245b9186456864e0a88dbf15384aa75b9d5e17a9d511aac6860118bbe19f80ae00882ce36a8e4663086aa36f4e473718bbe2e888125ca875936fc0462ef868619f802200f80322308db71da864e7604dab3718b562118a9627f8ae639aa5b2204a595317c99a47246ab5c49b7e64a98c51a9d73274d86961a986a928ad076315495f266829a839a5211c7ca2639446574558e462ec8bba347803e15392e633f87f600c8656084895e1c78a2a7409cbe2089cfe73387a217a9cda1ce9cad28ac1e648a495f2ee803e1538bb200c84aa2079d027de86167f6471f33f8bba00f854e724a60e795465733f87f60fd86562039e89195c3f633f8bbe0118bb200c868212a929a79d9e6a1c69e0502bc0ae45586560fca9720118bbe1c787161a080ae4b98bba00f8bb200c854e12a820634781e22549c861869c81254dcda73a871a72b46571c7971202b92e64559b7e19582f24c090ee4b348df266a7d9236c45e644a67d216c81e20d47235bb9ed67ae855e6f0471f02b97121c78722a85929245092e626887e20088bba011803e2ec8032321a8ea49f8f8e48083f2633883aa5e8d1e31785c634a47231c780ae5c492e6008804600f8032a85929245089a2a3a883e4a7927e48087fa3e3471f02b8aa60088bbe01180321c7883e1c88302373a2121d6812619f86ee0db47232ec803248c84a61c8483f00f80320fc82fa08183e51c8d1425c492924b98022011803e00c820248087f207789a27389ca6a3284ce1309c351c7c0ae5c492e6008804600f80321f8871e4a49142268883e0be872120fc0ae1c791425c492921f892e6008803204989a22a98022011803e00c83720fc87234808f8e49f471f2a980222ec80320c08dce884812612896ba0db40af02b9ce61008bb221d9299107e46e93040af10088363ab92e6100884602b841e739871e5cf92f91c7c0222e8847a1c7927646c9266a5c8a7a266a7da47f471f20e87ba1c58bb200c84a60118bbe1a0864e1c7924a521a9351c7c64e1f880462ef87161a08aa6a5c995a0b8871e1c8a4f646847235d19dd21ae9e5d1c7c0462ef87161a0a4f647c441f4b38eae10787161008bb200c883a1ee9ce61298dba4b988922668e3239187e24b98bba00f8bb21538d1e33faa3e442911288d90221ec896a07385f21859f4102bc0ae107c38247a40af3ab87e25c49b7e02b8e321c787162ec803204684a603589d21008022011803e2e8992a10782da64f953211d9979107ca6a26f84024b9a1aa69482e29c0841e31389526fd471f1008aa691483720b8841e195c022011803e00c9a1d107d92a57440af02b931a274802201184020d882da62a86fa20e40af4b997121c58eae6df840200f8bb200c811a12980ae48d92d2a5c921208481e6a7140af274841e100883a0358c4e1f8802201196f202b8ff60b88fb2656a1aa47b82da1f6845e699901d107c40200880469c08e1a20e9a521be82d902bc99a22487162ec803204684a60358a6a26f840220f96f228a8ff63fe900636a901a31aa2be357883a958a3c21ee807221680ae2b28e2e2578cfa9199a6502bcfb236f8db62d08fd610787b21eb88da23786561c787223a69f3217c80ad3abd7124c0495336e88922d08a2a3a88eae44590562548e5121dcaa6373a19221d96ba8845ce72a9a47e29788e16dfdb7e4c05bf710098ce4845b7f2c791e969fc3860e091995c4d25e5d092fa4b99bf669f971223e80225d080460b4803e8dd83fe103919a06e91320a689960609b7d5c4c8d65d08a9e2d0918645691620e099825c49a66465916e46d8dba718d10aa8f5bf74b99a7e4649c1e011803e0ec83920e18b4e2719bf6699992e2c48a1a4555bf70ec8a9e6fd8ae62da5c1f103a3756fdca9e2d38dc659ba595286c2e62865a7f5d392dd699ce324c6592b4b9928b26692cd4a0d28a45090464a0589b21180220118a962cda65e27e4c572648c555d3ca9e82f574b35799915d0c846008804627da5d2650573f3628e055cdc7da95e4e072a68e055ccdd3664a86921a89f095cbc512a59572b368a27d5c9c3f6a50571b10288395c5c0e66a957133738b5a0c49a655bdc37e98ea4c12bccafa2bc8a612b6cada2b78c315bcca7a8bd513b0df8b1e20d883a1f887ba44ea2f95bbd6ee160856a7e356ef70785566fd56eb1f1a79d578c3a6090837a90055df1f6845d576cb1e631555f9f98399556c18a05f93e514cccea14c5553305a8d5553c82a20e825a184c3d29ce45ef7d5861217b9f31525e082174538f053a74298050972248856235a7f28b48961411c3822a28856060829a42550130b1a2513a3cb42263889226f8b222158e8e41190123fd938d524c3f620e548b8aea299521c766798548333b8d3151fc11a51ec5168d7852550ccc8634e539f12d9ff94e6c64a0dd53973738ac53d5c2ea193a1a5381c2c62814b730b1aa792b1ca9e91e48c7))) (q (q (ReplayFast.packedGroup 6 0x8492e639e8b1e29f89a22d890766c3919225b98c61aa931a48a927211786a72058c91084d1ea27d821202b92e62d986a60e08a7e39e922e4b4889226687f2079a65a0ef46a7084972608482fa2d692e602b89f62d98de62a692e602b821210089f62d980462ef86821a98c5e39e92d1317c0322ec84aa1008c5e91a947e1bc8ca5317cbb22e88c8a39e929e49284861dd8c527d746a700880462e882daa24a46a11e86a66534b6789c8b66205a9892d9c4022ef80461a08b664a68c5e47f864e1db9e5d317cb1e29fa43e9739b0e49990762668b612d9c4022ec8ba200c993e20e84aaa558c8a0088ba211d9d3a49149f7080930120fc81620d421308093024b99156084883e27d87f246649f720f89a229f8b1e2d8907627d922a1faa43a377929927dce7a4c6483f2688a7e47a8b1e2d890768db9229084d1560fc821220f83f24b98bba00f8bb200c880e07884aa15382063479c82721861a724421300f803208448c720599a5084c8160819d11080d25e4b980220118202084840e6d382d24648c5e23192f9254c7e283b48c74b38846263885676e829a47a421308092e62d086ca084915a458917e45e91260e08b2a66083fe23591966d38e3246189be2158951084c0221b2803e06e82024b9821223183fe4669132484904627d921d231c02200c8122211804600f9b4e0b488c6472903244b88560379ac1231c8c64fd9a6e4b148c7211829a7499b6a2158182452421347492164af914e0ff80de2679b4e3aa92d5080cb4e02b92e60ec820210386ca27d8b662319b962c491924b782e60e18e5a08491c9396e55292d9155231d19238b92de0e18b4223588c646d8f1e8c248c747793f64b180de2314b6720887e210383b21b289f6536802201182d200f83920e18b4e2ef89c62128032396a2ce64b8b122d9a48e94d9946401a2fa3c78f0631a8ff247291d29e090313fce4e68989269396cbbe2e88d92536802201182d200c812221186823fca5363c8994641390063969aea45292c644f91c9401d15a461a68645a4e5b008804600f803265988c24a0927d27dc03e01183922d3884621389c621280322a489f66508b2e79b86fa64b882a204831a39642138ed912d080d00600880466d382d296983b24b9884600f8032084820204895e644b9126453914a4fd88560a69d25084d0060ec803e00c821209a500700880466d382d296980ae2ef8ba29a98d9220e87ba17087da19f88361a987e246c916a3ba92693fce43e45b86aa4504eaf7ef9f9615f9ebd317d2de31792292f2cbca4594e9b06ba9c9391cb3664c4dbf271884a2a698d136aca8e1e28ff1317cb322dd495f27d997e650495392ea7751b2c846008884e00f8b3282f8a9291d893633b81b5195c81a6238312a6a40af4b9865608580ae008803e00c8122257917a1b291660388206078a7251b2c952195821602b802200c812231786c9257c0ae19586ca3ab8952257821600880320488c5f2ec8c5e12a9919317cdc62ef8046204875a19f882a1b8a40d257cdc6085802200c81224b9803e2f282062ec80321288bba00f854e2ef804694e86820789a8e6a69a8a6a5871a1868f7a48c4953195821602b802200c81221b292e63ab89a23718bba00f8bb228f8e26254895e15382061288bca6bb9b021859aa12f2c0de0369235257c6ca3718a3e91e49534b989a2321917a085802200c81222ec916603884a205099791b2c65602b97124b9931a2578eae317845e1f692e62ee8bbe0118bb200c883a20a8bca0f486ca2038d1e12a81e233f89524a64c5f268919247a896f0e08b1e8ad817e1f1a445257d7124c092e65c480ae19589a249c91926df98c647a46ab0e1a49d195c6564c680ae5c492e6008804600f80324558daa1aa915a4788c5e477895e23082ea3fd9a7e46691ba574495f1aa80ae5c4915a4b991564788c5e6df972641b91991aac0ae36a8bbe01186aa257867e391495f4b9971202b915636a86aa20497260e0802201182d26df803e00c821220a87ba1f6896e36f8e9a1fc9222487895e4844ffb832a2b53a6cbba00f854e3a6921e0a6852e7594e9b3ba92ea94992c536fcbba00f854e45887f2079852e72e4dab008804636a9b4a0b346ab0e092e65c480ae4559b7e00880460b48dbe1aa91863fd916e45882f21faa7fe45e46ab5c480ae6df92e6455802201182d236f86aa0a68ff64ab9b0e4b1907699046ab02b915600880460b48bbe1a086aa74683f62ee802202b80460b4803e00c9d6e153821275785f271c46ab4be971202b9b7e45586aa00880460b48dbe6528bba00f8ffa153900649887e60ba8e9a5d191fe20583f67484e9b1e88e99401c0462ef86820e090061e88e9a4a650070088ba28558d5e1c38e1a1c287da32184753fecbb200c84a936fd18a4ba829a36f92922ee803e2ec803215384aa1f98e9a1e890b24888ff72058e093a6dd4e1c69d6136fc0462ef86822ee803e2ec803236f46ab5c480ae0088bbe011868619f82ce) (ReplayFast.packedGroup 2 0x2efc40e6d34b67103a5a5084cb1e89b420308082124c049f7211884e2ef421308492e647a89f64648b1e2d9928a8d54b672c78382211884e41d907a6c38f068988e7a49c931a2d987ba1f683a20e9845e0a681769ed92fa4b78bbf2cd89392d9e2ce4a6a43e48a83f686d49f745591ea)) (ReplayFast.packedGroup 0 0x2bc0ae0809311))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,256661320673644413977103364),(24,14041632284717),(43,54101563),(50,62754447),(52,30922330279),(59,3840672102620681),(61,22859012653),(62,9293627408785417),(63,2093335735418264137),(65,6451201581589127),(66,7612422758410375),(69,7611458537465989),(75,22588498057),(76,2290928897293041177),(78,4830535838628321796),(80,22181617672),(84,1589307898742986840708),(87,3500503850672786564),(94,14591656800300),(105,3500891359399975558),(111,14044990873741),(112,27425579149),(114,4511425704497862283),(122,3501489495608205956),(125,27836097159),(130,27690344591),(131,5174290599591316502),(132,5119507910001701913),(145,738988346639628114956),(169,4973807084423358980),(170,1108698586738673324548),(171,4584082397618343054),(178,566865395950370757179675782),(181,28501422229),(183,9859944751048721),(204,19248976242696),(206,9859951067148820),(208,31854777994),(210,2272956331817456446089),(216,21515020424),(221,5660817893912503325),(230,19524392069132),(231,9998206727893516),(235,32125832847),(237,19657937923086),(238,19662099985430),(239,19662099985422),(240,6351137682297994766),(241,2182526809497419281),(245,6730611074864262),(246,11016497343630),(247,13078217176214),(248,13078217176206),(249,13078217174158),(250,13078081645710),(254,30253334161),(257,59060881),(261,20075359784997),(262,10351222039006726),(263,896327513968417192470),(270,10277415978813956),(271,10280715588489253),(272,17548070171793),(273,10280715587439108),(274,10280715588487684),(279,88108),(282,58550957),(283,12392635386500),(284,16860476166309),(285,15691170269828),(286,15692244011652),(287,15692245060228),(290,7154040715702963204),(294,24471752326),(295,30917873831),(296,30914203270),(297,15829951401606),(298,30917873286),(311,58542121),(332,8530935482505890),(333,16862759955090),(335,45176458),(336,61429931),(337,31452124810),(338,32127669901),(339,61429386),(379,25544912939),(388,6731298269631625),(397,3874341426836497),(405,34273574542),(406,10770410850248210),(407,24060665864),(408,10774259140945426),(412,24474904210),(413,32528492723),(414,16654588274322),(415,32527967890),(416,32528492178),(422,1173105635710687685716108),(425,34273057439),(426,10068167183053329),(433,8597928101834805),(434,30252828304),(435,5921990066073608),(455,13449173914909719),(456,6696735056362541),(457,10911423485731878),(458,31320526473),(460,7444102608460729366),(465,32527967877),(468,25549431974),(469,2182844293613632026),(489,11052161512006698),(490,64326293),(499,4829585862192536068),(500,31316856454),(521,25548905120),(523,25280987295),(527,66928799),(534,34139095198),(536,11406618723912196),(537,11406619797654020),(538,1081101620936058874381),(540,7755433908709509),(541,8776738735734937),(542,30657321157),(543,28507736708),(544,30655220356),(545,31328406148),(546,31865277069),(551,30924181126),(552,8989152120498850),(560,3283766948358286364),(561,34267280537),(562,11547631627283976),(566,8316454204688524),(567,1750498318814559773),(568,14866129955985),(570,16247378221195),(571,61710022),(572,27835048587),(573,14183645927050),(581,2182562408059122193),(583,6362888918982235148),(584,8390194910039181),(586,4263158111562269),(588,1182781566487173585507460),(591,31729223820),(594,16448427742887),(596,3445226930200943177),(598,16374315118640),(599,15490522110117),(600,11757088458443790),(601,11759150178276366),(602,11759150178274318),(603,1750215465683399185),(606,31998186694),(607,27836124302),(608,31998186638),(609,31998184590),(610,17555464748174),(630,2183831177381321289),(631,11969020535539732),(632,6128983214411495961),(637,28642215564),(638,16797136956100),(639,15147331848340),(640,16797136153241),(641,16796599290004),(642,16797136160916),(643,10105486972067342),(644,295398763534954846256378902),(646,1126911498020117295633),(647,8530729735639207),(650,28325466644045),(658,61165193),(660,1533409089457764889),(686,33468270233),(687,24202297252425),(689,33484817065),(692,600830489276729248988694),(693,7786519121491432474),(694,16042700419222),(700,17281662946454),(728,24202299093072),(729,59087505),(730,59095256),(731,30256771232),(732,17139791915673),(733,30256742033),(734,59093152),(735,25028546304044),(737,15973573823145),(739,32125833383),(740,7011619336587609122),(751,59091601),(754,6872517841003017),(770,16317309628629),(775,34150123129),(780,8213862748890262),(781,15421656855129),(789,24202298039885),(792,34290916573),(793,24755145314344),(794,213845),(804,49900205),(809,49361553),(811,4530145099213014178),(814,65886379),(815,27291375242),(816,4295746193206367394),(819,10280714513697293),(837,1206476770245366554131618),(838,4602096380721852066),(850,1173027688467325008409),(853,17549015738547),(854,17212950832818),(858,3588920376148969138697),(859,9856644067895313),(870,33350330548),(873,31998188230),(874,2181820919266419214),(877,3211774283601949204),(879,17552106155673),(886,12389946040457),(891,33476931241),(897,16796192172697),(898,49888913),(900,4440069732687752338),(901,8672216411090069),(902,65399016),(906,208757),(913,17071072446105),(914,3418735867608593),(916,13449173917031486),(921,34291182830),(922,34291182782),(923,34291178686),(924,34290130110),(925,17557085609150),(927,14595961208985),(929,24471752329),(930,1587452352362983956),(931,756918155005587818320406),(932,207685),(933,2999707120820720249348),(934,27566103185),(935,32808217236),(936,7732335187937758230),(937,64317077),(939,6626366296447530),(941,207625),(942,295535712162958065968365078),(943,34156429370),(945,24472539303),(947,146193),(948,217873),(949,221969),(950,2784864855931409),(951,201493),(952,5992634760847917),(953,207637),(954,2994940296313369),(957,215833),(959,199475),(961,213789),(964,219933),(965,221981),(966,181023),(970,219935),(971,221983),(973,665327331016819347974),(974,203557),(978,199463),(980,215849),(981,5588619562386745881),(982,1163753641890538370178698),(983,217901),(984,217903),(987,30914203273),(989,4476100595728869524),(990,3876957332976145),(991,17143962644659),(992,213813),(993,8140671262207122),(994,211767),(995,1750216843839684113),(996,215863),(997,21379690544654),(1000,203577),(1001,204601),(1004,211771),(1005,11091820987079742),(1009,17131724417160),(1010,201533),(1011,1475336386818525848954920),(1012,17488091881488),(1013,7444245549811274778),(1014,10770410850248213),(1015,204661),(1016,1587346799245663240),(1017,11442425605167148),(1018,8316453933619245),(1019,17488091893800),(1021,66928273),(1022,19598090975769),(1023,215881),(1024,217929),(1026,7786378383466204182),(1028,14661583975062),(1029,217933),(1030,211791),(1031,11056284949043741),(1032,217935),(1033,3416945937627673),(1034,207697),(1037,215893),(1039,5279627789579062276),(1041,1533938094405071377),(1042,7516303143849202714),(1043,215929),(1044,7732475925962986522),(1046,2784589441151505),(1047,208745),(1048,201581),(1049,15691170269833),(1050,24202299085329),(1051,3419217037377049),(1052,8636832474039458),(1057,220001),(1058,5912985871642284561),(1060,1750498381620848652),(1061,813190783305485917192),(1062,8777915305133218),(1063,203625),(1065,2183901133802596893),(1066,4087236378506265),(1067,31317904009),(1068,1659510221278818836),(1070,19662107328025),(1071,17075365308565),(1072,20149464254508),(1073,2092772301066222106),(1074,8989152118129817),(1076,435012128997090793891857),(1077,203637),(1078,567765169637493801232900),(1079,16037049354893),(1080,31320526479),(1081,1968078748044876128906),(1082,2093335253306581512),(1084,603204246493442935081223322),(1085,6838365632402564),(1086,17141943347917),(1087,4439367835569164935),(1088,211839),(1089,4439367835577029255),(1102,5636169491821068),(1129,9998210889430041),(1130,4476809654866487),(1136,44385928),(1149,2292091768809470489),(1150,9857678894709273),(1153,6627193233942674),(1171,62215821),(1172,60904099),(1173,14181890072719),(1174,3826239727398295560),(1175,115353),(1224,785430348292074779144),(1231,1552287851583564167184),(1237,3284535427102428700),(1243,62740111),(1245,32139230891),(1246,5921427532294665),(1251,7262022546824845),(1252,49376927),(1253,33479290537),(1254,5662827526694398493),(1255,8169927603408421),(1264,3680009421474503177),(1274,8739762410117645),(1284,3266422002887440408),(1285,17137232331929),(1292,65394857),(1304,10033596720490504),(1307,4041570018404909113),(1310,12529670623366),(1312,62495405),(1314,4403548216751642792),(1315,1750498175462418449),(1316,49364625),(1317,1884960701038890131594),(1322,33350342356),(1334,28494066265),(1335,30104662613),(1344,813100675710062962705),(1362,8600948798943758),(1363,25270490249),(1364,32939009701),(1366,4582844745842440717),(1367,812739575612828821516),(1390,34156429340),(1392,25271017097),(1393,8777842682063509),(1396,1750392832935080982),(1397,1071499418283345197590),(1398,3418389583510041),(1399,49637932),(1400,180343565067147088731732315478024),(1410,24469110335),(1419,38400704017),(1435,66974903),(1439,24471752335),(1440,10351222039006729),(1443,8174409970164365),(1444,31988207241),(1445,2003297548416342053),(1449,31320527015),(1450,6063141479798824),(1453,4494256693794400930),(1455,10699422285438477),(1457,16034767653517),(1460,45176461),(1463,11842739051140),(1464,17144362402978),(1465,33484292791),(1466,5119330199421596689),(1469,1389292250501490705),(1471,2291703160174832157),(1472,21320097878553),(1473,12425382807745553),(1474,1750638916444369425),(1475,4474264344095261),(1477,2670921078056170004),(1478,59078809),(1479,2182844293479414298),(1481,48053905),(1483,31320001161),(1485,16242135356044),(1486,161565),(1487,17139789556377),(1488,17141404632728),(1489,1749582213826227220),(1490,34290909813),(1491,65389261),(1499,7187513558179853),(1554,8741145934869076),(1562,17070112436335),(1563,23130362021),(1564,16309645560461),(1565,14041901505162),(1567,31049471626),(1568,14177426481679),(1569,27690344069),(1570,9579574526485004),(1572,8142874722520726),(1573,32123213455),(1574,17139791922840),(1575,8989156282301602),(1576,4494115958587740834),(1577,6415946472304277),(1578,34290919577),(1579,15967257449096),(1580,34273584281),(1582,16930540702879),(1583,3211776070442574873),(1586,9998691797842452),(1588,8986886527348377),(1589,17140997254809),(1590,17140733544596),(1591,4087236386372121),(1592,1750392832942435871),(1593,1750392832666121228),(1594,66952899),(1595,6909079045310524),(1597,17552508808857),(1599,16249252829860),(1600,6146150981033273356),(1602,16225324520997),(1603,16240628226597),(1605,16243072505901),(1606,33464601736),(1607,15965241806889),(1608,1173419880323531782303894),(1613,34290913433),(1615,47536800),(1616,32808217284),(1621,4258307123239483448),(1622,17556937978518),(1623,4492422150982280337),(1626,4475607460997318804),(1627,8424348892370575),(1629,2310156276534588028047),(1630,22323175465),(1631,32928516757),(1632,66962079),(1633,6677218756628),(1634,1071661547869930533913),(1636,34290919649),(1637,27425327757),(1638,34291142295),(1641,25543128217),(1642,9999035523676692),(1643,19257708261896),(1645,8316453934626861),(1647,8597928077978133),(1649,7984500744212),(1653,5922058382938758),(1655,1876493624525753364),(1659,9859944751049745),(1661,9997661133616145),(1662,2202018058281445919),(1664,2181857343817667615),(1667,23376050819604),(1668,13971570371726),(1669,15489719176334),(1670,21319292572191),(1672,14868013200017),(1673,11564236477062),(1674,8317006083553328),(1678,6361796890916559880),(1679,4402422312391178288),(1680,4258094769580038669),(1681,7436502377770130),(1683,33065617046),(1684,33193800340),(1686,28361962132),(1687,4400730155536113676),(1688,8601227446249517),(1696,2289908344344033814),(1708,32123213453),(1709,4261164706184733),(1711,5173373463669519377),(1714,12461489343624),(1718,4258024414541537325),(1719,13079561179144),(1724,8989294794986146),(1727,17075369240229),(1731,211743),(1734,13078217174155),(1737,1750638641696484369),(1738,31326309001),(1739,28507671098),(1744,33484826837),(1745,33484810933),(1746,34290903733),(1747,59091616),(1748,147229),(1749,10104245042033684),(1753,5005812305239049),(1765,17209723291294),(1769,3429009950399816745),(1771,11406962991569417),(1779,8175715634696237),(1799,65389201),(1808,4259574310397581880),(1816,28604378947131),(1827,2291069634781395476),(1842,33464600712),(1849,33464595089),(1857,4402208040761703953),(1860,17549009960590),(1861,57594899999),(1886,4185965305452847133),(1891,1749476388784845334),(1906,65392344),(1909,8174203784155684),(1911,11498338456196),(1923,576701642920025920130074),(1927,4155611589918225),(1928,9857678891561489),(1929,9858297366852113),(1932,9858297369999897),(1938,2994939759442457),(1948,31863179913),(1952,32527688759),(1956,11839114382980),(1961,4087236379032089),(1968,8175716446294061),(1970,21244223109),(1990,34290096299),(1992,5992621179949604),(2001,316277776788966543950259442214),(2003,8989155071185063),(2025,17549547355801),(2028,11971014608316948),(2029,4294053204299113005),(2037,25280464532),(2040,5048294946381771284),(2048,17075377105061),(2060,11567324271236),(2070,12529670626952),(2071,17549015999641),(2073,33350321844),(2081,10280714513697284),(2082,850138490570293909512),(2083,8811378329066123),(2084,19670830431773),(2085,5588725115503012374),(2086,25543124622),(2087,25028545501227),(2088,13479879285156878),(2089,8772543756709009),(2090,147225),(2092,62740106),(2093,33735927442),(2094,16247378778820),(2095,59093197),(2096,33479309472),(2097,5984022775561750540),(2098,181021),(2099,15147331818117),(2100,174877),(2101,1750639125022396953),(2102,181077),(2103,3716535673136620047),(2104,8425243860378778),(2106,5622642505927118872),(2107,2292129223620727358),(2108,31328409797),(2109,14868010840724),(2110,17486887361703),(2111,62215823),(2112,4475783382857762964),(2113,30914203279),(2114,8989158574228642),(2115,32930355365),(2116,6626366581143600),(2117,33461973652),(2118,26486067365),(2119,32930621074),(2120,203589),(2121,207629),(2122,13096641922888244),(2123,11839114384521),(2124,55675557),(2125,53578405),(2127,4439367835572841607),(2128,12004201134830612),(2129,16860746438821),(2130,26488164517),(2131,31719771813),(2132,8174409967804548),(2133,2092772301059929108),(2134,15693453019797),(2135,4472477100292633),(2136,174873),(2137,8354875116201114),(2138,22280833894933),(2139,34290913496),(2140,4263157299952153),(2141,191341),(2142,1082837881437034504),(2144,8989158027117721),(2145,389390747736080220227266423816),(2146,10464724324998),(2147,11016496292491),(2148,17135753573012),(2149,15212553781407),(2150,24603868826),(2152,17556526153366),(2154,17132664728724),(2155,4602202693385159842),(2156,8988677133927586),(2158,19679011420697),(2159,1965296500801282052),(2160,4494221511301360290),(2161,33481140917),(2162,146201),(2163,9893138809500692),(2164,24474904213),(2165,10002063483222554),(2166,16797136956052),(2167,16796599294612),(2168,8386807884437007),(2169,12391577135651401),(2170,34289608370),(2171,8989294401258658),(2172,1749582148462719508),(2173,8777913827689634),(2174,181017),(2176,30655220373),(2177,16035842445477),(2179,1551520861901215186039304),(2180,33484288183),(2181,5660817893913029149),(2182,9857472864203286),(2183,9856648229432337),(2184,196431),(2185,5590769657777778198),(2186,8989020060222626),(2187,3429002803574500917),(2188,6128983214411520585),(2189,213819),(2190,7471476821518872),(2191,4602448570858699938),(2192,5847282178355238),(2193,17137901056660),(2194,3735817413719831185),(2195,59095200),(2196,14658763566228),(2197,14661852410516),(2198,14502291553137676),(2199,9997656972077073),(2200,9998691797842457),(2201,19598094151760),(2202,2263949626382899309218),(2204,34273571473),(2205,3897948306243662481),(2206,2180108357854895044646),(2207,65398935),(2208,11548799724179985),(2209,23380884744733),(2210,19532855917076),(2211,65392839),(2212,171801),(2213,38400704026),(2215,11979542804607061),(2216,4185720736740089988),(2217,9857679023157780),(2218,4155611589918234),(2219,9998210895723034),(2220,34290919640),(2221,24202295917081),(2223,33484826777),(2224,3875719578923537),(2225,5912387943879447048),(2227,66943159),(2229,2273153327120027823253),(2230,11428922413585),(2231,5639131018574353),(2232,11056628142729757),(2233,33481142455),(2234,121961),(2235,14864921996309),(2236,5173233621013901846),(2238,19662099985433),(2239,14661857919129),(2240,16248049867460),(2241,849633063622406318088),(2242,38401752601),(2243,8989155074337442),(2244,14868009003144),(2245,65392757),(2246,16930540709023),(2247,1951464593711159725300250),(2248,161567),(2249,4602449396168492194),(2250,26488166565),(2251,5588619561984085017),(2252,16247378778764),(2254,115413),(2255,19687880539673),(2257,14041903602308),(2259,59095185),(2260,33481125529),(2261,24202299088921),(2262,19662106279450),(2264,34291154103),(2265,32125832838),(2267,14536653850295825),(2268,1803166914215944196),(2269,65389216),(2270,1108916346946212882472),(2271,7755433908447364),(2272,10317281478887464),(2273,595841864647958121852769412),(2274,15147331820165),(2276,19657938711054),(2277,65389276),(2278,14041896262276),(2279,17144229513944),(2280,28507736713),(2281,11631872741957),(2282,11757088458445326),(2283,21489539625),(2284,11765270238502414),(2286,31729195077),(2287,7568867561991580686),(2289,17075374246100),(2290,12389946037892),(2291,10465396724358),(2292,17212682104501),(2293,13560860188301),(2294,4259435231866885261),(2295,31729193605),(2296,171807),(2297,1206513730503195102030862),(2298,3534680502528812543513),(2299,10106235355671569),(2300,12389946035844),(2305,3419216906848264),(2307,65398953),(2310,1587452352362197524),(2311,58556086),(2312,19670831480345),(2313,17075377134292),(2314,9859950664497689),(2315,1750392832129249814),(2316,10104240880494604),(2317,16860475116164),(2318,7448935515048132113),(2319,38401764895),(2322,16310720350852),(2323,62216363),(2324,14864923570824),(2325,33193800328),(2326,24202298038801),(2327,6062176724128388),(2328,34288008375),(2329,34291184366),(2330,11635106588817),(2332,5118802502559740948),(2333,7755157956270212),(2335,33484788377),(2336,22967089928777),(2337,32939018884),(2338,16247378228876),(2340,28507736717),(2341,3811453721503374023194),(2342,34291182799),(2343,10068163423646225),(2344,1968078748045682224273),(2345,14868010840712),(2346,11839114910340),(2347,3897032068249493636),(2348,32939022533),(2351,2273100658525706202246),(2352,19662099986966),(2353,59087513),(2354,1533938093599765516),(2355,6777679134029016629),(2356,31863179908),(2357,1515747497146862084),(2358,3805184816374909514766),(2359,8987851014893218),(2360,10068163423644689),(2361,11970669802961433),(2362,4367909821669803170),(2363,4422058708693517474),(2364,8672011196655782),(2365,1206503970153385453972009),(2366,38401752593),(2367,38401752590),(2368,4602343361617167522),(2369,8174189284707365),(2370,8989154671685282),(2371,33484820693),(2372,4602447398061304482),(2373,19735533097489),(2374,24202297250321),(2375,34279888070),(2376,47270111824),(2377,1750639056303963673),(2378,96319),(2379,6274247152919083),(2381,4476100042206569620),(2383,4602484650471949474),(2384,159513),(2385,31856872077),(2386,59093195),(2389,32123213450),(2390,11841933744778),(2391,17486617615527),(2392,23380216818196),(2393,16860476164740),(2394,34157226730),(2395,4402139599398264877),(2396,3393051811661551748),(2397,12942121703469),(2399,8316453904472613),(2400,34150085178),(2401,34139075191),(2402,150285),(2403,11428922419753),(2404,1016014860525030355990),(2405,4439367833563511960),(2406,1182753896725525078029450),(2407,9859949053882897),(2408,19662099986969),(2409,59087520),(2410,34291167934),(2411,12515146230301),(2412,34291182751),(2413,34282487967),(2414,6626901549670421),(2415,12528158519831),(2416,25278367372),(2417,104107),(2418,3876132708717076),(2419,8322989976095),(2421,12527359780376),(2422,5173551107811849236),(2423,4261370867760654),(2424,10315903189158404),(2425,25543392915),(2427,4263157568387609),(2428,185125),(2430,17555591830580),(2431,8986267379913378),(2433,4602061611485199522),(2434,31987417230),(2436,13975596903566),(2437,16383068421774),(2438,3735817413583510660),(2439,4902630611648519176),(2440,4006810749037784198),(2441,4403268670215762066),(2442,4403268670215775896),(2443,4476100113207472788),(2444,17075377134260),(2445,9859946764315668),(2447,2649236575264828042257),(2449,4475326264253695640),(2450,15147331832453),(2451,14041762306692),(2452,27417975433),(2453,8988400770710690),(2456,23128252557),(2457,16310720352421),(2458,4263158245243418),(2459,62740651),(2460,6696459621133875),(2461,4186037183464370730),(2462,2183160605466438670),(2464,4902736442195976712),(2465,4087445900257821),(2466,7825802244214951),(2467,181009),(2468,6626360531646506),(2469,6624298947344396),(2470,16797807253669),(2471,16309645560457),(2472,32527967893),(2474,6625946055496231),(2475,28494080647),(2476,28494080651),(2477,11565311006345),(2478,32528492181),(2479,8601642183781028),(2480,4401293109648187437),(2481,17139786148505),(2482,16249252828836),(2483,4263158245243404),(2484,27831123601),(2485,1750639124755791386),(2486,31328406153),(2487,8319278156978890),(2488,30791802573),(2489,60661450),(2490,10877042236038),(2491,969825588630150713860),(2492,5857215541300956164),(2493,27836108423),(2494,8597930390147732),(2495,19657937923089),(2496,33484820633),(2497,16310720350869),(2498,32927468181),(2499,10277415978813965),(2500,32122162831),(2501,7895482984604200),(2502,12531135705625),(2503,295536007888346133676176406),(2504,6415108256059431),(2506,28507736745),(2507,62215818),(2508,28507736741),(2509,6697630563904658),(2510,10877042234505),(2511,10877042236041),(2513,2069320298299128047657),(2514,16860475116173),(2515,5047132831447527958),(2516,15760022902922),(2517,33350314147),(2518,17554119159458),(2519,11014615406216),(2520,12942524356651),(2521,5174431337616544794),(2522,4902630614198654984),(2523,34291178707),(2524,3537446405188655676),(2526,7895892067936864),(2527,31865280709),(2529,16798347274957),(2530,14110754415240),(2531,21512855053),(2532,25383432240),(2533,66962127),(2534,3970782161124006538),(2536,8813030684322482),(2537,22279223282185),(2538,8072368135432852),(2539,4903334301642531340),(2540,917737665011678831778953),(2541,9997661137811994),(2542,12460950106757),(2543,14595947268624),(2544,28507671068),(2545,24467488279),(2546,8387786356333622),(2547,3500503231390880388),(2548,5174429134292276250),(2549,11635106587276),(2550,3418942158421533),(2552,14178115166778),(2554,1016014860589587770385),(2555,14588969297037),(2557,14112771098764),(2558,1587452355316300313),(2559,896201096038465680406),(2560,2272252536000769239688),(2561,3418941755768337),(2562,8314513383508493),(2563,917737665011197660434566),(2564,5913550128744010310),(2565,14592731589266),(2566,10281334062729737),(2567,8989225404431522),(2568,8600133716494996),(2569,9997661003594266),(2570,2309849960703174187652),(2571,24201998485),(2573,5590769657777507350),(2574,4602273061315110050),(2575,10005362681592340),(2576,4439684908055109270),(2578,14175565029946),(2579,34279889606),(2580,14538715573272081),(2581,6273820743984153),(2582,66968759),(2583,34287940662),(2584,14868009003017),(2585,13975078960138756),(2587,22349963628584),(2588,17488072983064),(2589,14175547695119),(2590,31998188174),(2591,118895),(2592,2355786148309162302518),(2593,55405747),(2594,31719770761),(2595,34279889479),(2597,34279889550),(2599,10458400857624),(2601,65399013),(2602,14252094864528),(2604,17143954774676),(2605,28367743155),(2606,61429391),(2607,3393052018089203844),(2608,4088064381053465),(2609,7473256136221257),(2611,17144231348952),(2614,16930540708999),(2615,17548075676306),(2616,2356454123339489559705),(2618,34290881177),(2619,24474904231),(2620,16310720088708),(2621,16449637535375),(2625,13696692466830),(2627,32943220404),(2628,1659510224232135193),(2630,30917873289),(2631,5263905602373962253),(2632,25412061834),(2633,4422057950488651924),(2634,30914203275),(2635,15417355334196),(2636,6274233598241321),(2638,9293627406424585),(2640,48054431),(2641,32931145907),(2642,48053913),(2643,17478938051124),(2644,28367202948),(2645,2106339609069093991057),(2646,45176463),(2647,49888921),(2648,16035841395332),(2650,2281673397298207730831),(2651,4296553891904025),(2652,34290876057),(2654,15973836477092),(2655,2183160609359280660),(2656,14183618093596),(2657,15420568418845),(2658,49885841),(2659,27687461007),(2660,59095193),(2661,6415946715522068),(2662,11016496293518),(2663,24202295128593),(2664,17073763355304),(2667,5263726725977360900),(2668,10281059184822788),(2669,10774465299375634),(2670,6626090876424741),(2671,22586398345),(2675,59064473),(2676,5840507096467247620),(2677,34290916542),(2678,33484298981),(2679,7931355768891529),(2680,4367839246761165986),(2681,8989158037357730),(2682,34290913505),(2683,2301059709731463063719),(2684,4493056915609301650),(2685,17136699139222),(2686,150076495907169898982802989576),(2687,1989234463802587969233416),(2689,17556951386777),(2691,1660319602229131801),(2692,33476144821),(2693,33468273305),(2694,34291184335),(2695,5992634760847405),(2696,3068225480511735821),(2697,8740314044197406),(2698,8740317007768094),(2699,27691655311),(2700,2584130318511991168525),(2701,8989158038144162),(2702,49901219),(2703,26267916738107),(2704,26267916753979),(2705,813190148403008123929),(2706,9575652813709832),(2707,1750639675316125201),(2708,19670824137742),(2709,17140733536921),(2710,19670824137745),(2711,1959035444460190441996),(2712,4492423457056567953),(2713,13449173917015614),(2714,65389215),(2715,15489449953420),(2716,14038137638532),(2717,14039212169865),(2718,17139791915668),(2719,11056636599491101),(2720,6128138514196347417),(2722,11759150042456590),(2723,5957174572686476),(2724,17549015993494),(2725,4902700979855825932),(2726,34273575071),(2727,3391920056075041305),(2729,16240655489549),(2730,16861684124292),(2732,27418237485),(2733,16730702321836)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34880,get4 s34880 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34880 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6749236676468f54099e610d8176167867b176845d14dc4ba27082d60c789ce0b6807e61e84e602699d22fc87aa62d80661118f423ad99b208c869a03e44bb1a186ba1af868e64999f266e84ba67884ea1ea98b627385361bb99d219e98791eac08aa54467b54099e612e99e222e859e45f44bb2fea90d013c48201386864789729013c4b6270804e3d08eb612e8bf22f98bee2f699d267999f2678888a9b698b661e806602a987203a832a1ea992517ec22666c44bb12e98b6013974a67480763d08eb617e84b6120843619e987a02a987a674922266c851661e99d267688b208f9371488c21603c869b22c99d919ed9b217f98f248883d265444bb0138f3e3e984b61a699f212e871637e879112ed95212e85fa62387ba10d869a27389ca63099ba19e871201f89c25bf469b10d85fa12e988e63099ba27289ce7a0843612d85fa013974a12e8f3e3e9988e16598c266e817627086ee649839655099521ee84361e4878e37a831e1a68179550c7ba2728ade55085e2301a9251bbc9c2273807e1bb82d9630c48227089ce2908a46192871a1d798c2649807e633c2d20d49951631c07ea5458c31ee89ce0a183964819561623d9ca20899511e6cdea1e656ab85a890a6764fdf27089ce01f96fd12ec04e5d299d201d8f423ad8f3e3f784b612089c261e80aa61c84ba03a99260c796aa0b586fa1b799f266e8d4284a56ab05d8436672859617496a961cc23266c574b5d298b66769872021809a61e992602a823612e58732bd89c22b7a47621f574b3d1905e12d89c2024974a22199e15d2c9c20248c263168dfe92199f1013c04e12d89c22fc8be667499e622298b69c3858266c404fa6b804e016806e61e99265c2d70a65457339b698795cac6861a3a8b666e45fb67385fa66c571301e89c6273814e9f3570b27089ce5bfc3520b4503f27089ce9fb44bb12e805a1ae832a40fa9ad5bccb3625056ef1569c5115ed6ee15e9be615d9c1915ec5a215e9f895bbdc2e7e7857280456bb5ae8582164855e7b156bb5ae9bd21559c055aec5621619bb5579e1369c289f954cc9a658d5503301a90d521c03200f81fd51fca6e88c4f1b3c6a4f94f0c0de3f8539f2958e6225e52eb22c93c11b1c16207f46af1b186ae66f9d3e1af9db54b9c02a00d81fd1abc6c666f86ae1ad9d4945fc91245f52df0a082d14b5da5e7084ee33b8aa1d4b4c1daa1d486722e88654b1cb26a8352bf017a6ed4abca8e7f8517f01d917d0ceca8e0ce40ff2c880fd44bca8a44b529f1fb96fd4a4cb1a5c24f8f2678f8d4a2c816744528301da4d549fc302aa4526b100aa8d499ca76aa052632a4a9dd492cdde7c652372f8a9d148ccdc6a81522f160a91d478c9ce4785223094a73d487ca7693952170209ddd484cb1ea6151d321391d1480caf665b48f7172987105bc16e23d4cbf05b8cbd43ecb3643e51ff63a80ad47ccb428c751ef004a151346cd1aa1651e32919a45477c1ae9fd51d3a2a80ad472dc8aa569e0946ee222aa251b76d499f5033e41e12a80ce84f50833728c3a9c04ecb2e58bae3728c769438da1112c53e99b8542009844a2ea84a9107cb1e10743c33b28ed26c390820f051b30bc9745468c07a92a519b14b863a78251972f78dfa8de51876459185462c59e15a9f9d461c5e6117517f2fca5e2105517b024892e93451677c08df67c2515b16185926e148732cd887112fd15a12f9dd613084d27b7515b456a50613684ea7cf515b7a79e9a13d9ea912fc4b212f939d0e3e95a14f838e0f850c37099bca1619c69189c6267df860e72a462718085fe74345bb0c4a73516bc8ba2f5a8663da444b11285ae7819dfe1829ded16bc5ae17e86027a245af7908626795444b982880e459916ea5681621538bb6112868619d85ba16b883916ec5ba1809dc677c868e77d45bb7799e6a1a39e75112c80e982916645b81621538c8e2eda95a154a0fe458915a1f685baa488676112860279d916a79a444b7809b8a77180662f990c2112516f45b9e0617d9de945bc60217a9e2d459e60a77b9e561869e0aa56993e77b9e561869e0a98281621538bb619d9e364599e3a45ac71a5d651674589e3ea489e3a1a39dcd458c7ba20e515b77e9e3e1809e85453caa60fca451452c2da01282fe439514397986727994a131f0864e1fa83860bc876aa448e8a2ad8a1144fc49e6e9466f4ff95aa08583b210497f219b9b0e93e466f0df97f21f086864bf93023c091326138a9a67d982619b985a62aa50aa3aa9465f2913793d96cd19bd7f21a18dea97397ca204a05ea37866e9a8a62d44ccf028ab87c25fc448b113a1010a2c28a122512f2679501449db7a6dd857e6db51131579fa927fc9fa1bf89fd43bc84600880460b3a0662814bcb2f29135278ca762c98f1e31a974a27850570df83bd40cc0f679450070a5a83e86e4a2b29ea4824068a293fccc868c540af02b92b93aac7e29304e5b079aa51379cb366364c5f2c7837e26881de283a85293642033c18211) (ReplayFast.packedGroup 6 0x27398ce66c99c267884f603e98b66728a4228b99260e58e26380953904dd9b2001997242b966213d99e103ec08666c99ca62d858a01b800665c8a4228b844e141851267099e203e99260e581361ba99f23888dfe555413766399c22908a4666e875e1c6954503ed9e266399c200199722908a4628b86fe1b999f238899ba1d78dfe1c696f9021d9b267298b6162806e0019972021844e117408762d987a66c8232672858a01b800665c89c22738a4228b80fa177846267084f204d86fe67c80866788e2237f99524e084020b4413761e99b267084f267298b6162806e00199722918a2e649836e0e5832a504408766c800665c8426348808667a8602663408727289c602140fb66c966213c99c103cd98e021cc3a14c406f27289ce19f806e02199c262d99ba672800665c8a42291868a1d780f261e8082141a571021d9ba672800665c8a42291808e04d99c21d7868a065850aa58406f27289ce19f99ba672806e27289ce19f99ba03e98b6670813661e800665c808e66c84f20a3a962021428f04d800665c8196142916a663419761e99e2029976904dd9b2672800665c808e109972e5c498f201b99c204d8506063c5fe663413766c99e213d800665ca4361a340fb27289ce19f99ba672800665c817603e987a020a572141998e670871a1a299ca63199260e5956103ec9ca273867e66e99ca01b80f303599ca00199722918a2e67080f2649836e0e5832a50640f327089cea054087678800665ca14a67488ba599406f1a299c1013c00665c809667c987a2908a2e846847667499c230099e23888dfe13f8135002cc2e03e40076708436013998e10a84ba00199ca66c857e136800a30e806e3cf8fa603c98f218399ea02180fb27289c62fda4e903ccc3a27090e28418716143878e61e831e0ca9926654903e1748179026c22e676406f66c84da00199ca15f84ba10e843e01b8be6679400b66c8006672857e10d800a021c5d6117400b002995101bc9c201d8066674888a62d400b002987a66c8006672857e678843601b85d2117406f013998e02e99b213684ba00199ca15f8bda10f8f3e3e9807a09781220c79221002d9e266c84da00199ca15f843627080d6149966202185d222e888a674400765499b213684ba013998e270800600280ba3f7807a097992601b809a154858607099e623e888a67699d22fc84463d08e9221888ae049850e678409b3f7992601b84ba136843a3cf8fa6013998e02e807a0978126048850e0c79371002c00666c84da12e843661e809a00299e21498086029c8be676408701684ba136843a3d08eb6013998e5a5808667aa71263c409b01689c21548586679888a67499da2fc88b21118f423a48eb6218808623e98f209581c1002d87a01684da12e804e663842a27189ce10e8f423ad800a02198f2031814e012808a649832a1bb4087029822603c400b61e917e1a699d1001d9b2136853612e804e66389c262d8066160843a3cc8f423bfa1263ad8086063987a08c800a1a699d22ff888621e809a23e9926064832a00180e9002c232a4e80fa03c98f20ca800a64986fa1b799f266ea9b61c590e1063cc3a66c98b6160842a10d89ca271850e5988532176408762d806612e99b2136858210e8f3e3e999e248899e266c84da14d843627089ce2908a2e0c7808661e85260ca99261be82d267c8e220268dfe674813722e9699021d8b6013998e10a8afe2bd89c627089ce02e813606399d2021804a05c825a17e93f5063d8b613685824a0813f22b99d904dcfde64983220cb8bda01984ba136858210e8f464178f428498f323bf85361ee804e663986626e829a0a387ce63c825a04d808667489d667c86e266e818e67a8c225a58c5a22988561de8df2065865a1988ea204f8e361828fc21ec418f2908a460eb875a0f49ec904dc06612e84da160843a3d0a126013998e02e842a27189ce012813606385fb08e99d914dc4ba013998e2708a4228b853664985fa61e872a66c84da1e699e219e99f23888dfe5e0829a559467b14d99261ca995266c84da12e8436013998e17e987a1e691e20c79502679858619e807a097a15119ed50219e479b270850e59a829a54b472b17e987a14d992601b84ba013998e27289c266c84da515850e9b6872a59a99d21c58bf2275844667c8f3e2fe8fa61e68d9d515c53666c84da649806e12e99e2a6c8f3e3e993736789223380879d478d9b213684ba013998e17e987a02e842a10d89c6273868e54099e6161966217681a6689468f6788a4228b99f23888dfe59c45fb14d992612e804e663842a27289c62708a4628b80d6139832a0db945652985fa67c89d6674868e30e8bfe66c917e2f191e262d858251d8ce29ca51e366c84366798586176947545fc9c22fbc09222146ef676823e03e468f67c8a4228b99e23888dfe52b45fb12e8536649832a139806e013998e54099e6a068f423a48eb61a398b61bb98f202985fa03a46ef679842a27189ce031814e0128092)) (q (ReplayFast.packedGroup 6 0x627979112fd76255a83821f88812397881658084be1ee88221f784d64eba4fa3c79b0e3c1907667d97765da84ba969978d135d75a5d88ae65da84d65e38bbea6497863ba94b1135cb1e90f9b0e41d84d512fc81658088125d68e5e1f8976238b8ae612fa34e5e38b1e90f8f1e6c3a23641d901e117976a135ca7a2d889a634c8cee5dd44bf2059602204975a0bc97622b993ae93e81da3c88f266c38ef63b490765da84ba5e3a9929e594b25df820a35b899eaa5839673c44bb2c79069111c40e20e443f032a9d510ec54e06343cf2fe8e250a9cdc638e8e3e2be8ae62d582d6a0b8a960a99b423608bc63898c3288f83ce629442386ba605106ca923dd432f0c0a6a21d643232a68f750a9c04600888460b398d90a3c5f61839faaa2e9cdd09de10a85b41979c4a461063c5d295d845d04fc5d666d845d04ddd163f040fb6c284d680340eb239a3da8cc40a72a9a211026c5529134087154a66d01cc02682c406f14684be59840571cea365013c9ca271a4ed002c5063db40072bea76d000c9c20019972000800a01390ae5cba6da17085c61bd86f21b699d262d99e667c99c264999ba2fa8869013c00665c800201c99f201399d201b98b601a99e22f599c202180561bc86da64999ba2758e965aa40870019972000807267c99e26708dfe66c84f628b8a42388806e62d804e6748af62b78c0e679894616489125ab84565c840570019972000800a01c99f267899c237f8a2e2908e2201b98b601399d20208af62b7847e17199e6251805624499ba1a5977101cc9ca2708a4228b8c161bd8e26367406f01b800665c800a0208002170aaaa67c804e67499e22708a4228b87aa64999c238889d61b08dfe5e0406f0019972002808200085c2aaa99f2678804e6748bd61a186f21b699c264999ba37f8072350813e436404f0019972270a131002d9c261e800200199722918a2e01b99260db832a00299e2013808662d808e17080a6aaa949e1b099f1021c00665c89c284c99b261e8232013800a678800665c800201b99260ca8a2e291836e13c99d24af88ba244949e67986c254099f1013c00a678987a0019972000806e649832a28b8a460db89c229086f667c8e2237f9506275a132674400b61e800665c800201b99260ca8a2e291836e66c84f21098af627289c62708ade300800a62d804e1428c3a51a8bc602186f667c89d6674a7328468ce2250408762d800200199722bd8ade881a14a17199d225199e6244946501bc9c227380961bc82d9013d98e02a805266c823213c832a03a8eb2013805666e869235a405727289ce19f404f66c84f2000800665c86861b68d6a66e400b0019972300987a66c84f2000808e17090de11fa15a14286861b6992666399ba0ca8d6a1c68f9a1e3400366c800665c842601b868602180021bf86e667c99ba6708d4200285ca113846667980fa013987a01584f26788c3a3308b8e1c59195013c0860019972000808e5c2400b001997201b80021bf99f26708dfa002804e02699ca11787c656b400b013800665c806e00086fe67c8086270813622299d22fa88421b999ba35084221a1842627289c62908a2e37a8e226288d66142800a32390ce66399ea30a8b9104dd9ca66c99e6163845d013c00665c806e00099c21bf808667299b223d804e679858e04d409b001997201b80021b999ba6708a42291809a142a2d6663871a5e8409b12b800665c806e00099c21bf99f21b999ba3508086023868627089ce6788bd237f8d6638a8fae3f3405761e99b213e80a65a74003649800665c806e00086ea67c99c2015809a67489d602184262708a4628b950a0db9a5a0fc84025c4964e4fd81da63c409b001997201b86ea67c80861a199ca66c89ca27089ce9cc888a23e99e61638bde33590b63e886821c5878e13d84f25cc99e1015d9f2670808666c800665c84262708a4228b832a61e99525c4825e63c8056674a6da6788e226768dfe08b9401015d9f266c800665c8426021832a61e971263c995209789c2275809a4fd4003649819600099c202199b20019972109832a61e9712141818e63c400306584ae0a3992666e8276670806e1a18056663871a1e38f9a3e78f4a3bf8ede19882a62e28002106405706584ae0a399ba64999c201b86860019972141850a61e99e201582a63b98faa488428f065800665c806e113992667299ba6708a4628b845e1f1828e1c6998e141850a61e836e678832a02994c10a3c00665c806e11384ae67086866728fda3bf8f9a1e4a0ea380832a67890ae61e419764999c201b99b227289c22908a4628ba53638980fa292987a0db84f24de40fb66e99c266c8a42291998e1d784c29c840f30a694d1021c0fa001997202199b267298b6162842627289c6670813617781960a384c203c428f02189c2065a6da67499c203e98b601b99ca00199722908a460c899260e5953627599f21ba828e66e4323001997202180825c2428f292998e1d79355065c00665c808602089c2) (ReplayFast.packedGroup 6 0x19da0b6110a09a4cc81ce1d5950a53984ba41d907a4068f06aa283a667d94fe05d94f2346886e24e467b17081de3958e5e05ca31a52fa5d617081de1829516534817239783cb1db83c9182c5c2077918e4648e562d5860a19bcb0a2b98a966d08e2630b90f1182c5c207781720809512182a5d652f8e3a19d94d239782d654282a21f99d85182d4d20e087c246391923958e5e38e8e3e942a4f25428c420a88bc629aa156357a8a5170c202397817238e8b0a2b98b5666985c262a993648c8c2e368860a19b90f24ad92fe489842619e8aba4a5467b1f0871619d864e1fa82f280a97461ae9ef119bc8466568346636460b3978835170c1720808e5e1708835171d7f2595985a18297c9170ce5e2c299a610085c219b9655170c4023978b0a6698cfa19e85c217182a2593867f317868d171c5c233e85c61a6867e5fa964e1f099a919fc5c233e85c61a6867e1aaa68634497e51aaea2635899aa1f097f51a6cf0a40d868e7ec8d1260f468f344983519fca7e29a9851170d3be4fd8a6a170467b3958e5e38e8e2e2b983220a1832e19e93be4da940218293b519eccfa38b85c634486635f9983e5ef964a182c7c267e45c72c789a2317962a59687c20e08a7e89983a1080c1de3978ae6a649192463989e2b981dea64998251394d20e081721f09516080933293e8f1e3c1a2ae8ce9509080e9922ef950a5368755077c20207797f2660962a4ad92ba3978172171989e5fd45c70b9837e0a5a17217e97ea3bb8bbe6c3a6fe4ef427b3a28a8a5f6420307785c64bf930205c8e5e38e820209e984e94286765f2876a19383cb1f9a02909ed2fe4c083821f08e563978e3a2c28a768ab913242a8f0a6c38d5e3bda30a47e96565f283120fa8e1a93c8cae320a711080c1de171838205c87c2397985a2a38756613820209e860a595427b4ff8b0a0f284425f2864e1f99141080c5c607782023449839080c5c607783826168a8e05c87c21d5984e1e182020a5831e3978cfa2c28e2e19f867a609965609e8a3e0fa980e07380deaa2a2920cc427b3958e5e33e8e3a2c08afa2b98b563dd8662302886e25181768e2839a0b38f0209ea09a4068a62073a3b1171e33a171467f0e08b2a47c8f02898467b0b98382a14a7ea3c08ab289846632b9a64643b8e5638e8d9687ba62630f827a2bc465b28493b5171c65a39785c5196c20205c8e563978e3a2b9831e0b582962da8a662a785c23669d9a77087861da86961af98125f39d8a75080de93c9216197460b4bf93020a582e6284a30a5f28f229428ef661685fb1e1a63517bca7612fc3825c7420307781720a5831e3978ae6344820260e99828d3a33a592820a4b482d61fc9c79080c1720778ae60808a8a267898e12fa3968cea34e170c3821f094021d593f512fd1fe38e8b022b992fe609a1b233983e334e8bfe24d420307781726038ae6660a3968ce8202604a17260243cb66083f64ff42032b996568d396362679369077ce5e05c8b0a0778d120f282e20b983ea592962a08095d90f2c1720778d0a34480ae3978e3a0f2902676387861df85c286c83e260f96c29038c7a41c43e305c8b1e07783ca8988f026c3a30a05c81de0f295da26689a239793d238296350f2cd123978cfa2c297e60f884be0f243e307881e64ef962a0fd83e1170ea3a4a543cb8ad95da41d97e6406896a22497d9077c1ce33e8b0a0778d120f2a2b6576907641f97e64ef9b0e4068ef625a896678c8a222b397a20ed844258a43cb07783ca4fc899a4f443cb0f285375f984bf26697d90f2d0260f297be10fc99a5ea43cb0738b0a11083ca0b9830d0f2cb1e8988f026c383820ed830f59282032669635077c1ce3448cfa07789b22689805077e2b657690765f9901aaa297d905ccb0a55a84be0779602669998252c978e14d93ae05c83120fa82025da8cfa073926e49c97622b980de12e89b241d908e25b901a3b5845eaa2a61e090977e5dd81763468cf28cc4203a1681734eb8b0a66994b2660978e2c7975a0ba8172a7597929c69b265da41735d693ae5d887e62c299a652c99825e38b1e5d8838249b92722c08e2e08083ea8268a3e296830e0f2a2b641d907a3ec8f0620a87ba1ec83a20e999f6084852a0a181765dd978605c887201243cb268897e5df420320a83ae4db99825e38b0a66994b217083ca39597620e087ba17b979210f976a2bc84ba2a5907a080978517be71a17b9fad170cb0a5d68e3a19d83e279983ae99c453712f8b0a07796025d88e3e0fd84420f8975aa2e87e67869e4217d85ea7a283ae77f41df12f956a5d88b025da81de14d94b20b98a8a170975a1fa85c65e3841e266977e9478d12174ca5639c45c71038835170cae6170a34e5e345c391885c2266a5f9170cb1e41b976114dc1de10084be20d41df5da956a5d88ae64eb81dea64978e135cf1a12e43b30068125077c3b212f81de1048835077d76a52c8a8a4eb80de0b984be49b92725d8a7965df899e22481de1aaa3be98fa9fe))) (q (q (ReplayFast.packedGroup 6 0x19ece3a377a4f2a168c42128802a0c58e110f2c64e0f2442338e8e3e10844931d9864e124466f1fa8ee9198c0128fc465b0768da9182c2961df90d1124c7e61219e0d110c3826d5a4f90cbcaba4a3430b124876109ec0168f24203800a699077c99a83541730cb8dde09e8e3a93c81de47991ea2c08ae6a168c42937860a3048c0624d81de110860a3668ae638e8b02080827a0cb8dde05c942e56b878680091e647aa4f2a168c429378c122fe8c060c2a6a2563841a56a959633e8d1228a959d0c2d5ae1d68a3e0c28f760b3a38a8338946565958e7108c52149953d182c1de11095ae0cb8dde09e820250b81722b9860a1d68a3e0c2a6260b585c6568460b07791e60cb91ea377827a38ea4f2a168c429378172080942e11095ae1e18ae69a885c6568841a282886e3068bfe459860a1b48df6767460b56395aa56589a681845c71e1829e3589da1110c32e377827a077820250b91e647a817238ea9d6942989e93c82d6568958e56a8c420a7a4de171a9f682d802a00684423578e1a320953e04a877e5c544432c5829e5608b0a9588c6a41e860a549844241a9351182c29e958902e6c3a3090f3c3ce88445c728f83ce89f432f09e81de080942e560817238e867655d876a193832e182a9d637191e647a8b5619b432f05c81de0808e3a19d958255d864e50b95ae0cb95aa97395262cf8db21da82ea09e85c64d4865a28e8e725639b2626c80de2aba9fa344959d196c1de5608e3a19d957605c864e080942e56b865a36c82ea2b98f760a185fa3bb8f8a1f98f55196d42e55d876a182c2d662f95a1171c3f61f99e650cbc1de55d958205c99820a9e5ce549427b0778e2e05c9582080942e1f88e5e38e881219d957620595260e1864e1daa2fa3c78f2288d8f921ed8726186a02d080c1de47991ea560817238e8e3e2c288c65498202204867655da5ce56b99362a998a293d953d080c1de47a91e609e8b0a231952605c82a608088350a9d5ae560a5ce55d427b38ea9d664d923232b420307784022b98b0a23191e647a958205c8e3a377a8de0cba05ea3895ae0c88d9a5688d624d495264b987f274141df2c28202231827a05c81de0808e3a38f8e2e2b9a85aa64867617197ca5fc93024bf99362a998a244d427b08081de05c8e3a09e82a6204867658a8e2e1f88812585a2163ee8f92193922a489a182596876e1c9a02e0cec6027f942a705c827a58a922a48982020778e3e2b9a9d659682a6585892a0ce964d17bcbfe2fe89f90a9e9d65968a7e58a83821f08e3a2b98dde0c0875a9a883221d5964d09ec2020778172a16827aa758b1e2c08e2e0a98f023c19b0e41e85ee2d88e72295897a198899a38b97aa04d97d917bca1629fa4c20edd7f61fa97cd0a9e9d638e8e2e2b982a61f097a21ff8ae638b8e3aa7582a61f097a25fd92b64ae837e38fa35a3c78c6a8a197ea0ceca9a17ba60509ece3a2c08e2e2b987e2204827a0ce83b64a5929a86043b738b81364ae92b6860433b0df82a61f097f65e88a7e1db82f236ca35a3c8904e3e4872e1a7a2ea93342a70df99aa8ab82860c898525fa99fa5f0427b0df8f026c390568d681ce079a7c9080c27a0ce820207781720eda85a0a943b70ed8b1e18287c21fca911182e9d638f8ae64ae92b65fda1725fa8e729818a3a17bcc0a34c43b72a08b1e0a587e220482a63a290b21daa5ad0a9d62a0a3d026585427b0ce81720808296077827a5fc9656284a85a5f2427b0ce817208082960778e2ea1685ee103828e1f0962a5e893be0df82e61da827a1f8a9d618292ae3bb9b0e0eda4e2073898a198428f17b81dea16833a05c82020a58b560a38dc6a758a9e208a5960a98e26764876a4a5a9e50a3c40ea16829638b860a2a387860a38e7219e837e0b9a2a63bb9b0e0ed81ce2628662938865a4ef467b1e18a8e0a58e3e489922a58a96164daa22a0e0864e47e892a3bc964e3c18f8267d86d65908d5e9e1428f38f8822811828e7fb460b0a597f65968a125f345ef077a85a0ce820205c8ae68309b4e2db82d63668a3a2998e721f885ee1e1876a5f345ef0a58e8aa899da10cec2026608172077860a20597f2a75985a17b984e1f092fe4c0829638f8b022b9a85a39ca6065f28a3a302833a3bc8f06898839a484817621b8945182cb1e1828f06898867a41f8ef678ca85d19ec8162c28b028ad8e722978a560f7897a0fda849182cef241e9e328ad8b0a2c08816a168e722978a560f7897a0fd85c35ef89a24ed42030778172080944e66095122c785c252f860a41e99825448816a75951629f8b0a2c08b6239c8a5e29583de25e83f653f89a24cc460b53482025138816a75951624a950a66095122c783821f08e3a2b98f060e882863dd8a3a39c45c3077a859080d4d238ba85a52f81371fa813688541df33e81de08085c253495120e0860a5138d1253f81e61fc83bea278a0d182c1de08085c2544860a5458a7e2c794d20e081721f0918e4648e5e33e8e3a2c28b022b9867a) (ReplayFast.packedGroup 6 0x46dcb1e89895da3c089b26c393f68c2972659351af1f09785438c172438518b33b8e9a06b8d3a84ca6da15e85d90a4c7e640741b35fa982206c82925f0950a4fd8b1e0ba98521de879b6c99809112c81620a41b360897ea0a493f60e08b1e2d7844a06c879a11787c605f83a63c1907a3c6c4ba602479b324993e205841106cd7c24fd83822c781b211787c605f83a63c08fb26158e321fb901d06cd50a4fd8b1e06c980a5b289b283541b333b8c865cd81b28a8444b0a493f611294ba5d495da26c97a5112d50a40997850a4c44a54291423c6918a3fd964e5f0845e1f183822c7829290f8f1e3c88f063bd83a605d98521de99ae14b80d609c82661e68822a569fa9462ccee3a681ae5cd88893c6d1425428ff63c698520b9a71a7639785438e5b257d444b11290f261591fe3fd8b1e438928652e97a6584a30e41b8a36266a881438d64e1fa90e144cc7da44c50e354292f2438a9e634d50f35e197c24099509112ce3254297c285787ee36e978643c83f664f845e112852e4079e0a88d863a44296ca3948c86a1f50f343c97c145fc172919516b2048aa69448a0d459e516a96515b336a9e10a4c7fe5f0428b0a48289450d85639e985144dc81622851333a6a13247750f35428a8256892fa4bc964e824a7da3c88f925c096ca321a40e50c8d363018d7a3368bc66028d0ea3150ef87d8a61438d64e568868e2be899a60250df26c896d436c9a225b50d332186d5245c99e24550cf825a54217e50c32a7a30d426ca8a9064963078896127fd09a84d89fd426e64a579a436a0846d32e9a7561b45067020a8bd417c08ea5841f707d88e640f4db736d9cc21859f313e0c9a65764db717a85f272748c307e8e9e0fd826e09a807a36d8f4a34488c13d2c1fa26089862c1a90536dc1fa012a61a68481f5230ccfa07e83f609a826e01ea6d20858db604688c24a592b649b929e4c548c310a802e19c91ae230933ea4c91bd36dc1fa0fd826a09b807a0b3a6d219c91e6463929649b92b60a58db53abceae3d2857e1609c593d2e6c28064eaf7c79eea1629bd5159ceae3e085663d24f833e09f11413c40291a426359f8e86098503f00480260714fdf09788393f6db0a1599af53f3d2b24a889a64a94faf7259ed217c9eb53eadfca1839cb53e7db7669d832a70542ab01782a93a7c84e3a74f9b8019c2215c9f913e1c6027cb4f833ab855a7b64f4b7ef85568024f477769e163d0c55678f459b212884e25e80ad15dd9b61668576156858e7b145777b885767ab459b66da57e1669ad9158c5621174f3f193a8553ccc97a6258cbe25f454b34c989615282693c6d61257d90265874eab0b9921e40b882a6c38ea93bfcb2251f4ee72a3a7f93b7cede7be9faa1559fed3b7cede7e1857e7ac4edf159855a7b34eb734c8c2e34e4eb37a59e9a1569ea13a8cea27cb85567cd4ea315f85667c94e9f212897e02b4e9700780420b49fd53a4c03a61d4e57269841d38fc9a62be4e3795b86b2716855e7f346b3162855a70346931ac869275c46b396e869338d86b21a49fe938ddd761a29d6d15ec2664db8d31158c57a1588e3615796ed38dc5627f1858a701456316385921589bf1346cd1a74c4e2b17f9f2d388cee21174a130a58a11359c01e01082d9356c74e1ce8d5a2874bff3598bfd0d6c64aa7d434b0d6a9520d24e130a88b26640a28507aea3a9b480ae07a4bff2ff9ecd37cc52e1fd9f8d03dc0f678a4dab5b48d9f367915a77885826ea4d9f773a80a6e4415301e91a2054456f5ae856d365c53ea56816a0f64d6b824837e6af4c2302090ae9598e191e6cc229139fad167c7fa3ba456f1e6856e167aa2115bdbba15b9be5359d90e7ac85627c14d1b2f985627514cf33c1a1d5338cc323224cc300d801a06d4caf9eda0ca3154c830d4807e0b34c3f0c0a9f530dc3869f4a43d308dff2814845e164856270f96d27eb4c1b020846d304c8562699985302c56e75f4bff6429f852f9dd6a756858674b4bd31e182962a3955d2e4c23e0899b652e2cb968f14b6f204927d2bfc78a5f34afb0b98a821074af70da82f64814a431d48c422904af39c2972e3864aaf2f08da1291d5ca20296d9290c49e1288ddea364a231dba22d19ec67a8d8498b262967516ee5e60c483e616e8f868414a0f371817239a410f100810e0d849c746da09126ece1a89f870a1c38c7a3f187da419498b54f968a57296ce59e87c240982f204d87ea51c8e325d196da0a896ca491924225ad9368c998a9259c402046a9561458c0214848a733b8e9a06b91de177a13297196f1222cd3234e8d0aa68486b25e897e33e81ce8288e51210c676a518d528af445b004845a51e47cf07e82691eac2f2107479b5ae9ee27e7856a70b475707698811cbc2d64b787051cad6ba430918a7b646ef290a0e287d46d7903909a38946d3650a2023a746c38349a0d1afc16208146bb2f684ee82146ab2a58a610f5cb368cc40c303083d51a7d84a30d8a6a29d950d1a6cb022b9a6dd)) (q (ReplayFast.packedGroup 6 0x224898e67741170af81154a5d15a24d52932c9a21a8589265488c54600584751afc0b21af481b377881a62e51f3731a1e27e251e3044947903bdb1e810a03680e80ee73751af175905e177514300a82f692f5137175a74a17750e347f92264324c633488c628e5509313594e52ddd07a3c198c92b4ce1a31b8c7a842a1ee8f442d310c801e01084260b4870d26ee6ca04f43970a183966228fc5265cb3a65d48c733a8c7e34e488b078aa89187c61e16941ab06a95a119fcc86113a97909fc44e5cda64e17541d39d7826d06ad7ea0e081d226e81aa6088ad2231a1160a1827e4fd818226b8996424427f074a116453807e2a99dca06a8b5e2ce83f20be8b5a040888a0b6867ea548042011827e892889e4388a6231e8dc21bb853234c48c72b481d226e88c6450410f0af810d2b4c1d226e83f2a73984d286c52e18f9be5231c8c62058b0a39b8d1202b92f27e949bb5fa81d249789ba4fd964e488984d26ec1d21008a1a478964e613914221d97c204d89ba5e14a1b07481aa608a272593984e4a597c29f6899729e98091a9c40264f41d307495a11a3c012a9c428b0b98dae2028ad1075c7c235241d306a98221a381d266083fe54297ea478980a0a293f626a80de075428b2dd8aea0ffa19a5f0998261583fa60d91aa60241d78b7aa766b141d306a98222ca868e2d786a64bb92f654297ea59382e644d8dea7078e824fd9122060899660da796615a4221fe8f265bd8ed260289aa037824207581d20a249970b988d628689969fa8e2e4788cfa91951370b98b2a6148a8e44d93f646b98369e59856478a4221fe8dae3c78f223cb96f63c18ef644682860a599f646d99ee39497861ee845e5b28cfa1228d3544dc40e8d38ae22b98b7a6028a3628e913660da7966158dae21a51372d288d6224898e658913661591e236ba71d44dc1e68f9482f1fda0ed209c7da20b479b263a5911a9c37e0e0961d1a3d5a25fa950a613868e1e688262a0838206a982247c86a65f082ea44da2b641d907a3e28f06462845e1f6993e32483f61f893f6523929261582865b28dba321844e1468702120a83544dd29660846a706a98221a9845e4628f0641ea2b626991fe4b0913547cc80e3248e0a602845e4fd89a625b50f3269a7d91e6d84e1e6882706a98225e19296576479b06a9822593980a269a2b62be907a1f88f06324918a117468f56897ea1a3984e43c984e1a381aa6088b2a614950a5f082ea1de88261e693f5209d1424a5a2b641d907a6c38f0647c918a20583f6209845d4a5c9a66025287788a5425c0469f03584826b2468f1a781aa608984e1a391424a0c17259b468f4508382204a85a324868e11787c632b482f0fd882d462c382a0950e35b8a70106ac8fa06a90e2931984d438d18a96990e149fcf023ecaa7d21ac38638c87fa21a521792aa47546eea3e33f81e246e518b438840e0ff93f65d3918a60d950a59391af6028916614518b82f8a362cc88e66859eca91da4aa33b8935438c8fa06a984d3c6c29635b4bef1dda2a9250c1ce8e4493734e89362fb89413b3c52e30d4423108a81d34bc39a093cece09343ef32ea46506ac1aa56841b333b8e9a06b83ee06c4c1b005854d06ccc1a09c826a9b6936e34b41ab06c97ea06a9821306e132176488b4bc92faa98467f10087de20e427746d9b5293e41ab48581aa0be83f286892f2295a84e02b9fa506ad21606a964e09d8812918a27233e867e4fd4277593838247c8f1e6c38f0641d82763c693f509dcb1e100993e20e845e1ee99aa0e9828605d904e043826aa56aaa63b88ce611d41ab485817259b8276485964e46b81720e08b1e47c8f1e3c199aa0e9828605d81aa4fd91b61178cee3068a3a2979a520db90e2208888a39b50e320a85e6398972e34a4c1b399888b33e867d06ad04e100888a06b81aa5b4845e1f7846e3d1488b09a8272222845ea568c1a3b8488b33b888a3a642774858276438516b2a98aba63d916909dd8aa35e8aa647f92f209d50e3485a972371a8ea48c98aa2a98b5e05c8a0e368a46692688123538cfa262918a4fd927e31790e293d961149fd7b693d9779462cca646287dd26ee43e3c7a2363c187ea0e08b1e20e993e1ee845e30d99aa0e987ae46d856a157828619293f6773904e1bd89b9485d21645052471178d9603dc52e03d521748583f20be8b1e845914e21d828601f91e25f0924649f93f664f845e365815205f852e6e3527f0e08ca664f87ba11783a25ce8291491d1e20a18b1e5e182da632a5e63c087e23eca215485d142485887610093f65939223135980921de3523218aa67728875485c81e47897c2593813690f97863c78c9288d829211751f35f0a43e59351b70e096e944cc41220e43e33248a0d06cc1b25fa83e260850df104993d0f8d50a4378dde204a4624bc8e6a3448d0a2b98b0238e80ae937915a0f850df60291b65e19132593880e3828c924fd90de11751338c287f21358f1e4fda23644c845e40791e338c9855) (ReplayFast.packedGroup 6 0x37d95ad63ce00e614c4d27fb534b7cd8b0f121957519ccd3256e98ce03a8e626149c1a15889e64db9cc64d28d3905acd1202b8d0a340a1ee9d6854e971a66e00d816a11386722c3a83a2cd8d994d2cd1202b8d0231f9af288aa00a96c82224d29339614cd126238d3a02b8c7e142842220ea112095925544dc22a7314c1b90d8c1a44d4e63109842e04f4d77109946903acd3a3988d7647f8d3203a8d02633842632998f231ea75a2e3953e4de856241796c6614825e64f537b623854e15e91af009801604a4d7734e8e6263c953e18e845e35d856246b993e09782565fa84f25f04d7734c8c2e63c953e6338cb662398ba3478d760f5e1360f5a13135dc93e5659956130937905bc93e2ce816d072cd766d0416f05b81c9398ce6263cd43203ac0ea63a58e762398db0958e29398d53e111c6424d440eb6338d3203a856263689e611195b9279d1fe3428d122d58cb61098ff620a883a8b38e623978402153a5c699b802600d816a11384560c6889e19c966aa0e89ca36689e62c358db03a98ce34e85124d498735de987103ad8ce34c988e03a883a09598d903ad8ce03a95ba34c8d12623882a639883903acd32633988e023883a0ff8d3a8ce8c7e1428e2a053820a03a81b963ad8ce34c973e34e58e749598db34e850a38a58cf34c89bb04f8cb626e4613148882a1848839138c4e212c84ca7c544e37a884e27da446f5b1846e11d8d8638658c77ef85ea7d958c32d5851651e999a84f58bf3b28e1962eccb6a4a854d62ddcee17f9f61629c426870a749628cb5a8e1589f8709135623c5b26ac50ff2f189ca43f588b1e7a352428494b4928949620de7e1329df95e1cc420024e2b38a9cb617a9ca138ac5f238a577b08f8232712573f30b8c0232242af4db8cb697182ad1a8dc9673586a271d53df5de9b3608b9a9d428c51a310a9791e7d73e14946eb4288fa612b86861ba879e1e49fea0ca871a6c285067cd50f743d875d4f6cda628da0bd3aed65a39e965d0d3c2f23ae40b702d811e0d388394dedbe24de9f6d4e2d7867dc85fe73f53834f693de39e93e54dfd3824e28e7a4df587b7dd9f622759d5561de33a9cc587369e823a05042270899a7a0879a9d279c9e629845631778561089c22608c9b61619c12604b8aa643f44fb13e84c67da58536149ae6615c4c26c75853131984b13c9f5160dda5669289d664e58236be85ea6b9580b6029b3a13ca03d602c4fa13d9b1d5fadafa17c9a9d5f0dcde17c9fa93eacfaa17d85f273f57b780384ea7fb57a71309ef95e1c6021839ca15e0c906801577b08f822673c57730958839161dea27cd85867db4e8f017a6f248b4a6f29b8e8d01cc0728d9576f837931d5d4c1da4d2c1e64d241cb072854d4f3d636215964d346d3de21593cd302c3869d94be705f976d155cd1a2f985563024cc3330a7ed160c582776574b01ea45d5cfc07a854573b15487dd137c4de03457332e7aab55cadb568e4572320292c5521d4865198d390c8ca9a0c8a1d95c7c1ae09a55f727095f557ac77a57a51e30a1829aa2c81a9114c01211491e107ce3de07c81295c5c29a50448330ff8831378cd62618430b37883095c4cf6e099570b59a8d315bfc4564a64e776bc8c7e59a8e755bedb0a80288b280156f302b81fa3a756ef6c2821a73156eb9a59c4d468d1a2053a55a145450331480e214056e311385195b2c4861c956bb2398d1d5abcb262ca98215aac85248d56a30a692c15a6e7b209b5697a0e8d35498ccea11998fd376cdda49856732c6aa4d23ac19e23a4bd7095a4a90f3cdce0f348672f58865499c6de87446bb01686b9468c25246852372c9926548bc05e48d52032f6922d0b0ca9a0b04aef2bb920159acd0a3408d1202b8bc53aec7ea3ae5667274aa5d553cbaea7b4163058954d598c59aa8d561f29daa45584cdeaa8a45e72cb8a9217985d6055a7990c8cd4e0c855f7823a799579c286632495f8ca895d559c1da558c1e2591488b33f8889557d08641a9811555c2fa92855472d48de2a1048f323588f1550c9ae25b4d833718d823628d76371817294f4cf333c8f1d360ca96360a8cd23cc98e8ea487336288f10b0c2c221c48f389f88f154ee1c29035537a63a09954bc0da03796a24e597ad23ccd8a23c550f0e0860923ccb720b1973e3f19b2a38648c323c88c1542c9a6835550778585ea78f55034b28a2a4b84f437859dda3d0845d52ed01e5ce91894b0cb264b0509729b898e4254b432d0a495529e99a230496326889614b9d2e61c1549f0df8382589547f39297e551dccda24f546b87d96b5519cdca3708531515e4b2a298879506c29a1b0541306086c14dec9127d8537305da3b94d5c9aa038a6811b0c6c20e6533f07ea8794bec4860dcd9fe9a29f310bfc02612a424f09391b5040c2fe04083714bdc33608d839d4bccffe23252ef313a20d03acb3203a52e78a78701034ca6262480d14b0e14268352b34208f6d4abc9ae06098e54a9c9b2604529b2e58c7ea5e42bf)))) (q (q (ReplayFast.packedGroup 6 0x2ac0b6030918630085121588e6202a80ca0898fd22d5938a17f990605a40cb398918630085121589a0a6819b0a7069cc60868fd205a862a80540ab02d80c2461851212ba13602a822603286463daa12217f9cfa6a79cee48b9cf1032c5fe73e85926d840ab6c29c1a73180aa08680c9030c0b6068a88a02d80c23218519068c0b664680c3030815734e80b614498cd030c0b614884d220e80c206b819e0958d32955813d032e012802a0065be8e8d030c0c2032812b05585b295640cb02d80c220a883a02384d231f8c7223e84ae16181a204a88ee211888634c84c62708e62682a0127fb9f8a1859cc603283d249584123418a9a2f188be34f8d523519fea806871a1a5919523bc55220a883a34c86e6131c13e4958d123f4823e13146e7804a00a8019f8a2f8922e3258fe5161c0b6468813d134c0c2665883a134825604f44db29e8e55134c0c2665808e06e814e04f44c717a9fbd0abc5fe725412b1b99b09049d13680240c314580b502fc8baa1ba7a502dcd3a63a80c202d8e6203a8c6e31e8d3202f8dc634091fe59a89ba9d6a1ee96c89ca42b972e1318d765728c463a68a665b3967a5a790f25ac40bf03098ea34c8c6e0498ca6134808204a80b202f82ae04f44d33f79185049c0c263a8d3231e8c6e398812ea6f8aa620e83f2474a73a049972e51a8cb604fce2a844412704b8aa6398918604f807a32d9376049a1f643f44cb020a435030c0c234e44c78528f5a8c34327204881657296d65b3967a0bca679030c0b60309ae67cd8d327d9823e0c9938620e98e613d43277cd9f6e16184ca7a840c302d84c634c80c220a883a26e832632980ea51c84f61f883f65b1825616c81ae5f092125fa95ca0ca90b10c9c0c203a9b0a20a87e23299fee20e83f651c83260ca96ce5d195c9030ce6226e88ee136882a20e8e6226e88ee5b1905e16c846a4e193de17a814e03283d249580c200084d123bdb0a4e19e3e20aa00a6819a0a08d822a7069cc605380ca0f4925603084d323b84124748c25131c4c613d84c613498ce5b185b26368839136d8724e144c713684d202d80ea1318829136c4d263380b61368bde61c937e17f882a20e8d124959a9d2f7d6c616c86e717a9af9136c6026cf44d313498ce13684f715e8561136d6c616c9f8a20e82561859cc5134db0a63380b634ca00a20a883a1349c1a08d9385134d6c616ca1124958d123fb44cb016a1bd131d6d64e196ce29f823e2c78e7a2d896da41da2ce2059b0e59e962e57244c37da84f67d4435f13284c280f40fb03e84ca1319b3902dc4d202d835e13686e61588d3232d883a10093791b9c25e77e44db4619ea2097a9b9134c35e12cdf366129ae50d7d0ee02d84b20d784ca130a03e7be90ae5e085b20948e290d7c4b27b49fee134a00e42b972e20e86a6097856234c8cb64de40b7136934a5bb9ae602099a26679f367db8e627d484f67da8c0242b972e154868602d8dea04b8126619887200c8e0e87da6da7dd8c8e2f78cca42d90d684a8d72350987a1b99f4902dc4da4d296ee6b99f527cd84f67da999e6688c0202080b620e812e0d78ce15bbd34a6129f354d2c4da4d290ee5bb84ca130808220e9a3268da03e5cb812e61988720d48e0e06aa6da764a04a275a0355bbda0668290ee020883a7fb84d2803972e04b986621c835238381aa9b69a3d4d2c4da43b96ee4d284c25e0c56205885fe73756ef136934a13284c280f96c616c85ea7ea534b63c8c023ad8c8943bd0ee131985543bdb0a1339fed136d0ee7cd9ea21369f5143bc4b25e99ed112cc4b612c9fed3d6ca9684c4ccf2baa489311cb5602098650bfcc460bf853d32ecc4262e48bf6288f591aec6ba22f4c2731e8aa643b49071aea06e22fc8be6cc46bb22b88b26ce44ef6d89ca273d8c2e72544eb30986b9139c4e67c59ad613f9ef9139c4ee13984ea6ce44ef80f84ee6c748db241a07a2369c5130bcc262f68c5a97c8ccd126c49a127802661f4b0f32e8e65243ccba39b46bb2f684ee8e086b91aac9c21aa48db242a071178c5e223649079dc890e2419c4527fcfd25ff89b260940eb03a8d3919cca9227f416f2c3953d03ac16e8ce80ea19c974e31e887a9f0a00519ccd3203a816e633a33a802973e144a1326c2a00622c958d078c8b25ff416f34e816e03a8d3263396ee54f81e28039fee13484fe7cd97866c241e35bb98ce19c80ea8048e6234c8c2e4d2882a7fb81e220e534b802a01270685622438cb65658d1e0f5c3d624f41e331e8c2e47a808e62396c64179f8a15486865e08d0607881ae4d295955e0d8a62f1a01a34f8bde84aa17682756ef50c8671078d3524959cc6078959d05bc67234c8d0a3408e6234480ae37180ea6819a0a31ea10a87b89ba5bb8562072a13205b56ef3428d1202b8c7a87ba10a3218d02629905e8f490ca50b953e55d87727fb534b31ea00a2209781305d6ee7064673633867203a8e6234c95ba34480ae54f8c169d68b8e4d24c173008c16803a01a) (ReplayFast.packedGroup 6 0x646808220a925220e847a02c83d252186e911ec0022c38519055c05a00084e2348815611e825b20e825a14844177c5841681b44b36ef8416711447b00084e201e805a055847a33b8fd212c85b61308bce08e98c5130cfd22259c1a79c88d912cc0021388696016447b33b8d221728585055c05a12b800201e8cee15481560d78fd222f826679c8b0e0abc06619198b63da8f3a10582ae7a8435f26e88ee2e04157016800201e84e234885ca146405b000807a33b8cea1388d2205581ce016835e12c8ca611e947213a993e09c936e13044eb0fd953e48495ca8e4837e3c78f060e882960a6967687181a911ec0fa11e825a64f44b30d78002138807a016a5c233b81562bb8cea3488c9e12c847a4e1889605884c3419818d11ec4d203e808211e435f05580021388d223fb80fa0d7825a6209e3d0d7c002138805a3488fee03e815602c835d016c156000807a15484e234888f616f84d23fb8dea130821609484ea60884ee17a9ea20169f6913bdeb67f0805b2f6805a8dc44eb7cd9ed280384ea6c244c3000807a33b815620e84fe20a44b3324883a38692560f48d7a9b991d22f14157000807a2c3800201e85521388d221348fee37a815613b84b222f89121918f6a17f8f3a7a892027da44b313484ee2df89b9055c00201e85be04f407b00084e2327845e12c883a055807a096854205941ff803a00a18588ae801416722fa1121579f2e17f9cb501ec0021388c9e01e8c0e05584b20208476912882a20e84261178bde02c83d207f925647481669b9953a3f4863e1309c192f7c0021388c9e150813d089cfd218f84f5055c002138807a30384b202084763488fde0558be101ec0021388d221468002138845e01ea57612c8c9e0898ca646b8545089c4e20008d221348fee117807a95d989610b84b232793862f78ce608983412f7c4d211796b206188bd01ec07a00084e21a5cd22146407b00084e23278d2212c84d21a58ce61178fee01e825e4938f4501ec07a998822606d469733d851a3018e1a3fb44b300084e2348852212c45677f0855e71344b300084e232785663038d221a5861210980fa99984763fb938620a810e008a1f609982720f484b1159c0021388d2203e845e147856695d889662582664e145671388002348851e03e845e2f7892e1598be300086bb493813d159d8967b085661ae969d2f7c0021388c9e33d8d2214780fa13c8fed2f3dbe217a9bf11b9c6e67064b0f16d813d26ecb0e6d844e3138800283f938a26e4b8373182228024b7f08789112c3dc1a08b9c4904ec5b63038139292c02686249bb7cda01618a9cc5244c4d27cd9ed230ba00d089c03e089a6b504ec4760058341019ded21b99cc68018066105a58a04e48ef08e821e73c48db1b989fe80248bf7069be217f9b61225c89622fa00a5de9b3522fc23608e9b09225dc1a5de9a791bae702048461712ba00e7fb9d761ba8c65138c61613844b3646882a1f884b213edb4651c953e06a8eea57240fb03e84fa7cd46e7801890a802469714888f513ec0fa13e9ae5185c6167dc85ea7f2468f6de9c462759c59185c5f63e144b343b84b1130c17e56e435f56e883a67586160d784c1185df366149d79184d8726c29c1a08da00916cc97a4e788969404587994851d145cc8634d44ff0f4868e9ba44f3301a9d9138df367e2861a80544d31389f369aaa00d03ac25603a42ff0bf8b0d131d68e20e419b32e84c503bcfaa47c40eb03183d29ba40ab602a00e7fb84fe6c2405f5ed9ed1000c0aa34c8c420178002461800a853a712099400334c80aa000a14e26e400302a8d3201789ba9c48e9e31080ea10a883a20a8d3a09783f62e3874e1ce8c025b1905e1f4a2ce623855206681ae11a802a04a839200084d22878d1e9bd8b02356a7a29c2989e06aa7323fb851613caa9e03b451768a86e5134e0e25cfaa122ce40036419a0617c8001017c4d234e4053017805271144f7731a00e7fb81da3809659134d8ce02a850a34c883a20a8b8e292880e1d3874a104973e3f1a70a8af44c7a168ec5068ded26c2a0060688f350f5db0a7319fee801a00e38082a9089e1f69c041a380188ba80341274f781266c2412b5fa9b09030e35242084a902dc0127a440ab34e80aa32180b502ac0aa7db9f3602d84ae04a85624619be216481a27da8bce0899f520588e0272896be3da8f66427906231680c22df422702a80b604a8522068df6e7cd9be2164918612b85126b982321918f66418816a89e9f65055c14e184412b05580aa6b99f3602d851620e812a0958d3272885f26239f2d04ac82a20e808e02a9f3604a9f2e17c9ca205381ba0f480aa7cd8e6202d9f66474823e3f4a5fe49540c323e891284d9f6102ac0c246180b6a2280a905accd22e08cd502ac0c213d80b60309186a2280b664680aa34e40cb0898c1502ac0c2461882a20e80aa49583d603080aa46180b620e882a495851284d80ca61c8d3234488da4e040cb461a1361449b0a706a0064baa009)) (q (ReplayFast.packedGroup 6 0x69a405308d9b5d000c05a01580029c480c61f48d35013cb1a54240030168056000850601c4003017804e01680560318002014a6e9000c04e01580b2000405f0138056000a0fe5dc818d014d392816404f015800201385ca0539772956404f014805a015850a013883a20a925634d8d122258fd1014c00201680561428c0e01380c610a883a20a840234d8c9e31083aea3d88121d3874a83e8b5207b897625c805233d805e211809e249a32a0b2a475017c93a2b78b3664840532d4894e30385521138cee2e1821612b805e191805227482d63668aaa60d8a61017e00e7fb8e02017405312b8f6a427805281ba03681a8e0201940533dc902a3daa12202f80522199c4e81d890602e40bf6ce9a7a6cda3a602ec90a26d404f01680560318c86013850603080ba094879d02ec0020168056013850602ce0fe063404f321805a01580c620e80c220a83d20138411019c906319405f6c2a00e017a005013c05620e805a20a80ea0f4a40e3578c8614980c6030800213c8dea12b842a085806606a8d3684c95525378c9e31083ae01388128b9a0fe95a8a3202c844e1bf81fe1178cf615988fa02f40b30b580b21a480ba23e8cee117856602fc0ce1579a7a02f9c45033dafa02f9fb902ecc9e33d8996154837a19190c63da942e848829e6aa9b7a76b9daa6eb9da501cc82a058883a03a818d019ce1a2a58d8a8b998be12a405f1b980bd015c05a01c80563db8c4202e87d23a18066000a85a0328fee3f480ee190813a01740cb02e87d2030812d015c072016850e34d80ca000805a01c850e14190a202e806620aa2ce20e93920158fd208984f60d7845e4938cee10483521c080ce27f822e26b89aa1a89765033dfbe17c9cf1032c002016807214385063278066428a3526228a4a10e40a32e5819d01cc0a201680020198072049938603b8caa04e84e61f4802615340a301c80660008d2204980a101cc00201c924e03b800201c806601680ca0338d228b385268d985ca02d40cf0498fd1032c05a31080023278072019842a3488e9e54ea5466224073019805a00080ca01c80ce3f4a85a03b813e0bf85b614940cf1458073032806601680020558fd23488072117894a03e9402380a6964449fed01ccd1202b8d223108c9e03284ae10a855233a853262b842288aa75a27280ce01ca8ee03e812aa0e8d9a27489ea0f598ee01485ae1914157016800203284ae019842a37a84f234885268a38e9e1b58f5a0f581568b38d1201c80fa04a98ee22e82aa02f93ca4f1899273c4157327a0fa25f88e633d855216d86463da909e03e812a63b88ba31940fb03ea00d04fcc3a14284aa06380269cb40ab30385ca33d40a302a938501de47e1e74067019813e0558001019c0660168b8e8b3800204f80660168c423db8d22128917a02888f6139924e085a0fa01d855207d413f04f8066016816634d419f2ea8cf5059cc3a5c4413f019805a3109711019c00204f8066055d24e03b413f019805a5a4826502cd56a52c9ea642a838257b40773eb98ee01d813e0684067000805a02c806504fcbf28dc40fb73d85f27f040b32d58d22310842a3fd882a8b38e5ea5e84aa303850602c8012009802a59a826611383922728931019c00234884ae08580fa493a66e16d82661548cee79c80661918f6a3ce84b210592027c49f0e22b890a5ff40fb20e882a1f884020fd805a000a0fa3488c423278e9e12b821610a8cc603e8436303850602c8266113953a05d845e33d81f656e88fa067892e01582ca63b83d606a97ea04f8eea0a6839a3c28f0e40d8f5e48785aa35785f214b9cde552962504fd5164afa58214b9fc103ec4c606340b3141a546099407b28d8a568e7405b00084e20168d1201e80b203e813e33a8ce64e3413f01684e234480b203e800201eaa2e49391fe04f842103ec0021ae80b301e805a1388d1202c80fa06386be00084e203e8d22134835e146815503ec07a016800213891fe3448426303842203e881608240fb00084e22c3845e99b816502cc0021388d2222580fa02c851e055c07a4e140b300084e201e805a47f8d121098c0e10880b24db813f495815502cc00230384e232782ae04f85b6488407b00080b213080b257080b208580021388c9e096818e1508d22134855233b9e7201e425b00080b20968c0e0208b0e11d40b302c8326095805a1388002493825a23d8d2203e8d1233e8f4233b96ce5ac96c228a969d0c9c0021ae80b300084e234880fa096805a47f8d0a3448c9e099827211e81ce1098c0e88a84220f4988611d8cee1f88402937953e02ca7160c944c309486b911ed36e06342af00084e23488521096c0021388d2209680021388d2214680021388d22327805a34282ae279813d0abd1fe646a40e14692520968112870a8f204f41575419df902cc4fa26240670199c1901ec2ae22f405b1388002348807a016815620e851a494882a386844e3b280b209683f63a7946614c86d63538a3e1d7881d02cc002348851a) (ReplayFast.packedGroup 0 0x5708b823a))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,58816572),(1,66968787),(2,30913940105),(19,3418185304658457),(20,2562975973163408393),(21,2562979757172204040),(27,15966047651884),(29,4494256550039330957),(30,33482459847),(33,62740013),(38,62215725),(40,31870261420),(41,33484271257),(42,16317976496781),(43,105667),(45,23123270279),(50,17133742137481),(52,4439367835573112470),(60,10456784189973),(61,16240655496749),(63,4088545417140809),(64,14864921993863),(67,24333591173),(69,7612285319457925),(77,4296555239849501),(84,3104116989732395657),(90,48883865644),(91,24471686684),(92,66975412),(99,25277581452),(101,8985096189202063),(102,34270433447),(106,108628),(108,7473197636989585),(114,33484826325),(116,21512918664),(117,2291069634507192857),(119,1750639056302920217),(120,14029664848393),(122,6697627877712516),(124,2180414674313517801097),(128,4476100938921240741),(147,435196650728413934655496),(152,6415123048637068),(157,3241022729239057),(158,24199113355),(159,2180397365117103448196),(162,1173551092564140244505),(163,1681503402617730513433),(164,11056284545341981),(169,5567453780011548),(175,3665026476184084),(176,28642194053),(180,16796054013592),(191,8988394590918311),(194,15899748553366),(195,14177444078110),(200,4475326053665813140),(203,8776323730554934),(206,12246979732519),(210,2272955696431133692548),(211,1127379202644706617887),(214,17136699124787),(215,12938357274641),(220,4006808822984237094),(227,13079830937759),(229,658832929005493176006617617),(236,11564639916678),(237,17066889346591),(240,9612010123181582),(242,6697279019576885),(243,33480356023),(248,34290891949),(251,17556949260459),(262,4476100939863124116),(263,1750498386051349014),(264,17554119163042),(270,16105633552522),(271,12519985159734),(272,1659439783815161873),(273,19340218908),(274,66943135),(276,12530208809605),(278,12531282546821),(283,8772750992022148),(290,2291601092023177007764),(292,2199871742327149082),(294,12530075127975),(302,24202294082065),(303,4263367760701981),(306,16860475116169),(309,3417908541405713),(310,1750110876922034710),(311,2272848031429791132713),(320,2732300437442567359505),(333,27674321466),(338,8316522924425361),(341,8315216174537236),(344,31724754060),(347,16240656586797),(349,16243074091053),(350,16240785823880),(352,3392488159987390989),(358,122051),(359,2290823413427354137),(364,2356255332532155416226),(366,6697630564434079),(368,7260506947887670),(369,8595173534886425),(372,34288012990),(376,16243074091148),(377,2180776548677667080336),(379,16042431721685),(382,9859946361662484),(386,849632958894326690321),(388,6626019492526097),(391,2768959386840521252364),(393,8390120671074353),(406,4261368982942225),(408,24199113351),(411,1533338997470542361),(412,7931630646808741),(414,17549016000680),(415,8776738604931753),(419,2254040223951671818252),(422,17280324184781),(423,12461489278473),(425,24338838161),(426,8777843493670038),(427,16792828323893),(428,4401504215880720941),(432,1533938094539286540),(433,11772274744966),(436,8741214802241699),(442,4494256546676804740),(443,1178151740606210692957338),(458,8315216172458029),(459,4402985264509692548),(469,27690279439),(486,1015996775757776696342),(490,1750498386057641501),(499,14246448276108),(518,34273578143),(521,12600003083921),(523,2292129223620727355),(524,30248892575),(528,17135624611481),(538,1912883895376754261526),(540,33476143769),(541,33468268697),(546,22969371628049),(553,27564006033),(560,7296795679728785),(561,60119721),(570,16247378223755),(572,22962928652814),(573,31853726349),(579,17555460282539),(581,4262747667444241),(589,16247380089546),(592,19672971622937),(599,15490517915813),(600,11758256689548305),(601,6661688801178257),(602,8989154671674521),(610,4493479059356990504),(625,1172757472211851555857),(632,5179121528474974745),(643,34290891956),(644,2079664646142489),(646,5990971912495628),(648,3429006858427067957),(656,8988464387024040),(657,17477337120296),(658,20438914697),(667,1478355771288324444694),(683,16866929109155),(692,4602449322206653090),(700,8773300747840137),(701,1995641482896413373076),(702,3418389980396057),(703,8738238887383577),(720,7444245411029359130),(731,34273578137),(733,12426413471971860),(738,33350340308),(740,9776969032201),(754,6872517868277769),(756,2181856928273281548),(757,11841396611716),(761,14038112418317),(763,4265425313742362),(767,16240656543789),(770,2649308844859670951455),(772,6677217972756),(774,2263985793164192862373),(776,17135354071689),(781,2199942180328199199),(783,17136699139225),(791,3876957330356753),(792,17556949029601),(800,12391154001033),(811,896255139508607269402),(815,53303467),(816,7470927073058957),(819,31729202828),(828,10107616599489050),(838,4474758353990748688),(843,738952317704364890120),(857,28501427861),(858,1173027688191373359633),(864,8989158971638946),(869,11842743254678),(871,16239850231853),(874,8315354557268013),(877,22317396011),(886,4060747978860732553),(888,8953889882942005),(889,17139791923348),(892,6696730069065773),(900,2182737021564630028),(904,11842610086028),(909,8597928905074733),(911,1750110876922034713),(918,19670836723226),(925,2356399942087072109218),(932,27425588877),(933,14593809532568),(935,99982),(936,6626366555704357),(938,6622644828650009),(939,8597928099768365),(940,3392699692494375972),(941,121063),(942,17488074555934),(947,2199942180328200735),(951,12942121660461),(952,11704364767277),(953,2181927506129205785),(959,23380213668425),(966,5046603687848586257),(972,14252095658155),(975,6273821281380889),(978,16383060557457),(992,1750110876525148697),(995,3418322745441809),(998,3537448470930546733),(999,5216926062096908),(1011,15420585976378),(1014,3392697615340816904),(1020,65360501),(1025,5162117008296000025),(1036,16240655491117),(1039,27425577607),(1043,22722979985),(1045,19662099986958),(1056,33480855193),(1060,2741605516151369745),(1061,2996110820121608),(1062,1317236374719967764),(1064,16455141249700),(1072,8989156282296994),(1075,1117146988831660321812),(1076,17140191679138),(1078,1750180281311310353),(1079,7893760834351248),(1080,8989150367265310),(1085,2272450765371596149892),(1086,33480354509),(1097,3392487346090027020),(1099,2784586084132881),(1100,15418437218448),(1103,1087900016641920569467945),(1104,2273100658525706203795),(1106,469914741051359855680754820),(1107,33461973640),(1110,8530935485400226),(1112,81981),(1113,2291247826794722321),(1114,34290888345),(1115,16378096074801),(1119,34290916532),(1121,31724750988),(1122,19526681647645),(1126,11703801371177),(1132,1749582217047980564),(1133,9998691795745297),(1134,4476534775903761),(1138,11841237439502),(1140,51199120),(1143,14112771098769),(1144,8777703724691989),(1147,8174409967804551),(1151,130755),(1156,30118296093),(1157,2032968127292796640900),(1159,23380213643801),(1164,34290911897),(1165,23376048437785),(1169,8315353079557179),(1170,34273581227),(1176,16111142791853),(1177,25414952597),(1178,11634164964492),(1183,10036289808914973),(1184,66940596),(1185,4474469961970193),(1186,34267545230),(1188,2995352075776534),(1189,2236207099733992899746),(1190,30783656612),(1191,4475982331013661),(1193,17058561827345),(1195,1750392626507691025),(1196,17133742142089),(1200,1533938094539289620),(1201,2994939356789273),(1204,27686616591),(1205,4402419562538360844),(1207,14592593963652),(1209,3139339580075857195093),(1210,7187518400502281),(1211,1551522952028839123104264),(1212,14819778231545352),(1213,352252385969729494486747719697),(1214,2051486117367931232297),(1231,16383072353937),(1237,4902630614204955153),(1244,31729158669),(1264,812973870064823706126),(1267,14589755689502),(1270,32002907853),(1284,1533938094539286545),(1286,1533938094539289100),(1301,33475893445),(1305,8777914221419170),(1306,4493834069012474530),(1309,31595006092),(1311,3714384826538147345),(1319,17063668103707),(1321,1912486243806747106442),(1326,4297793131534877),(1344,14178118582861),(1347,849633170826804343313),(1355,2347230007739602444809),(1356,10870717717022),(1357,14181755332240),(1360,1750109912567132689),(1361,8142461599575702),(1363,4494256487640688807),(1365,3843903804776723089),(1367,15111154187941905),(1368,4474829684793156111),(1369,8739901728104975),(1401,10002613238786589),(1402,1681901869892786732057),(1405,2309849961116707397773),(1412,7471477626825246),(1415,1533409159787852825),(1432,17556949293218),(1433,3680572646977970700),(1434,17556010027170),(1436,3418941756816913),(1445,4602272580278772898),(1446,1792456376975935218318),(1448,1533938094539289625),(1450,23391085279769),(1451,28507683357),(1454,8953285932849867),(1458,10911423485731881),(1464,15967257449126),(1466,8175712408467468),(1468,51199633),(1471,30783658665),(1474,17556009240738),(1477,1533938094539289105),(1479,14110754415246),(1480,4474263532485145),(1482,849632184013104097294),(1484,32677140652),(1486,49637421),(1490,11840188914313),(1492,14175547701263),(1499,3716535688439017487),(1565,30252567205),(1583,17142348867753),(1584,1206513735297286489327752)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xab80ce53c847b0eb80ce1ee80de059964110dc0ce5ff42af02e82ae70793510abc0ba0aba37510ae33a06a82d60a781290abc0ce565958e26a842a10282ae55aa33a0cf81aa9f082d60a79db90abc0ce56582161f6a33a0ab442b102942d105e33a06a43fb0df97290f7e37602e43c705f83c50f6cfc23c491b50f1c63e6e443afa9a80b90cfe0f29df8d390ccc7729d342cb2018ee9099c75e14392b1089c7720399702950833d07dcf8a3d540ff35780fd030ce3256040bb02e80c2101951609980ba1018bbe08982d61038b7a28da34e2b881f606a80ce030829a604812a683902e6c3983e0fe897e2509659089c0ba10181f60998bbe06a80c21ee87da117951660482d20e097f507dc0ce030982902ec0c202e940104ac98e21589d29729dba33ea0f29df8d25030c22610180c203382660898bbe06a9832606951a07d8d9a04a979507dc7ba1f697fa11783820b440c3089840609982262ef81aa10380ce1ee83320308d9a0b581f652ca23a0b294e60a8817621582728e89dbd07dc26608983322ef81aa0a680c207d9a0e40b91024069b0e0b58dae103a34e2de8ae22ba8a3628f83ae0f183da25e897e33e81ce8e4aa4258a43db5dfa17259243c72639d290ebcbbe366840e0fe83da07385c623c977d07dcbbe0b58d9a07d81a9030cdae2ef81aa26f80ce5ab840e1ee87da117818a0eb94d2539838238ca34e2158b7a2b88aea28d83c603083d653f897a33e8fb640743d72638b42403a0c50f1cb7a28f83fa0f7895253f43af062829a0eb88560b49a0e2b3837e0e0903a58a90160fe891a26397e50ebc29a26f97da0e08e3247da47258d8f020fe8b42601433303394f25f8a34e2ba97fe36b8b462ef81aa29c89be10391f659083fa866981e5ec88928faaa3d089c0ba089a33a4fd422709980ba27482260cc8d9aa7393ae274812a4cc433303393d24f887ba1f693be11783820b4a9ce4cc422709980ba10282264cc43270b58d9a17142d3215829a48da0d291c426756b80ba03382664d4952656d959656082d2101942d0b4cbbe568958e36b840e0b9a34e2de8ae229b8a3621a959d099c0ba03395b64d495965608dae0fe8e32563882e56741a3545965a618982a5e497f62ca8d4902fca8e0a587863a240bb8ce925e02e95ae06a80ce545982a5fd904660440bb497826602f818206a87ba02e81a20b2c1aa9b394b1068c1821ee829a9b394125da40bb06880ba54641a31f6845e03380be06a826606080ba068966653941a35348e320ff80c252e40bb1f6845e08580be099818206a87ba0a6839a3c290364878dfa02e87ba02f81aa099829a50481a102fc1aa09980be08580ce1f6942e0abc1c21178186563a7c203789aa496426703382aa1ee94f25ff80de09983825f842ab0339595099c1aa5ab829a42a8dfa8c1425b037a769094c88a8f88e59083cb4a0bc8db2083a43d033e4c603341ff07f9ea5033cb665d380cd093e212a848d5e08edea606a40cf2cc80ce89383fe03ee0be28d9a168ce8b3289388e624d9eca33b8bd691d40cf033951603e80ce4cc40fb8ce80f9049cd9a52ca23a04982a276840fb08e80f9067d4e653f944e534845e26783c646d94be3c08dde90e40fb06a80ce06780fa53694d252ca23a9a140fb06781aa2c980ce1ee87da08d951a53494e653f845e51380c20e0899e05fa36e89640cf8cea5a603e80cd08ee5a603ec0ae20880f9053d6029c680b103ecb3282f8a3a03e40cf8ce819e05380ce4fb980203787ba06a816608d9645059c37e0b9813d033e33a053816603382370ffa5a5033c1aa1ee80cd059c19e06a814e1eea5a60ff816608d90423c5949e46942370a6921ea8a912e60441671ee87da527817a469817e3c08f0e6c38ed29279632558aa95053c19e05993f206781668cea5a606a87ba0ff81a2037814e05f817a1f68d9a0b585c65df414f05382e659241678ce8166969822706a87ba0ff940a4da859e4ef41ff37e80b1068c3fe06841671eea5a682f83fe2a481aa0a681a205980de267885207f8f0a0e6817605f893e33b817907fc29a2a38ffe3bd90368b1833237f921d068c1aa0688d9a0b581f71719769068c29a1ee87da05e817e0e68f026c3a33e58d419f50b95ae02b8b32969a0be0ff882228e8a3e2a4958e06780fb39a8e722c08e3a05c8d0a24d80fa456419f4d4959e03781aa267819e1de81a202fcd9a0b580bd068c822324817a55d87621d686da197812e292a12e143853e9578729067d05a549416722480de2679321058cdae46e415738c87b1017d36a5939636590964a29c8186017414f29d829a518839904fca76469829a518413b05f824d049e71a049412b0b585c5049d4b21db94bd03ecba62f08d920b440ef050865e1c340eb55a95ae1db9575033d34e501936616793b9030d4d21fe944d02fd56a171942d02ec31e05f9b9a3309d1d02cc2e60df8b260a6a1ce886409f36ca32d01cc66a1d640671b78759017cb22822405b037958d) (ReplayFast.packedGroup 6 0x1ee829a4b0980d033c7da11780ce4cc80ce03b8b1e53491b6053cf0641e812b12e94e503bc05e54440cf03393e205380ee50087da4ef812a20488164ed936a14b877a44e9e1278e8592913a66ea5682fe189412b1ee8129053c7ba20880ee04ad3be2a08b1e04980ae0e091524fc93d2108899a2d8907a3c183a2084828606a80f72cda7a903bc05e4ff40cf03380ee0538b1e05f87da1ee80f626c84ba037896e41e908e3c18ed60e982420df81ce4a2962903dc12a5f692ce4b288e6344a89604985b2a568ce603d414f01787ba2088412049814e05989b212e80de4238ed6a92416760090da5f5414f0498b1e05f812a26c84ba037896e41e907e4238f063bd8ed6578a59e0c497a104ad7da4369805049cd12174a84d03bc0ce5f8896e26c97fd033c05e033985a03b805e5fc92fe4c0838260380de04a814e9d697ca1de8125053cb369b88d8e21b983a27e891696d965504ac05e1ee81aa059813e59582eaaa697c9049c63e78e40ef017985a017882205f87da1ee97f24bf9302108980e03780ee2c48b2606aa6e2363886e60e8a0a18f899e0a18d2d03bc0de05f91b63c28ef696780ee99b852e18f9be65d29af503bd1fe34ca85a39c8ce6336928e88a40cf017982502ed4e619b97a901bd3ae4ef892a4ed405f497814e02e82d205c966e017a79602b80ce2d3806e049814e02e80ee0b4817259b99829e580ce1ee81aa0b5819e09394ee52b94fa53882a204a419f58f95fe591944a10a9631053c2d20eb80b9049c0ba03b82d205c966e017a79602b80ce2d387ba37a819e049806f6d38a922cb8bbe01b412737a817259b99829e581aa0b5814e1038b7a28e8e6633e812637a8d9a0b596120809446276943d053cdea0b583b6049c12685c814d0edc20a37a8d9a0b59612080976e50d82a271f420337a829a03f95ea768419f03b80ba0b4998203382022ef819e06a420337a80ba03b82d205c966e01799829e580ae0338b4e06781aa6d38a922cb806f57d8dda1b488221088b962e785ee1068202149827a127a75201b419f0ed819e53c43b737a95f203f94410c9c37e8ab9b5241542d301795dd093c3b63ba405f0179739067e1725dd40ff0c789d20c9405f02ea796093a33a06a819e0178a9ea7aa3760f7a2b2313840a45d80fe460405f03b82d2067805e09380ba9e587ba545840660f8eda50042d306780ba66082d28dd83de102915d0b4c05e02e9982596419f01780ee8ce81aa09380ba1ee819e7a984d23579992604419f8ce81aa02e9982093a7960678a9ea7a83de8ac8c4e48380fe486419f01780ee8ce81aa02e998209387ba52782d258c405f03ba33a06a824e062855202e80ce1ee805e10d819e102840607080ba9e5998208292d26d6419f0df99829e5819e8d3840e2b98b7a59b8a3a39a8e661f88cfa53994fe9f18799067cb2a154819e4cc443706a805e660818a154944e102840639f81c24f39ba1017cb2a9e5829a01784d20fe81e6601405f660a7960a6805e8d3840e2b98b7a28e8e6633e964a9729635017c9d20c78dea01743df02ea79602b90c1093c0ce5f880ba660964203b87ba49794f28ce81aa1fc8ee903bc24e03b80ba0339c1e1018bbe06a956a0b58d9a9e5942e1719592562842a566424f02e824e03b95ae0ebca0e208a375093c0ee02ea796093956a560833e5d4a5dd0cfd982549424f05c966e55d405f513936a58d965a037805d03bc0ee093418706193510b2ca42a1642ab99b890d03bc40e02ea79602b80ee0aa97520b28a9ea7a9b4a8c38c8644a91c647691d646780e242542cb03b80ba9e5840a0abd5ae5679352563891650b424f02ea7966d382aa033833e9f0959e563898e7a340ef549998202ec3de0ab824e0eb80ba03387ba10382ca03b940a102983211e81820df84b210d841511ec1821028a9e5149606037a17a1da877e5868dee57340ef0b28822103840a0ab824e0eb80ba03387ba1f6a33a070817a06a9456556847a21586c2717829a4cd9452535837e1fa80ed11ec2ca103840a0ab824e03394f611e93e50b2c40e10282ae09383ae02e87ba8ce81aa58e94ea4f597de3ba81661fa952d093c0ba8dd82ae131840e102824e1308b2a0b287ba4cc93ae202a911131c40e13144d30df96a10f5cb2a4fc93be1178be638c83d5093c0ba093a375131c3ae0b29369093c0ba8ce81aa03394561f684c20b282ae0eb8a9e1ee840a1038822070817a06284c60dfa7b63c09b0e824824e21582d271787fa4c9424f4ca824e4ec44c74d8941a4c744c30b280ba0339c1e4f8443793294b10b2c0ba8dd82ca0ab843602e87ba10284c60df89c6130841603bd9f63c2903626a81820858a9e504a4ca3bf8286357a212903949a04b945a03880ed131c40a0eb944e130c2ca0ab84361ee84b35c584150b2c0ba8dd840a0ab843606083ae02e8a9e1eea33a06a94e629d829a0e68f0a3bd90364878d5e884a40e12c82ca167979912cd60e78895bd10dc0ba8dd8436105840a)) (q (ReplayFast.packedGroup 6 0x2e920a46f927a4a8a7da26c8fce9f89146a13840289140bb09a8dc691f99362a9817a92ba662208845e02ea9d505ec26a64d916a371a47e5a9a9721ee8402a62a1aa1f8845e0b8817a084824246742130e083ba33c8ee105ec242572413f007802243240cf75fa022275a02502ecd2215b40b308480ce47f80b209b88121b882c902cc0ce05e91fe6d281aa01794de1f6826a08480ba04f845e02c9172508943a52d945e53088a28c3a7da121863a2088a3626689a626c9dee40c94ca53193262e3892209840b36d281aa1ee80b1066c7728eb40bb033817a1f68212017845e066951206680ce6d281aa01787ba5b395aa02e9655066c19a03391fe1f6826a46394722288822466419b03387da09a9b4a06a87ba06682aa02e95761dc852e0b4c63a7e1417b1f6826a6d28dc696c88163fd8b0aa758d1202b88a2109aa2e998928a0fa817a28f856e348a16d02cd68a56097a202c962904fc05e1ee9686533979e55e80b258840bb0e182e602e80e604f42ab54f866e59e419b1ee961657295260ba87720e0819909bcdde2b4a27e69340d32708a96034426b99b83ed02cc77202c42130338c86903925235e8d8659a8d35080c38208441c34db85d9066e21a872821103dc2c603d40ef1f6845e03380ee4c293120669fa6596419b03b819a5f395ae5fd8382017985a2c793124c280ce1eea43e3c79b0e3c190769ed91b660a9402100981229e8b62266983e20d8d1223985b23398d31066c0ee017985a56b81c203340ef03387da03b91e647a95827e9952606695760809352082852e05b953e1dd863a09b420347991ea7e9952606695761fa87ba90f8f1e3c9a2363d8852e18f81da18b87a61c6a791066c38689ca85a4d48cfa18d40ef03387da06681c203b8ff6100a98a08282025a2826a5e842031f68202585852e572877618e848609bdf861269f3109ac7768eb42030e087e21008b1e1f687ba082820290f82f23c797463c182860e9836205d826aa568ee29a7aaa5080c52e080420b100904e04686f2816826d080d67a18e9e0a91396d261b8d9d03bcb1e1ee824e03b93be58a817e0df83a63c1907a41a97d903bc24e2c780ee4da91b6049cf0641e906a58d40ef0938b1e1ee81261f8882203ba43e0bc8f1e5d1a2360a19a5214b829238ba49a399820a4b4a66e72140ef03b93b5049c3820aa820290f87ea3c78f069ed91b64f8812614b92d20829cb9080c2024ed41c31f687ba20498b289caa3a59ba85a49286e21b6866a09391fe2b98b0233e8d0a344966a28081aa07093be58a8c5e5f941c30e081c215b82d2339936a4ab9641070d29607042d31fc8721066c0ce1f6805e5fc92fe4c09fa659582d24ff840289c97ca14b819a413811a25986de1be86f2915947a87a929a125966a940419b5b3877618e84867cc819a7e142d301797f20b497ca90f8f1e3c1a23646d8ab60a442d301797f220482aa080c52e18f8201096d0a234d424f205a95d090c52e18e9f227e184b67c940cf1f6845e0338242549942e56b8ff64d491ea549881647984222e795821f682aa14b863e0939f8655d8e021e28dde7e68e7654f4243033942e033805e1ee95aa56b95822a0838614ba30a1fc8f1e3c89b0e88d8ef641d87b22ad8ac238ba35659b957666b820e22a958d03bc52e18f81da47240cf1f6845e03387da03b95160908ff651342435348382017951229f8b3e1ee824214b87f2096881252fa7c636ca43e9f68c363c78f2e2b08f06402a7b622394f2a13a89e53f425b0aa9e19090d19246394d220884220aa852e1fc9fae37e8e027f78bfa7f4419f235891d03bc0ce1f6824203b819e20d8812205965a58a961614b877a0599e11067d1fe1f6913a05d827209aa95aaa98ee210986f61b68c0e42b969503bc0ce47f82421ee88220fd819e58a92260e08422096964203b812658d81aa59291a62668ff9096cb1e4628f0641e95328d5419f1f680ce1ee824220882aa47f8b1e07f81aa06780ee04984224ad92e294992c9067c37e47f8a8209697e20678cae33197e63448d31096c37e2c7a30a3c78f069ed83a64b6817614b87f21089f8e1c88c0e69041ff3ba81fe1fc97f5090c05e61682423fd9655090c7da090805e5fc83821eea96e8c28ab63c78f223c18ef60e9817620d827220480d666b97c9090c05e5fc852e4c092fe20883f609082aa108965618e87f25b39fae31fa675093c77a1f99fad090c05e5fc88220fd82aa59582031fc9f8d067c18a0dfa7b63c08f0e6c38f5e968a392181861d059e44e15240ef2cd8ce621b8d8e1a6a5aa27e40cf1f6845e03b951603b80ce2ca805e54493325348a7e26ba26646240ef033805e03b940261695425fd40ef0338b2a01780ee4ff93be4628f0641ea35626993d103bc18a03b89aea67896e4238ed618f825a5f640ef06287da23e81c201792fe4c0816603ba75a5f2877a6e640ef03b81aa3639bb237e9b9903bc05e5fc838203b416701787da20897f20aa8a1903bc05e) (ReplayFast.packedGroup 6 0x1698cc652e91b60e698262c48b260a181aaa9e985a6038dae0588e5260e8cfa8cca0ba8f5a87902dc05e02c806661797f238c87da11795aaa9fa2364428fc23ca852e1fd80b6595a96e93fa4c25448a2605e860e39440b70fd805e02c806661797f238c87da11795aaa9fa23644280c636b8dba61680b65f240c71fd8e32394aa3e33e8f4a60e406702c8066031965e1f697fa11795b62c780ee09d940903bc0b201980ee1f6845e5fe931a4c5852e059951a043840205e863a5b6904e259820a04682b212381d2012417b1009e0a09ba95a5b4926a61b416702c80665fe80c659787f21f6845e14b95b62c783824c693161ee906ea5ba30a07f90b238b8f1e06a82863c1a23646283a61e9983205d864a2cd981a2669846239a3329b9915a9e88d7e0c540ef02c806603195b62c787da11787ba56d97fa5978202546a30a03b8f1e3c181e9031c06602c87da5fe845e56d8b1e031940a46d8f0641e813f41a9819031c0b201987da11797fa0fd852e031986204f951a5c981665f4877a784413f02c97fa1f6845e14b83f60be813e0828d965f496da1dd82d1031c0b201987da0fd95b611797fa4c693161eeaa62a50951a5f480ee066a40e5b6406703180b21f6845e08480660de805e2c78e7a3f497f609d9659019c2121f6845e01987ba05e887258281aa2c5824203095825498ece55d4243582824258a93be35a97a1090ce3214baa7e3f08f1246d936a30d93b5084c7da117806602c840208083b601787ba06a8b1639e95ba5fd965a52787f638c901e3f08f123ca83a69e3a4fd080c40221d8153207a989031c152031820201982fa0fc901206a8b161f6845e02c805e38c82120de83ae3f4421338c80660fc87da11780b201796f239e95ba4c297cea9fa24a36ea236718983d031c15201982fa02c805e1f683f2203a19a117a2fe04f82128659b1a0f98b0603182fe39e95ba5fd982a38c87f652e4153019815209095de019855284583f20d086fa09a42430908065099ce7a5f3420339e97f5019c0661ee87da11782665828392080958258a8b1e0dfa2fa3ba8e7a42c8f1e06a97f60a18f06a9ea7b65f842031ee87da11782660e4960a38c8e7a08083baa5b9659080d52614b82010eece321f6845e1ee80ee903aa7ea5b8fba58595ca3e497010e4d60a534944e52f8e323b342671f6845e02c805e0998ebe1ee8e320de8b1e0e08e7a5f3aa7e36e8fc288d8f1244291b60e9aa3e500817660f83f61f3437b01795b9099c7da11782922a0837a5e883924ef928609943935e887da11783f6066826709996890dec7da11782922a0839255d87ee14b83ba4d4863e4a1953e9038c860de86f620890a27e3a44e34a43bb1f6845e14b83f609a837a1bd863a54f825b32182590e4c7da11787ba2c7838203b826a0e483a60e891e22f9439338c927d09ac3f614b82690a4d4d252f942e1fd8e3236e82922c78fc288d8f12442aa3e39494fe33e918a46d94f24cf93310c5ca3a87742ab39e9515080c3868bea32205540670198e7a54595ae1f68b1e5fd845e38c87f614baa7ea5b8fc25968f1220391b60aa83f650040675778202019aa12515805e2ce80b60c58822791837a14b9b2d0c5c55237383161d8875a19986e21b6866a9038e1e3868a2e28c8c7a1f48a1e009903e14f8392859856d019c066080ea1206a80b637380b21ee82021f883161d686e2903863a29142030f58e3214b83ba549944e49f82010eece320e181563f0a2363ca910a93f83ba183871d0f7d5260a6944d019ea1206a80b61ee80661f888220de852e0f5d58258a8eea534437b1549e0a09b86f6903986d03cc0f25604067a8481aa1548dcea8e8316019875a0de866a53491920b2a66e37c431728f831689f8dee77286e212887510deea121548dce1d8875a1b886da19aa40e3868c6e31e87d22878f6e0048026336888614f9a622ff8556275832a6c440b71548dce0c4880ea7daa1201987621b886da19a8e0a06aa40e38689be31b8c7a1f48a1e841801200980b60fa888614f837a1c8856e3938cda348a6160f7863e4d4a7be4f483d64f843df4b59ee615a9fa10f6ca8e1e2a74d0f1ccee06b8ccd0ede2fe21642430be82410ebc3daa9f438f40d96aa3a641f333ba78a07c971d05ec17a21d411304484590d0c5520e383ae32190aea6fa12e1548ee20d08d9d01ccdd601c43af9c08e1a1be9a510e3caa691595c60d842ff9b9a1069ee9215084c7521d886de69440c702b820603182110b2cd3234d8c6e45642ab0e39e1909bc552782a44e36a426b9038e1a89f96a63659246348916e78242679038c861bd8259090c0a68d48dce1be86e20998fc5084ea3aa5a8761054d14e2a982fa0fc87da11795824ad92ba89d93be05483c507ac38246283a2478983105ec82202986e230f413f203810e07a40ef3578d8a63781a902ec0e65f640b301780b203b80ba47f92fe43240bb03b80b221c81aa62a86f61be916aa5c87da0178a6a2c5813e47f90ca))) (q (q (ReplayFast.packedGroup 6 0x4eb94168b6967506ce116453807e2a99dca0fc82fa2d6a18e07e90e665781b2084438b38c81565d68dba394861a17d9ded0b6d93e11e42bf210914e2a99dcaa4693ae4ed91560ac9386a4c93bd0accc864949415082c06664f800211787c64ef420703282ce03b826612583060fc81fa5bc82fa8638b5e20e87ba0bf820a3fb811a91a91c2238a78a0a182064398a2e51e81aa025892a0b6838a0ac84aa1488c4e101984260582be60b440761a929d0b3cb5e3af420b0e0849238c931661890e624a81a907fc3f212581fa5bc82fa8638b5a2d78aa6845914e329a0a610d8af20409dca01f82fe227820a06c90e665e924106ccd660b681b2519838a2ce8d3a34c8c7a07f42b32d68b962ea8bae11f8e4206c8b3a9664207004802a0ac412b2eb8b8a10140efa5280cb03b80ca2058a0e05c812a2a0843e59ba5b239b8dd20b3848a344848e03f81aa08184b25e897e247ea1faa6744b35769026170448f5fd95da40989a25ee448b4ef90264ed42cf33e817259b8b5e4eb8d125d8926e5df80b659a8f7a11796fe59d420754d8dd22978a3a2cd848a989866209e82ce42fa632081a38a9848945122ca3a3748f7511ec0b6117435b20385b902dc3d602d426709997d10aace7a60f40cb04a843e2c780ca0d6847a0aa848a5e882ea1da9b265f6448b576902626c97a911ecb5e11e8e7a96095da26c981911ed7f64a995d90aac2962c780d206a847a0aa97d911eca822c7838257687c29a189b21828d5e903969d0d6cb1e2d78fd24ef940a0e0a26240987c238c87f63c093b63ec880e0c4835a1eb40cb04a8a8210f80ee4eb83065d8979649c926e1fd80ca5d6928659da40e11e8a96434447b35781aa0a699c611bc9b25da40cb03b843e4eb812a20383120348dce06a82d65da87620a680de26c9aae6718ff2032414f03481a904ad4d204a80ee05c881659b8d56283846e54583ca52f412b534846e053951a10f933252fa2e23f0908604a414f053a872034c3122038b5a2a58dce37b80d21d8414f534846e06a843e0a88b1e4cc814e632446f03b94b110fcff610f44671f2800110fc0ee5c9846611b843e5f490265fe443f0fd81fa0a58a8210f91fa36e90263bb8ef25f991023c1880233f8e52458a28910fd7a25ef843e576446f119972654680ee0fd81fa53f94d252f8cfe4a7446703b979603b97260fd81fa5df976238c975a52c8b1e10e9116421a356116c99a5da4307a53979107ec1fa296830623041fb07ea18e529443b36e8802a9944379a2849e27081d10f1ccee11642ab26c80de41a99c641f8d5e3ff8ef64bb8e190a4c06633b81ae3a6816234e85de9b68579058ca9627083c652090fa2cd81fe83896b503bc1620a480661128b1e03180ee54697d20ba8076618877a64f83f612c40ef031829201981621128b1e2d784661f880760aa80ee3f48e7a64f97f65f383d238c8dba10eaa3e394843660f8cfa183a87a60a9812a6780de68e443b557911510dce32a8f8e5260f8cfaa1e982a60480de10d42ab058829203182aa01dc44e0199492321867e62b91ee2ea8dca1ba80760058439119cc920a4c2921178066524846e4ef817e18f847a5f64293117806611282925464163058848a2c784621198c9220388165f4848e0ba849612cd40a6c99819125c0665244467546918e464881610844630198b9a498422733a98fd058c4b612284b21f8880e1318a820898e7a12581620f4993d089d68a5e892864ef41632a0838238c82264e1967a36e84d25ac948e0a1829a05881aa11884662a58d8a2208a05134d69e12e907640691022228e525b08cfaa1e42272a082260369286190812e5ea89b26c542274ed82ea08993d1131c4b220384b61228b1e51c933252f864212184c653c84d241a94e5134d08e3b5935653944c74cc947233b94e604b80e26b884c32e396a634a44b703b848912ccc92122449b449857e2759bc5125d7ce50092865b5448f5f487725b6448b1178392122848e019880e20597d25b697fa1dc863a1f19fed123c816546448b117848e0e4880e019848a019949211b93bd123c45e0a4c3922038291122ca8211b97a24a1968910de99e9a3843511ec4ba9a3a7ad11bcb5e02d445b31a8f060e7937248d443726ba681065c8162068196195442b023846d106cc7662f4407019a6bd0fbc06648143eb0199489027c77a02743e72cb86710f5c0665ce43bb019a6f90edc0663a543af019a2cd0e6c05e20e43930198829072cdc2072437b01987090d2c0661c4434301987050c5c0661c042ff01987dd0b4c0667f542b345282cd09fc06609f427783d8af509bc4ae44f426b0198489090c0664b942132739141082c07e0d241ff29386ed07ac81219e41d3372954d066c06665a417b3a88eb1059c7765b2416301982860a6871236281a903bc3f664f40c7019939102dc7c600040b333fa2c1019c05e02c806661797f238c95aa1f6845e1ee87f614baa7e3ef8fc288d8f5e3c4910a02d93fe05f863e) (ReplayFast.packedGroup 6 0x2e817259b80f2044ca6a5d897f65e88d620bc87fe57540f301180ba003806e4ef8a0e47f81aa03c806a62a92322ab40f31f897624b194d102ec04606a800e01b80ba4ef80660eb8ca65fd94d297b97a1011c00e0b380f2003806e4ef81aa5d882a25fe97225348ca6011a98a1ee97a21f891b103cc00e0b380bb06a800e01b93be0198a6a32983921f894d203c82e63aaa5a23578f229038ef65a280ba0cd406f032962901ac1722d58dc645f8aa662a9936a3aa49a3428d220848389003c11201a81e206a8a6a366800e05c966e052806e12f817247f966e2d780b649b975a117a43e3c88ef63e4a42a68694b259d8402046904e231a456874a83a399414b5e497ce0a887c21f991b1003c38229a89be2c78b3e0c182a21f0a6868aba66a3788f023c28f063c5930e4c18e321fe8fb240d907a2b583761ec97460c989de94888fe6048652326814a0bb8956217800d044c06a07881aa032820605c966e044960224a9615044c0ca596406b01a826601981e20e081aa29a89be2c78b5e0448b5632982da02d845e11894020eb93b68a5820e3c78f222238c6a3e49a1a4e1844e090819aa2183560d1a6ba3748a61044c06a0788b5e3f48b5e10082d901ac26607881aa0328b5e01a81120a3c4120b6411306a8a6a2c78b5e0eb80b6117828e0eba7c601981aa20a87e2118a4c23c78f2231a8ef63e483c652f9a1a51c811211382424b781990f1c29a3aa8dfa98d428f0e095165f3829a90f8f1e97683c660a406b2d780b6a1c806a618829a0198eaa37ea52a87c426701981e206a80ca099828e32993690a3c0ca4da83820328b5e0eb80b6117965a513961690a877a0ba92923bca42e2148f063a6839e2429641099c1e2081c0ca3ae41e306a8a6a09981e20a38aa677282062d58dc645f98aa48c9936a3a916a47f8d123488d5e084a6860f78aae0e243df4e893a623793a90edcabe8368efd081c28e07882660e081aa29a8b1e2d783b60f782a21f0a2ae0008f023c282fe6c3903690f89de4ed97aa21482063a697b10f7c0ca08093ad0edc1aa29a80a60118d5e9a193ad0a3c1e209981aa0a38a0e1f8817259b917e34483b60a887c29f197450edc7e252c977e1168af90a3c1e209981aa0a393ae4cc87c216794090a3c1aa09981e22d7828e00087c21f194b201a97950a3c38229a8b1e1ee82fe154828e0a8a6868ab8d5e3c08f0a3c1a40e3bd903641e89de94888523a683b654696da0b9877e88643b70e089be2c78b3e38c806a3f588fe53c428f52c859e5e541e309981aa01981e2329828e47f9152432428f0328b5e0a383ab02d845e0e8c81e324428f2a99dca0198ca60e08a6a2c78b5e37383022ae80a68d48d5e35e8c4e02d915611796b614c8c924f487e20a3a5229b599c641f82863ffa8123f1428f2668d3234193f1078c066099838206a8a6a0328b5e0ed828e2d591fe22887e220480b6117883a9f18412930841e0a48f1e3c88c6a3bd838e0a6923697681e20cd438f53984da53c43635ea84da5ec42bf20783910a3c0ca2d7828e082c412082428f019826606a8b5e0e487e202d845e229846221e828e546981a38f98310a3c38238c806a53994f226984da2158abe28990766c391020ef8e52183a01d099c1aa29a80ca2d782660a38aa677282be0d88b56371917e62a923264da8ea47f9f4e3448d220848842368898a2f0838a4d6a9324d7438b2a98ca610081020bf827606981c25a643630a380ca29a82be0e089be2c78b3e597936a580961638c8ca60a887c28b8929e0bf8fba3f08cfa40d8f12414948227783aa24096410afc8760298402357a6864d6428f0e080ca2d7960258d936a51387c28ab82060008f0a590838e0bf42779c284ca0d8426706a80660328b5e02d845e4da8ca60f7922648a846a58d82923049641074c7ca117419352fa2625d6414703296020a3944d043c06604384021a9904e11d827501ac7fa38c838229a89be2c78b3e0a6a4220b98afa3c78f229768f0631a904a3bd839e48d81460cd806a22c81923b0a1224878bea21840472a984020409a222aea9f2373a19200d801a011828243d81d212842070a88c1106cddca19f40ef5c1a459032c0ca0fc883e03281b203b82ce2a9914e772a91a08197620fc92ba5e8a58e0ac9689081c3f2019883906ccb5e03283f20b680ee0be81b237aa94e099864e1db892a06a8a9a8bba99506cc206618820603283f22d7838a1f088361f882da03b8b1e2a9a11645388427728286a4698ca3c08f063ec907a06c82be12e97ae19387a694b9e3506cc38a03283f22d787c200082fe0b681b1081c38a03b80ca0fc82fa2c782060999c8e5c3828689481a9081cb5e03283f20b6838a1f080020bf81b203b8b1e84582be0a198ca7238f0641e84ba5ea41b303283f203b8b5e5bc81fa08181fe06c92ca26692e10e2c0ca0fc8b5e0b6838203b8b1e0c1926e02d8aa6845914e1179dca0a1883aa4688361ee87e20e88f023ec91020e292765d781b2)) (q (ReplayFast.packedGroup 6 0x1888e51043d77607594f103dc00e072aa122a5802e0328b5e59096021f0963600089a6576944e03cc876100804320881d21d18c3d00bc00e0328b36043804203c837e03d802e0708b5605c9b965d892b65fd8a7e59b97a236c876e9f6a2aa268968a97f97e500bc0f603c8042043800e03281c205ca46633e8c5e2cd8b5605c9b96371802e92692aa25a41c303d80f20df810e2c781e104fc2e63c640f703c804204380f604f817259b8212081a5ce070413f03d80f20e2810d03dc0f2010810e0038b3603280f62d5817200b917e37198aa6e5a49a33e8d8231792e103dcb5e010800e2a580f2043821603d82c207282121f0800207481c22c7a43e04d9b0e38c907604f41c313597a903dc0f61f08b5e03282161048b1e20d87e2a44909103dd4b25e5976a2a082e61fe83c503cc0ca58a8042043800e2cd80ca2c796021f080f23ae965a05c966e29f814658582661f9864e1db8b6241d907a3e28fb23c187261e998ca17a82860c89fe503ccb5e010804603296021f0922a4898382043800e2cd8b1e2a58cee58d906a26c907641e95da3ec8f0651398ca0e9896a0a181765978de68cca2e2214964a585a8629014043043821600380ca2d781c208280f64ad82ce5fd8a7e03c804208340f3043820a03d800e2d780ca08581c207697f653482e603ca67903dc20a0438b5e032800e08581c22cd80b61178cee0818a7e39e828e03d8a020b18c9235f82d21f882a25c283565f489b21ea42a30a3800e0b182d20438b5e0328216070820a01083890a3c10e2d780ca085828d082c10e2d780ca003821607080662c780ba3ae965a58a922648a8cee0eb8a7e0e082665858b621f9963641d907e3ec901a3d48ef60d1a59e572944e97f844e0b1964a0c585d62248962192852a2b287b5081c4d660441c32cd82a2a9590dd058cb560b4881237798d22dba3124418c4a345889d043c00e032816204381c24da93be45491564eb820605c966e25a93b69739401081c1c2058800e2d7810e4ef93ae1f08002032936a0b08a9a2708fd25028e3207281364ed83028d48dce37b88764e1a96220884de93c41d30c08dce8848dee21d882230fa4f23a9a0320db41c32d7810e011816210081af06b8cee3a694825c7a7d685281c1043c00e0588a9a2cd8b5e2dc80f628082c60438d7e0b48fd259a93be02d948211741632c781d205882064ef93324eb81d6284940a4a093b500bd89a05c8dc659ba49a00b42072d7804633b800e2cd81ae3a6948223a8eb634ea33221b820632282ba08282cd0aece9a21b81ae27d8cee34e8b3623a9482229a0b217684261448422208a789082c3560c1a872052899a576420750ca14a82c85d9011c2fe0118205058c1d20328b5e082837e0038b5e058845e02d94d24ae92b62a082a20b397f60eb97a29f68db21dea2aa5a2a5fe14d42a343eaa12362aa7a90383ea07282ba1a0416301981ae11aa5c24778cee3a689f6058844e34e8eb6a6841d30038b360328b5e513962a4da81d258087c257680020bf81ae33ba3320c341d301988a602e4127100a27289595e65e540432db8a9a27098d23128e4603da4dd00bd17e3428dc643e8b562cd812600b80420c6889e1aa412745f8a96360a62aa0e411300a83b1011c1d2000400f06a80460a886860038a6a0328b1e04983de05c966e101839604444071a1aa2a9a19629049c1aa01182a21a1800e2c781260f781723718a0e92687e20e5947d0f7c1260df81aa01182a20038b1e07883971f08441049c1aa01182a200380ca2c7962a04998c90aac46e9f6404700380ca011976258082131359769052c2aa6114047084814a00381aa29a8046083d7a29f680f326c97d9011c39647f821205280f200381aa29a89be2c78b5e02d845e32487e2392a4fa13596723c78c6a01190ca60497aa60197fea23820d0f1c9b21074397084814a0df800e0328b1e2d7881e324845e02d81e1084c14a0038b5e0848812a168cfa3178c92344845e02d97e5084c14a00382120b3838b13583576048e7a6064213052837e03c800e06a8b1e2d78aa62ae80a60f38d7a77281e202d845e11a8c9263587e251a853239284d66018d0634c41e35fe91665f6414b03c800e06a8a6a0328b1e02e922a48981e258583a2084965a64f8462099a52241e907e31a8f5258d814a0d1c7761908486140432757287760bbc6424be426726c9635084c0ca43841e307883022d78066000800e06a80ca2c78eba2a980a637b8d5e58d95ca41a89b2190908e6718ed60e541e32048c91052d5ca113812a090819a87ba8869ae83560d48dd263040f300381aa29a814a0df80f252c82e6078a2b608481da8e442130a68f1e3c88f063bd92f5081c45e02d9761078d07e3bd907a3c190766c3837e0a682e68e4aa320e7414b032960203cc0f2003406f596944e01b96160ba8eee36c84861cc40f30198b5e032821644c40bb0328b5e11780b658a406f59682de513404710c8426090400f06a800e01b8046) (ReplayFast.packedGroup 6 0x1e0a745084cdb22fb40eb64f844603a9e39082d85a08297f1083cb9a1158225055c156789420b97397c9081da1a0768f9507dd7c62849651078d58256b82a655d41d7284965506ece3206e41d34438439070d7ee5e79ab658841bb36e834d04cca8255d95b604c9525068c3e61794167121809d00ec05e059401f00e801e109842e97081ba33b85d5064e4220b9a3ed059c80e20c41635fc985e5f2978e8579511055ceee1fb8dba07d414700295b904de5825fb412720495b9044d5ba05c8d5639b8d0a55d958209b95821939569043c00203dd7f21f0978d03cd7f21f997c903bccee2cc893634c8eb632c96b9035c1da8b6864259f9c8902ee87e3944073202a7f9011d5764d495b64a1942d00bd4e609494fd003ca8e5f287fe9fe400b00280ca0038042035807202e80465858a9a58087c25968a7e00b96420e08b1e03c80ee4da40f31f9864e5968a7e59096362698b6241d8f8a82581660b888e2572404700280ca02e804201140d702e800a01c8042032804605140bb02e800e0b18a9a032800a03c961601980425968a7e48a922600b964201c89c239e965e2d58ca64daa45a41e8f06462845e0c9844e0ee83ee35f802a00682f6988827e8df96e22b6853102ec0ca00280f25858042596802e59080722c7944e1f980ba29f80d654c8b61035d07641f8f8a3bd809e66b848212180d66b295c903cc00a03280420eb8eb9002c07200b800a043813629f811203c815697382aa4eb40f300b8072002810e04d811203d87ea97380f103dc0f6100802e01c800a0438136044800e2c78a7e2a6975a5ea87c21fc89a6136a97e2d882e20a1907e23883663ff967a0358c5223241135dda5ce5ec410f00280720e0802e4a0810e29f8e7a5e598321f0811203b9409044c02e002928201c8b1e0438e7a60c8a7e03d804200381263c1835641ea1e5043c00a4a080720e0804200b8b5e60a979261887c21fe810e3f499f63c08f066c3907a9308a16916410f010800a5e4802e60a80f601c800e2c78402604a25629e89a60a18b762d8400b03d807200b8b5e019800a02d8ca61178c921f8810e29f811205582f2136841e26b93d1055d6724ed41134f884d65ff410f2d7807202d845e32487e2002804200b982a04497cd002c0f600380720108b5e8bf800a100838a3f440f701c804200b8b1e03d81624a081920688a7e2d8810e05589a69739769043c10e5ec41a3545979240997cd064cb1e41d907a6c38f0690f8191058c0ca0c1a8721f082e6763878606841579f187f20d840f70588b5e01c80b611781569f180f6019802e20a87e293084da3c88ef63e4836253999ae0279a1a03584826b2969d058cb5e01c80b6117815603d802e5ec94f21faa43e3c88ef63e49a1a66b809e1a796b1055c0f639e8066010802e0eb983254682e620a87e205540f701c804200b982a54582e605897ce1fa80f5058c04254582e600b982a01c83ae61887fa055c4da0d5413701c804200b982a5f387ea044c2f203dc4da604407300b80ca58a97e201c97a20bc80f501cc07201092820b3407301097f629f80ca58a802e5f8806604480725e88ca6a0193bd044c0ca58a802e5f894d20b980725e880f71ff80f501cc0420eb82cd011d2823ae400b0b18a9a8c483022708b5636f88122db8072624800a0d28d8e058404300380ca0109b4a05c966e011922648a962a25a8145011c00e0109b4a05ca46633e8dc600b91fe926804625a95024b640470108dc60039b4a05ca49a0118a0e1f8966e00b8b1e9f181129308f1e3c1819204389925df8a1253f4113010800e6d2817259b8a0e1f8a7c600b8afa0e3410f5dd8a1253c404700380426d28a0e1f8817259b802e5f897a20bc80f5010c02e032804258a97fa5f880465e882f220180f713697d9011c0ca010962a0df802e5f88b1e01197625f68a7a2698b6241d907a6c38f0640194d221d840207893bd013cea684781120db4047a84800d010c00e00b8042011804e21c80f660c97d21fa82f2136981903dc7fa38c80f61f081365ec8e321fe83822c7836205597a903dd7765d680f30bc81d1013c046010802e01380f25e5951a28497d103ce7c62c787fa043a4c21368f1e3c1a236064a2e25da404f01080ca2d783a9011c0420038a9600b80ca2d79642597922648a961601388720729dca011960214c929e33e8d31013c0ca585800e5138146362a40e572804e58d40430038a9600b8b5ea8481ca03d81c201097961f080f2000404300b8b5e003aa1203d81c22a58dce3898c4e07287fa38c8dee21d8402081820a07587c20108001075c9ae2c7976a59d84da41a80e2075420b100800ea848b1e2d793d24eb8a7a26987c22d8800241d88223ec939a30f42072c793e25ac97fe29e89b241a80e210781d74bc907d070c00ea8481c260c97965468f8260641c32c787fa04381c20b981d6074c4da5da41c32c7810e38c87fa0e094b20e394e61f081572858a262698b6241d9b0e3ec91020ef8156)))) (q (q (q (ReplayFast.packedGroup 6 0x81820a2058d56084800a5f2985a5fc80f2288421355d95ae0f29581068c01e068821200293020ac421308481a306895ba002978e5f2985a5fc810e617820a24a876e193a2e21fb929e0fc82fa06a8fba2a68f920da87264998339084caa600791e647a90d1068c01ea3a8206068883e082c2120829655084c00a065420755a800a5e341a30fc81960029656082978d065d57656b956a549a5ce560419356a92c654441839ac854e525407f0d283421cb87421cf873a01fa80105ad93e102844e0fb8167006802a048947904ac01e113812a64f840aa5e826a055e6ae8f3947904dcb4a30290b9034c0d200740d719da9463df40d33718ac5011c312203875a32180d2011a40d01be35201b882230f87623a9850e8c4406f0c0a4a683d850e385404f20583e1011e11e554801a854401f035804601b953e4e1804e10283fe51c95ca06e96da5a281365b5974e00796b25a7904606a413754f811347d841501bc046035953e4e1967a013805e10283fe20a947257287e20baa4c23c88ef601b96d65d3801e5ac81aa0a696f501be59e5a7404f0118251007d74e017801e05581a1011c0d6011804e017840a0ff806e20a81ba1f8a33a06a80ee04481364da962a590904658d41370a6805e0dfa5a23aa9e4a3c78d5e37e8f065b994028979829044d44e4cc94f20df81da190818209189aa53940e31fc93bd01bc04e017882a03583fe207804e017882a1f880d60ff840a2d38046038a33a06a829a04496164da87720bb8a9e01b41139689e4a29489e22bf40e3035804e017882a9e592560ff840a2d394d252f944e4cc92d2190820612198fa5459c9a2a7a689036c9aa233404f01180d6013841203280e2036880e20a8c921ee80d206a8b2654493fe5fc950e5e340db01180d601384120328b5a54497ca4ff80da1dc81126178642121826e4a141130358412205812e03c9b21038c046035804e10480ca038880e54493fe61680da1e297f20e081966178c92a4b80f60a5860a85e82de2c4921205d8efa33b90028cc983a8a0980d038c046035804e10480ca54497ca4ff985a0368db266b8eee3e280e232487e205940e35fc97ca5e380f23d5404f01180d6154831e064871600281120cb8dea2a980a68d49dca3578c4e013868611aa6c635e98d606a85324ff8e826038642448911e03890ea3e890621e5816a7ff404f002810e208804d044c046064800a0c0811203583f23f48136617965661687fa38c8dae084846293e8f223cb8ffe4468e52a8f8cfa60e824a06a89c22a695463228d35092d80e42294826094213002985e61683f259581361fe8fd2043978e20887821909ff1064c11203583f2011800a5fc97ca617965690f8f1e88da2e20e8978d044c0d60fc804606e800a47f81122a98266000801e8c380f5044c00a4ff97ca5fc985a0819655011c0d6154811237a80462d7805e102812e4d4942e3a080da44786423f29b066c2877e1f541572a79dca5d081270728531011c19204480d64d480461ee8066208956a049804e104942e04b80d2036877e06a82d60a79aa5049d56a4d481260fc942e56095b656a815655d412755a95b654995820499575011d35220a87e2011939254995aa56381da19080e226c83c20924047064821201195a909bca660dc4213044819203583f24d495b654995aa55d8dba58b9e1e6c3876641d956a21c958e94681a9064c1ba0448dc60848a9e389999203583fe10282662d5a596007a10a318a30e2ed8191084c0d60448212099c0662088a0d084c0d6084824f1128411084c11262a993600791fe842a9e64328bb6348819330698fd044c0d604495ba10283fe50b95ae56093525498192093411306e811203583fe102821209987e209ba79649582760a3957255987721909cc10a3e5be67b8eee6c38f8a42e8166547427755f95221e286420769cc109bd42250a941e081940d099c1120178829044c0d606e82660198822044426706e844a084952656b95820819575013caa60c08c3e01380a5093d52a56c865a561404750b8a8201142134d1933a4d0934e0e18211035c266035824e002883a017951204b93fe03686426ae424f035883a019935250b956a036877e1b341bb0eb9281035c39a094839a035887603581ba20e800a5fc83825f280665e397f21ee8aa6121849238c985e2109f4506ed5760358aa620e806655a95821d9864e210a93268b8435049c76606e40eb2a982763868e1e5cba455035c0ea0358836204839a3fb40eb0e680d6049883620480ea56e41270358836204812600297f24ff985e19082da78e8782a4b40d70e680d609395ca54f800a48f923a7e98fed093c24e00297ca093800a616824e03587760028836907826e59588163f4864212182da0dc8a9a366a77a79e426f9608816588424f03595ba0939525035c0d6099c39a094d6ce002953d035c39a03540eb0029859035c0ea094800a5f180d64fe42534d380d655c40eb03a800a64f93fe089864278e4227) (ReplayFast.packedGroup 6 0x382880e07c959655d95b6563959e03091a901ac01e54f956a549942e56395821df82e62a0a2f28c24037007801a00380d23fd917e07a800a3448b8e262957605b942e563959e1dca241007c01a00384022a980ea772800a21d81ae127953e007820207ea98207f401f006840206b800a47f806a65e91ce26991c5003c09e034801a036800e007985a5e3985e544946e2a3803601c80a659540370348161007c00e036809e034801a10088361f8985a4bf93025e3985e5b3980e1e08dae31490a6613955600d83025fc90e638c801e06b983a83b982500dc152006401f00d81ee5a6400f036809e034801a3fd81ea094801e03881c20e080ee544800e07d40ef00795fa5d5a2aa36c9789038c1ea03480da0068ff6027825200780f61008ca6038985a5e397ca5fc9656680a5de0738db5038c4c21738261036c00a027c09e034c01a031c40e0e640a70fd8359027d5ba07a801a3fd819501fceaa37e9e49013c44e041804d01dd726006406f0dfa432968405b0df8296202877e426404f19286661ed81a69d8400f0039655012dfee380a00d011d082127403b11380e100acf2211380fd007c2265e287665f1401b007801a00a939600a801a00780d2011402b0068046007802a00e839a0ff8c92207844e6d2816605583ed00ec02a006801e01d804500ac04e006c046007801a00e802a32488128ce8066083844e01f80ee06694aa060403b00680468ce812900ac046029801b011801a01b801a00e801e011844e019830200297f24bf93fe4c0985a64f80c63249656204985e93e8dae3c78f2e31a911aa8f820e60e980e2a1802a2708a9a0b1954604583ba0c5810a35f86660128bc614c853a175402b11381aa0668b2609083521ce9ac9006c03a011801a64f8c9210483d21f8800a5fc88164ff985a5f29512617a5861de8e32603a59e3bb8f8a440809e394860218a9cc1006c03a0078046113846a64f8c920fc87e200297f24bf93fe4c0985a5f2965636c82f290f8f1e3c88c6a3e4805a2708a9a0b183ba0c583ee3638d7e192802a00682f61cd848260396e22a1a63e30c983a2f18532341973609fa6eaa1e405b36c844e06a8b2629c8242192873612096e26b2835209a403b011801e00e805a03682864e58169036c05a0e6840a50b83fe54995820118c921f890ba3c88ef60b9935235b958d016c03a011801e01680d3a85806d016d5aa00e9352011801e55d805a01dd93e01d8411016d58221c958e06a89b264f8c920fc87e2638952500ed5824d4804656b805a034803a549925e50b8a8e32487e220490ba56d8f223cb80c236b8ffe4468e52a8f8cfa56793da8ce8d3656395969f08c4e03780d9034c05a56b95820078046113957636c80d250b8a8e1de82ea64f8c920ff87e2549838642ea41a3c8828603fcf92038e2260c540d34978059029c40a64f406f64f80c6104405b011806601695ba093993d016d5ae56a8a7e560935247a91e6011801e64f8c920fc87e254995ba59c959697f958e3e3959d013c0460078aa606c40470078046017804e0e683fe20a805a4e5881d016c046034804f0168046013806e00e80a652c97925d896024a081125e540a7011806e00e805a029965a58a838203840a7011805a01780a603f82960b9882a1f892c696896f606a8f222a48ef682f85fa60a40ff016837e011804e54594d2038c7c299a8415029c04e01694024cc87860388ee501bc04e016804601b94b25d697925d880a658083fe0e640a71de87ea792841501bc06e017882a20e87e20ff944e585965a58a82960ba90cd01bc05e9f1806e20a87e29308f223bd80a60a5813e17e9811029d4be545a5ce534406f4cc93b628493bd016c046017801e4d4956a560925e50b805a0e683fe20a95261f882e642e8f223bd806e4e5957501bc76a887958d016d5ae55a8046013942e03f8415013d25e011c04e01b814601195aa5e393fe03d97f261795120e08e320168dce60380a65958312203875a19287f60dd8fc23c4a2ae05340a7908a0aa04f405b051804656a80f65e3806e544985e5fc804e007985a1e180a620388360c4830a5e395aa54482964c093fe4bf87f67fc9d9609e866201682821d68752375853234e850e60380de6c8405b0128c820229b2208c9c3d011c14601b804e007800a4d495b655a958250b80c20438dce0168046549405b2a087fa0e1a4220b98f1e3c8a2363bd805a861410f002814656e40a754487862a395aa4ff84125959e3a2f482320878fe101bc04e007830205181a256a93fe04381d637380a62a9806d075d5aa03da94a59597f2617985a36b87fa38c838293e8f1e3cb8f0644699f6394982633e9481068c00aa8595b9051d282013c01e068804e058800a051957656d956a560942e1938dba03087ee1da81323d5a40e3e4a9464438f3e80a9fe639483d21839cd1058c16256a404f068820a0138212002978e5f297f20759511084d35255d95aa55a958250b95265638a821da81da4f0420b)) (q (ReplayFast.packedGroup 6 0x158b9205040572e4805506cc12604c8f9d06bc22e0889a75069c22a06940536d9823e01441a72e49b660869c25068c7c65fc419b1549731007c552007400f003845d028c5520284197154895d064c552a0a4183154a39905cc5523a4416b154903d059c5523cc41631548541057c5523084157154a329054c55211c414f1548cbd051c552959413f154a44904dc5529c1413315490ad04bc552955412b154a665049c55265f4123154a10d046c5528514117154847d044c55211d410f1548cf5042c55207140eb003845e28180e9041c0ee00295ad040c102704855a6fa410316285727e040ff03f80f303c858a1569a7103fc102162857203f41033e7855a6fb832a6dc40ff7e1832a75640f770a85727e640f369d85726bd40ef5fb87c656940eb06a80cf03a80ce162858e7199c6e2759b81033c0ce16892d503ada3e1a3859276ca072275a07d039e872544402300885b1038c02299540db0089469035c02236040d300896b5030c02245640bf008a1f502bc02241c40a7008a5fd027c0222f1407f60c80c639e982501dc40201cc00e11783d620e406b1569acd010d56e1f1979d00fc00e38840330038cf5008c00e117803201780222ee8ba200fa34e1038e9e1668b328e6989633d8fe900fc00e00c805e02b884e2ee884a2e8803e3cc8cf606f856100fc06a969803e1b2403300c80ae213884a4c4a51e307403f0958e9d00cc032707804100cd1d22ee800e00f854600881b601f80762ee800e00f854601c80222e8839211f8032321a15100cc0720088bb200c811e1289ade00c8bb2128802201c811e1668d226478bc901fcbba003803e151802206d845e01c8bb22e8803220384aa3a783d2048991a11d8ee101dc00e11780222e8856215b806611f407301ca376010d1ea010930101cc3f2474406b211884ea9b405b16fa34500dc00a00380360bf882900dc05a00d95262d791ea479800e11787e220495ba0bf9582a858dee9038c8600087be0e1942e5638a96357956a0b981aa0ed8d7a57495960b2899a41c8d0e567405b00d95262d791ea479800e117953e01387e220495b656e82fe56080c214b80021ef8386563956a29eaa1206a89be2c591664d4820250b82e642e8136039906e3c78f2223489a6266a23631a8ef6565959e1ed83369b9864a0a182420dea11a10a9476870404f20a803b00382fd00dc80ea5083f60fc935250b958e037803a54f812e00d9b061df839255a403b2d7a9420fd935200e958e26c83f250b880e20a8dee90380662a58d5e55aa8c206a4037003863a117402b6e49b9e15f9b85007d9165b78575006ca8229e9425003c00e11a8066034801a00795aa4bf930200a839232984961f89512595980e9688f1e31a8036a8481aa0a4829a683982500dc01e00680d256a800e00a83921f88496595806632995129688f223bd82e660397ca01180365b340472a2833100ac0d2007801a61693024bf95aa003806600a81ba209985e5958dae0df880a5fc846238c86a6544a2fa0b9807e3c78f223cb984e88d8ef64468e5233e980e34c8d360f68cde3fb844e0138c7289a834100ac01a034801e61695aa00397ca36c97f203c83821a9993e54483f60ba8a8e1de96568aaa41a8c296ce0a1802900ec1ba56e403700d800d007c00e0068496002800e019801a00783921f88ca611a91e647a952650b958e56090ba6c39076011aa1200e404701182be0034047003801a00783921f88066329942e549958242e9b0e41d91ea479958e11a9b4a00ec29206a8abe56540371138259007c00e01980d2006800a560952656b838629f95ba1a9882a0eb942e9f187e255da2fa1de8db23c8a41a8aa8f920a1803a54f400f00d80d25e38036034801a56a800e59583f63fd81fa20d985e60e97f22038cfe4a797c9003c03603495aa0038046007a40e0168dee35795122a580f608e401f0118036034801a007985e56a837e003985a5fc80f61fe80be54484026888a9a06a8e1205da7d5011c036034801e61793024bf95aa00397ca2018046106805a0649432049984d016dce600640470bc8036034985e616876e6a097f1007c03603495aa06e801e5fc97ca284951100dc036002956900dc036003800a560804656d805a01d942e54983861fe8e7a56ba40e37b8d5e2a5998a06a405b006800a01195b6030803650b958255d813236e87ee0fd81fa3d5959e3e481d1011c01a00291ea479803650b95820038ff606e952655d81e21fc83861daa40e5878d8206a4037006800a0038402046a45691f80d256e801f003801a100811a915a47e470a78a4138b5647fa27205c883a39996fe1149266a54a83a36689f227b82b6040a80e0579975003c01e034978e00d80d200780765b3803606e800e00780d256a9512617980e016965500dc01e034978e003801e03495aa54497ca05880d20068ff65958a125fc400f007800e034801a1008aa621d80d6011978e5b397caa4c97f1007c00a00d801e006806a0fd81fa) (ReplayFast.packedGroup 6 0x3f942d005c01200a801a001800e019818e005804201d840e0128052000942e34d8c8604c805e03f4053012801a00a80120058066010840e01d801f003800256e801ea1695ae55d877a50b404b00680120038042103818a00380b65f8404300f800d007c58a15c9f85005c00600a80660638c0e005800d004c00e0158012005cc9e043401300e801212b804200a8006003804a016801600d8d363218132142806a018801e30a807203b810237e812238d401720a801e018800600a800e1f8805a010801201284ae34d8c8604c850a84d80f201b806a30a8072040811a005805101cc00e03c868a1c696823d38fa61e3879203f8dfa0498e3501ac06a6f6401738d8dfa1ad985a60a95ae604801603289a622d8e06596a7c61074053003800600a8062010801284d806e34d8c8601281aa014807237e8e35007c062001802a0038042004801e34d8416321987601b807360a8856604406f3e6855a6fe405b0169c09018c00600680120108002103801e0038d361058c8604c98761848d1a7114013015800e010811204a8066028802a001800e00484a2018805a186806b6f7855a6f8405b0169c31018dc0a6f986026f6405b1569c55015cc0e010c02a001803a063403f0158be6565402b026800d006c00e0f5801a32a800e0438c0e0018029006c83a006800600f401b0198006003813e020827201840070038006aac825e01c4007003aab201d803a05d8cc60169996951808e23d8182042815a03180aa3288c9e000839220e87e20fd898234d8c86142806a2d5a85a00181922c4801a60e800a567401b003801a54480ee010877a2569fb61569f2a18a9cb1006c00a00695963158992067406b01d95ba039806a0528eba2be899201f982901ad85a617965660e980e6098a8e0a2405b003aab201d817200e816a05d80c6028819a0168ede01e883a732882a00083f61f8806a02184a605e84ce51c953e0ca921201b95c9021c00e00d96ce128809101ec03a0038172028819a016aab203180968b38085016ccaa016809e0228c0601e409700380a2aac803a05a800e3b780c6000806a51e84a209480931338179021c00e00095ba1f18ebd01ac0b215f806a6b4407b0d286ae005405f303809604440572f98185007c01e0e64053066a425012dbee705855a70e401f014800e026a33a014840e00b800eaac805e063a7320078d2204c804a015807a802a0064ba9b0901ec55e7ee9fbe4ba9af9015dc1a71585f66fc404b103802e003aab2017818e00781328cea73210280f201280561569bee6fe9bfe37e823e1ac812603f80dd015c05e063813203c802e9cc8dea6f98f9a7059c2622c8dfa38d9afe06c81021e894c1012c58a15c9f924ba9f95007c04a007858a15c80f63809f85012c04a5ba855e9a49fc1007c01e705855a6fb401f0078e021569c29014c40e009c02e003aab20178562003808634c401f3809c01005c072081802e038800e01e821600e840aaac8056461818e007a72e005802632a802e003811e4a6810d007c04e00e807a085820600b800eaac805606383fe00792560d780521d58091015c07a085820600b800eaac804e102803a06582d6015813e00580829cb861203f94b1015c40a00381960b581aa055821600baab20ff8562033801e05192560208055038c03a04b971a04b80e255a807a003802e18fa33a01e800e05f8216aac803a36681aa0b580fa4b540e300e807a08580e204bc0365e340e3003802e4e58a9e5b9aab20f381528ce8da22ed819a03885e101ed3ae0318205008ea1a2c08d12947966201e8021011c2ea01140e3058800d008c02203840fb9dfa7329249185037d3f64cb88564ca402f00b974e2d994022d980de03e802e4d4841608d936a47d93bd037c02e0378b328d3940903ec02e2cc8b66a64933100bc23600b40b33f69ad1024c0926a4402f00b821603e402f0378b325d38b6a2a8802e5979846618981a245951900bd74e2cc8b6a2a88216105800e1d580b220282ae0df905605f8f1e3c1839e00b40b32cc964a003a99218f944e02c963503ac56204da575037e33a9e580ea06a8b2604b829a050800e660817e18f813a037964a5f987f201b413b5f696361f18441037d12e037899e04e9629050c00e04ba33a03a81aa2d9829a2c9a796660936a4ef92d21f183f904bcb6682f8aa24cc800e03aa0be2a89982513a0be05f8aa29e5837e07694d253994fe1fc863e267824503ac33e2d9a0be2a8a7965d382ad007c01e017800e053a33a05981aa28d889a2de86c6102898232d812e005a6b221faab234e810e303807a3019bce3ab8df64fa92d6126868d007c05e003814eaaca33a05981aa28d889a2de86c683c840a050898204ba6b2292801e03a8056357936a4d48eaa4cc414334881b5007c1ba0074057014814201581ae6a4409315f9a85014c1a6014402b024802a1628581024c02a78f8596773401f0179916007aab2024a30106eccaa2fd810d06dc9862608a369524057))) (q (ReplayFast.packedGroup 4 0xc03a000800e0029581003c03a006800200387c656a953e00d9576004804e1f88816549816e90f852e18e8f223c98f923d89a1a18b863200581ce0798cfa567a4662c08981004c03a000800e1f1801a54f803a000800e1ef87c655a95ba20e95aa00d957656d8dba38c87ee479958e0078e5233e8d3634c8c7a31b800633680c202f80d200481ca28d942e5688da62c581de567401f00e800200387c656a803655d910e4458ef63ca804690f942e0fc9525006c03a000800e1f187be55a95aa479803655d804e00695ba9038c863628d7a568801e41da52234d80ae5638d0e266959d007d5b636e8e321f8910202e401b00e800200387c601395aa00d95764798816549838690f8f266c3902241d801a0058a7e0078b622ac8b1a56580a656781e68ea958d007d58e479899a269959e0299595006d5aa00d957620595260bc87e2479a40e0358022568959e9ff958d002c00e00281a1005c10600340132a980d9001c012003803e005801200a801a001800e01d840e007818a00e818e3038116020800e03a800211980fe528401f00383d6001801a00a8012010840e01d818e3038032327801d010c01a005802a001800e0f5840e01d800e06380ea0578002) (ReplayFast.packedGroup 0 0x80c60008026001802e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z581:=zu 11 0 [9,27,43] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2193:=zu 41 1 [43,45,57] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2474:=zu 47 1 [45,43,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3059:=zu 59 0 [58,63,27] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3071:=zu 59 0 [63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3349:=zb 2 5 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3510:=zb 19 2 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3548:=zb 23 3 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3583:=zb 27 2 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3586:=zb 27 4 (by decide)
  have Z3587:=zb 27 5 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3594:=zb 28 3 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3599:=zb 29 1 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3603:=zb 29 4 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  intro h16 h23 h62 h64 h78 h87 h88 h92 h93 h96 h100 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34880 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 35 3 (by decide)),(R (R (zp false [23,27,54] [] 0 0 (by decide)) u88 88) u92 92),bk1.1.1.1.1.2.1⟩,⟨(R u96 Z820 96),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u23 Z1590 23),(R (zp true [35,38,59] [] 0 0 (by decide)) u100 100),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,20,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z172,(zb 62 0 (by decide)),Z172,Z172⟩,⟨Z1014,(zp true [11,41,47] [] 0 0 (by decide)),Z1014,Z1014⟩,⟨Z1950,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z1950,Z1950⟩,⟨(R u120 Z2815 120),(zp false [6,30,54] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z348,(zp true [14,26] [16] 1 0 (by decide)),Z348,Z348⟩,⟨(R u23 Z1155 23),(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2204,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),Z2204,Z2204⟩,⟨(R u64 Z3070 64),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1354 u92 92),(R (zp true [21,28,59] [] 0 0 (by decide)) u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3451,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 41 5 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.2⟩,⟨Z906,(zp true [11,14,37] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [38,59,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [7,26] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R (R Z1090 u87 87) u93 93),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R Z1993 u104 104),(zp false [9,53] [46] 0 1 (by decide)),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨bk49.2.2.2.1.1,(R (zp false [9,17,39] [] 0 0 (by decide)) u104 104),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1207 23),(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R Z3153 u93 93) u126 126),(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1399,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1399,Z1399⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,30,39] [] 0 0 (by decide)) u104 104),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3495,(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 47 3 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z936,(R (zp true [11,21,35] [] 0 0 (by decide)) u100 100),Z936,Z936⟩,⟨(R Z1780 u100 100),(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨Z2669,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z2669,Z2669⟩⟩,⟨⟨Z262,(zp true [11,38] [16] 1 0 (by decide)),Z262,Z262⟩,⟨Z1107,(R (R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u93 93) u126 126),Z1107,Z1107⟩,⟨(R Z2046 u104 104),(R (zp false [17,39] [46] 0 1 (by decide)) u104 104),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2986,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z2986,Z2986⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [26,37] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1306 u93 93),(R (zp true [19,28,38] [] 0 0 (by decide)) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,19,59] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1428,(zp true [25,41,59] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨bk49.1.1.1.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3564,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 53 5 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z994,(R (R (zp true [11,28,35] [] 0 0 (by decide)) u93 93) u100 100),Z994,Z994⟩,⟨Z1858,(zp false [5,24] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨Z2731,(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2731,Z2731⟩⟩,⟨⟨(R Z297 u78 78),(R (R (zp true [13,28] [32] 0 1 (by decide)) u78 78) u93 93),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1138,(zp true [14,19,38] [] 0 0 (by decide)),Z1138,Z1138⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [9,39,57] [] 0 0 (by decide)) u104 104),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z500,(R (zp true [35,41] [16] 1 0 (by decide)) u100 100),Z500,Z500⟩,⟨Z1323,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1323,Z1323⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3375,(zp false [17,20,51] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,35,37] [] 0 0 (by decide)) u100 100),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1525,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1525,Z1525⟩,⟨bk113.1.2.1.1.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3595,(zp false [20,29,51] [] 0 0 (by decide)),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 37 1 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),bk65.1.1.1.1.2.1⟩,⟨(R Z825 u78 78),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u96 Z1605 96),(R (R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z179,(zb 62 3 (by decide)),Z179,Z179⟩,⟨Z1031,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1031,Z1031⟩,⟨Z1962,(zp false [6,51] [46] 0 1 (by decide)),Z1962,Z1962⟩,⟨(R u120 Z2821 120),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [14,35] [32] 0 1 (by decide)) u100 100),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1159 23),(zp true [14,26,41] [] 0 0 (by decide)),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨bk43.2.1.1.1.1,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3092,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z3092,Z3092⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1359 u92 92),(R (zp true [21,35,59] [] 0 0 (by decide)) u100 100),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2329,(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),Z2329,Z2329⟩,⟨Z3456,(R (zp false [17,29,39] [] 0 0 (by decide)) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 42 3 (by decide)),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.1.2⟩,⟨Z921,(zp true [11,14,62] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1731,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1731,Z1731⟩,⟨Z2648,(zp false [5,29,53] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1095,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨Z1999,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1999,Z1999⟩,⟨bk113.2.2.2.2.1.2,(zp false [9,18,24] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z380,(zp true [21,41] [16] 1 0 (by decide)),Z380,Z380⟩,⟨Z1260,(zp true [14,47,59] [] 0 0 (by decide)),Z1260,Z1260⟩,⟨bk107.2.1.1.1.2.1,(zp false [29,53] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3237,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),Z3237,Z3237⟩⟩,⟨⟨Z602,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z602,Z602⟩,⟨(R Z1407 u92 92),(zp true [25,26,41] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,39,54] [] 0 0 (by decide)) u104 104),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3510,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z3510,Z3510⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 48 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z971,(zp true [11,21,59] [] 0 0 (by decide)),Z971,Z971⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,39] [46] 0 1 (by decide)) u104 104),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z270,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),Z270,Z270⟩,⟨Z1111,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1111,Z1111⟩,⟨Z2051,(zp false [18,20] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨(R Z2993 u126 126),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z470,(zp true [26,47] [32] 0 1 (by decide)),Z470,Z470⟩,⟨Z1310,(R (zp true [19,35,38] [] 0 0 (by decide)) u100 100),Z1310,Z1310⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3322,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z3322,Z3322⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (zp true [7,21,28] [] 0 0 (by decide)) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1435 u32 32),(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u49 Z2505 49),(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3575,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 57 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z998,(R (R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z998,Z998⟩,⟨Z1890,(R (zp false [5,39] [46] 0 1 (by decide)) u104 104),Z1890,Z1890⟩,⟨(R (R Z2758 u56 56) u62 62),(R (zp false [6,24,27] [] 0 0 (by decide)) u92 92),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z302,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z302,Z302⟩,⟨(R Z1142 u88 88),(zp true [14,21,26] [] 0 0 (by decide)),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2155,(zp false [20,33] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.2.1.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [35,62] [32] 0 1 (by decide)) u100 100),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1327,(zp true [19,47,62] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3395,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z758,(R (R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),Z758,Z758⟩,⟨(R (R Z1541 u32 32) u62 62),(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,⟨bk49.1.2.2.1.1,(zp false [5,17,53] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3603,(zp false [20,30,51] [] 0 0 (by decide)),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 38 3 (by decide)),(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),bk65.1.1.1.1.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,13,28] [] 0 0 (by decide)) u78 78) u93 93),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u96 Z1654 96),(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z189 u100 100),(zb 63 2 (by decide)),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (zp true [13,14,28] [] 0 0 (by decide)) u78 78) u93 93),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1979,(zp false [9,18] [46] 0 1 (by decide)),Z1979,Z1979⟩,⟨(R u120 Z2867 120),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z357,(zp true [14,47] [32] 0 1 (by decide)),Z357,Z357⟩,⟨(R u23 Z1164 23),(R (zp true [14,28,47] [] 0 0 (by decide)) u93 93),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z3102 u92 92),(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u104 104),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z568,(zp true [7,11,21] [] 0 0 (by decide)),Z568,Z568⟩,⟨Z1375,(zp true [21,37,59] [] 0 0 (by decide)),Z1375,Z1375⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3463,(zp false [17,53,57] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 44 1 (by decide)),(R (R (zp false [27,39,57] [] 0 0 (by decide)) u92 92) u104 104),bk1.1.2.2.1.2.1⟩,⟨Z926,(R (zp true [11,19,35] [] 0 0 (by decide)) u100 100),Z926,Z926⟩,⟨Z1754,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1754,Z1754⟩,⟨Z2652,(R (zp false [5,33,39] [] 0 0 (by decide)) u104 104),Z2652,Z2652⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [11,14] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1099,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨Z2018,(R (R (zp false [15,39] [40] 0 0 (by decide)) u16 16) u104 104),Z2018,Z2018⟩,⟨Z2962,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z2962,Z2962⟩⟩,⟨⟨(R Z400 u88 88),(zp true [25,26] [32] 0 1 (by decide)),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1278,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1278,Z1278⟩,⟨(R u107 Z2241 107),(zp false [51,54] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3255,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z3255,Z3255⟩⟩,⟨⟨(R Z612 u92 92),(R (zp true [7,14,35] [] 0 0 (by decide)) u100 100),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1411 u92 92),(R (R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2457 u16 16),(zp false [5,6,29] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3540,(zp false [18,29,33] [] 0 0 (by decide)),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,(zb 51 3 (by decide)),Z88,Z88⟩,⟨(R Z985 u87 87),(zp true [11,25,37] [] 0 0 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1838,(zp false [5,6] [46] 0 1 (by decide)),Z1838,Z1838⟩,⟨bk113.2.2.1.1.2.2,(zp false [6,18,29] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z283,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z283,Z283⟩,⟨Z1115,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1115,Z1115⟩,⟨Z2058,(zp false [18,29] [46] 0 1 (by decide)),Z2058,Z2058⟩,⟨(R Z2997 u126 126),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z478,(R (R (zp true [28,35] [16] 1 0 (by decide)) u93 93) u100 100),Z478,Z478⟩,⟨Z1315,(R (zp true [19,35,62] [] 0 0 (by decide)) u100 100),Z1315,Z1315⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [3,6,39] [] 0 0 (by decide)) u104 104),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3327,(zp false [17,18,29] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨(R Z694 u16 16),(zp true [7,25,26] [] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1471,(R (R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1471,Z1471⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3583,(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z160,(zb 57 5 (by decide)),Z160,Z160⟩,⟨Z1002,(R (zp true [11,35,59] [] 0 0 (by decide)) u100 100),Z1002,Z1002⟩,⟨Z1913,(zp false [6,9] [46] 0 1 (by decide)),Z1913,Z1913⟩,⟨Z2770,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),Z2770,Z2770⟩⟩,⟨⟨(R u23 Z310 23),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1146,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1146,Z1146⟩,⟨Z2178,(zp false [20,51] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z512,(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),Z512,Z512⟩,⟨Z1340,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1340,Z1340⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3417,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z774,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z774,Z774⟩,⟨Z1572,(R (R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1572,Z1572⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3633,(zp false [20,53,57] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 41 1 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,14,21] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R u96 (R Z1675 u88 88) 96) u128 128),(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R u96 (R Z1675 u88 88) 96) u128 128),(R (R u96 (R Z1675 u88 88) 96) u128 128)⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z193 u100 100),(zp true [7,14] [32] 0 1 (by decide)),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u23 Z1057 23),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1989,(zp false [9,24] [46] 0 1 (by decide)),Z1989,Z1989⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z365,(zp true [19,26] [32] 0 1 (by decide)),Z365,Z365⟩,⟨(R u23 Z1170 23),(R (zp true [14,35,59] [] 0 0 (by decide)) u100 100),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1385,(zp true [21,38,59] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,29,33] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3488,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 4 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z931,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z931,Z931⟩,⟨Z1775,(zp false [3,17] [46] 0 1 (by decide)),Z1775,Z1775⟩,⟨(R u120 Z2661 120),(zp false [6,9,24] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z244,(R (zp true [11,28] [16] 1 0 (by decide)) u93 93),Z244,Z244⟩,⟨Z1103,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1103,Z1103⟩,⟨Z2038,(zp false [17,20] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨(R Z2972 u62 62),(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1301 u93 93),(zp true [19,25,59] [] 0 0 (by decide)),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,5,20] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R Z3262 u128 128),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z616 u92 92),(R (zp true [7,19,35] [] 0 0 (by decide)) u100 100),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1421,(zp true [25,37,59] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨(R Z2484 u128 128),(zp false [5,9,20] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3550,(zp false [18,29,54] [] 0 0 (by decide)),Z3550,Z3550⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 53 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z990,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z990,Z990⟩,⟨Z1850,(zp false [5,18] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z292,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),Z292,Z292⟩,⟨Z1127,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1127,Z1127⟩,⟨Z2067,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z2067,Z2067⟩,⟨bk43.2.2.2.1.2.1,(zp false [9,29,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z488,(R (zp true [28,47] [16] 1 0 (by decide)) u93 93),Z488,Z488⟩,⟨Z1319,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1319,Z1319⟩,⟨bk45.1.2.2.2.1,(R (zp false [3,9,39] [] 0 0 (by decide)) u104 104),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3351,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z724,(R (zp true [7,26,35] [] 0 0 (by decide)) u100 100),Z724,Z724⟩,⟨Z1490,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1490,Z1490⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3589,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z164,(m.conC 8 (by decide)),Z164,Z164⟩,⟨Z1006,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1006,Z1006⟩,⟨bk109.1.1.2.2.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2779,(R (zp false [6,29,39] [] 0 0 (by decide)) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z331,(zp true [14,19] [32] 0 1 (by decide)),Z331,Z331⟩,⟨(R u23 Z1151 23),(zp true [14,25,37] [] 0 0 (by decide)),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2200,(zp false [20,57] [40] 1 0 (by decide)),Z2200,Z2200⟩,⟨Z3061,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),Z3061,Z3061⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1350,(zp true [21,26,38] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3433,(zp false [17,24,30] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨(R u96 Z809 96),(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨(R u23 Z1586 23),(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,20,29] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3641,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 35 5 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),bk1.1.1.2.1.2.1⟩,⟨Z821,(zp true [7,59,62] [] 0 0 (by decide)),Z821,Z821⟩,⟨Z1591,(R (R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),Z1591,Z1591⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z173,(m.conC 6 (by decide)),Z173,Z173⟩,⟨Z1018,(zp true [11,41,59] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1955,(zp false [6,29] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨(R u120 Z2816 120),(zp false [6,30,57] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z349 u87 87),(zp true [14,26] [32] 0 1 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1156 23),(zp true [14,25,62] [] 0 0 (by decide)),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2205,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z2205,Z2205⟩,⟨(R u64 Z3071 64),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [59,61] [16] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1355 u92 92),(R (R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3452,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 42 0 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.1⟩,⟨Z907,(zp true [11,14,38] [] 0 0 (by decide)),Z907,Z907⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,29,33] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(R (zp true [7,28] [16] 1 0 (by decide)) u93 93),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨(R Z1091 u87 87),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1994,(zp false [9,57] [46] 0 1 (by decide)),Z1994,Z1994⟩,⟨bk113.2.2.2.1.2.2,(zp false [9,17,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z377 u16 16),(R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1227 u32 32) u56 56),(zp true [14,38,59] [] 0 0 (by decide)),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨bk107.1.2.2.1.1,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3211,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z592,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),Z592,Z592⟩,⟨Z1400,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1400,Z1400⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3496,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 47 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u23 Z941 23),(zp true [11,21,38] [] 0 0 (by decide)),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R Z1781 u100 100),(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u120 Z2672 120),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z263,(zp true [11,41] [32] 0 1 (by decide)),Z263,Z263⟩,⟨Z1108,(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u93 93),Z1108,Z1108⟩,⟨(R Z2047 u104 104),(zp false [17,51] [46] 0 1 (by decide)),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2987,(zp false [9,24,30] [] 0 0 (by decide)),Z2987,Z2987⟩⟩,⟨⟨Z459,(zp true [26,41] [16] 1 0 (by decide)),Z459,Z459⟩,⟨Z1307,(R (zp true [19,28,47] [] 0 0 (by decide)) u93 93),Z1307,Z1307⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,6,17] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3318,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z3318,Z3318⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1429,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1429,Z1429⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3569,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z995,(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),Z995,Z995⟩,⟨Z1859,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z1859,Z1859⟩,⟨Z2734,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R Z298 u78 78),(R (R (zp true [13,35] [16] 1 0 (by decide)) u78 78) u100 100),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1139,(zp true [14,19,47] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z501,(R (zp true [35,41] [32] 0 1 (by decide)) u100 100),Z501,Z501⟩,⟨Z1324,(zp true [19,38,62] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3378,(zp false [17,20,53] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨Z750,(R (zp true [7,35,38] [] 0 0 (by decide)) u100 100),Z750,Z750⟩,⟨Z1527,(zp true [26,47,59] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨(R u113 Z2521 113),(zp false [5,17,33] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3598,(zp false [20,29,53] [] 0 0 (by decide)),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 37 3 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),bk65.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u96 Z1608 96),(R (zp true [35,59,62] [] 0 0 (by decide)) u100 100),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z181,(zb 62 4 (by decide)),Z181,Z181⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1964,(zp false [6,53] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨Z2827,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z2827,Z2827⟩⟩,⟨⟨Z353,(zp true [14,37] [32] 0 1 (by decide)),Z353,Z353⟩,⟨(R u23 Z1160 23),(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z3099 u128 128),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1360,(R (R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),Z1360,Z1360⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [3,23,39] [] 0 0 (by decide)) u88 88) u104 104),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3458,(zp false [17,29,51] [] 0 0 (by decide)),Z3458,Z3458⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 42 4 (by decide)),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.1⟩,⟨Z922,(zp true [11,19,25] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1742,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1742,Z1742⟩,⟨(R Z2649 u56 56),(zp false [5,29,54] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1096,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1096,Z1096⟩,⟨Z2000,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z2000,Z2000⟩,⟨bk113.2.2.2.2.2.2,(zp false [9,18,29] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z381,(zp true [21,41] [32] 0 1 (by decide)),Z381,Z381⟩,⟨Z1266,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1266,Z1266⟩,⟨bk107.1.2.1.2.2.2,(zp false [29,57] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3248,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),Z3248,Z3248⟩⟩,⟨⟨Z604,(zp true [7,14,19] [] 0 0 (by decide)),Z604,Z604⟩,⟨(R Z1408 u92 92),(zp true [25,26,47] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [3,39,57] [] 0 0 (by decide)) u104 104),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3517,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 48 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z972,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z972,Z972⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,51] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z272,(zp true [11,62] [32] 0 1 (by decide)),Z272,Z272⟩,⟨Z1112,(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1112,Z1112⟩,⟨Z2053,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z2053,Z2053⟩,⟨(R Z2994 u126 126),(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z471,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),Z471,Z471⟩,⟨Z1311,(R (zp true [19,35,47] [] 0 0 (by decide)) u100 100),Z1311,Z1311⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,6,24] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3324,(zp false [17,18,20] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨Z688,(zp true [7,21,38] [] 0 0 (by decide)),Z688,Z688⟩,⟨(R Z1436 u32 32),(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3578,(R (R (zp false [20,23,39] [] 0 0 (by decide)) u88 88) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,(zb 57 2 (by decide)),Z141,Z141⟩,⟨Z999,(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),Z999,Z999⟩,⟨bk45.1.1.2.2.1,(zp false [5,51] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R Z2760 u56 56) u62 62),(zp false [6,24,29] [] 0 0 (by decide)),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z305,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),Z305,Z305⟩,⟨(R Z1143 u88 88),(R (zp true [14,21,28] [] 0 0 (by decide)) u93 93),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2175,(zp false [20,33] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z508 u78 78),(zp true [37,41] [32] 0 1 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1330,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1330,Z1330⟩,⟨(R u45 Z2312 45),(zp false [3,17,29] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3399,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),Z3399,Z3399⟩⟩,⟨⟨Z767,(R (zp true [7,35,62] [] 0 0 (by decide)) u100 100),Z767,Z767⟩,⟨(R (R Z1545 u32 32) u62 62),(R (R (zp true [28,35,59] [] 0 0 (by decide)) u93 93) u100 100),(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,17,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3613,(zp false [20,30,53] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 38 5 (by decide)),(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),bk65.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,13,35] [] 0 0 (by decide)) u78 78) u100 100),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u96 (R (R Z1672 u88 88) u92 92) 96),(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u96 (R (R Z1672 u88 88) u92 92) 96),(R u96 (R (R Z1672 u88 88) u92 92) 96)⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [5,23,39] [] 0 0 (by decide)) u88 88) u104 104),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z190 u100 100),(zp true [7,11] [32] 0 1 (by decide)),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1986,(zp false [9,20] [40] 1 0 (by decide)),Z1986,Z1986⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨Z359,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),Z359,Z359⟩,⟨(R u23 Z1166 23),(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z573,(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),Z573,Z573⟩,⟨Z1381,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1381,Z1381⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp false [3,27,39] [] 0 0 (by decide)) u92 92) u104 104),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3464,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 44 2 (by decide)),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.2⟩,⟨Z927,(zp true [11,19,37] [] 0 0 (by decide)),Z927,Z927⟩,⟨Z1755,(zp false [20] [40,46] 1 0 (by decide)),Z1755,Z1755⟩,⟨(R Z2653 u56 56),(zp false [5,33,53] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [11,19] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1100,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1100,Z1100⟩,⟨Z2020,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),Z2020,Z2020⟩,⟨(R Z2968 u62 62),(zp false [9,20,30] [] 0 0 (by decide)),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (zp true [25,35] [32] 0 1 (by decide)) u100 100),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1283,(R (zp true [19,25,35] [] 0 0 (by decide)) u100 100),Z1283,Z1283⟩,⟨Z2242,(zp false [53,57] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨(R Z3258 u128 128),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z613,(zp true [7,14,59] [] 0 0 (by decide)),Z613,Z613⟩,⟨Z1415,(R (zp true [25,35,47] [] 0 0 (by decide)) u100 100),Z1415,Z1415⟩,⟨Z2474,(R (zp false [5,6,39] [] 0 0 (by decide)) u104 104),Z2474,Z2474⟩,⟨Z3546,(R (zp false [18,29,39] [] 0 0 (by decide)) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 51 4 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z986,(zp true [11,25,41] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1840,(zp false [5,9] [46] 0 1 (by decide)),Z1840,Z1840⟩,⟨bk113.2.2.1.1.2.1,(zp false [6,18,30] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z285,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),Z285,Z285⟩,⟨Z1119,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1119,Z1119⟩,⟨Z2060,(zp false [18,30] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨(R Z2998 u126 126),(zp false [9,29,33] [] 0 0 (by decide)),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z480,(R (zp true [28,37] [16] 1 0 (by decide)) u93 93),Z480,Z480⟩,⟨Z1316,(zp true [19,37,38] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨bk107.2.2.1.1.1,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3328,(R (zp false [17,18,39] [] 0 0 (by decide)) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z695 u16 16),(R (zp true [7,25,35] [] 0 0 (by decide)) u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1487,(R (zp true [26,35,41] [] 0 0 (by decide)) u100 100),Z1487,Z1487⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3585,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z161,(m.conC 2 (by decide)),Z161,Z161⟩,⟨Z1003,(R (R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),Z1003,Z1003⟩,⟨bk109.1.1.2.1.1,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u120 Z2772 120),(R (R (zp false [6,27,39] [] 0 0 (by decide)) u92 92) u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u23 Z320 23),(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1147 u88 88),(zp true [14,21,62] [] 0 0 (by decide)),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2193,(zp false [20,53] [40] 1 0 (by decide)),Z2193,Z2193⟩,⟨Z3047,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z3047,Z3047⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1341,(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),Z1341,Z1341⟩,⟨bk109.2.1.1.1.1,(zp false [3,18,29] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3418,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),Z3418,Z3418⟩⟩,⟨⟨Z775,(zp true [7,37,62] [] 0 0 (by decide)),Z775,Z775⟩,⟨(R u23 Z1583 23),(R (R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3635,(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 41 2 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.1⟩,⟨Z883,(zp true [11,14,25] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z194,(zp true [7,19] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1067,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1067,Z1067⟩,⟨(R Z1990 u104 104),(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(zp false [9,17,24] [] 0 0 (by decide)),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z366,(R (zp true [19,35] [32] 0 1 (by decide)) u100 100),Z366,Z366⟩,⟨(R u23 Z1172 23),(R (R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk45.2.2.1.2.2.2,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨(R Z587 u16 16),(zp true [7,11,62] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1386,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1386,Z1386⟩,⟨bk109.2.1.2.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u104 104),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3489,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 47 0 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u104 104),bk1.1.2.1.1.2.1⟩,⟨Z932,(zp true [11,21,25] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1777,(zp false [3,18] [46] 0 1 (by decide)),Z1777,Z1777⟩,⟨Z2663,(zp false [6,9,29] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z247,(R (zp true [11,35] [16] 1 0 (by decide)) u100 100),Z247,Z247⟩,⟨Z1104,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1104,Z1104⟩,⟨Z2041,(zp false [17,20] [46] 0 1 (by decide)),Z2041,Z2041⟩,⟨Z2975,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),Z2975,Z2975⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [25,62] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1302 u93 93),(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3263,(R (R (zp false [15,27,54] [] 0 0 (by decide)) u16 16) u92 92),Z3263,Z3263⟩⟩,⟨⟨(R Z617 u92 92),(zp true [7,19,37] [] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1422,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1422,Z1422⟩,⟨(R (R Z2485 u104 104) u128 128),(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3553,(zp false [18,29,57] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 53 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z991,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),Z991,Z991⟩,⟨Z1852,(zp false [5,20] [40] 1 0 (by decide)),Z1852,Z1852⟩,⟨bk113.2.2.1.2.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z294 u78 78),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1128,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1128,Z1128⟩,⟨(R Z2072 u56 56),(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨bk43.2.2.1.2.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z489,(R (R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u93 93) u126 126),Z489,Z489⟩,⟨Z1320,(zp true [19,38,41] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨bk45.2.1.1.1.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3357,(zp false [17,20,29] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1492,(zp true [26,38,41] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk113.1.2.1.1.1,(zp false [5,17,20] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3591,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z165,(m.conC 0 (by decide)),Z165,Z165⟩,⟨Z1007,(zp true [11,37,62] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z1939,(zp false [6,20] [46] 0 1 (by decide)),Z1939,Z1939⟩,⟨(R Z2785 u126 126),(zp false [6,29,51] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z333,(zp true [14,21] [16] 1 0 (by decide)),Z333,Z333⟩,⟨(R u23 Z1152 23),(zp true [14,25,41] [] 0 0 (by decide)),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2201,(zp false [20,57] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨(R u64 Z3063 64),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [41,61] [32] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1351,(zp true [21,26,41] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3434,(zp false [17,24,57] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨(R u96 Z811 96),(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R u23 Z1587 23),(R (R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨bk113.1.2.2.1.1,(zp false [5,20,30] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3652,(R (R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92) u104 104),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 36 5 (by decide)),(R (R (zp false [23,29,39] [] 0 0 (by decide)) u88 88) u104 104),bk1.1.1.2.1.2.2⟩,⟨(R u96 Z822 96),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨(R u23 Z1592 23),(R (R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨bk113.1.2.2.2.1,(zp false [5,20,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z175,(zb 62 1 (by decide)),Z175,Z175⟩,⟨Z1019,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1019,Z1019⟩,⟨Z1956,(zp false [6,29] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨(R u120 Z2818 120),(zp false [6,51,57] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z350 u87 87),(R (zp true [14,28] [16] 1 0 (by decide)) u93 93),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1157 23),(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2206,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z2206,Z2206⟩,⟨Z3076,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),Z3076,Z3076⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1356 u92 92),(R (zp true [21,35,37] [] 0 0 (by decide)) u100 100),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3454,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 42 1 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R u65 Z34 65)⟩,⟨Z908,(zp true [11,14,59] [] 0 0 (by decide)),Z908,Z908⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [41,47,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u104 104),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [7,35] [32] 0 1 (by decide)) u100 100),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R Z1093 u93 93),(R (R (zp true [13,21,35] [] 0 0 (by decide)) u78 78) u100 100),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z1995 u104 104),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨bk113.2.2.2.2.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z378 u16 16),(zp true [19,62] [32] 0 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1254,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1254,Z1254⟩,⟨bk107.2.1.1.1.2.2,(zp false [29,33] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u64 Z3216 64),(R (R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88) u104 104),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z593,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z593,Z593⟩,⟨Z1403,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1403,Z1403⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3498,(zp false [18,24,29] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 10 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z960,(zp true [11,21,41] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1782,(zp false [3,29] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨(R Z2678 u100 100),(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R Z2678 u100 100),(R Z2678 u100 100)⟩⟩,⟨⟨Z267,(zp true [11,47] [32] 0 1 (by decide)),Z267,Z267⟩,⟨Z1109,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u100 100),Z1109,Z1109⟩,⟨Z2048,(zp false [17,54] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨Z2988,(R (zp false [9,24,39] [] 0 0 (by decide)) u104 104),Z2988,Z2988⟩⟩,⟨⟨Z460,(zp true [26,41] [32] 0 1 (by decide)),Z460,Z460⟩,⟨Z1308,(R (R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1308,Z1308⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,6,18] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3320,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),Z3320,Z3320⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,19,62] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1433,(zp true [25,47,59] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3572,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 9 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z996,(R (zp true [11,28,38] [] 0 0 (by decide)) u93 93),Z996,Z996⟩,⟨Z1862,(zp false [5,29] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R (zp false [6,23,39] [] 0 0 (by decide)) u88 88) u104 104),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R Z299 u78 78),(R (R (zp true [13,35] [32] 0 1 (by decide)) u78 78) u100 100),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1140,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z1140,Z1140⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [20,29] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z505,(R (R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u100 100) u126 126),Z505,Z505⟩,⟨Z1325,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1325,Z1325⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3392,(zp false [17,20,57] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨Z755,(R (zp true [7,35,47] [] 0 0 (by decide)) u100 100),Z755,Z755⟩,⟨Z1536,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1536,Z1536⟩,⟨Z2522,(R (zp false [5,17,39] [] 0 0 (by decide)) u104 104),Z2522,Z2522⟩,⟨Z3599,(zp false [20,29,54] [] 0 0 (by decide)),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 38 0 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),bk65.1.1.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1617,(R (R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u100 100) u126 126),Z1617,Z1617⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z184,(zb 62 5 (by decide)),Z184,Z184⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1965,(zp false [6,54] [46] 0 1 (by decide)),Z1965,Z1965⟩,⟨Z2830,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z2830,Z2830⟩⟩,⟨⟨Z354,(zp true [14,38] [16] 1 0 (by decide)),Z354,Z354⟩,⟨(R u23 Z1161 23),(zp true [14,26,62] [] 0 0 (by decide)),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨bk43.1.2.2.1.2.1,(R (R (zp false [23,39] [46] 0 1 (by decide)) u88 88) u104 104),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z559,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),Z559,Z559⟩,⟨Z1362,(zp true [21,37,41] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk45.2.2.1.1.1,(R (zp false [3,24,39] [] 0 0 (by decide)) u104 104),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3460,(zp false [17,29,53] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 42 5 (by decide)),(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),bk1.1.2.1.1.2.2⟩,⟨Z923,(zp true [11,19,26] [] 0 0 (by decide)),Z923,Z923⟩,⟨Z1745,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1745,Z1745⟩,⟨(R Z2650 u56 56),(zp false [5,29,57] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1097,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1097,Z1097⟩,⟨Z2006,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),Z2006,Z2006⟩,⟨Z2942,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z384,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),Z384,Z384⟩,⟨Z1275,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1275,Z1275⟩,⟨bk107.1.2.1.2.2.1,(zp false [33,53] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3250,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),Z3250,Z3250⟩⟩,⟨⟨Z606,(zp true [7,14,25] [] 0 0 (by decide)),Z606,Z606⟩,⟨(R Z1409 u92 92),(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3521,(R (R (zp false [18,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 51 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z983 u87 87),(zp true [11,25,26] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,53] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.2.2.1,(R (zp false [6,18,23] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z276,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z276,Z276⟩,⟨Z1113,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1113,Z1113⟩,⟨Z2054,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z2054,Z2054⟩,⟨(R Z2995 u126 126),(R (R (zp false [9,27,39] [] 0 0 (by decide)) u92 92) u104 104),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z472,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),Z472,Z472⟩,⟨Z1313,(R (zp true [19,35,59] [] 0 0 (by decide)) u100 100),Z1313,Z1313⟩,⟨bk107.2.1.2.1.1,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3325,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z692 u16 16),(zp true [7,21,59] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1437,(R (R (zp true [26,28,35] [] 0 0 (by decide)) u93 93) u100 100),Z1437,Z1437⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3581,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z158,(zb 57 3 (by decide)),Z158,Z158⟩,⟨Z1000,(R (zp true [11,35,41] [] 0 0 (by decide)) u100 100),Z1000,Z1000⟩,⟨bk45.1.2.1.1.2.1,(zp false [5,54] [46] 0 1 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R u120 Z2763 120),(zp false [6,24,54] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u23 Z308 23),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R Z1144 u88 88),(zp true [14,21,38] [] 0 0 (by decide)),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2176,(R (zp false [20,39] [40] 1 0 (by decide)) u104 104),Z2176,Z2176⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1338,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1338,Z1338⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3412,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u88 88) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z772,(zp true [7,37,47] [] 0 0 (by decide)),Z772,Z772⟩,⟨(R u96 Z1556 96),(R (R (R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u93 93) u100 100) u126 126),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨bk49.1.2.1.2.1,(zp false [5,18,20] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3620,(zp false [20,30,54] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 39 4 (by decide)),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk65.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z191 u100 100),(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1042,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z1987,(zp false [9,20] [46] 0 1 (by decide)),Z1987,Z1987⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R (zp false [9,15,39] [] 0 0 (by decide)) u16 16) u104 104),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z360,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),Z360,Z360⟩,⟨(R u23 Z1167 23),(R (R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2225 43),(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z579,(R (zp true [7,11,35] [] 0 0 (by decide)) u100 100),Z579,Z579⟩,⟨Z1382,(zp true [21,37,62] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk45.2.1.2.1.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3465,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 44 4 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u104 104),bk1.1.2.2.1.1⟩,⟨Z928,(zp true [11,19,41] [] 0 0 (by decide)),Z928,Z928⟩,⟨Z1756,(zp false [3,5] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨(R Z2654 u56 56),(R (zp false [5,39,53] [] 0 0 (by decide)) u104 104),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [11,25] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1101,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1101,Z1101⟩,⟨Z2021,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),Z2021,Z2021⟩,⟨Z2970,(zp false [9,20,53] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(zp true [25,41] [32] 0 1 (by decide)),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1284,(zp true [19,25,41] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,5,6] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R Z3260 u128 128),(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z614 u92 92),(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1416,(R (R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),Z1416,Z1416⟩,⟨(R (R Z2482 u104 104) u128 128),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3547,(zp false [18,29,51] [] 0 0 (by decide)),Z3547,Z3547⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 51 5 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z988 u87 87),(zp true [11,25,47] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1844,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1844,Z1844⟩,⟨bk113.2.2.1.1.1,(zp false [6,18,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z286,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),Z286,Z286⟩,⟨Z1120,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1120,Z1120⟩,⟨Z2062,(zp false [18,51] [46] 0 1 (by decide)),Z2062,Z2062⟩,⟨Z2999,(R (zp false [9,29,39] [] 0 0 (by decide)) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z483,(R (zp true [28,38] [16] 1 0 (by decide)) u93 93),Z483,Z483⟩,⟨Z1317,(zp true [19,37,47] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨(R Z2294 u100 100),(zp false [3,9,29] [] 0 0 (by decide)),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3339,(zp false [17,18,51] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨Z696,(zp true [7,25,38] [] 0 0 (by decide)),Z696,Z696⟩,⟨Z1488,(R (R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),Z1488,Z1488⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3586,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z162,(zb 59 1 (by decide)),Z162,Z162⟩,⟨Z1004,(R (zp true [11,35,62] [] 0 0 (by decide)) u100 100),Z1004,Z1004⟩,⟨bk109.1.1.2.1.2,(zp false [6,17] [46] 0 1 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u120 Z2773 120),(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z328,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),Z328,Z328⟩,⟨(R u23 Z1149 23),(zp true [14,25,26] [] 0 0 (by decide)),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2195,(zp false [20,54] [40] 1 0 (by decide)),Z2195,Z2195⟩,⟨Z3052,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [41,47] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1342,(R (zp true [21,26,35] [] 0 0 (by decide)) u100 100),Z1342,Z1342⟩,⟨bk109.1.2.2.1.2,(zp false [3,18,30] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3420,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z3420,Z3420⟩⟩,⟨⟨Z776,(zp true [7,38,47] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1584,(R (R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1584,Z1584⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,20,24] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3637,(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 41 3 (by decide)),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u104 104),bk65.1.1.2.2.1.1⟩,⟨Z904,(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),Z904,Z904⟩,⟨(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128)⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [7,21] [16] 1 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1078,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1078,Z1078⟩,⟨(R Z1991 u104 104),(zp false [9,29] [40] 1 0 (by decide)),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z369,(zp true [19,47] [16] 1 0 (by decide)),Z369,Z369⟩,⟨(R u23 Z1202 23),(R (zp true [14,35,62] [] 0 0 (by decide)) u100 100),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨bk107.2.1.1.1.1,(R (zp false [27,30] [40] 0 0 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.2.2.2.2,(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1397,(zp true [21,41,47] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨(R (R Z2381 u78 78) u126 126),(zp false [3,29,51] [] 0 0 (by decide)),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3491,(R (R (zp false [18,23,39] [] 0 0 (by decide)) u88 88) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 47 1 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u104 104),bk65.1.2.1.2.1.2⟩,⟨Z933,(zp true [11,21,26] [] 0 0 (by decide)),Z933,Z933⟩,⟨(R Z1778 u100 100),(zp false [3,20] [40] 1 0 (by decide)),(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨(R u120 Z2665 120),(zp false [6,9,30] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z258,(R (zp true [11,35] [32] 0 1 (by decide)) u100 100),Z258,Z258⟩,⟨Z1105,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u93 93),Z1105,Z1105⟩,⟨(R Z2043 u104 104),(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2976,(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),Z2976,Z2976⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [26,28] [16] 1 0 (by decide)) u93 93),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1304,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1304,Z1304⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,5,29] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u64 Z3270 64),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z618,(zp true [7,19,38] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1423,(zp true [25,38,41] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨(R (R Z2486 u104 104) u128 128),(zp false [5,9,29] [] 0 0 (by decide)),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨Z3555,(zp false [18,30,54] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 53 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z992,(zp true [11,26,41] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1853,(zp false [5,20] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.2.2.2.2,(zp false [6,20,30] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z295 u78 78),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1129,(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),Z1129,Z1129⟩,⟨Z2102,(zp false [20,24] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [9,33,39] [] 0 0 (by decide)) u104 104),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z495,(R (R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u93 93) u126 126),Z495,Z495⟩,⟨Z1321,(zp true [19,38,47] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3359,(zp false [17,20,30] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [7,28,59] [] 0 0 (by decide)) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1519,(zp true [26,38,59] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3593,(zp false [20,29,33] [] 0 0 (by decide)),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z166,(m.conC 1 (by decide)),Z166,Z166⟩,⟨Z1008,(zp true [11,38,59] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1943,(R (zp false [6,23] [40] 1 0 (by decide)) u88 88),Z1943,Z1943⟩,⟨Z2787,(zp false [6,29,53] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z335,(zp true [14,21] [32] 0 1 (by decide)),Z335,Z335⟩,⟨(R u23 Z1153 23),(zp true [14,25,47] [] 0 0 (by decide)),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2202,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z2202,Z2202⟩,⟨(R u64 Z3065 64),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1352,(zp true [21,26,59] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨bk109.1.2.2.1.1,(zp false [3,20,29] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3436,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z3436,Z3436⟩⟩,⟨⟨Z812,(zp true [7,47,59] [] 0 0 (by decide)),Z812,Z812⟩,⟨Z1588,(R (R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1588,Z1588⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,20,33] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3653,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 37 0 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),(R u1 Z18 1)⟩,⟨(R u96 Z823 96),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u96 Z1604 96),(R (R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,20,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z178,(zb 62 2 (by decide)),Z178,Z178⟩,⟨Z1025,(zp true [11,47,59] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1959,(R (zp false [6,39] [46] 0 1 (by decide)) u104 104),Z1959,Z1959⟩,⟨(R u120 Z2819 120),(zp false [6,53,54] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z351 u87 87),(R (zp true [14,35] [16] 1 0 (by decide)) u100 100),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1158 23),(R (zp true [14,26,35] [] 0 0 (by decide)) u100 100),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3080,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z3080,Z3080⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [59,61] [32] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1357 u92 92),(R (zp true [21,35,47] [] 0 0 (by decide)) u100 100),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2328 109),(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3455,(zp false [17,29,33] [] 0 0 (by decide)),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,(zb 42 2 (by decide)),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),Z35⟩,⟨Z920,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z920,Z920⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2628,(zp false [5,29,51] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [7,37] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R (R Z1094 u87 87) u93 93),(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1996,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z1996,Z1996⟩,⟨bk113.2.2.2.1.2.1,(zp false [9,18,20] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [21,28] [32] 0 1 (by decide)) u93 93),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1255,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1255,Z1255⟩,⟨bk107.2.1.1.2.1.1,(zp false [29,51] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u64 Z3220 64),(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z596,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z596,Z596⟩,⟨Z1404,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1404,Z1404⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [3,39,53] [] 0 0 (by decide)) u104 104),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3503,(zp false [18,24,30] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 47 5 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z970,(zp true [11,21,47] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1784,(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),Z1784,Z1784⟩,⟨Z2681,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2681,Z2681⟩⟩,⟨⟨Z268,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),Z268,Z268⟩,⟨Z1110,(R (R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u100 100) u126 126),Z1110,Z1110⟩,⟨Z2050,(zp false [18,20] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨Z2992,(zp false [9,24,57] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨Z463,(zp true [26,47] [16] 1 0 (by decide)),Z463,Z463⟩,⟨Z1309,(R (zp true [19,35,37] [] 0 0 (by decide)) u100 100),Z1309,Z1309⟩,⟨bk43.2.2.1.1.1,(zp false [3,6,20] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3321,(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u104 104),Z3321,Z3321⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,21,26] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1434 u32 32),(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3574,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 57 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z997,(R (zp true [11,28,47] [] 0 0 (by decide)) u93 93),Z997,Z997⟩,⟨Z1863,(zp false [5,33] [46] 0 1 (by decide)),Z1863,Z1863⟩,⟨(R Z2757 u56 56),(R (zp false [6,23,54] [] 0 0 (by decide)) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z300,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),Z300,Z300⟩,⟨Z1141,(zp true [14,19,62] [] 0 0 (by decide)),Z1141,Z1141⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [20,30] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u100 100) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1326,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1326,Z1326⟩,⟨bk45.1.2.1.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3393,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3393,Z3393⟩⟩,⟨⟨Z756,(R (zp true [7,35,59] [] 0 0 (by decide)) u100 100),Z756,Z756⟩,⟨(R Z1540 u32 32),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3602,(zp false [20,29,57] [] 0 0 (by decide)),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 38 2 (by decide)),(R (R (zp false [23,33,39] [] 0 0 (by decide)) u88 88) u104 104),bk65.1.1.1.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2575,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z188,(zb 63 1 (by decide)),Z188,Z188⟩,⟨(R Z1038 u88 88),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1967,(zp false [6,57] [46] 0 1 (by decide)),Z1967,Z1967⟩,⟨(R Z2839 u87 87),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z356,(zp true [14,41] [32] 0 1 (by decide)),Z356,Z356⟩,⟨(R u23 Z1162 23),(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z565,(zp true [7,11,14] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1364,(zp true [21,37,47] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3462,(zp false [17,29,57] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 44 0 (by decide)),(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.1.1⟩,⟨Z924,(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),Z924,Z924⟩,⟨Z1746,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1746,Z1746⟩,⟨(R Z2651 u56 56),(zp false [5,30,33] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [11,14] [16] 1 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1098,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨Z2017,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),Z2017,Z2017⟩,⟨Z2946,(zp false [9,20,24] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z390,(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),Z390,Z390⟩,⟨Z1276,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1276,Z1276⟩,⟨bk107.2.1.1.2.1.2,(zp false [51,53] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3252,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),Z3252,Z3252⟩⟩,⟨⟨Z609,(zp true [7,14,26] [] 0 0 (by decide)),Z609,Z609⟩,⟨(R Z1410 u92 92),(zp true [25,26,62] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2435,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),Z2435,Z2435⟩,⟨Z3531,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 51 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z984 u87 87),(R (zp true [11,25,35] [] 0 0 (by decide)) u100 100),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1833 u100 100),(zp false [3,54] [46] 0 1 (by decide)),(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨bk113.2.2.1.2.1,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z277,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),Z277,Z277⟩,⟨Z1114,(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1114,Z1114⟩,⟨Z2056,(zp false [18,29] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨Z2996,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),Z2996,Z2996⟩⟩,⟨⟨Z475,(zp true [26,62] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1314,(R (R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),Z1314,Z1314⟩,⟨bk107.2.1.2.2.2.2,(zp false [3,6,29] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3326,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1439 u32 32),(R (zp true [26,28,47] [] 0 0 (by decide)) u93 93),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3582,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z159,(zb 57 4 (by decide)),Z159,Z159⟩,⟨Z1001,(R (zp true [11,35,47] [] 0 0 (by decide)) u100 100),Z1001,Z1001⟩,⟨bk45.1.2.1.1.1,(zp false [5,57] [46] 0 1 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨(R u120 Z2764 120),(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z309,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z309,Z309⟩,⟨(R Z1145 u88 88),(zp true [14,21,59] [] 0 0 (by decide)),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2177,(R (zp false [20,39] [46] 0 1 (by decide)) u104 104),Z2177,Z2177⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1339,(R (zp true [21,25,28] [] 0 0 (by decide)) u93 93),Z1339,Z1339⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,18,20] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3413,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z3413,Z3413⟩⟩,⟨⟨Z773,(zp true [7,37,59] [] 0 0 (by decide)),Z773,Z773⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (zp true [28,35,62] [] 0 0 (by decide)) u93 93) u100 100),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨bk49.1.2.2.2.1,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3632,(zp false [20,30,57] [] 0 0 (by decide)),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 41 0 (by decide)),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R u96 (R Z1674 u92 92) 96) u128 128),(zp true [37,59,62] [] 0 0 (by decide)),(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (R u96 (R Z1674 u92 92) 96) u128 128)⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z192 u100 100),(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u23 Z1044 23),(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1988,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),Z1988,Z1988⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(zp false [9,17,20] [] 0 0 (by decide)),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z363,(zp true [14,62] [32] 0 1 (by decide)),Z363,Z363⟩,⟨(R u23 Z1169 23),(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3105,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z3105,Z3105⟩⟩,⟨⟨Z581,(zp true [7,11,37] [] 0 0 (by decide)),Z581,Z581⟩,⟨Z1383,(zp true [21,38,41] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk109.2.2.1.1.1,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3467,(zp false [18,20,29] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 44 5 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z930,(zp true [11,19,47] [] 0 0 (by decide)),Z930,Z930⟩,⟨Z1774,(zp false [3,6] [46] 0 1 (by decide)),Z1774,Z1774⟩,⟨(R u120 Z2659 120),(zp false [5,53,57] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [11,26] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1102,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨Z2022,(zp false [17,18] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨(R Z2971 u62 62),(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1296,(zp true [19,25,47] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z3261 u128 128),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [7,19,28] [] 0 0 (by decide)) u93 93),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1417,(zp true [25,37,41] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨(R Z2483 u104 104),(zp false [5,9,17] [] 0 0 (by decide)),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3548,(zp false [18,29,53] [] 0 0 (by decide)),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z113,(zb 53 0 (by decide)),Z113,Z113⟩,⟨Z989,(zp true [11,25,59] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1849,(zp false [5,17] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨bk113.2.2.2.1.1,(zp false [6,18,54] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z289,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),Z289,Z289⟩,⟨Z1126,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1126,Z1126⟩,⟨Z2064,(zp false [18,54] [46] 0 1 (by decide)),Z2064,Z2064⟩,⟨bk43.2.2.2.2.1.2,(zp false [9,29,51] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z484,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),Z484,Z484⟩,⟨Z1318,(zp true [19,37,59] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨bk45.1.2.2.2.2.1,(zp false [3,9,30] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3349,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z3349,Z3349⟩⟩,⟨⟨(R Z697 u16 16),(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1489,(R (zp true [26,35,62] [] 0 0 (by decide)) u100 100),Z1489,Z1489⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3587,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z163,(zb 59 2 (by decide)),Z163,Z163⟩,⟨Z1005,(zp true [11,37,59] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨bk109.1.1.2.2.2.2,(zp false [6,18] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2776 120),(zp false [6,29,33] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z330,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z330,Z330⟩,⟨(R u23 Z1150 23),(R (zp true [14,25,28] [] 0 0 (by decide)) u93 93),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2197,(zp false [20,54] [46] 0 1 (by decide)),Z2197,Z2197⟩,⟨(R u64 Z3059 64),(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (R (zp true [41,61] [16] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1343,(zp true [21,26,37] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨bk109.2.1.1.2.1,(R (zp false [3,18,39] [] 0 0 (by decide)) u104 104),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3432,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z3432,Z3432⟩⟩,⟨⟨Z808,(zp true [7,38,59] [] 0 0 (by decide)),Z808,Z808⟩,⟨Z1585,(R (zp true [28,47,59] [] 0 0 (by decide)) u93 93),Z1585,Z1585⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3639,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 41 4 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.2⟩,⟨Z905,(R (zp true [11,14,35] [] 0 0 (by decide)) u100 100),Z905,Z905⟩,⟨Z1678,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1678,Z1678⟩,⟨bk113.2.1.1.2.1,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zp true [7,21] [32] 0 1 (by decide)),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R Z1992 u104 104),(zp false [9,29] [46] 0 1 (by decide)),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2893,(zp false [9,17,29] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z372,(zp true [19,47] [32] 0 1 (by decide)),Z372,Z372⟩,⟨(R u23 Z1204 23),(zp true [14,37,59] [] 0 0 (by decide)),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk109.2.2.2.2.2.1,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1398,(zp true [21,41,59] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,29,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3493,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 47 2 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z934,(R (zp true [11,21,28] [] 0 0 (by decide)) u93 93),Z934,Z934⟩,⟨(R Z1779 u100 100),(zp false [3,20] [46] 0 1 (by decide)),(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨(R u120 Z2667 120),(zp false [6,9,57] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z261,(zp true [11,37] [32] 0 1 (by decide)),Z261,Z261⟩,⟨Z1106,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),Z1106,Z1106⟩,⟨(R Z2044 u104 104),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2982,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),Z2982,Z2982⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [26,35] [32] 0 1 (by decide)) u100 100),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1305 u93 93),(R (zp true [19,28,37] [] 0 0 (by decide)) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,19,47] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1427,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1427,Z1427⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,9,39] [] 0 0 (by decide)) u104 104),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3557,(zp false [18,53,54] [] 0 0 (by decide)),Z3557,Z3557⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 53 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z993,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z993,Z993⟩,⟨Z1856,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z1856,Z1856⟩,⟨bk113.2.1.2.2.2.1,(zp false [6,20,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z296,(R (R (zp true [13,28] [16] 1 0 (by decide)) u78 78) u93 93),Z296,Z296⟩,⟨Z1131,(R (zp true [14,19,35] [] 0 0 (by decide)) u100 100),Z1131,Z1131⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [20,24] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk43.2.2.1.2.2.1,(zp false [9,33,57] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z499,(R (zp true [35,37] [32] 0 1 (by decide)) u100 100),Z499,Z499⟩,⟨Z1322,(zp true [19,38,59] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3372,(R (zp false [17,20,39] [] 0 0 (by decide)) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1524,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1524,Z1524⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,17,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3594,(R (zp false [20,29,39] [] 0 0 (by decide)) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z167,(m.conC 7 (by decide)),Z167,Z167⟩,⟨Z1009,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1009,Z1009⟩,⟨Z1944,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z1944,Z1944⟩,⟨(R u23 Z2807 23),(zp false [6,29,54] [] 0 0 (by decide)),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z347 u87 87),(zp true [14,25] [32] 0 1 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1154 23),(zp true [14,25,59] [] 0 0 (by decide)),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2203,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),Z2203,Z2203⟩,⟨Z3067,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),Z3067,Z3067⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1353,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1353,Z1353⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3439,(R (R (zp false [17,27,39] [] 0 0 (by decide)) u92 92) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u96 Z813 96),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u23 Z1589 23),(R (R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u100 100) u126 126),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [5,20,39] [] 0 0 (by decide)) u104 104),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3654,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
