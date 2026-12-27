import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s38412 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 8781532962685419290638) (lf 57349)) (node (lf 97318121824393) (lf 1080987068958376032) (lf 114361155321906) (lf 97318121824393)) (node (lf 61028197523471) (lf 8855446054063609479208) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726059) (lf 1044957718224109576) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004103) (lf 3162479) (lf 1098968479770247204) (lf 13490004103)) (node (lf 8707709974640019669132) (lf 136347495350300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 729111) (lf 131953878499386) (lf 729111) (lf 729111)) (node (lf 132507192107241) (lf 122608164421682) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14027202697) (lf 1135014319085289502) (lf 8560054952304818077732) (lf 14027202697)) (node (lf 105015911276715) (lf 774706000950558750) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056347) (lf 139646433067062) (lf 2056347) (lf 2056347)) (node (lf 16712114409) (lf 7231862342004387381256) (lf 16712114409) (lf 16712114409))) (node (node (lf 10551960982613777399822) (lf 131948911968291) (lf 846773498377797674) (lf 10551960982613777399822)) (node (lf 55530505183301) (lf 9371954882630858309662) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852564549) (lf 8855446067257749012544) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 8781388846397831544844) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3391821) (lf 10738630676) (lf 1335443)) (node (lf 1400875) (lf 864777994168942620) (lf 1071984267280367720) (lf 1400875)) (node (lf 44535523156041) (lf 123156845821996) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016824881924623630434348) (lf 1098994316951322636) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 11476787339) (lf 3391869) (lf 801737501433020464) (lf 11476787339)) (node (lf 12953460909) (lf 1144019866924613660) (lf 12953460909) (lf 12953460909)) (node (lf 1728663) (lf 13825065036) (lf 1728663) (lf 1728663)) (node (lf 16577896691) (lf 1044957721847988286) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946329093) (lf 1144006675268616232) (lf 855787294299766820) (lf 1946329093)) (node (lf 1135012671898730668) (lf 138549069316126) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 138553499295956) (lf 7822284280641524072506) (lf 138553499295956) (lf 138553499295956)) (node (lf 16980598971) (lf 8707655911099364409352) (lf 16980598971) (lf 16980598971))) (node (node (lf 1581217) (lf 1008913531397734458) (lf 8781505956480817807402) (lf 1581217)) (node (lf 4899528711) (lf 136350717116456) (lf 4899528711) (lf 4899528711)) (node (lf 7047274535) (lf 9371873840927309676616) (lf 7047274535) (lf 7047274535)) (node (lf 3440925) (lf 6567833600744187363340) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 7010555462912068419604) (lf 11074084997)) (node (lf 59926672416811) (lf 927833887449874460) (lf 114362363281476) (lf 59926672416811)) (node (lf 16174948559) (lf 8265042159511796252716) (lf 16174948559) (lf 16174948559)) (node (lf 62129856929871) (lf 1826976) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11610988677) (lf 1597468) (lf 127555966599272) (lf 11610988677)) (node (lf 3422855189) (lf 1117005965339246620) (lf 3422855189) (lf 3422855189)) (node (lf 16711885013) (lf 138553498501216) (lf 16711885013) (lf 16711885013)) (node (lf 136905641320661) (lf 15973736558) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10805764245) (lf 13087752250) (lf 107763145932836) (lf 10805764245)) (node (lf 140200686117023) (lf 9150422816960100646942) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709622460577) (lf 9298167921729048674362) (lf 123709622460577) (lf 123709622460577)) (node (lf 139105067180221) (lf 9003056017858387312648) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 125905692598437) (lf 1008911880586788928) (lf 936852088397889584) (lf 125905692598437)) (node (lf 128107132035271) (lf 8264979106917989695528) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 1135039055815114828) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211559) (lf 1062952875548573708) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 127553281785876) (lf 10134610055)) (node (lf 103915460059277) (lf 13422362652) (lf 134156391448686) (lf 103915460059277)) (node (lf 102762089264516544363790356) (lf 9372062976718496792620) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144046262788341966) (lf 11006631972) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 11879440525) (lf 138551552344092) (lf 1071986464424575084) (lf 11879440525)) (node (lf 2040001) (lf 1144050653250650140) (lf 2040001) (lf 2040001)) (node (lf 614427) (lf 927847081589604406) (lf 614427) (lf 614427)) (node (lf 16712130803) (lf 8781289765007005958152) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959676955) (lf 16913031292) (lf 97867675353126) (lf 3959676955)) (node (lf 12953575601) (lf 1008893184392658974) (lf 12953575601) (lf 12953575601)) (node (lf 1990887) (lf 954868679756578880) (lf 1990887) (lf 1990887)) (node (lf 140204578889919) (lf 765699906978791436) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 126455045701766) (lf 1117002671837872200) (lf 127555160834096) (lf 126455045701766)) (node (lf 99740291179273090748661770) (lf 9150485872852442087464) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803241) (lf 9150666041026793046100) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391797) (lf 103364831592462) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 127552879132686) (lf 1106053)) (node (lf 128104447402121) (lf 1144037463741677664) (lf 134152364916786) (lf 128104447402121)) (node (lf 100949364644900102929432590) (lf 9150666016837537234984) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 116009215295500) (lf 16846250155) (lf 16846250155))) (node (node (lf 1646729) (lf 3482023) (lf 103365234393126) (lf 1646729)) (node (lf 62125695672361) (lf 954865381221548060) (lf 62125695672361) (lf 62125695672361)) (node (lf 778263) (lf 109964048269376) (lf 778263) (lf 778263)) (node (lf 132507192074417) (lf 1062965522482430002) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 936845489046913160) (lf 13087604776) (lf 6567833613938326896676) (lf 936845489046913160)) (node (lf 7010609527555859234970) (lf 9150359766565317345310) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321741) (lf 1008922871206674486) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 90169080578056) (lf 2056315) (lf 2056315))) (node (node (lf 105014032031887) (lf 138549404860470) (lf 9002803834970951778346) (lf 105014032031887)) (node (lf 97926681115943859833552900) (lf 9298275992726942973982) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 9150666030031676768320) (lf 16443580645) (lf 16443580645)) (node (lf 3195149) (lf 8560036924712169029644) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3408207) (lf 6567779561946705330196) (lf 872488965)) (node (lf 90068884532266470469812234) (lf 954849988058529820) (lf 1099008064067895404) (lf 90068884532266470469812234)) (node (lf 62127843434569) (lf 139649520484396) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873069) (lf 950349691261059092) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 1044931881311469616) (lf 7453250302387237781643)) (node (lf 16174686377) (lf 1117002666804314140) (lf 16174686377) (lf 16174686377)) (node (lf 1630359) (lf 17046683724) (lf 1630359) (lf 1630359)) (node (lf 16846315699) (lf 14161576004) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408773) (lf 107213926875180) (lf 1062952877159186468) (lf 14295408773)) (node (lf 35738356244535) (lf 86866519310366) (lf 35738356244535) (lf 35738356244535)) (node (lf 778271) (lf 9298023806540972556346) (lf 778271) (lf 778271)) (node (lf 16846315707) (lf 97865662087176) (lf 16846315707) (lf 16846315707))) (node (node (lf 303139) (lf 1135014320964337722) (lf 114360618450986) (lf 303139)) (node (lf 13893165191) (lf 864783491727278120) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 9150666034429723279432) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 8560081960708442816524) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3490135) (lf 7010564470111323176980) (lf 13221601413)) (node (lf 26941055082509) (lf 1116985074618007580) (lf 130855037943876) (lf 26941055082509)) (node (lf 16175079633) (lf 1008900880974053420) (lf 16175079633) (lf 16175079633)) (node (lf 13503521126143666995278) (lf 1004399484933111844) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 43432789794823) (lf 105557411520540) (lf 1062953976402378814) (lf 43432789794823)) (node (lf 169328146415636) (lf 1080980466318344220) (lf 169328146415636) (lf 169328146415636)) (node (lf 1843417) (lf 138555109113976) (lf 1843417) (lf 1843417)) (node (lf 136905641205973) (lf 720652915320127496) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1319061) (lf 1597516) (lf 8781695104366632828964) (lf 1319061)) (node (lf 1144019871287689374) (lf 864777994974527518) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1013431976714698912) (lf 9298276008120105762874) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139104127525053) (lf 134149546344456) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8412490009117514285188) (lf 1116998271643877440) (lf 12617908272) (lf 8412490009117514285188)) (node (lf 114912455598217) (lf 9371783751342576058408) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205353373736) (lf 1144052852273938508) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162411) (lf 104463000387596) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 134150351650836) (lf 13356032135)) (node (lf 97318390243469) (lf 15033171996) (lf 97318390243469) (lf 97318390243469)) (node (lf 134704738771093) (lf 622646) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946257) (lf 1044957720237375526) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14026924169) (lf 13087522846) (lf 6272640672762163413028) (lf 14026924169)) (node (lf 34638576115755) (lf 6862945487022662680606) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810643) (lf 1116998268757737526) (lf 1810643) (lf 1810643)) (node (lf 17114783975) (lf 747685508200841224) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627475) (lf 107214866432054) (lf 12617826342) (lf 12550627475)) (node (lf 106115557105825) (lf 1144001175227039774) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925315) (lf 1135012667535753280) (lf 1925315) (lf 1925315)) (node (lf 1148555360443547838) (lf 1044923083876270092) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 57727112241189) (lf 116561319460940) (lf 130853695766576) (lf 57727112241189)) (node (lf 59928820162629) (lf 1080956277062467624) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579048063144) (lf 9372081013107238862932) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359031) (lf 7010501416418004992014) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 738678309751390228) (lf 1597573)) (node (lf 11342749833) (lf 1135043458626453624) (lf 1044942878306795588) (lf 11342749833)) (node (lf 131405532717199) (lf 9372062974519473537064) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792478765) (lf 1004396184787566604) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1006739467) (lf 3408249) (lf 792727003643379754) (lf 1006739467)) (node (lf 11216124835161333661736) (lf 900825483422728220) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 103367511432038938879508502) (lf 123158187999296) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057660081) (lf 116012436914256) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3422724115) (lf 927833893154439208) (lf 8707655926492527198244) (lf 3422724115)) (node (lf 9224218816401005428890) (lf 105563719991326) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389369941) (lf 1080987063388209206) (lf 8389369941) (lf 8389369941)) (node (lf 8523833459) (lf 7010510420318724866056) (lf 8523833459) (lf 8523833459))) (node (node (lf 8191210140627843072142) (lf 878307492936286266) (lf 9002812842170206535722) (lf 8191210140627843072142)) (node (lf 1026937276696404162) (lf 9150359772062875484200) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676933) (lf 9372062987713613070400) (lf 15906676933) (lf 15906676933)) (node (lf 3162383) (lf 6567806579146423091212) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 8707601874500905631764) (lf 1409392645)) (node (lf 837764100167843978) (lf 1134993975837704220) (lf 107764890763326) (lf 837764100167843978)) (node (lf 62128917192781) (lf 1080958476085542956) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091565) (lf 14161182740) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42334217805837) (lf 3408255) (lf 11812470832) (lf 42334217805837)) (node (lf 3959873587) (lf 116553870311452) (lf 3959873587) (lf 3959873587)) (node (lf 6510288981) (lf 136353267253326) (lf 6510288981) (lf 6510288981)) (node (lf 8121131123) (lf 1099005867393450088) (lf 8121131123) (lf 8121131123))) (node (node (lf 3691175955) (lf 954857689941966892) (lf 7231979450987862016036) (lf 3691175955)) (node (lf 69823350956087) (lf 1080950779504148510) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826975) (lf 1116994970222952506) (lf 1826975) (lf 1826975)) (node (lf 14020088513050675347548) (lf 1098981672299167752) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1351843) (lf 900827140743299136) (lf 130853293113386) (lf 1351843)) (node (lf 57729796874309) (lf 954855485616865320) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 1080977167783411788) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 96766418878476) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7231862348606289805445) (lf 3539291) (lf 1098981673104474132) (lf 7231862348606289805445)) (node (lf 11068532859376786243596) (lf 94561624227868) (lf 129756331606096) (lf 11068532859376786243596)) (node (lf 679955) (lf 9150512896649229615148) (lf 679955) (lf 679955)) (node (lf 132507192058063) (lf 122608164306980) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13892706443) (lf 10939367452) (lf 936856485370658884) (lf 13892706443)) (node (lf 34638307581975) (lf 1080987063388209180) (lf 34638307581975) (lf 34638307581975)) (node (lf 761939) (lf 102259682132022) (lf 761939) (lf 761939)) (node (lf 1135043461982863572) (lf 6493884492663606050824) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1319049) (lf 15033172003) (lf 130852890460196) (lf 1319049)) (node (lf 175926223028272) (lf 8855301933377975222302) (lf 175926223028272) (lf 175926223028272)) (node (lf 876647) (lf 7600959383852160712768) (lf 876647) (lf 876647)) (node (lf 1139548160517701820) (lf 8781289767206029213708) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 30239321546759) (lf 1144019869408149568) (lf 104465416306736) (lf 30239321546759)) (node (lf 128107132035209) (lf 8265006128515753967656) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915945) (lf 9150666037728258162766) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326251) (lf 127552744914956) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1188989884648439812) (lf 3228009) (lf 801730904363253796) (lf 1188989884648439812)) (node (lf 103915460010125) (lf 17046683676) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406084) (lf 16107044918) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856716849) (lf 14966669354) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805682313) (lf 878307491057238046) (lf 8560036937906308562980) (lf 10805682313)) (node (lf 11585104751532957843482) (lf 7600815249972386922526) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827019) (lf 1008916274136809526) (lf 1827019) (lf 1827019)) (node (lf 1693419988264583272) (lf 936836692550746120) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10478164980977407000588) (lf 109955995164726) (lf 107763280150566) (lf 10478164980977407000588)) (node (lf 565315) (lf 8265096195010743402526) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 8855365002464456196160) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 6272631652368769122316) (lf 3187075) (lf 3187075))) (node (node (lf 26940786647049) (lf 136352529055820) (lf 1044938479589195826) (lf 26940786647049)) (node (lf 100344827939109294114947140) (lf 8265069178910537269288) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052578913616040) (lf 9372063005305799114848) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522871) (lf 846767998940528654) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 855771900063236116) (lf 1597575)) (node (lf 15637815465) (lf 774706000279355420) (lf 1071971073140834384) (lf 15637815465)) (node (lf 8781650092566125297806) (lf 105564659515436) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722466349) (lf 1004410478438940684) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10403029131) (lf 3506553) (lf 1044928582776586282) (lf 10403029131)) (node (lf 11216124835161333661736) (lf 1008911876090232860) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 2023641) (lf 139650862661696) (lf 2023641) (lf 2023641)) (node (lf 1085498367919390896) (lf 134155385405556) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013723795) (lf 1080956277062393896) (lf 846774597486788644) (lf 12013723795)) (node (lf 139100906021037) (lf 116558836432926) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389369885) (lf 1144046255204073526) (lf 8389369885) (lf 8389369885)) (node (lf 8255266875) (lf 93467615510536) (lf 8255266875) (lf 8255266875))) (node (node (lf 15100813471) (lf 927843788759089210) (lf 1044938479052324906) (lf 15100813471)) (node (lf 1026937276495052932) (lf 113260972589096) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 1080973869248512072) (lf 15369543845) (lf 15369543845)) (node (lf 3358995) (lf 8560054939110678544396) (lf 3358995) (lf 3358995)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 8707628896098669903892) (lf 4630683653)) (node (lf 1053944578863022218) (lf 837761893560287260) (lf 129755123646526) (lf 1053944578863022218)) (node (lf 132505178595529) (lf 8264979109117012951084) (lf 132505178595529) (lf 132505178595529)) (node (lf 1135039063399415980) (lf 129756533358700) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 9887797121271134789642) (lf 3539327) (lf 1098976176351641650) (lf 9887797121271134789642)) (node (lf 133053390676130) (lf 138546787221532) (lf 133053390676130) (lf 133053390676130)) (node (lf 8120967257) (lf 138552693194836) (lf 8120967257) (lf 8120967257)) (node (lf 8121131093) (lf 1099008065611399276) (lf 8121131093) (lf 8121131093))) (node (node (lf 1302679) (lf 1116999921515298860) (lf 8781505953182282924068) (lf 1302679)) (node (lf 69823216705567) (lf 7084387480700872769566) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457348696) (lf 9150539925943575281722) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675347548) (lf 104462731952136) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1351717) (lf 927847087293972544) (lf 8707664940288851722288) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 1144006672784998440) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 1117015860944044108) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 855787292689154060) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617368583) (lf 3440993) (lf 9002866873271107174420) (lf 2617368583)) (node (lf 130304007577771) (lf 1144008871808172060) (lf 130857453863016) (lf 130304007577771)) (node (lf 1728659) (lf 8855446056262632734764) (lf 1728659) (lf 1728659)) (node (lf 9372026984762366017742) (lf 1098994318561935396) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113810124955787) (lf 123158389325852) (lf 13959954512) (lf 113810124955787)) (node (lf 11437512780695877238806) (lf 1117024657037197340) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 680011) (lf 1135009369000722486) (lf 680011) (lf 680011)) (node (lf 2023543) (lf 76974940848136) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 16107724912) (lf 8560081975002093977638) (lf 1269787)) (node (lf 175926223028272) (lf 7822320294045380313118) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990885) (lf 9150485886046581620800) (lf 1990885) (lf 1990885)) (node (lf 14093884496544902529118) (lf 7231790286609372577804) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 92370185240710) (lf 927851487487967304) (lf 8781587024572645507120) (lf 92370185240710)) (node (lf 8560262138234951729288) (lf 900812289551695912) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388457) (lf 8855446078252865290324) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244337) (lf 130851279847436) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1188989886728839172) (lf 3195245) (lf 936838893184614436) (lf 1188989886728839172)) (node (lf 6936768500368374268044) (lf 113254932594716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002017000365523092) (lf 105565599039546) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129454063665) (lf 1044957720908464176) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027071629) (lf 1008913529518686238) (lf 6494019616045590200356) (lf 14027071629)) (node (lf 103916399648939) (lf 9150341752166807830558) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056403) (lf 123151745384502) (lf 2056403) (lf 2056403)) (node (lf 1693419988130267224) (lf 6272631650169745866760) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1279072873654419468) (lf 113260637044790) (lf 129753513033766) (lf 1279072873654419468)) (node (lf 1630403) (lf 9371900839435329765406) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 8855392024062220468288) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 7010501415318493364236) (lf 3350935) (lf 3350935))) (node (node (lf 97318121824421) (lf 1080980471888609364) (lf 8560145031993947045938) (lf 97318121824421)) (node (lf 100344827939109294114897932) (lf 8855392010868080934952) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960491) (lf 1004392885984198664) (lf 7449960491) (lf 7449960491)) (node (lf 3506491) (lf 97866064740366) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 107761669537806) (lf 90117)) (node (lf 128104984289447) (lf 1117015865977405536) (lf 127555295051826) (lf 128104984289447)) (node (lf 100949364644900102929465414) (lf 9150593959243499175976) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846282987) (lf 14161084424) (lf 16846282987) (lf 16846282987))) (node (node (lf 1122437) (lf 3342703) (lf 11007164452) (lf 1122437)) (node (lf 8707709976289488437388) (lf 138546787041308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 680007) (lf 136351925076026) (lf 680007) (lf 680007)) (node (lf 132507192107217) (lf 950367285460631602) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14027202721) (lf 1144003926154002462) (lf 8707628904894762926116) (lf 14027202721)) (node (lf 105015911211163) (lf 6862963501421172195358) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956932425629850) (lf 1008919572671742006) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712114393) (lf 8560027915313891016712) (lf 16712114393) (lf 16712114393))) (node (node (lf 10551960982613777367054) (lf 131948912074806) (lf 7010555475006696325162) (lf 10551960982613777367054)) (node (lf 42336097181701) (lf 9150666011339979096094) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852564517) (lf 9150593972437638709312) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 90169349013516) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3457357) (lf 6125057704176870785044) (lf 1597587)) (node (lf 10994520700901422022666) (lf 900806791724777500) (lf 1099005865044639848) (lf 10994520700901422022666)) (node (lf 53331750412365) (lf 131952938975276) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824868412175078228012) (lf 14161117196) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13624270987) (lf 3416479) (lf 103365905481776) (lf 13624270987)) (node (lf 132504104607917) (lf 109956263641116) (lf 132504104607917) (lf 132504104607917)) (node (lf 1827015) (lf 14227767372) (lf 1827015) (lf 1827015)) (node (lf 16846332147) (lf 14161526846) (lf 16846332147) (lf 16846332147))) (node (node (lf 5704491029) (lf 11544059948) (lf 882808892064038948) (lf 5704491029)) (node (lf 138551150198956) (lf 139648580960286) (lf 138551150198956) (lf 138551150198956)) (node (lf 794719) (lf 8265006138411358617658) (lf 794719) (lf 794719)) (node (lf 17114816755) (lf 8781442887394336833544) (lf 17114816755) (lf 17114816755))) (node (node (lf 1843361) (lf 1080966176089964602) (lf 104465013653546) (lf 1843361)) (node (lf 13893181639) (lf 138549740404776) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 9371900862525073948744) (lf 7449927719) (lf 7449927719)) (node (lf 3473693) (lf 846773496364531724) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 8707655917696434176020) (lf 13221568645)) (node (lf 24741897609229) (lf 954855485616750620) (lf 127556503011396) (lf 24741897609229)) (node (lf 132506252353737) (lf 8855337969871575646252) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856897103) (lf 1004393987374891044) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 94567463469188) (lf 10939187228) (lf 129754989854828) (lf 94567463469188)) (node (lf 7852154917) (lf 1135020364117164060) (lf 7852154917) (lf 7852154917)) (node (lf 1777877) (lf 139653010145376) (lf 1777877) (lf 1777877)) (node (lf 139104664576213) (lf 16376291444) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237141) (lf 12886237248) (lf 8781587017975575740452) (lf 1237141)) (node (lf 140200551866527) (lf 9297996769550045495326) (lf 140200551866527) (lf 140200551866527)) (node (lf 1013431976714764496) (lf 9371954898024021098554) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 139104664527069) (lf 127552476479496) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125905692565637) (lf 1008913531800387648) (lf 1044938479454978096) (lf 125905692565637)) (node (lf 128106595147913) (lf 8855274917277769089064) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487820840) (lf 1144046255204073548) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227943) (lf 1071960074803331084) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 9003074038853966594068) (lf 11208351879)) (node (lf 130304812884139) (lf 622620) (lf 130304812884139) (lf 130304812884139)) (node (lf 102762974726248130400632852) (lf 12482723894) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144045712696983758) (lf 14966620196) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14026924173) (lf 139646432993308) (lf 15839002732) (lf 14026924173)) (node (lf 2039977) (lf 1144052852273938460) (lf 2039977) (lf 2039977)) (node (lf 1007643) (lf 954868679756480566) (lf 1007643) (lf 1007643)) (node (lf 17114800375) (lf 78074452492296) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671579283) (lf 17046986878) (lf 882808892198256678) (lf 10671579283)) (node (lf 12953575585) (lf 1080950779504328734) (lf 12953575585) (lf 12953575585)) (node (lf 1892547) (lf 1008911876090331200) (lf 1892547) (lf 1892547)) (node (lf 140204578824383) (lf 792721504743063564) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1384489) (lf 1135017070347386952) (lf 8781713125362212110384) (lf 1384489)) (node (lf 13893197963) (lf 9298059825442386935848) (lf 13893197963) (lf 13893197963)) (node (lf 132506789159081) (lf 9298239993616737894484) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424565) (lf 10738581518) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 129751902421006) (lf 1138821)) (node (lf 11879653541) (lf 1117024662070427760) (lf 936853188714823742) (lf 11879653541)) (node (lf 114912858300559) (lf 9298239969427482083368) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 1004392886252634124) (lf 15772246187) (lf 15772246187))) (node (node (lf 13490266249) (lf 3506545) (lf 1044926383753330726) (lf 13490266249)) (node (lf 62126769446957) (lf 1008908577555300380) (lf 62126769446957) (lf 62126769446957)) (node (lf 974919) (lf 12885524544) (lf 974919) (lf 974919)) (node (lf 132507191877809) (lf 14161428530) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 936845490254889100) (lf 92369915920424) (lf 846773497975144484) (lf 936845490254889100)) (node (lf 9224227824150620029098) (lf 9371720695450234617886) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389402717) (lf 1117009263874179126) (lf 8389402717) (lf 8389402717)) (node (lf 8523849851) (lf 6494001586253917896712) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191075032088930599054) (lf 138551552344118) (lf 96768432144426) (lf 8191075032088930599054)) (node (lf 125908377215173) (lf 9372062969021915398174) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 9298239982621621616704) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 8707610877302113878028) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3440975) (lf 846766899831537684) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 1008893184392282140) (lf 15839232108) (lf 10994736881380117200906)) (node (lf 62128917192783) (lf 837764092583657516) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127639725) (lf 1004392886789505044) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1155085) (lf 3539325) (lf 1062946279820984368) (lf 1155085)) (node (lf 16174817457) (lf 1135017065582231580) (lf 16174817457) (lf 16174817457)) (node (lf 2023575) (lf 116562057658446) (lf 2023575) (lf 2023575)) (node (lf 9224480056519836713138) (lf 14966882372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 116558232961156) (lf 837764099630121004) (lf 1071960076413943844) (lf 116558232961156)) (node (lf 35738356244511) (lf 927828389891850270) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843423) (lf 8855337977568157040698) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 882808890184990728) (lf 16846250171) (lf 16846250171))) (node (node (lf 319523) (lf 900825483422728227) (lf 127554758180906) (lf 319523)) (node (lf 15503777927) (lf 900812289283113000) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 9298239987019668127816) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 8707655913298387664908) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 97866467393556) (lf 11074183301)) (node (lf 59926672416805) (lf 1134999473395925020) (lf 134153572876356) (lf 59926672416805)) (node (lf 1080987069898670280) (lf 1080958476085723180) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 140203907735787) (lf 950357388916310052) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1215988393071165446) (lf 105557613084700) (lf 1071961175657136190) (lf 1215988393071165446)) (node (lf 169332575715348) (lf 1117009263874179100) (lf 169332575715348) (lf 169332575715348)) (node (lf 16711885001) (lf 139654620758136) (lf 16711885001) (lf 16711885001)) (node (lf 139104664461525) (lf 6051162634893771505672) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1220745) (lf 13826023502) (lf 127554355527716) (lf 1220745)) (node (lf 139650863194270) (lf 7600923336363444011038) (lf 139650863194270) (lf 139650863194270)) (node (lf 1013431976446263456) (lf 9372062984415078187066) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1139548161054703836) (lf 6051171644292049518604) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1026913085091496068) (lf 1135012670153392192) (lf 8707718983484380266544) (lf 1026913085091496068)) (node (lf 128107668906181) (lf 7379562412976084877352) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803303) (lf 9150539936938691559502) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195179) (lf 8781532961585907662860) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 747687708834709540) (lf 7305658333200028598407)) (node (lf 130304007577765) (lf 16107044892) (lf 130304007577765) (lf 130304007577765)) (node (lf 134705007206597) (lf 13825065014) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856946225) (lf 122608164356138) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11879587983) (lf 89620801306654) (lf 6494001601647080685604) (lf 11879587983)) (node (lf 11584834533905444192282) (lf 7084306415907579953182) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810635) (lf 1135012667535654966) (lf 1810635) (lf 1810635)) (node (lf 1144050661371822310) (lf 765699906710355976) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 12550627467) (lf 105564055535670) (lf 8560145025396877279270) (lf 12550627467)) (node (lf 12953460897) (lf 7822347315643144585246) (lf 12953460897) (lf 12953460897)) (node (lf 1925283) (lf 1144019866924712000) (lf 1925283) (lf 1925283)) (node (lf 1148555359906676926) (lf 1062937482385784844) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 26940786663433) (lf 123156241842252) (lf 134152230699056) (lf 26940786663433)) (node (lf 44535388872717) (lf 1116985074618302504) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 9298240000213807661152) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408183) (lf 7231862345302922264590) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 765699907515662356) (lf 1138823)) (node (lf 15637749925) (lf 1144050655733727352) (lf 13154877508) (lf 15637749925)) (node (lf 131405532684431) (lf 9372080988917983051816) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722662989) (lf 950357387305697292) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 2885787659) (lf 3424633) (lf 801734202898137130) (lf 2885787659)) (node (lf 1369155862660481064) (lf 105558217064476) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1777875) (lf 131954281152576) (lf 1777875) (lf 1777875)) (node (lf 132506789224625) (lf 127557510332520) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 82814444134824463330082835) (lf 1008898686447255592) (lf 8781442902787499622436) (lf 82814444134824463330082835)) (node (lf 9224227823600260169882) (lf 109961766567966) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820701) (lf 1117015860944044086) (lf 6241820701) (lf 6241820701)) (node (lf 8523833451) (lf 8560036922513145774088) (lf 8523833451) (lf 8523833451))) (node (node (lf 8191210140077751713934) (lf 900822190994817082) (lf 97867943788586) (lf 8191210140077751713934)) (node (lf 954873085387358340) (lf 11274731560) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676901) (lf 9372081002112122585152) (lf 15906676901) (lf 15906676901)) (node (lf 3244303) (lf 846770197829599244) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 90169885884436) (lf 2483134469)) (node (lf 1053944578930204834) (lf 1144001175226662940) (lf 9002947961154144174142) (lf 1053944578930204834)) (node (lf 62128917192777) (lf 1116987273641377836) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590573) (lf 14966489108) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887652997285959254020) (lf 3441023) (lf 103366039699506) (lf 9887652997285959254020)) (node (lf 7717969971) (lf 123151745384476) (lf 7717969971) (lf 7717969971)) (node (lf 5973385289) (lf 123159530176596) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867093) (lf 15570108499) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2080563207) (lf 1008900885470511148) (lf 7674701308757696561188) (lf 2080563207)) (node (lf 69823350956063) (lf 1116979577059983390) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 9150512904345811009594) (lf 1843297) (lf 1843297)) (node (lf 1711436586065756268) (lf 12617580552) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1368227) (lf 105564055633984) (lf 134151828045866) (lf 1368227)) (node (lf 44535120437257) (lf 1008898681950617640) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1008922871206674508) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 846774595876175884) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3318163) (lf 12617678868) (lf 1105927)) (node (lf 97318390292645) (lf 94563100622876) (lf 130855843250256) (lf 97318390292645)) (node (lf 1745107) (lf 8265096202707324796972) (lf 1745107) (lf 1745107)) (node (lf 140203907735759) (lf 1044957720103157796) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671480967) (lf 13086851100) (lf 1062957274937262148) (lf 10671480967)) (node (lf 11437260579116744491030) (lf 1117015860944044060) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761931) (lf 927843783054671926) (lf 761931) (lf 761931)) (node (lf 1117027414004498644) (lf 7231754255613330292744) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1777825) (lf 15033720928) (lf 134151425392676) (lf 1777825)) (node (lf 175926223028272) (lf 9150449838557864919070) (lf 175926223028272) (lf 175926223028272)) (node (lf 106994141370981130044981282) (lf 7822320312737077985344) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9335178535360133824700) (lf 78074720927756) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 56628540153895) (lf 1144019866924638272) (lf 8707746005082144538672) (lf 56628540153895)) (node (lf 8560262142083443769540) (lf 8855301938875533361192) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608430249) (lf 9298239990318203011150) (lf 128108608430249) (lf 128108608430249)) (node (lf 3457325) (lf 8781713105571002810380) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205152082650513412) (lf 3309929) (lf 103365100175396) (lf 9740205152082650513412)) (node (lf 130304812884133) (lf 105557411676188) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117540287063797563540) (lf 16643981366) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695761) (lf 116011094638640) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11879424137) (lf 900827138461597726) (lf 8707610890496253411364) (lf 11879424137)) (node (lf 105016045559987) (lf 7822176178857304195102) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056415) (lf 1117002666804314166) (lf 2056415) (lf 2056415)) (node (lf 1693419988264583256) (lf 1044923083607834632) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1279072873654468628) (lf 109964249595958) (lf 114360350015526) (lf 1279072873654468628)) (node (lf 581699) (lf 8855392005370522796062) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 9298086860234290741312) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 6493992581253686394892) (lf 3227907) (lf 3227907))) (node (node (lf 57727649128485) (lf 138551552344140) (lf 1062952878098710578) (lf 57727649128485)) (node (lf 100344237589254090412032012) (lf 8855364989270316662824) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 9372081019704308629600) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 846770197963816974) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3457353) (lf 1062937482922655764) (lf 1204363)) (node (lf 128104984289417) (lf 10603446300) (lf 1098992670905106512) (lf 128104984289417)) (node (lf 8781650092566125265038) (lf 109962706092076) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792233005) (lf 1044951121422778380) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476770955) (lf 3187075) (lf 1062942981286101034) (lf 11476770955)) (node (lf 106114751766697) (lf 1080969471201902620) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777815) (lf 123158724870216) (lf 1777815) (lf 1777815)) (node (lf 1085498367650955440) (lf 1540179) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013756563) (lf 1080971124227833896) (lf 7010564478907416199204) (lf 12013756563)) (node (lf 139101174472877) (lf 123155906297886) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101305045) (lf 1135043453861691446) (lf 15101305045) (lf 15101305045)) (node (lf 17114833147) (lf 846773496096096264) (lf 17114833147) (lf 17114833147))) (node (node (lf 12953329823) (lf 954865386523361338) (lf 1062952877561839658) (lf 12953329823)) (node (lf 1630279) (lf 116559507521576) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 1117002666804346952) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195157) (lf 8707628891700623392780) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 93468420816916) (lf 4630814725)) (node (lf 1417261) (lf 864783491727163420) (lf 130854635290686) (lf 1417261)) (node (lf 14027448521) (lf 8855274919476792344620) (lf 14027448521) (lf 14027448521)) (node (lf 1135037413930598572) (lf 134151156957267) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 81000834017453136196747268) (lf 1597475) (lf 11946688562) (lf 81000834017453136196747268)) (node (lf 133052920774802) (lf 139646433067036) (lf 133052920774802) (lf 133052920774802)) (node (lf 8120901705) (lf 139652204838996) (lf 8120901705) (lf 8120901705)) (node (lf 8389566549) (lf 15839420524) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237127) (lf 1335350) (lf 9002866882067200196644) (lf 1237127)) (node (lf 69823216672799) (lf 7822257243650597011486) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348688) (lf 9298113878533520130106) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1711436585663037532) (lf 107761266884616) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 3020234789) (lf 927847081589628992) (lf 9002812845468741419056) (lf 3020234789)) (node (lf 99135754527527676485877768) (lf 7084387486198430908456) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 1135030259721961548) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 882808890453426188) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 104463537258516) (lf 4765048839)) (node (lf 103915460059301) (lf 442396) (lf 134155988795496) (lf 103915460059301)) (node (lf 1744981) (lf 9150593961442522431532) (lf 1744981) (lf 1744981)) (node (lf 1144046262788374758) (lf 1099000915631702052) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 927828394254614662) (lf 131954482479132) (lf 1062977066146562152) (lf 927828394254614662)) (node (lf 11437512784544503480342) (lf 1135039055815114780) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1007699) (lf 1144016568389681206) (lf 1007699) (lf 1007699)) (node (lf 8523817079) (lf 720654014831771656) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080612379) (lf 16644333688) (lf 8707655927592038826022) (lf 2080612379)) (node (lf 21475369008) (lf 8855337962174994251806) (lf 21475369008) (lf 21475369008)) (node (lf 1876163) (lf 9298059838636526469184) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902398014) (lf 81373255860236) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 126455112851618) (lf 954873085252239432) (lf 114361021104176) (lf 126455112851618)) (node (lf 8560262142083443769480) (lf 7822320299542938452008) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899561) (lf 9150593983432754987092) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309873) (lf 134149814779916) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122439) (lf 3244397) (lf 1044925284241702948) (lf 1122439)) (node (lf 8707709976289488486564) (lf 116553870131228) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 729171) (lf 12482871354) (lf 729171) (lf 729171)) (node (lf 13577312605488510992464) (lf 14161412144) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14027202701) (lf 1080971123556745246) (lf 6567806592340562624548) (lf 14027202701)) (node (lf 103916399648923) (lf 9297915704756752678942) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728667) (lf 131948912148534) (lf 1728667) (lf 1728667)) (node (lf 136905775554793) (lf 6493992579054663139336) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1302559) (lf 116561319460918) (lf 130853024677926) (lf 1302559)) (node (lf 1663171) (lf 8855446048566051340318) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 9150539929242110165056) (lf 7852630117) (lf 7852630117)) (node (lf 3514795) (lf 7231862344203410636812) (lf 3514795) (lf 3514795))) (node (node (lf 11342766245) (lf 1117009268907638868) (lf 9002866889763781591090) (lf 11342766245)) (node (lf 1695823) (lf 9150539916047970631720) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 1004393985495842824) (lf 16040960235) (lf 16040960235)) (node (lf 3522875) (lf 1044938477173276686) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 114358739402766) (lf 90119)) (node (lf 11342766217) (lf 1135030264486920288) (lf 129754318340146) (lf 11342766217)) (node (lf 100948774286038799349235726) (lf 9298167911833444024360) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 14966390792) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342520453) (lf 3375473) (lf 765703206855852070) (lf 11342520453)) (node (lf 1450033) (lf 139646432886812) (lf 1450033) (lf 1450033)) (node (lf 974931) (lf 138550948364346) (lf 974931) (lf 974931)) (node (lf 132507192107185) (lf 1044951123972915250) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 792721504878035080) (lf 1144021518340046878) (lf 9002776810074652622884) (lf 792721504878035080)) (node (lf 138001528610987) (lf 7822194193255813709854) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810525) (lf 1117005965339246646) (lf 1810525) (lf 1810525)) (node (lf 16712016089) (lf 8707601867903835865096) (lf 16712016089) (lf 16712016089))) (node (node (lf 86441664369572064459407374) (lf 136350381572150) (lf 7231916403891613597738) (lf 86441664369572064459407374)) (node (lf 97926681079912863791333380) (lf 9298239963929923944478) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 9298167925027583557696) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 6494001588452941152268) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 6272631656766815633428) (lf 7158066364012550996100)) (node (lf 10994736881380184383522) (lf 86866519113756) (lf 15570796648) (lf 10994736881380184383522)) (node (lf 62127843434573) (lf 136350985551916) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824881924623227781164) (lf 14966423564) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 11476885643) (lf 3441021) (lf 882802294725836848) (lf 11476885643)) (node (lf 16174686381) (lf 954873077803057180) (lf 16174686381) (lf 16174686381)) (node (lf 1826967) (lf 15033172044) (lf 1826967) (lf 1826967)) (node (lf 16443662515) (lf 14966833214) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981046450943836164) (lf 13087637548) (lf 936852087592583204) (lf 10182981046450943836164)) (node (lf 138551351550124) (lf 837756396002263070) (lf 138551351550124) (lf 138551351550124)) (node (lf 778319) (lf 8855301948771138011194) (lf 778319) (lf 778319)) (node (lf 17114816747) (lf 96766150443016) (lf 17114816747) (lf 17114816747))) (node (node (lf 15101075617) (lf 1116994973108994106) (lf 8707746001783609655338) (lf 15101075617)) (node (lf 15503794375) (lf 139649252048936) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 8855446071655795523656) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 7010555458514021908492) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 96766955749396) (lf 10000375941)) (node (lf 59926403964965) (lf 1008898681950502940) (lf 8781713136357328388164) (lf 59926403964965)) (node (lf 15101206729) (lf 9150485875051465343020) (lf 15101206729) (lf 15101206729)) (node (lf 69826572574799) (lf 1004396186398179364) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1171471) (lf 13086670876) (lf 134153036365940) (lf 1171471)) (node (lf 7852154901) (lf 1144027563506122780) (lf 7852154901) (lf 7852154901)) (node (lf 15101272265) (lf 136355548954736) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028069) (lf 16376389748) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1319063) (lf 13087801408) (lf 114360215797796) (lf 1319063)) (node (lf 105565935583390) (lf 9371783745845017919518) (lf 105565935583390) (lf 105565935583390)) (node (lf 8302034753247350751392) (lf 9150666026733141884986) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 139104664527037) (lf 129751499767816) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 774711505958748292) (lf 1080969474624847936) (lf 1062952877964492848) (lf 774711505958748292)) (node (lf 119311039013061) (lf 9150422822457658785832) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807456308923179341512744) (lf 1135043453861691468) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309863) (lf 12617613324) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 129752305074196) (lf 13355835527)) (node (lf 130303739125901) (lf 13825064988) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726246480931749908) (lf 12885426230) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1974385) (lf 1004399485067329574) (lf 1974385) (lf 1974385))) (node (node (lf 10805698697) (lf 139651063988252) (lf 15973220462) (lf 10805698697)) (node (lf 16644571304) (lf 92369580261406) (lf 16644571304) (lf 16644571304)) (node (lf 104576584825608356753915930) (lf 1008911876090232886) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712130791) (lf 81372987424776) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671579275) (lf 17047249022) (lf 1044938478783889446) (lf 10671579275)) (node (lf 12953559217) (lf 1116979577060163614) (lf 12953559217) (lf 12953559217)) (node (lf 1892515) (lf 1080969471202000960) (lf 1892515) (lf 1892515)) (node (lf 140204310388927) (lf 103364831576076) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 26940786663461) (lf 1144024269602144328) (lf 9003074054247129382960) (lf 26940786663461)) (node (lf 1053955576127045770) (lf 954855485617045544) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136904835670185) (lf 9298276022413756923988) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506485) (lf 6125057700878335901710) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 130851414065166) (lf 1204357)) (node (lf 97318121808009) (lf 1135039060579942512) (lf 12752224318) (lf 97318121808009)) (node (lf 131405666967751) (lf 9372026945722454507560) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023324234301610) (lf 950350790235832332) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490266249) (lf 3252619) (lf 1062940782262845478) (lf 13490266249)) (node (lf 62126769446953) (lf 1080966172666970140) (lf 62126769446953) (lf 62126769446953)) (node (lf 581655) (lf 113262583201856) (lf 581655) (lf 581655)) (node (lf 132507057856721) (lf 14966734898) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 936845490254889096) (lf 837761900606865448) (lf 7010555471708161441828) (lf 936845490254889096)) (node (lf 9224227824150620029082) (lf 10603642910) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321693) (lf 1135023662652096566) (lf 6510321693) (lf 6510321693)) (node (lf 8389615731) (lf 6567788562548890320904) (lf 8389615731) (lf 8389615731))) (node (node (lf 8191210140627843104918) (lf 139648916504630) (lf 846774597889441834) (lf 8191210140627843104918)) (node (lf 117111478853765) (lf 9372080983420424912926) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 9372026958916594040896) (lf 15638241445) (lf 15638241445)) (node (lf 3293453) (lf 91268860657676) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 7010501419716539875348) (lf 2483101701)) (node (lf 102815948431499) (lf 1080950779503951900) (lf 15973449838) (lf 102815948431499)) (node (lf 53331750395977) (lf 954857684640120876) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091621) (lf 950367283447365652) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 24740957888523) (lf 3359103) (lf 1071953479075741744) (lf 24740957888523)) (node (lf 1080969475564863656) (lf 1144024264971190300) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9076798002143725928598) (lf 123159127523406) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007157) (lf 13959323728) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 878304193461829676) (lf 1098981674178215972) (lf 1237015)) (node (lf 69823350956091) (lf 954849988058726430) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827023) (lf 9150485882748046737466) (lf 1827023) (lf 1827023)) (node (lf 9372081034555501134010) (lf 936852085713534984) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 352291) (lf 900825489529700416) (lf 9003074050948594499626) (lf 352291)) (node (lf 8486430125394151096454) (lf 92364077449256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577847527) (lf 9298276015816687157320) (lf 16577847527) (lf 16577847527)) (node (lf 3440927) (lf 8781442889593360089100) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 936852086518841364) (lf 13221666949)) (node (lf 59926672416781) (lf 1144006672784883740) (lf 8707908152260916215888) (lf 59926672416781)) (node (lf 696403) (lf 8265069181109560524844) (lf 696403) (lf 696403)) (node (lf 132507192090831) (lf 1004400584444756004) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1216014781350232070) (lf 107215269134364) (lf 1098982773421408318) (lf 1216014781350232070)) (node (lf 169332575600660) (lf 1135023662652096540) (lf 169332575600660) (lf 169332575600660)) (node (lf 1777865) (lf 139654889193596) (lf 1777865) (lf 1777865)) (node (lf 9298276040563618513108) (lf 6124949611188743929864) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14563844233) (lf 14228414548) (lf 9003074047650059616292) (lf 14563844233)) (node (lf 139650796044446) (lf 7822284265248361283614) (lf 139650796044446) (lf 139650796044446)) (node (lf 843877) (lf 9372080998813587701818) (lf 843877) (lf 843877)) (node (lf 1139548161054703804) (lf 6124958620587021942796) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1026915284114751620) (lf 1135014321366990912) (lf 8781505959779352690736) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 864783492532666408) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 9371900865823608832078) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244331) (lf 107761535320076) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3178857) (lf 765702107344224292) (lf 1122313)) (node (lf 130304812916909) (lf 16643981340) (lf 130304812916909) (lf 130304812916909)) (node (lf 134705007206549) (lf 14227767350) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856913489) (lf 1062972119015325738) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14027071631) (lf 107212987351070) (lf 846768000416923684) (lf 14027071631)) (node (lf 11585104751532957909034) (lf 7379454321087469649950) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2056413) (lf 1144019866924613686) (lf 2056413) (lf 2056413)) (node (lf 2039929) (lf 792721504474628104) (lf 2039929) (lf 2039929))) (node (node (lf 837756402512576650) (lf 107215269134390) (lf 8707718977986822127654) (lf 837756402512576650)) (node (lf 869299194305052832) (lf 8855364983772758523934) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990851) (lf 7822347334334842257472) (lf 1990851) (lf 1990851)) (node (lf 1148553160883421374) (lf 10738565132) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 57727649128487) (lf 123158389325900) (lf 855787295239290930) (lf 57727649128487)) (node (lf 59928820162573) (lf 1134999473396219944) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150634525732254580904) (lf 9372026976508780085344) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424567) (lf 8781388847497343172622) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 792721505279934484) (lf 1204359)) (node (lf 128104447385737) (lf 1144052856904466556) (lf 1044949475376562256) (lf 128104447385737)) (node (lf 8781650092566125297862) (lf 11543167020) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930637) (lf 116011094343692) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885804043) (lf 3449251) (lf 103365502828586) (lf 2885804043)) (node (lf 1369155863667154988) (lf 927847081589604380) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1827033) (lf 136352327729216) (lf 1827033) (lf 1827033)) (node (lf 1085498367919587536) (lf 129756533588076) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10403094675) (lf 1008913530189774888) (lf 9002803831672416895012) (lf 10403094675)) (node (lf 106115557187757) (lf 10603823134) (lf 106115557187757) (lf 106115557187757)) (node (lf 8389369933) (lf 1135030259721961526) (lf 8389369933) (lf 8389369933)) (node (lf 8523833403) (lf 8781397851398063046664) (lf 8523833403) (lf 8523833403))) (node (node (lf 1319071) (lf 102265520750650) (lf 882808892466692138) (lf 1319071)) (node (lf 1026930679425286276) (lf 102265856147496) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 927851479636213832) (lf 16443547845) (lf 16443547845)) (node (lf 3293455) (lf 7010528436916257636364) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630618117) (lf 3342673) (lf 6494019607249497178132) (lf 4630618117)) (node (lf 1053936882281627786) (lf 11274616860) (lf 9003056047545201262654) (lf 1053936882281627786)) (node (lf 12396716465226540220488) (lf 1144008871808253996) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1135039063399416036) (lf 14161510560) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9887797112474035109892) (lf 3473791) (lf 855781796473192498) (lf 9887797112474035109892)) (node (lf 133603213598867) (lf 131948912148508) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120901717) (lf 131955623329876) (lf 8120901717) (lf 8120901717)) (node (lf 8389599349) (lf 15570985064) (lf 8389599349) (lf 8389599349))) (node (node (lf 3691241495) (lf 1008913530458210348) (lf 8560145024297365651492) (lf 3691241495)) (node (lf 34638576148511) (lf 1134993975837900830) (lf 34638576148511) (lf 34638576148511)) (node (lf 12986944728738600517712) (lf 8265096210403906191418) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711436586065756252) (lf 8560145008904202862600) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1400995) (lf 107215269232704) (lf 846774598292095024) (lf 1400995)) (node (lf 57729259970569) (lf 1116985074618122280) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 1117009263874179148) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 8707664920497642422284) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 7674701299961603538964) (lf 1006706695)) (node (lf 103915728511147) (lf 927836086473162780) (lf 134154378182736) (lf 103915728511147)) (node (lf 1728707) (lf 8855392013067104190508) (lf 1728707) (lf 1728707)) (node (lf 140203773485263) (lf 1062965521542905892) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13892706439) (lf 116559171977244) (lf 13154648132) (lf 13892706439)) (node (lf 11437512784544503578662) (lf 1135030259721961500) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1007709) (lf 1008908577555300406) (lf 1007709) (lf 1007709)) (node (lf 1135041812513980628) (lf 8559919828922833928200) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1777801) (lf 15033172035) (lf 93469628776486) (lf 1777801)) (node (lf 21475369022) (lf 9298023791147809767454) (lf 21475369022) (lf 21475369022)) (node (lf 1892581) (lf 8265042170506912530496) (lf 1892581) (lf 1892581)) (node (lf 1139544861982818492) (lf 720657313635139596) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10847144904496058220550) (lf 1144021520621748288) (lf 107763951239216) (lf 10847144904496058220550)) (node (lf 7969930299079227113608) (lf 9298023796645367906344) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803301) (lf 9298276019115222040654) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178801) (lf 9003074034455920082956) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205152082650513412) (lf 3342697) (lf 855774099891798052) (lf 9740205152082650513412)) (node (lf 130303739076749) (lf 109955995058204) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 16912449590) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695729) (lf 122608164405296) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14026907785) (lf 954852741804097566) (lf 8781397866791225835556) (lf 14026907785)) (node (lf 105016045559979) (lf 8264898036627138740254) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826971) (lf 1144024264971190326) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466164312) (lf 10738532360) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1279072873654468620) (lf 10939367478) (lf 8781695105466144456742) (lf 1279072873654468620)) (node (lf 614467) (lf 9150539910550412492830) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 9371873836529263165504) (lf 7315726437) (lf 7315726437)) (node (lf 3252619) (lf 6567779557548658819084) (lf 3252619) (lf 3252619))) (node (node (lf 57727112224777) (lf 139651063988300) (lf 1098981675117740082) (lf 57727112224777)) (node (lf 100344827885064449117683724) (lf 9150512894450206359592) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 9298276037806919712880) (lf 7449976939) (lf 7449976939)) (node (lf 3391803) (lf 93468018163726) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335435) (lf 3162443) (lf 1071944682177413140) (lf 1335435)) (node (lf 15637749897) (lf 86865042718748) (lf 13960183888) (lf 15637749897)) (node (lf 8781650092016033906830) (lf 11543347244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623630630956) (lf 1044957718492545036) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624254603) (lf 3219847) (lf 1098971778305130538) (lf 13624254603)) (node (lf 11879686313) (lf 1116998268757737500) (lf 11879686313) (lf 11879686313)) (node (lf 1728711) (lf 138551887888456) (lf 1728711) (lf 1728711)) (node (lf 1085497268139327664) (lf 1728700) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7748434236364146507923) (lf 1116985077504344104) (lf 8707664933691781955620) (lf 7748434236364146507923)) (node (lf 105565801365676) (lf 131951999451166) (lf 105565801365676) (lf 105565801365676)) (node (lf 16980386013) (lf 1144050653250650166) (lf 16980386013) (lf 16980386013)) (node (lf 16980599027) (lf 7010555456314998652936) (lf 16980599027) (lf 16980599027))) (node (node (lf 15100813471) (lf 954870335869190202) (lf 12617859114) (lf 15100813471)) (node (lf 5302198343) (lf 123156577386536) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 8265069196502723313736) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 9002776796880513089548) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3473749) (lf 6567833605142233874452) (lf 9463472261)) (node (lf 26941055131685) (lf 900812289282998300) (lf 134153170223166) (lf 26941055131685)) (node (lf 132506252353743) (lf 9150422824656682041388) (lf 132506252353743) (lf 132506252353743)) (node (lf 1135039063399366828) (lf 134154579869812) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9887797121271134789636) (lf 107212987154460) (lf 104466222415934) (lf 9887797121271134789636)) (node (lf 1089973376418857106) (lf 1008919572671741980) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15101272277) (lf 131956428636256) (lf 15101272277) (lf 15101272277)) (node (lf 7852564565) (lf 15839518828) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671546515) (lf 1597494) (lf 104464611000356) (lf 10671546515)) (node (lf 106115691405471) (lf 8264979101420431556638) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457315920) (lf 8855446063959214129210) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 139105067245805) (lf 114358336749576) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 88255274378863047984037892) (lf 954868685058244672) (lf 97868346441776) (lf 88255274378863047984037892)) (node (lf 114912455614661) (lf 7379535391378320605224) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642281) (lf 1144037459110920268) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 936852085981970444) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 107762072190996) (lf 9597689991)) (node (lf 95119232770189) (lf 12482723868) (lf 130857722298476) (lf 95119232770189)) (node (lf 64327135043605) (lf 9371954890327439704108) (lf 64327135043605) (lf 64327135043605)) (node (lf 1080995317913796814) (lf 11006533668) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 9597722761) (lf 136350381572124) (lf 1071984265401319528) (lf 9597722761)) (node (lf 1581225) (lf 1144046255204073500) (lf 1581225) (lf 1581225)) (node (lf 679963) (lf 900825483422728246) (lf 679963) (lf 679963)) (node (lf 8121147447) (lf 6051171642093026263048) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959660571) (lf 16644595832) (lf 96768163708966) (lf 3959660571)) (node (lf 12953575613) (lf 9150485867354883948574) (lf 12953575613) (lf 12953575613)) (node (lf 1876131) (lf 9371846814931498893376) (lf 1876131) (lf 1876131)) (node (lf 14093884496544365527102) (lf 738678309214519308) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1035920284480454790) (lf 1008916280780783688) (lf 8707908134668730171440) (lf 1035920284480454790)) (node (lf 8560262142083443753096) (lf 8265042157312772997160) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 9298167936022699835476) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326257) (lf 81373390077966) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11342520455) (lf 3309933) (lf 1062939682751217700) (lf 11342520455)) (node (lf 8707655931444491223180) (lf 123151745204252) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 729159) (lf 116560715481146) (lf 729159) (lf 729159)) (node (lf 13577312605488242360368) (lf 14966718512) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11879587977) (lf 1116982328389730334) (lf 846770199440212004) (lf 11879587977)) (node (lf 103916399583387) (lf 9371702681051725103134) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056395) (lf 136347495530550) (lf 2056395) (lf 2056395)) (node (lf 16712130805) (lf 846766899026231304) (lf 16712130805) (lf 16712130805))) (node (node (lf 10551960965571011592206) (lf 123156241842230) (lf 134151559610406) (lf 10551960965571011592206)) (node (lf 1613893) (lf 9150593953745941037086) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 9298113881832055013440) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 8560027917512914272268) (lf 3178761) (lf 3178761))) (node (node (lf 128104447402149) (lf 1135023667417153620) (lf 104465550524466) (lf 128104447402149)) (node (lf 61028331806795) (lf 9298113868637915480104) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846266603) (lf 1004399483054063624) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 1062952875682791438) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 8781695092272004923406) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 1144037461594194016) (lf 130853829984306) (lf 15637749927)) (node (lf 100949364644900102929465358) (lf 9371954888128416448552) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 950340894631034892) (lf 16040943787) (lf 16040943787))) (node (node (lf 1384585) (lf 3457393) (lf 792724804620124198) (lf 1384585)) (node (lf 35737416605737) (lf 864793387331960860) (lf 35737416605737) (lf 35737416605737)) (node (lf 679959) (lf 139650460008506) (lf 679959) (lf 679959)) (node (lf 132507192074449) (lf 1044957721042681906) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 936836692953890952) (lf 11275624488) (lf 93469494558756) (lf 936836692953890952)) (node (lf 138001260109995) (lf 8264916051025648255006) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321749) (lf 1144027563506122806) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521933528) (lf 8781388844198808289288) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 105014166282395) (lf 136352529055798) (lf 8707655929791062081578) (lf 105014166282395)) (node (lf 97926681115941660810297348) (lf 9372026940224896368670) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 9371954901322555981888) (lf 15906709733) (lf 15906709733)) (node (lf 3178765) (lf 846767998806310924) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3359055) (lf 6493992585651732906004) (lf 1089541)) (node (lf 10994736873683535806474) (lf 927828389891653660) (lf 1071986466303623276) (lf 10994736873683535806474)) (node (lf 53331750412361) (lf 138550008840236) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091627) (lf 116009215361044) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624500363) (lf 3473789) (lf 936845490254381104) (lf 13624500363)) (node (lf 12953460905) (lf 1080973869248479260) (lf 12953460905) (lf 12953460905)) (node (lf 2023623) (lf 16643981388) (lf 2023623) (lf 2023623)) (node (lf 16577880243) (lf 1098994320709419076) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408787) (lf 94568939175980) (lf 1044938478649671716) (lf 14295408787)) (node (lf 1564735) (lf 864777994169139230) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 9150449853951027707962) (lf 1040479) (lf 1040479)) (node (lf 17114816699) (lf 8560090965708674318344) (lf 17114816699) (lf 17114816699))) (node (node (lf 15101075617) (lf 1135009371618508858) (lf 107763548586026) (lf 15101075617)) (node (lf 13490512007) (lf 837761893560401960) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 9298167929425630068808) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 7231916387398939181068) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 846774596413046804) (lf 11074117765)) (node (lf 59926403964941) (lf 1080956277062172700) (lf 129755526299716) (lf 59926403964941)) (node (lf 16174948553) (lf 9371846803936382615596) (lf 16174948553) (lf 16174948553)) (node (lf 13503584177088541573222) (lf 950356289404665892) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 43432789794827) (lf 107214866432028) (lf 1540256) (lf 43432789794827)) (node (lf 7852040213) (lf 1008922871206674460) (lf 7852040213) (lf 7852040213)) (node (lf 16711950553) (lf 139654083887216) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028053) (lf 5239505895649074839560) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237129) (lf 13423370312) (lf 8707908128071660404772) (lf 1237129)) (node (lf 139650863194298) (lf 7379562407478526738462) (lf 139650863194298) (lf 139650863194298)) (node (lf 1013431976714764448) (lf 9372026955618059157562) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139104664395965) (lf 130851011411976) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1026915284316102818) (lf 1080971125838446656) (lf 1098981674983522352) (lf 1026915284316102818)) (node (lf 128107132035269) (lf 9297996775047603634216) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487591464) (lf 1144050653250650188) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326247) (lf 8707718963693170966540) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3228003) (lf 130851816718356) (lf 11208417415)) (node (lf 103915728511141) (lf 14227767324) (lf 103915728511141) (lf 103915728511141)) (node (lf 134704738771141) (lf 13422362678) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856946281) (lf 116011094556710) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11879440521) (lf 10940039198) (lf 16375873652) (lf 11879440521)) (node (lf 1531963) (lf 756691602441043998) (lf 1531963) (lf 1531963)) (node (lf 1827037) (lf 1080969471201902646) (lf 1827037) (lf 1827037)) (node (lf 17114783987) (lf 738678308946083848) (lf 17114783987) (lf 17114783987))) (node (node (lf 12550660251) (lf 102265520603190) (lf 1098981674312433702) (lf 12550660251)) (node (lf 12953559201) (lf 1134993975838081054) (lf 12953559201) (lf 12953559201)) (node (lf 1990891) (lf 1116998268757835840) (lf 1990891) (lf 1990891)) (node (lf 1148555360443678942) (lf 882793497290637324) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 22542605918217) (lf 113262784528460) (lf 129754184122416) (lf 22542605918217)) (node (lf 59928551710733) (lf 1008898681950797864) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052579048063176) (lf 9372062998708729348180) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522869) (lf 846766899428884494) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 134149948997646) (lf 1335429)) (node (lf 128104984289445) (lf 1144046259834699888) (lf 936856487249707076) (lf 128104984289445)) (node (lf 131405666967695) (lf 9298275998224501112872) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 1004393985764278284) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3375481) (lf 11141382182) (lf 1138699)) (node (lf 1369129474381414440) (lf 1116994970222805020) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 974871) (lf 116561118134336) (lf 974871) (lf 974871)) (node (lf 132507057856689) (lf 116011631607876) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 936845490254872712) (lf 92369916100648) (lf 8560081973902582349860) (lf 936845490254872712)) (node (lf 9224227824150619963546) (lf 102265185058846) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820749) (lf 1144030862041055286) (lf 6241820749) (lf 6241820749)) (node (lf 8389615675) (lf 846767998537875464) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191210140627843104910) (lf 139651063988278) (lf 8707664936990316838954) (lf 8191210140627843104910)) (node (lf 125908377182341) (lf 94569274638376) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443613413) (lf 9298276011418640646208) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 6494019602851450667020) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 7231862348601457147924) (lf 4630585349)) (node (lf 129205167038635) (lf 1116979577059786780) (lf 16376103028) (lf 129205167038635)) (node (lf 62127843418185) (lf 1008900880973873196) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823917) (lf 1062965520469164052) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 42333143932939) (lf 3383707) (lf 1098975076840013872) (lf 42333143932939)) (node (lf 1466419) (lf 113254932774940) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 131955220676686) (lf 1777753) (lf 1777753)) (node (lf 68727597867123) (lf 1099005866588143720) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 2080563219) (lf 900827139401121836) (lf 12617809956) (lf 2080563219)) (node (lf 35738356211743) (lf 1008893184392478750) (lf 35738356211743) (lf 35738356211743)) (node (lf 2089183) (lf 1008908577555447866) (lf 2089183) (lf 2089183)) (node (lf 2072701) (lf 1044938476770623496) (lf 2072701) (lf 2072701))) (node (node (lf 417827) (lf 900825483422752832) (lf 129753781469226) (lf 417827)) (node (lf 1646665) (lf 927833887449989160) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 1008919572671742028) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 9002803818478277361676) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 1044938477575929876) (lf 13221798021)) (node (lf 59926403915789) (lf 11543085084) (lf 127557308317776) (lf 59926403915789)) (node (lf 942163) (lf 8855364991469339918380) (lf 942163) (lf 942163)) (node (lf 140203907735783) (lf 116011094540324) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671480971) (lf 109964249595932) (lf 12751994942) (lf 10671480971)) (node (lf 34638307680295) (lf 1144030862041055260) (lf 34638307680295) (lf 34638307680295)) (node (lf 2040025) (lf 900822184887795766) (lf 2040025) (lf 2040025)) (node (lf 1135043461982863588) (lf 6272523563778688778248) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1777813) (lf 14228676692) (lf 129753378816036) (lf 1777813)) (node (lf 1581121) (lf 8265006123018195828766) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 900825483691229248) (lf 876645) (lf 876645)) (node (lf 1139548161054572732) (lf 846754804666581004) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1368103) (lf 1144019866924613667) (lf 9002866888664269963312) (lf 1368103)) (node (lf 128107668971721) (lf 7822284270745919422504) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404841) (lf 8855446074954330406990) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309867) (lf 114358605185036) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188972292462395396) (lf 3211625) (lf 792723705108496420) (lf 1188972292462395396)) (node (lf 130304007577741) (lf 16912449564) (lf 130304007577741) (lf 130304007577741)) (node (lf 134704470204565) (lf 15033172022) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913457) (lf 14161362986) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14027202703) (lf 837759151492251678) (lf 7010510435711887654948) (lf 14027202703)) (node (lf 11585104751532957909018) (lf 756691603917439006) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810587) (lf 109956263641142) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466164312) (lf 103364831543304) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1279038238836817932) (lf 109955995058211) (lf 104464745218086) (lf 1279038238836817932)) (node (lf 1597507) (lf 9150512888952648220702) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 8265069192104676802624) (lf 1990819) (lf 1990819)) (node (lf 9408965512754617893054) (lf 6125057699778824273932) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727112241161) (lf 131954482479180) (lf 882808893003563058) (lf 57727112241161)) (node (lf 59928551661581) (lf 1144006672785178664) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579047833768) (lf 9298276029010826690656) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3506487) (lf 90169483231246) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335431) (lf 3408201) (lf 103364831641620) (lf 1335431)) (node (lf 11879653513) (lf 756691601501437980) (lf 1062963873886077008) (lf 11879653513)) (node (lf 8191291231262545068174) (lf 102266124582956) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930605) (lf 950367282910494732) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9597722763) (lf 3473785) (lf 882798996190953514) (lf 9597722763)) (node (lf 1369155863667154984) (lf 954868679756480540) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1777863) (lf 138551351017536) (lf 1777863) (lf 1777863)) (node (lf 1085498367919587504) (lf 134154580099188) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013707411) (lf 1080956280485314600) (lf 96768029491236) (lf 12013707411)) (node (lf 139101174472891) (lf 113260301500446) (lf 139101174472891) (lf 139101174472891)) (node (lf 6241755165) (lf 1144037459110920246) (lf 6241755165) (lf 6241755165)) (node (lf 8255332411) (lf 91268592222216) (lf 8255332411) (lf 8255332411))) (node (node (lf 12953329823) (lf 107214866579514) (lf 936852087995236394) (lf 12953329823)) (node (lf 8412670170696942895236) (lf 105564391079976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1008916274136842312) (lf 16443547813) (lf 16443547813)) (node (lf 3326223) (lf 7231889365801174908940) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483200005) (lf 3375445) (lf 6567806583544469602324) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 92362600939548) (lf 127556100358206) (lf 8633913990596238000266)) (node (lf 123709085573321) (lf 7379535393577343860780) (lf 123709085573321) (lf 123709085573321)) (node (lf 1080994218402152620) (lf 116011631378500) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9887797121270128132100) (lf 3506559) (lf 1062947379332612146) (lf 9887797121270128132100)) (node (lf 102266595197074) (lf 136347495530524) (lf 102266595197074) (lf 102266595197074)) (node (lf 6510288969) (lf 136353669906516) (lf 6510288969) (lf 6510288969)) (node (lf 8121131109) (lf 15571083368) (lf 8121131109) (lf 8121131109))) (node (node (lf 1237139) (lf 1116987276527599660) (lf 8707718976887310499876) (lf 1237139)) (node (lf 69823216705591) (lf 1144001175226859550) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 8855392020763685584954) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711436586065690716) (lf 8707718961494147710984) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1466531) (lf 927847081589604387) (lf 7010564485504485965872) (lf 1466531)) (node (lf 57729796874249) (lf 1134999473396039720) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 1080987063388209228) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195173) (lf 97865930522636) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 8560145015501272629268) (lf 2617319431)) (node (lf 97318390292621) (lf 1080958476085461020) (lf 129757942218856) (lf 97318390292621)) (node (lf 1990867) (lf 9150539918246993887276) (lf 1990867) (lf 1990867)) (node (lf 140203773452495) (lf 1062972118612672548) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13892837519) (lf 116561319460892) (lf 1098992669026058320) (lf 13892837519)) (node (lf 11437512784544503578646) (lf 1144037459110920220) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761883) (lf 1116994970222805046) (lf 761883) (lf 761883)) (node (lf 1135043461982748884) (lf 8707493781512778776584) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 972865490509791368) (lf 15033983072) (lf 7010555472807673069606) (lf 972865490509791368)) (node (lf 175926223028272) (lf 9371810767442782191646) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925349) (lf 8855337980866691924032) (lf 1925349) (lf 1925349)) (node (lf 2089087) (lf 6051198665889813790732) (lf 2089087) (lf 2089087))) (node (node (lf 127004935774343) (lf 109964249628744) (lf 8707800048277673082928) (lf 127004935774343)) (node (lf 8560226109437932765320) (lf 9371810772940340330536) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388489) (lf 9372062995410194464846) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211569) (lf 129751768203276) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1188989886728839174) (lf 3178861) (lf 882795697656070180) (lf 1188989886728839174)) (node (lf 130304812884109) (lf 5100716060) (lf 130304812884109) (lf 130304812884109)) (node (lf 9002984002601856041108) (lf 17046683702) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722499121) (lf 950363986791481392) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11879587981) (lf 954870333990141982) (lf 91270471270436) (lf 11879587981)) (node (lf 105016045559963) (lf 8855193846986918133790) (lf 105016045559963) (lf 105016045559963)) (node (lf 1728715) (lf 116553870311478) (lf 1728715) (lf 1728715)) (node (lf 1693419988264484952) (lf 6125057697579801018376) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10478164980977407000588) (lf 13086851126) (lf 127554489745446) (lf 10478164980977407000588)) (node (lf 1614019) (lf 9298113863140357341214) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 8265096213702441074752) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 846766899294666764) (lf 3293443) (lf 3293443))) (node (node (lf 57727649128457) (lf 1008919579315667022) (lf 12617924658) (lf 57727649128457)) (node (lf 100344827939109294114947084) (lf 8265096200508301541416) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742763) (lf 9372081032898448162936) (lf 7315742763) (lf 7315742763)) (node (lf 3440955) (lf 8707655914397899292686) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597579) (lf 3375437) (lf 1098966279941685268) (lf 1597579)) (node (lf 8560081976655523119240) (lf 837756396002066460) (lf 1062977068025610344) (lf 8560081976655523119240)) (node (lf 1712209) (lf 116559775957036) (lf 1712209) (lf 1712209)) (node (lf 110016382146554406048989228) (lf 1062972117002059788) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10403045515) (lf 3375485) (lf 11409817642) (lf 10403045515)) (node (lf 132503030833321) (lf 1135012667535654940) (lf 132503030833321) (lf 132503030833321)) (node (lf 2023635) (lf 139651399532616) (lf 2023635) (lf 2023635)) (node (lf 1990771) (lf 1827004) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 1134999476013858856) (lf 97867541135396) (lf 1220629)) (node (lf 138551351550138) (lf 136350046027806) (lf 138551351550138) (lf 138551351550138)) (node (lf 16980353237) (lf 1144052852273938486) (lf 16980353237) (lf 16980353237)) (node (lf 16980599019) (lf 8560081958509419560968) (lf 16980599019) (lf 16980599019))) (node (node (lf 123708011454623) (lf 1008908582051905594) (lf 8707718980185845383210) (lf 123708011454623)) (node (lf 6912811079) (lf 131952670539816) (lf 6912811079) (lf 6912811079)) (node (lf 7449944167) (lf 8855365006862502707272) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 93467883945996) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 846773496901402644) (lf 10000343173)) (node (lf 26941055131661) (lf 92364077334556) (lf 8560226106682844512324) (lf 26941055131661)) (node (lf 15101206735) (lf 9371783753541599313964) (lf 15101206735) (lf 15101206735)) (node (lf 1957999) (lf 1310803) (lf 1957999) (lf 1957999))) (node (node (lf 11610988683) (lf 1335324) (lf 107764757299268) (lf 11610988683)) (node (lf 1089973376418857106) (lf 1080977167783411740) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14564368585) (lf 136354475212896) (lf 14564368585) (lf 14564368585)) (node (lf 139104933028083) (lf 15973638254) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671546503) (lf 12483584058) (lf 8781532974780047196196) (lf 10671546503)) (node (lf 140200686117051) (lf 8855274911780210950174) (lf 140200686117051) (lf 140200686117051)) (node (lf 123709890896033) (lf 9150593969139103825978) (lf 123709890896033) (lf 123709890896033)) (node (lf 139105067245757) (lf 8781695088973470040072) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 95119098552453) (lf 954870336271843392) (lf 882808892869345328) (lf 95119098552453)) (node (lf 128106595147973) (lf 7822257249148155150376) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 1117024657037197388) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162407) (lf 1044938477039058956) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 114359142055956) (lf 11208302727)) (node (lf 130303739125925) (lf 12885426204) (lf 134156257230956) (lf 130303739125925)) (node (lf 102762974726248130400632900) (lf 9150666019036560490540) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144046262788374734) (lf 14161313828) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10805698701) (lf 136352529055772) (lf 15570567272) (lf 10805698701)) (node (lf 16711688361) (lf 1135043453861691420) (lf 16711688361) (lf 16711688361)) (node (lf 1007691) (lf 105558217064502) (lf 1007691) (lf 1007691)) (node (lf 8523800631) (lf 6124958618387998687240) (lf 8523800631) (lf 8523800631))) (node (node (lf 2080595987) (lf 16912769148) (lf 8560090982201348735014) (lf 2080595987)) (node (lf 106115691421873) (lf 927828389892030494) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925351) (lf 927847081589702720) (lf 1925351) (lf 1925351)) (node (lf 14093884494345342271550) (lf 747685508469276684) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1035920284480454790) (lf 1080973874818842696) (lf 9003056039848619868208) (lf 1035920284480454790)) (node (lf 5302231115) (lf 8855337967672552390696) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 9371954912317672259668) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375413) (lf 792721504877281294) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13490004103) (lf 3342701) (lf 1071946882005975076) (lf 13490004103)) (node (lf 8707709976289488486540) (lf 131948911968284) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 974937) (lf 123157785346106) (lf 974937) (lf 974937)) (node (lf 13577312604388730732592) (lf 103366039068722) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14027071625) (lf 1134996726899245086) (lf 7010528450110397169700) (lf 14027071625)) (node (lf 138001394393259) (lf 94568603549726) (lf 138001394393259) (lf 138001394393259)) (node (lf 1663131) (lf 138546787221558) (lf 1663131) (lf 1663131)) (node (lf 16712130793) (lf 7010501413119470108680) (lf 16712130793) (lf 16712130793))) (node (node (lf 10551960982613777399830) (lf 123158389325878) (lf 6567833617236861780010) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 9298167906335885885470) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 9371900858127027437632) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 8707601870102859120652) (lf 3211529) (lf 3211529))) (node (node (lf 11879653543) (lf 1144030866671910996) (lf 107764085456946) (lf 11879653543)) (node (lf 61028331806735) (lf 9371900844932887904296) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726091) (lf 116011094310920) (lf 15906726091) (lf 15906726091)) (node (lf 3375425) (lf 12617629710) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p38412 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c762d2858726394f4e2408538a7a30ac48fb53cb8dc614bc35f86c50e364f2a9c1c44d27054f3e3878734a79b0ac48f653cb8ece4f26325864f0ae14e2e293938aa78f22bc42a538b8a72215445787a9115a4e2a9c6c51927194ec629593b0a78b0594067818a8fe320243f853c3a4de4f061aa93bf90ba4ef642f8804a77721549dcc8af11594ede29386df06621d6a9dac1670a624a04186813d05754e560919394a767149c36f833b0eb54e36199938ca763130428d8546a75f1d6c9d6c8ad115e1ffc1aa53ab866614a428593652722228423f88a310ae14e29d4c1610e1e14a409a82b1066a0bbc3fa88a30f5605fa9d3c6df06624e429d2c52b27094e8e1d183daa7434a8c39a539f914622829cec529065605840bf539b914a20ec2314839907e217c4548734902f20e44518816a7331cd4951926ea72f0ac4177483b912a20ea9cac513272711342588463255e49ba9c8c5270e164d943ad938f9142228c458538d8a4e1c2c9b288a111461eac458938b82fe123c3ad53898e4e1b8c9c3c52f067e1da29c2c4c726e54e0e231883b112a1e840b953818b4a1d9a9bfc7350a724a8e95188a0a6fb1b8c29785cb0ae21c943258766a6f71afc3628570a6f3217c3d85377a54a05ca9bac8a30f3d4dce28e8546a6e31bcc9b7c85d10be22629b6c32f250a4dae1aa93698f524d9e45787fea6cb1c2c39a536382b64a140b993618f5222bc3ce535f82724a0231ec52b0c7906f601d81bca6bb026c96847bf80e61efc44d877c8b6b16d42d984aca6b7181c32d531b836616d498d5359808a030a9abc5870bd14d562c38636a6a706d404d8261046d4c3e13b930ea6a3180404d8265046d4d3e3a2858f0c754b862d8860725c207829a6c60104654d2e1958afea68706dc9a153498b2a1b3a9a3c5f926814d162d5820325b1150624b84990a814d0e08b82bca6830254113533f8a3611d299ec0a104694c3e02280c3261e0c9299dd26b01854ce60db86a5057520464298810a66f4c143da5335874a0f6a999c7450649077e0ff81dea663095c04d8230a65f17dc311532d874e0092995c37108ba0e1a43bc7b710ee0a42994c11702554c9e04880b2a64b06a411e8222a647199431a53218cca17a298fc4bf095911be026846f02554c7634085eaa63701a40ef52b1809a4ac2438c88d10e14c660b5816900491e2644e8788a62f22bc44753158f7e226c989c7d5051d4c462cf866f0b8521ee446887aa61f1d243a0926aa4cf4bdc14b47558362499a3a6c74d09da1d521ccc37707314c3603484aca61716942f5461d8c3a0a44984c87710f14c1e0d8804704e207123b8c5f7035a1dc296cc06303b921fe14a878910ef22743eb477181260fbc3b848658aa61f0444e88648ee3187c43b877125b11de63bc887ea60b226c3df52cf81260fbc9678228a60706c4027859903951f0e2bd8371006a0fbc1c486bb0c451dd63ba87c290d7154c3bc886aa6030de403284130b5e0eb297fc5f704494bf631a92fb8bfa17fc28152f985224bde3df889b0fa94bd635286cea5e7024c11f8222a5e31f043e5c89d0f954b8e0fc81b125e207242aa855725c54bc6004800b03ba157c11a52ef8c0208d2976c7c90f0d4bae1bb804f0b320e52974c377009e16641cb52e7898211da3e4c89b0f914b963008636a5c70774970c01304694b7e1d384cd07b521f643e878d90a61e3296ec78b25b7223440752d98f92089a15ec6a505794b5e0d8804f0b3207223dcc88d0f714b5630580a7046d4b4e08b86a505f20af2405c787101602ec091838890cf1dd44338552a5a3181c11a52cf8c3e1f2444d88768c7b146c25e85448c7318e42ab863ca59b06b402c81d4a59722bc3d452c98b221d2a962d2c524b5493621785bb2499413e89382c7209d4b1e02b85a103a92e465c885bf18892fe66058c090d662fe2962d25f0cce4982961c0a70a052d6e050860104712bb636d86f706b2224c44a88028a8314ac2a0876709fa10522f8c5f115da2d742de8b5aa583225c40dc88910354afe29584c5088a15122f8c5f115f216ec57b45f18b7e17045c145ef8be215542f74f0383da079478152bd8a56131c2a3529f8a5a4a7a95dc3cb077e12b295cc6070cb94ade3b2865ea56b180c32c47298e561ca42b852b382ca00921eec3a5074e07821ebc3dd092e0f5a958c37708de16541cc46038c0a180c28152af90ae172645188388b8f17242a685c6a55b144c23092ab82e24aa641d88950f414a9e28681710a6e4a963cf92a39146215a950cd110c2a3452852c3df07e541de83b820b214920be7ae820b1ec51d8629784ad0ec2140a3bdc77b105d122624784890eb54a7e1d1841aa53b0e8c2958437082d4a6e393876aa5331c843a9529785c20b7457c46618c0e08e232fc6610abe197a94ac75b25271ec442f88b6a5230574177528f8c16140a185c2fd014a08da184c30b0a020c22946c5f70c394a2e2cf85f90c914a2609e816303254a1e2c485e6a50b14a40ad9276a50718ac3198570a503059c0c6527f865249f615882d6a4f70ac4165527986e210cc2188384a4ef0cbc93652758cda19a490f527382ae49c604382e4a4df148c25885070a7149b609a817ea4d7026404e8502a4d315ac2ab926780960732932c1170575498e0d481bc9da7498c019802d1da5498e7bd80291e01) (ReplayFast.packedGroup 6 0x30e41bc94a1126212c49c14933926624d4a50492d902a1ea460f871b0dc614bca33831d125a0d1461cc139095a065471a492d8e361b8c29787670ca6193c1bc83ad002e5282495c92b125a528260dc62d2695205660f8c19102a525c610485d8a56068c9c24815982e217440a8c2890bb0cb41948c34902b1c5462247a99832307c3d493db29391ea65c78c1f1832217460d87a90e36126424a87670ca618fc25784c90986310462d8c53189a1704292839d189210841ef837f080620541dc4c1b899a306a61bc86127b21e9e40487a6983712bc2648c37295a306a61bcc391881306ea558c3690bb306460f8c1b28922174a4ecc471841217642e8c24a697189c2b8485d8a46508442e885f100a305c9a58354a89351e46108c1f18324f6e9ed8c24a85b04e40ca808902ad4f6e291942110ba217c4028c1706aa0ca460a4c478a3a50b2622d3db08fe4eba60dcc450a5e306c0d1937298372e3c60f8c1918363082622cb8f183e306460d949d188a311c61b8c5d8a4e512261ccc5d187152765c78c1f18325274a4b8c5ca8931c54a24549d9872525e295851d0892150a62ecc5b18ba170425d86db0e2a0cb4936c6f7111e22b64578527115a1d6a628c52b26e5306ea5787a98e36306c29184b729661b643d494210b8252a23d4d4b102ba148c6198329292e2c2493687a9115e2154a4e8c50a92f0d54402885f10ba525c62854b38a5e1da43b383270ca64f04628c4b70a1a148ca108537084e3142a58c4b70a4630f4a1085c110ba217c44c9499185552bea578c45188e30dc25c93daa95f12dca5594ad98524f6e2868523065a4f6aa55c4b70a4630f461f94210b821b6ca54d36f0ded529e38a8527066e1b7c3ad54a58a1a1c540ae833927174e2ca51c48108fe4a52a50c4cf0a5e1c6c37193cb0ece1c1c340831d0e99527e38a8337282d52762978653068a1daaa4dc4b90e2a0ce49c553eb8a620e8c21d93eaa9331b7437b54978a62194c06b8767094e106a40ac82710291186226846088e311c41c586368f6314a43d85495a6ea2002a49c5fb2865310e2de85c118850eee1ce83baa923068c95f54038982500a3cfc35526d6200424788a3275e1e7ca37548f851a0d6260fcc1f2917522c60c538382464e0aa46c37f0771522e9b68c14a913048c0b95487858a05ca3bbc00710a61ddaa42c30902d64b460da92d088eb114c28f8474a9070224223810ca903047c0b9547f8a520cec936547d899a0224087810d012e030c024804507aa51ee2548156983f307ca3c8afe907f217c41f4f159e7e3c1c0f48f14904f22bc41354798a3a51de29581990992151a977c1b525dd307e60f8afea8eb1b8c9e58ee98e0e4ef49be4c1f983e3ba2a37c4e309aa05ca60fcc21183214c4a37834318521434291832706aa201442f885d0a7211fc937880111461e7c26793af09c605cc08f8c1f2807114ca015473889a12d409186b90a26118aa38c33106a9519629194649dd330642988ee928df06549af4ee9984a0d0c0b38ee91851221e4448886a8db1b942e58706a36f473c88682c3236d51ae25687070bbe0eb2a34c38b08e1519e29786e30ed1500e3639402a8cb4f04a104ee9864e0654774546388724a7a774c1390a62062c29386db01a62e3c4918c2103b212e4a10885d10be201444c83590dee17040fb81ed18360224774536b8a524daaa2ac6f311435154450536986aa4da49ce52958a4e4a52a30d4450de54ebe29393aea8bf1c2ca2ec6b526fd516e0938024a8b31b0c2b85371897249bc35c9370a83b148c285870b2839515e09185130d724e0aa2ac8a31121514e3d2885f11515146387944f8d6a1cd294ad29502fd50a62979428a89b13b4277830ca89711343598462a8931b6c19693ae8f631ec40bf5447a6ce0d5aa0dc52b283551162e48890a887020c03d8024a8831ae4379543f8db64e429bfc5230972142c9bf543d85ae50ee17787eb8fd61fd645187f4a87311341bf845e8fd322bc3f45317a62e1fa2a1bd3b9111d50d61ce8843915e210c24854338dce1ba42b8543189c64eca23ac4c308e950be35686f2a85b14ac22184c50a85201e4048806a85722d4416c889105950a638d8768a7ff14a419d93fea84f1ad437954258dba49f2a11c33f062e0db2a10c4b90a1a14e2a0fc5230dba1c5419b941d8eb64eec29c541b88921522a0cc32906a9505e1589290a50314c41a19280a82b12eca09c5bb0ded14d625b84330a69504622b8502a81f16ac2f5540da4d6009220dc4410835502e24583baa81317542b894078c4e1c7c3a554058b1a071a19ec53106794ffe38593ff24d90cf619e9280a807147c23a53d38ffe2014457885f0f5221749e9817ea67f114c99f47b390121eca3f6c8950fd9500637286e10ae14ffe94993b2a6d74dac0bf53fd9146228439b53fb8e164eb29fcc71527594fde3ff8805115e217c3d4885d02fe135c29c53ad86624eb49db5367a6ce22b29fac2c321054fce2978341031a14043b453c7a78e1ea29f8c40f0cb94fbe39287230ae14ef622b87230d554b9e22992e68f631ec49de8356a7db14bc39383430edd4fae06b8416a7d3114c23a53e7818a4f960ba80ab02094f8e2298470a7c3217c42e53df8bf61a049aa53dd822e0ada9edd3c10a714f660ae8172a7af0e9c25653d58a3a1d3a9bec5d526f9)) (q (ReplayFast.packedGroup 6 0x19143ac848b081154e62fd8636aa6f1aec92f553586fa1ab49f15533a6ea05c2a98c82d116a1d7aa97d46108c554b60248394aa574e143985529880650ac3ac552789560632a92c8230f45548e0b094d2aa331b6ca8c55218686547e3938768a7af01849eb551d8e161d62a8dc48f0de554663228758aa2f05c427083f2aa2b51cc35c9460aa27100ca88c4df0eb1543e271875aaa1b4b2c9dc9431a86251fa970c4bd25c1542e38595098db61d623b9c44d07b60f5c1cd837d0ee6172422f4817902e117aa83c0a125a1541638a95038db61d6a208c60308220f92a80c3a3082d53fe0218392a9fb122c37754fb898e152aa7cc4c70a8553de28386b324de53d6957845ea9e71d0428154f18a1a14e40ad94ef90aa4b2c0be54eda6c205f2a74c08b29d153ae9dd8538a9d3132c2f294aea9cf0dfc23083f1104620f2a72c7e92849538e28386b92999538623085c910ae14da62dc50f06fe316c230477b880619ec3bd888aa9bf04f401254dd8db6536e385875aa9b3062c0b38346a9af51bc39a54d58b2a0e5236bd44508bd1b4636b85590da1534e38a83352529534643b9262a99f15e493154cd8a6e4abc23154cb827a0472a64c5b103c1531e062840490931c6c3b547778eee2122a62c58b0729530e28c93cea83f026c06153f7909e4fdca0f837d0d5a11e2a60c04f293716640e65421a6de14f2a0fc5bb0df15026975821ea7ef206442785bb0772122c37b53d38e361d9a9ccd4970ecd4e4e1ef8402a70701341ca534d8c8a100a9a0c5e507ad001e003878aa5ff00fc0218472a5e7047c23b52e18a36150a967c4250c2a4b1e1f88403104e207a956c5cb2811202e1b8880a88e3114c23852a78afa4b3a781c513270522be28593989147148c9fb489d8a464f4a44dc44d2559225629192a691270584a4d488d8a0e4e4a444c4b9283d1dc61238770883714b420d41bd8b0a06f2441c51926c92206291942090f306d49a6487583564d020efc1b303bd21a60da92e090c707ac781485f83de4b1a429c1ad25e520260d692fe830314a40c0453d8a4614f20eac1ab03a9089e0d68226844706b41114229835a08a2112c1ad044908ae0d6822a870b0dc41c2438786e20e1a1c4c37107111016292840488c71134231445f889a117a232c44d08c914ee291853a8eb7149c3ad41858a5206120bec52902f9060e29481828ebb149c3ae47598a4e1d62204c5250811100e2928402880f149420347fb90121fea3f3c8090fcd211e42f88468f33217c3cc47a590be1e92003c88d000d1e064468780901b2274406479b913a1e6a3dbc89d0f6d214644e88789047222441147d391121f4a248c8950921213e44a88928fc722543f1481d91462072410c8a310411f8645187e0908b22bc4224113915e044a3f9c8af0fe51ff63fe8882909b1ff443a48358ffa20d2409c7fd10251e5642987948f07214c3c145539136154a1f0c89b07c1212e44d88808f23226c3c8455390c6154a424c8690aa5139642884e4908f213c27248459096139240ec84d09c9124642384908f3321242484773908a12421f0c81d07c1044e3cc8112800f1dcc00345358a4614d2a5fc13502ff14a40bf45378a4614daa5ec01b057d52ee3528119057552e609c818c8ebf149c3af52778a5249daa34c51f28d14e062979380a85b1334a1653dd836e4f729afc53126bd4dce2979372a68f06b49a3533d836a4cf296cc1b325b14d760da935c96b706d45ad42bd836e0af21eec1b307b952de2d892b8a53714bc94d4661836a19820e6c1b10399072e0d881ca87230ddc1c8439786ee0e5a355c4570d550c2e0da830a823b116408e41c78362071a0e4c1b1039107160d881c483c306cc0f04231836a08c22a4c52b0a91151e29585468a8b14ac2a245438a56150a0eec1b303b9076e0d981da83b306cc0ec447988a611e2239c45308e511de229847687cb0dec1f2439386ee0e4a1cac3770729105e29684168a9714ac2a543ad86f20eb211cc1b5047108ce0da8232846f06d411b4235836a08d220cc52d083110562968414883b14b420e476f8a5e1dba3b3c52f0ecd1dae297876a857f06dc15f42bb836e0aea15bc1b7056d0ae60db82b8a4cb06dc93241918a6206420c5c53103150636298818c831f14c40c747698a5e1da23b6c52f0ed952d638d9466a77b1b9c9de5351836a4d429a2c1b326894b560da92d4a5c7094c97152898a624a22a59c13702ad064e2988192a9630e9425654af874610ec1ed54ad899652ae2ef8706a9434a040125437a86e1bcaa4ec5610bd151a622986cb28d14e063749380a92f1b2c36193c8a893189ca1954058b4e17b29e2c52d074612b2940c531278921ee35d9280901f21ec40753db8a324f62623c6bb188d4e6e0ad93fe904b22a442f8824a503113428c9280a70b20fc454534b8b1a17aa940c73502464e6a62dc8170771314ea2286f4989b033c0698024988f14649c14c4582724a0229cc5230a71310636e86f298731c3c9bf4c1f91421cd249ac52b03324d7a499c6db0e161464498c6b528aa1cd2496c1b128091ea63d482ad18322e3c60f831d125a0a348e4492d8f52308a495c80706a5205638f871d0ae11ea640a84cf0f51206644a8818902b1ea460f8815125a177c62386e30e0e1b1c18e86ad0e36519c1a2893312560574371852f0a1a) (q (ReplayFast.packedGroup 6 0x431ab6dc04b009e11cab6cc5630ad21972b6bc5570cb91dbe0f086e90b621dbaaf8c1350dba12e419d95f12dab56fc29c56afa92e5abc34c56d38ea25abc3a756d1a3b603e47d85421897210cca109412835f06ac0d782d8ac37586c42b56cf86120c340b58234ad9b142c29b56cb897a146c2a356c989be100ab63c6a52d8b163c36756c385721aa43538768ad8313b4277830ea5270cec949947ead7f111c2f183da8d47205435156bd8b6a0782b5dc5ff07c95ae625f83daad6f16e437b56b5846a181c3008698ad67157c2f356b1808a012423956abad225aaab57c71b28924e62b56c587043d5aae62696a9ad2206440c7813f25650216a19876c80fb021403e8024ac23011cb0856a7a982087ab52c55905714e1e3939386ad47022c08656a1909a1ef2b4fc167031d5a7624d84a907b156cead994bead37092c87f53378af2498c99b81d4ad331ae487356978ace1b4ab20c08b2c815a568599693a02e0b0483955ef826a57a6a5395ef2bd15a460b1813d03195a3e35d888cad1b565c1c2568b888e043aa65c16329955a260b0870f28755a1e19a8135284a05843f7937903095a1609e833cad071bcc450873a8fe351cc3f89424ad030aec00d8234abd71ae4a3981232bd559fe2e280732cfb1e0c439567b87be101ab3cd37502f1545625a9514acef18c43a85675896a515ab28d4252ca254f2ad0d4290e361b9c3a795a10ea159ce35d8cc8a9bf04fca6f534d885e0f7c1ce934cace3527c3fa88b1294d50ee1588335287650922a4c43f0a9150d609a9434acdf1b7436d8a84acdb549c2a3966b8932126c9f9557daafa1bdaa93c4ef09da0d04a93966986821da2b33c63f0ecd59963599460acc71314b30c4450a95597e25a8c5398a6118ab2ec6310e99596e30a96598e1e1cdab2bc4c50886152aa30d46108bd509609a9424acab159c31b565387ca140ab28d3790fdd534e36f94d2ac9f1ad461c5425866a5092b26c50b28a9211e42388a8ac971b44873477b8c2a0f7c3bd56498a221acc41cc83908c5591e92a920105864512b22c7b90f15590e13c8b5b050557aeaf5927aac83178c22383d6ac7f1b7436d8d1ea8ab1ad4a2a563d8c620a0ab1bd6372c7e58f48c0563f847a09247c9563d84863e8ab1bd10b2c6e43f2b1dc23d0496466ab1cc245238958de11f8f76ac6b158436956338b2e0732b18d631161a0ce46315631866e0cec587562f866a42d2b16c2b1216958ae318827aac5301341cc562789aa14e2b12c75f2c474eec29b43cf879e0f0425656218b52169c256561f8a0e118ab0ed44508c5586e41083f6ab8b1624ae25619835a08f40de5617a45e47dc161912e9d333a6486256158dbe584eaeb8536ac23164cb0847f18fe22102b08c2750399583e283952eac1b12d4b05c6b90a1e54bab04c4b50a1e1ae436e952eac0f0dfc2305605a70a4d92b01c33b18d950de35a870b286e1d6ab00c6db0dba343aaffc6f326df4dbc29b55fd8db61b7468b55fb801608d2afcc7210ea257cc1884739914a1ce2afbc09504453a6674c90b2abeb10f42a44e99858641ca740ce991ca20b0c74055f384ca4bbaad1c09b2b4557c626b84d5252957be3f888b8abdb12d435985112a5d57ae41f87e4abd30cdca1255e7876a4352a2ad45528a11fae15883370dbe527c3f582d68f971f2c3eb55e582ba14640ba55e3874610e41ed55e189722252aefc50d2bbb12e4aba55678a1a559aaedc32f026a228c1aa55cd8a1a573444055bdab7a0f4aaecd37502e9575e4568854a55f4abca3955d588c60b2e42087e70595574e35986f2aba3132c2ef83d2ab9f144c93795cd90ae4dd4ab354e78966539aae5c1230d7254baae4d39f0e69571e0508024ab8b161c3a645538b3e154aae1c70b10f5570604d8234ab7f543442a55bd80860e62addc37b0a0556b6ad68538ab734f8493755b78a0e14daadac653082956ce9e3926ea5274a4c3af55b18d764f3aad7d3ef0ecd56b619a816110aa4b2ca5f55ab8c16029c11a5431916650c2ad4c1610672569e38a938aab4b011c0e655a38aae08d22eec5d30bba15c2ad0c58f0da5567e2c7959d8bf615c2acdc61514a556660e4800903b9565e40987bcab2b475422e9044ab27195c32a8570ab234fa49f1874b0252563e2c8839491370dfc091889aab1b048c62d40d982ca03640c5558b8b7612ec36d83df073a1914201957f105551fe0ad947eab13209c202553b8c8a1c2c9dc953b0eba03141938190ab0f056c0bf5585875a12b2ac1c37f248d548e09a9522ab03314c22f5513905622cca89557f909e1bdaabec7991131550eaa1817caaf7158436747fb85de1fec45555798e36147c26193e9292e1d9c255944902ae087410b8696aaef559cabad2a50a7155ce9f085388d471a8c36755718c5a0e52ab7c84f0de555b6393876eaad7129c1ed556987461052a6bd375273e535aab3c15b02e555964549563a7c214eaa24c62d289155861ef8844aabf1b84355555d893212ac0ab439380920e4aaadc0490b2a0e5aaacc39d2725538628384b1085a0dfca70555780c60782aaac5c12931554e9e38536aaa31c6caa7c6e30ecd553636f94daaa9704b40be55498b320e62aa3c6dd26e15516416885aaa871234202554188464e4aa9fc5df07b60f5c25392b1295954f619a8161297d54ee9dc88270e16) (ReplayFast.packedGroup 6 0x1b7ca9851f38986020c0948156a3e314348afd3c10a7143867d1910b049e471286ec2330472026c14150ad8c02164c12f863697bb16f42dd8bdc98774384856867521b92c2612e8047018524be46d85bb119d24a612f96f2924750a437394b5125224bc3a689231612156c38d971b0ea124be4918b09125e156c2b4915f0c6d24be4918b0906ee00442b48023003e156c61d892928521b9c25384990e361daca5a86850c621a0416e8683046a030c0e483d32c6e24bc15d91f1127217045c751ef910e216a491d15f1245463628f8398a2bf24a4b774923924606d449481b7036230ecb94908b801e0074061507b875e179a7d9c14b043d3dd62c885950e993c2e55385bd14793bee52385bb147930c661881f303da07dc77b4c31986207d40f48f0a9de73bcc8e44c3198623bea779d12f04923f12584cb092909310e8cc9127047a470a584c2a12e423dd4b878fb30e3650a424c89292b8a155c61d86e90dce12ac3b594b5054e06845c7865d2dee524c779944d161247c46218089295d3bce15d82b9003608d4b604c5f9de6422c0f3907a97232e3c6218b9118bd3c9e88f8f0d9e4e07d40f48f0c9e4f457c0f38f269f671c6ca1489290ae6155c61d86e70ed6199434282a30ea21d342ca95a12d825b0c8c691f31f661dc48f7570f85561c6ca1497211252155c37484a70ed65c3c3a884eb2e455c3e2ab858f0e9e038407d84eb082e19727bad7210aae24a4a1486e9094e1c6c3b58f752892163c3a784eb2e1e5c92b94d119231a090c7d9572592523dd42c785570b265c94b8cd719225d5c9e89282431f795c9638d89290e9e13ac11d94290dd2129c3b5933d0cba105cb40c103218d3dd611d8557187624a4a1486e70e361dac3a8874d09d6165cb918f752b435a04ad04f75ad825b0c7ba5723a8521ba4253871b0ed60aacb87d70f0cb95c8649494290dce1c6c3b594b5286617ec3a8971d8e9a5c6e28f86d2ae2b5c6cb8a8f93048a3ddab8ac2472e295c6e7e091290486466ab87c0e101f6105ab7fc4b9086257fab67c96712d250cab3cc68126ad572e00f80110185277650185bb13b95686b679678a99b164c0e44f59806e00ec0198f5893ef27dca6689df0862275aa66c433085a27ba4fbca0113ba10a44fb536f8962533261dcc3b0556521261dc2dd187624a49064c3b987624a49b78d3785d2467261dc929055e5684a26851d0a3e141469b94290db25c3cb7f95cb12525bbc61d570f92520abcad0944d1a6e52d4b778c3cadff52d4a1486e912525c5c9125693832e06329b7c9292e1e24a415795a1289a147c38d876b2cf2094c330800b003604ac1b596928deb12e49b786f4ab4324a4ad096ef85425c3aad0d4290e361dac49487510bf61264a5a95a125925c7ca42c9292e1d34de15789292852127c24c871b0ed652d4297823b290a34dcad08751259217ecb7f96ef2e365c74b8fc6850c6d5c7611d933b2c6d5c6e38d876b12521d442fd81b5046e007ca4957199f8a090c8ce5713834a31428dcc597038d34deb89851d0a3e14148dc82af0476521449494290dd21b64a5a970f054e0aacb8b92252b962a345e18d3703761f9e35c87e6ab9716f45e08a39177e12e4ae55717ab8a17a2b89c9292e1e46e4a1486d9054e0aac158851f0a0a5c4ab8ac24f21f95c4e5c98c6d18e216f435c965f0246296a8dcd4b518e60abc11d948523715c4602381c4ae1f06841b65493925250a424c871b0ed652d4ad087512592524aa42c9290e361daca42830cabb357643d5570d8c0e4d4ab84d55302f95bfe2fd85932dde0732494c36712514b2628f86cb25924f8a8a6c15d1e05445695281748fcf51cc09188410fce0b32882d105229a090488a4929862e0c6c38d876b2cf224a2b7ec2c320d14fd688b8f83049a453a494d42906360b741b296ff27ea24a4b7e83172e12318ab85c2e9213d5c26b8382e92316441c161824b23661d148d75707a346474411e8241047e44f491c96111f915c0e9b786f6a1d7456c12290eaacf3181c11953f5a7ea5bf415894290932314418b8c7ea7eb5bf4158831714ba4fd4b8196fd125250a425c831b06ca5bfc28690b10a72420c42b82c1049259e29fac50d2e0612e4b7e94290db2433c29c82cf10b2423c42781fb27ea1bca494c317063624a460b4c3183de43aa494d703063650a424c8c510e361dacb7e82b1185e12e4528815d0a1a249c49486e70db20b745c7970518624f24b76945718595c1625c85bd295214e2b81d4b5062e5bf463991b9a96a0ac4641518f951e0ac4540517f841a071288ecd3f0562344a7dad1bd223e092c9024f91866a47f27bacf911eea09141218fb49eeb44741238f749f23463c87d824f1f2144268bf9109237208f488e5109848209148845701803604aa8bfd18f22fe092c87d56ff895612640e280410096055ab7dd3e302553e86b7d8f75047a3e82584cc3d186658bc58456fd862e5b0c85d56fb848608fc88456f7adee0642b7ccf9122fe092487d56f781ae1972b7ac6b92cbd5bce2c981c6ade3011409556ef801e0044a1955578a2e02c40bb41798b62555a0b7c16f09ae05e22d3c5a70dd55bb628f862d0d961d2ab75c76b0eda1ba49f755e38bc6578ab74c5090a6d5b9e1a096aaadcb14242188536adc71a742078696adc306cc0d8821eadbf16e4b4e56dd86ba)))) (q (q (ReplayFast.packedGroup 6 0x143c25a85bb06fe1b5e36b86f8adbf0df4b6f552b896a54aac0bc8eb11da0092c0ac8ff12020092c09c13b0102055aa30c4bb0a1e0dfc35c9460b0231b6c1999390b01f10eca8055298db61c543229528b01b0a2c1a9580b8dce0aeac04c51506fe5992c03c32d06522a12960d3e905da1ab41be86f925820ee2b51c4472d45601629393b91086600e26d9502b00310fc2a284970936105c27f818aac0f143cb03572583da5c92bffc50d2da95c1636e9704acb71454b2d543b82c250eaa09c4b7282510462758410a9c712e4a714c5b8966316a457c6bb115d5f1e30097c6ae6b08fc9434d979b2a365a214c42b08514dbe283936eac7307c4b9a54f7847a58e21f0c4b129ed044e228811286eb0dd41f0538d82b64e32bf5c52f2fd54ede38593b6acf31694b3c569382725a4a584c09b161145fe020917eae27028411841bd835206f2998c1b526614b4e0db92d2867b04e419e42ed897a0bb2b36c4c92e25067e0cf966ca9f31474a7c5469897e51a2bfec715065a540abf8c4b52fe15b2632296c90eb9573e09195ceaff71c2c199938aaff314d4219885b0cff221c33f57f7834a5b2a19ec19706795fd637486e727de4f243b5531f88a64c7abf9c5030823028c20852c787be4b1a967c3df0a2a4b3abf8cc4709c621eabf7c16703155fb61ef8db0afd711541bc84cf0dc612b2bf4c71529095f9e194893cafcb158c2ad85ed1e2617a2bf1c6b90d6a27f241cc6bb107159262589648afc30f7ca4257dfa73e4d92beec4bd0a364f8ab7fc37b0ad20de42b1843f2dfd43d61bb83790ac6156c262844507a60f5404585e89e7f1acc92d4f159e7e3c540f781f521e95f6e1bb856d0ab6130c36793e2afb34e14399552b8d6654aab7fc65b082945d632d841ca29314043a850f18c8a259279fcf3f22ea079c8a44f1f8a125bfa4eec9dd14013c4e22397cc90c730c478f886321e207c478957d786ee0de426683d8ae4f5c9c8cb57d586725f4e3ad97d1891e05fa181c3030a05437686e827aaf9f1c843a849e7883e57444ecc9e7084610b44ec49e793ce109c4eb57cd86ee0de404484cd07a94566220910f86f60de4ada4f1f98623c7c88781e722b157461bb83792ba15f2e1078e44af93130423957c784b218dabe2c1230a264d8abe1d31728495f064fa89e506fe27fa068c0d107c6105abdfd70f0c6a17f43b3552b8a2254ac23157bd8c7e16e434b42ed8a3611ca175c2ed09c60baa399c73309aa1ceabd2c4c926e54eee9dd94a69ceb04d40be4c2b8a764f1c0c04b0196020ce46154e6b9cea5e9473557bbaf4637e2bdccbd715d60cec5d457b780925ed62c88398af6735fc19d8ce2af6314b429897af80125eb600580da92bf257c4b08570ab3316ac0fc858d2b3139b61188233001639b2bd5c1b7036a0c42af9c09b2be55ea63558570a5ef18342b84dfd80b24bda42fc1ab10bd37e66fc8dfcaf4f157c11a57a5847a3942a66c047299939b62ab81c89caf026c1184e458b1a387e02381c89c23391470882451c3d3916121824f1cd9382e7058e45048e395abd1c5ab03b55e860f98249171d5e7e1278ebc80df01bc3e6c7810f995e7673e8e25047e39c2bcdc58d042a01040e4579984125e0abcbc7bb0f0601bab97c0731cf31e0c3dd4e538abe18da724c7910199380611f972e9bf337e470081f11ca537e60f98df89bfb39246fe81f51cf15e563da87c9268d1dc62be8770af1b17dc1135769af1a5da26fcc1f71bf15e4e2d881da9ccb19145324e4380c607626fdcdfb1cca37f40f38e489bf737ec0f281eb1bf137ee6fd81f11c855e462fa861eaf1f0ccc19d8c64af1b14bc298978d190e0ccc587578d8a5e14c4babc32b065a2c8aba8c52f0a625d44591975718ed5e2e1ff928aaf13017c0ee578780be0762bc2c7cb05295e0e02f97818b560772734d7812f06390c0f98e68af0707b40f28e52af03392473c81e91cc95dfe27984e72ced5df63228b98aef701540375779a60a5d62a91c6df2a455dde1d7844aaeeb12dc6a9577386660cc41968b24aee32c8c1978c76aedf5914059576d8a1a12dcb6a576b8f1a02cabb4c52f0a625d9e63c8b1106723262bb2c0572ea90806100805f2ec716c40ee5761812a089a02ec05d01b55d7e2fc8226aebb19bcbadc59f0b895d6602c9754aeaf0cd464357558b460752ba9c52d0a5e1a0432f57518a6258c2ba7c5f92e515d36332970eae9701642d081d4ae930284330574782b614340b8574590aa56de25895b6a83b1b7c258941cae8701cc3c087d8ae831714b9fc84d0f8d5ca604a9729051d5cf6332865eae7716c496c57398a5a14c4b9bc0a100c6036a16ac4c90a8d0b4e16a848f05a502d601a838525ba02d2b9ac23d2e6700b493157318c02096499e572f81265caa9f8c5fb0b621a0c9f8572d8066498ab95c5f905265ca63e58226ae4b01642d092f785264bdc0ea57238a9a154430f572180e65c6e4098784a50f024c1134db1873a109c2024d9f8ac21b049434d979b3e36642138db09b2b10c46ca4429884a10a46cb4d95885610cc6ca4d9f884610b46cf570f8bf618d2b7bc4c10a3e1b1c9f156ef8b0e163c38355a1896e109c29b5545896e5b32a98c4b70a79524e031876ea90b10ac32294290eb211fc24585372a8a100aa14c8b5116e20b49f0840308fa14da9a6c645269a) (q (ReplayFast.packedGroup 6 0x34aac95c32f18e960f635a83551006213ca8d983d09ae4daaa8dc4812a350f9e1f38736aaff123cabf534988e64d249f44467869e119cc93c31f218d635e28a873709be0fc2b4cd45302e9119ec9399250a2a1ad4c08969931ae12e429c937f10aa215c42c84e321ce4b2c9cf884f0e661bcc247817d08ce29c2c4ec4470d39119e06284b90a722184403835b050a215c9ba817501560fb41f790d921aa119c2358595313a0412c6bd92531ae649cb4c96cb31b94b068588ef503e2420a37cc4bb0a3612f437c92c0b24f649435a8515324e12e429c98d710b20c9c42786f30db2547ac93d92531ae649cc6c592982e6047c9395927ad965a62c6bc6b531ae0d5440198f3890263cac92d925323631d2c92d6992d963302960d2c10f425202b33c5bb0976213c37c848b282955be24096668267047c0ab412f863e4312090c28d06b502be28b815b0db60cccab7966706aa4ebc35886b7025e04cc3ff880110061c4c9dc9375109e1d7c0b981750dee167c09080aeb24711242a540af815e1ddac8fc4b50d72647ab4cd6990dda1b4435a90e6ad335a64566936d1a19648630a8ad0ad331bb43689698b23f056c781591d86560d52c8dc4b92bb5435e1f490d6b233562c6b648a78b76229ac8bc5bd0b762f2ac8ac37f322534ae1ce957c977b2ef42de8d2ab22712d4287845e9a2316f46885911997a194c65658b3906e20f49dc882331661d6ac87c591072124ae4958840b1e30314c78590d850e0d4ac85c71b32130d143b459078dba5a0ac82c2a52d15640e1d1843b303d55be19986db115a0d54240956f100564061a498ffa3fa416c160913cb1fb1ad435c8ddcab0312d4ac058fb8eea1e2ac7cc863171d10de26284370a8563de2de86f0a5871c9c961830f31eb182c1f258f3909e546ac78c2850209602636e9808b1df155432e533f897a4cfac76c4c5074610dc1ea532d86f24cb2c75d7dd2b1e1d4ac69c81531a5599e36d88acab7b10dc1d184c52b7a599aa9ac7890efd1be642788190df254d41dc45418ca610f4afa85410a85120e241881cb1d34f243b358e786fa1ab4bee58e5847a44bac71c5870bcd1efe42f80570f7d638665e828d1739637e143835aa7fb0d549b5880109c64ff2c6ec3331985636e9328310b1b30cbc63758d78a2a60f2c6ac43b253d634e3a8874f0d864a0ac68c08b07b5633e1ef8827108a120c9c958cd821e103c08258cb8aae18bc11c827cb193036c08258c7808e50daabdc5552af51fee3fd93ceb18b156c2b686ceb1871ad435c8de2b18316d40ee58bf8ab6158c2f4588b8aaa622ac5ec5630ada1bac78558bb8ab6158c2f358b9ac42179a8bac56306f215a41bd9174b16f1554b1458b58dba54be25a952eb167137c1f9568b81125a2ac58ce631c660b047465549809e5522c57c6830ecd62b69c09716b157012c0e558a98b1e5f1ac53c04b30d9629608b82beb14715742b58636b14358849ab589f83b2076c03385b4b13b0f2497f8394b137029c11c531f874e4c7ab2ac5592ca94b5696a8502b133180411b5897836206d413c43f9867631ba1fac3f509a60fe2c27d6511a2d2f6e5ed8339066a345a5edcd43067633522a3c33f309e151a453c5bd17b519fe33f88a6a98b0f1ca6258958b2217fc31a58938b26072ac48c63921c5623e3008634b11b1624abd85e8b117157c31a58898c0208e2c43c5570ace1b3ac42d8752d89620e36e86db17716206387870b179161fe2cb82691c3d61f614491dcb0f74394858866f21bd61e624a8502b09b1a94c2658778b1e164423c58758ab2159c31a5873ad122f02c38d4290ebd61be21196e8b0db164c0e6586b81aa0432c34c22d061d619e98183d6a86f165c0e554318db650da3d6c7ad286161961d4841cb0c70d8c86358618e361d42c2fc33f2535617625c85090d7253d2c2dd2a3279d61663148570b0af0ce4a825855864e248ac29c4231ae16146bdb83d6b09f1264a8f40d187460342a7ac42d06fe53d429b584d8b2e1b3a961c52f0e4e4b0c187584b8c361ccac24c05f03c1611e0dd9082ad2f155cb4b58458b720f6a238c4bf08e1610e97f8156b0832284378583f8d666062bb9c5bb2afd5d5e197832b19b52d16bb99757168960f61aa936b1002138c9cf944eaccf131421b93a295db1b64b33435986660d642408aec915b0ccc9b584e3275d0d6636d833306b21ec43ff84e3115960ee35a98398c2a1ccac1bc5cf0bb24fbac1ac6dd0db633b2c19c6b50d7235f2c18c2370aae0732785c37908aa12b277dcf0b0b823beac17c5090a6960b629784530a3e1c6c935582b817e030401254b38986049ca5946d7896a1b5a82bd1f920ae0b1491a51e58752112a8e9c213078e01428d6c499095649ca8d2c4930942055a882d105234a092c11e91aca34b47941229188a30b4614126823f234946168e98247230960a62ab855f0bd9047609b811cb04f04ec0355825ade6071c2cb874ab0473ce491b81f52279608636d9460a8f7125ca3d57e5874e01aabebc0892fca5f5ac0fc3db07aa60762c58398b03713340ab808d05c9510625a9440918b22c43fa82ee902f1134287881c8c27235446b802480f32314461802480ef205c1dc400180ee000403c4381885e184c1c083f08de31bc423f86f8a7231b6c28a86b5272159ee36d942b8c8a1d7ca15967ab033) (ReplayFast.packedGroup 6 0x1c54677496faaaa28ea471c5b90cf5200e2de94988f3302bc64846f98a1a5c12320c71b2dda136a26ed3e908f212fc97544dbafea1da226cc4330862353a268c7f505e1113e2138d70877710b46444373815e297a0d7c0af08ce506c54d4133a106079484740af92de02bc2dd81af02b665dc25d846706e604cc28e84c90a8a107c21f83bb0666200a1ddd36d02b63404683991f0a2e0e7437c8d0e815f06bccbb896f0976119c9b683730266506c67d8d191302260c0574133a6da021c0ad83bb26d60d54096848f100a4f8444099813316130c09983a087774db40ad833331ba143444095cd323e215442b8861023e343c9659375100e130c1ad81572a96113a1d0d3af32820d521cfc04b02550dcecbb81af08ce5e940438373035e4db40ad86ed26d60d540968801100a4dd49f08881330233e4261851732510dcebd2871b064e63643b495cd023e5572159ce410a0506becbb81e312de12ec233999123de663c3cc8a690a3a13242a298f1083e10fc54281350dba505444787e905ae0acc0d78abb155e0e74c0241af826a1b74a0a888f0fd20b6c0d788971036224441093b90b7612ec1dd8cef300a1d7c26a84df0e260dcc1c0c3a1073e0e04ca943bb8b7612ec29488e31a562b1426e84db09a21364c6783bb070219042d188652ec92a165428a772b1629e23ccd98f010e12ec1d7852915a22b7428e84c90db60ccc2a28a7f087e04d455f839d300a1e643ff888f05b6310437b81cf0d5a16e4a208ac906a65f741429408b31f5e9453453f7886612ec28f93f6b007093c85547ef8866663a3f6c4330a791e6636d87ef0fda1e644599802b323119ccc891efb2ee25bc04384bb1dea64f48f783b7278254c2c27d84f1a856646a0d8a68b31f2154a9851ef86aa47bc401598d8ffa1f1ac68c11f27b155fe1998354aadf11cca6a93e8a4db0e74a988855104e5502695c4bb0a522a146958ac490070d549b5957f100533be36d926c92e3012c0e2496f88ce634428e97a5257e6634cc7936d19de25c44b7956eb31f4db467a598db1a2119c28e92bf14c155beab780aeb3174db468b59838112178cb7084cd0112190c154968b2d7e025c99659399dea420c0f3908eb1a36344ca59938a7af4f5ccc15989820a043c21d80dab303647c6845939b1a229a2c78c33314e16346cc098d1110221549658861100e215c9ba850d0dda64e40ad84cd011249cc09698f0b30b04d41978182b307111cb2085e30552043cbdb869caab313340949558b1a3646c52d53d7888e114c29784cd0112190cc6895e332b64f5cc1680dab303660464d5481a9024fa2cc0ca6111022154965928518cd36f628b8dbcb2d7041408780c5083e1012ca0c80126ea51bac8ec32b02c22274c8e5845913a0d52c04d3c725095f661978c62aeaf0cccbab4359851a16f41ac51ef900a135cab9467da3de19f2a0dc51d28355a8e0f59764a7cb4b2c9ce464385525a8a228c1b7036a0c22227c28527c90e0ea928405089e11441c083b90c86190406380c90705560608f80ab2e8d512e276876888cf119ccb547738e1e1444ae446d790ae4dd4ab3446788ce322cca08467330a660c35984b50dae5f64c0c980919cd1b5e35984c90a2a1114044877319ce1854a25947b308a1b5aa25c4b50d66512a36bd47b0dae0f523b9c089088a12d422684c90a5204d436e87730de616e4ac057d9b30612d4359998508ce6602a25c11f2fb2512acc1c4673306323acc3d8f711224e7cc1d5985b2866502cc1d6cb3281660628a8d5719ba65ee30a9906ab035604447837d10860e6c1ea5973a9660092a54c5bd0dba52a2ca0c4670dda6504cb9997b1ac6185435a90e3310a439acbdc467097264c442b939f32f665fe25c993110b265f636e884f284d65eec1d8cdeb2f316442c793e2b2e76504cb9596d823e559aca0d96d08ce650464853e782b6223c44892cb26ea4f9c0be594188ce12e4c98885510ae21649659375109e65dc043851902b61ad40ba951b188202ac0be994119bd65de37682e4b2eb1ad4620554b818a552acb6c46732da12e4c988859109e12e435a8c4114e565ce2338c9287070e0c3bb59718c7e5492cb7c51932dd634625384990bc66342cb7c61b329a514c39b596d88ce2a62cb5c467192d65a614e8c18b2cf16ec2e08bd2b2cb1bcccb1c6dd18c965060628107020a1a4415299411831264e4c9842713316576cae8898b2b7021ccad5961a8a21704c20595f885a354acaed3e13275656e154810eb2b312d4450c5110d66310445093ceb2af111c1ea555589765552caac6b31881654e4329754b2a313b418947b1826a1ec2ca7d36d18e9653628b80b102e9652e9b68c6eb293156c01255d3896a574aca3cac9051a290aca2c12d26d5650e26499228daf0df436b59418c3602c47b553fd8c2a4ff2c9fc6170e6564f61978a5ab1cf16f4860473187e2639c3985559871a4bfcb5896db00a115062a08653087a13ac2768415094e1d9aa92c4212ab10fce1ef952507e564ee25c9930b1e305d40be835b015663c2abec5c10de1366625d85bb073a1134abe4bd997b236642e08be897b316f42dd8bd8b273047cae65937888a18f2c9ac211260d649604b810e88cf119cc925933869e649a233c467307a0cbc63459318a1614e2c97c50b2bff12e4aff592d909e1bc2695c6dd026a))) (q (ReplayFast.packedGroup 6 0x626aa08d46d28d5503628f9590901700d440554098a165fea9ebc4b52c1d4ed6265953ea76712ccac6489b8966226a9ccc45127694a9e0d692a6a67f142cc2d9930a5bf05849dc92cb0e2a5f5295fc6bb1a7133be09a8ceea3df0cbc1998d0e9baf375ca868d04a35b0cbc6394d4faa1a353a0c0c1810306138c2444f1fa6d60d5427195c910011d7696593b90eba1d7c27197d091470ccc3ff880511464ee49f09627091139d62df97f89b1b09fcc4982789af309347bb4d618d7664fa41cc50b096220e26a7c8550a7534ae2c786d499ef1c2c39b444f88b2115c15d4097812e113c6ab40978866025a677c6df2529339e9b88cf695a316b437540d1887603423eec7dd05252a16285945093a71154add49cf8f725cb24e0c5af0cb926ee2dd867a936f441c8a782471f05232e2859364912f0cacc1e486586565f62415c70f0c2e1cda40dc61724551eb641392cb09c6137caa146af8d5e21aa3ccc5710e525042389c5e325ad1c4622095b48c8703e407b869c89431d443a7862d0da5123635c9473288a1bc2233c50d0dae14da227c433089d0e0e28695768703134445840af8a1a55d4ba340978856354202dc0af08ce190c02d84bb012e358c28e84c92f4a506c2a28d6b1aca107c21f86db1abe0e7432297732a25025e02d8097015e119c1c0851d09925e94a0d8545306a107c21f94611afe64646bc43818c86025c0578a9919ca35dc36e848c85b71ae4c0c405b815e119c02d851d10c906be250813b2819025e32180af08ce147c26188cb012e358c66f97a5283618f46b58d65083e10fc19d96671abe20ac459839d2d91025e46584bb08ce02bc04b87992f4a18f4c1a841f087e06bc28b997703c62a144478891112e213c3f493b91042206c1c187ad2b1626dc67089bb026a0cec9d9980505b61d7c26f87130e220e023d6c7ad19cd0e0e41398350976274c4e78d8d1aea27042dd839d07be0e0a542d7a5306a2a14a0a815b09760ebc6738d71026a310419d839d2bd21ab4c028d252fba4cfc3ce8721009a047c4c18ad0950b60d4a0a8d8c938314a467694351ae91e663218798812f190c46584bb075e119c05784c30a3e506c54c8ce502b604d436e80971b0e0cecaf48d230e422704447879d18821ab49f193e9009a55c408f89830ea5270625d8a84812f02bc321846728362a640ad8ce51382270c46584bb075e130c28f86ed0e36025cac891ad28921ab408f87511882223c44887e926ea50944c18d2295a3147cc7541af815e06bc550958b1529260e18c896faaae306204bc71b0986147c04b48cb88ce02bc28f805b10cb4afc6444643815e190c4328cdf2a8e3582432c6430a66016c057886491934abc9374865b0ba323a321c53300b60ebc25c80af08ce147c43289b51366337c36e8a930a1a14e4a1086431aca0aa456897ff1ad52196299805b097202bc21685090a6e215c42c9375109e23244658467015e60d426184b910c9232e25c8aa12daa29ca464c4b90a1214cc02d842d0a6e02bc42c884f1192324c2dd99630ded232623380af0a66016c25c8509085a14dc42c88c90e36147c3218087109e215c9ba8855104e130c1d782a92b2243643568441188233844b6896b073a0f7cabc958132d5232638d884f0986147c1d784b914e6310435695908c872164427885726ea130c25c86430d5a4fa408f956712de29ca321d57d18822ea21b9c5c10ded025e9cc959080b702bc6488373015e12e467788c900b612e40578509012e14e442b88590b92213ca3986432ffe338a04bc5090dda05ec02d8097015e60d425c8a9b086214dc42c884f1a55190ec1a94411afd025e2668089088e0b9432185e32bc6656c04b92df01b5016e25c80af00b623264c18d6a80b702bcc1a84cd0972119c2848d4f32ee078c02d853910ae21649ba884f10cb50bc28f8e7480b71424c1a84b9153610c429b885510b21fa49dc884f154229cc46588c9026a0cec9d98c41300a0b6c3af87130e221adc02d97550b4621926a7c4670a3e556404494b332ee0aa4cc14cef815e357436d80af1a9e12e42338cef0db6353c28484b90a3e130c548853910ae21649ba884f0de61ab473ad96d27d1346608f957686e70dcc3cc448d896a048cb054373815e0dcc0448c8886e70dcc2464cfb8972141c35c961d31ed12360578c8a86e712e4057850919f665dc1b9848d1e3e056c29c885510ae4b2c9ba8d19023e5d1c05580b118320a740878105083e031473a91ee9a33142425c853910b2213c05786ed3036346436e9441191d3c7e0578a9b08623c7c08f94e3152d47bea718ce29e3f12e428484310a6e216442780af0dda606c68c86dd1a57510454b4d1990b2213c42b85c919c61ae4c8996df0de1123666e8d571aa61b7435c8f1e86e702bc67d99770a1212e42338d191a56047c1b9815b0a72215442b92cb104e4dd4ba380ab0162306414e810f020a10ec062817d091a04d467083df32d534ae233851f0986142425c80af27d21ab429c8859109e659268cc4c30a3e142425c8cdd1aae1b7426c8f1f0a6e1ab442b93e926ea65b45484cfb8a1212e4057846702f665dc15493d7136226b466e86dd15a233be6a9960b02462a42568c71b0a3e130cac886ad2d5e107caff4a85a5964ee4c0281850ebe0e6c1ce80c50c7e106c6b7498399be5ffc54949818b82) (q (ReplayFast.packedGroup 6 0x30405f932d305650bc08f82dd29520fcc5788b17112a64dc6528cad07be0fdc2028615018a520c65e4171834202245f880ab296660aca17811f07e62bc406080bf265a0b7458b8895034264dc04482a102e233e46dd81350d6a14649f38c4082e3056c04481a1054252a4a17811f015664dc28b81710f421e8c4278823195a0684c9b80ab01120a84a548d030dba1334852837d2d6e0f62681c089099a340c1ef90a507ee0df4cab92a0912b12e4c46815b11296236c468a5b0a12022426686dd31ee111c1ed85b92e0712e4b81588d957263c453b4b1795e20fcc04481a1054252cc5f8982b29521334a1780c1017e4cb416e811f015664dc20f810d07b60f5403192b1162e12e40578a650846298ac35cab908462b0aa76c15b29da5d1a58bccc1173a16e458b8a7d02b6146435a8177325a1e8258bd8cb062a1ad48b38f3103d6471a578c3f30112068415094b317e260aca5484cd018202fc99682dd015664dc22997bb15e22c6c58b842316292bc604494a9099a2bc422383db0b722c6c59084b90a1614dc42c884f0d6a1bc2a54c43b30d52bc65788b6d96c22dec5bf991315e92bc637a85090a1a142c55c46f595e22bbc5948b670dea2d8a578d4a9311a0f7c5958b6d15e21bd636e86b50b7a1bd2a54c4b9166a2e14a548afab11b12e4b74885710b2208442783f70c2a65d459843f3899a02240d094b317e260ac06080bf265a0b74c6c82a107e5429e286974720f34dd442b853a9a0b303c5f58bf51812300c28a961a87e7068416e942f023e02ac2298089099a5eec58f8d052f26018cc4f81db31aa139c29585ab2af64f8c6fc837d07e5341609d942f023e02ac04484cd2fca031407180d507aa18f41be83f3311a33f46898d05084641e485381f11de1623609a988c87e7303c5f58bf51492300c28a842307e6559ac46ccbf14da056ca769566af7714c4069942bb13e609a8c7d7bb313d2fc60d0808929660a842669905020a043c062841f088a2fc416e988d31d60c541ae96ab285664a47218b1f05ba02240d082a1021e111408280c5320a463c08f942f3312028413e988b26ae218c5d0592985ba1334a1b930308ee047c8c78b1ea8571334a5982dd31d60c54062970928556466c4d827cb1d73634050932d31b20a0c30086350716622c9ab83d8b1b34c0c0e5858d07b15c26c6c98eb2e1232f46608b9d194a644e35a9986ae135c24c7bc4b931e22ae456d8a4b295352a4b7458f18dba633ac75cc6f2e12296ac6cc12d026a055c08f8c6f08ce296ac46c089099a0e348f9812908ee6234b4e570982b612e42869708b19f1ad4c9744678972119ac65cc7f2d123302a78c4b929e1463e6398c8319920cd48c74c07a31e34fc547850b180d463e3878161030a1eac9ba87f505de4474ab3918ea8572c34615c6dd16362c84aa38b0e980f056c6154bf181120684150810f0876111420f8105320a1334a34851f2ab20c6c06294b308a60b740e5828304f22d6c050833d2846009409d806331362e4c5d0988331962bd46038be718022fc419d942ab1972b94c50c4b9026a6284a788a4cb14312e419d97ff1482291ca158a3eb13737ecc508862b123022426683d507b2111c07185e90b56609ab0dc3df08461854b0d853ab0b72e741438c20b08715dc1da8001306b5c6c1c2581bb12609fc0e25819afea0d9490657fbaff6433ac09c14b327160060cb81390dc64fcabfdd08f059e42eabfcc1b13292072abfad1d122de07b40f581e5246e3ce489e97d980825f562c681caafa3012cc6557c988b2114c09554f38e9253cabb9c2dd03b15d5ebab91e10cda476ababc6710cde493abaac4c30252610ab82c6a505715bb609c9281031604340b19442830b058409a83350309516628f96ed28b21d2ab6fc0552d9300a4039564d8aea16841db86730b89524e2bb885f070a20343e050e1ac86012cc4981cb04fe155c6bcc0a104711dbe8708d78827f1dbca49813f0325550e6108c252a862bfab13c609046d587e0dd9072ac3b113c745560f900e0d52203c8272772101ab05c6532aa1581e36a97c90d9d578e12d81c4a05f07ccb964f59812202da7abcf59205e3d5c01c8f7aa05f00c401a902ea1c3578c87082491f81578e127824b1f4535e68948d7921c1572638d93d48a7b18241194403910a222c41393e10a7614f4269847d0805558629285092ac156ee28f871b0e95564622984570da954460cc813929b25642204c34f00b5101e204840709165442a22c0d7288a067427584ef082e56d6254818aab5b161c2f65591827206640c8558d8e4e1d9aac5c7010b1255ec2f65581801a002c17c825b046e159c15f480b8afa0fbc4055579876a0e12abbc3010cc155d612f986c80cb07ec0ec406180c201940a784aca88f0cc4a2393b6aae31124a7d554b8c024cf2aa3c4b92c99550e25c9543184e64ec35a8859109e310460a5543949e550c25c892318525ffc60a53c7aa7a4f1cc9d5543aa862bfc527850d2a8e305c19f8c152be230a2aa3c4b92b5a3052aa1c33d0682305c60a8c29149e1434444553f8a1a14e260ecc1d0c2a1994397989083030ccc0c05513868a52d2a51c1610e2a528c29e4181a7724b2c0c0546b8a1614eaa24c50b10552d16bab8b44a88b0674c00441189fe1042a20c4b12c3d50d62599606a85f1334c09460b8c16) (ReplayFast.packedGroup 6 0x23fc38480ab020a03140be8bf512f105f6286852302b614ec42a8857259605f4243848f026a20745da8ce707be2eba2cdc08903420a840b884110b4e1334c81855702ae04ac00d83e511fa5f5c2eb80af0a5e1b5c2aa801503ba045422c855924ca047c2998b6f0a421b44281859b0e4e438c396841f077a1d845fa84672ff62ed25facafb15ee18545774b6f8636508c86e46d78aaa13340ab812b002a077408a84590a1a047c299860f0c665ed4c49862f313614841eb8503083e1c244bc86d70a7525e657d92972a562bca2ebc11505425a14b55818b12f20d7487080e330a102be208855503420224266815702e204ac00a81dd003614342d382a1023e175c25c87ad123e02ba3d6cb6f10c64c0c1eb841f088e340c2de87ac96df620c579960d15dd1eb6a718b728baf10442aa81a1011213340ab8171025600540ee81150a1a169c2ac92650542640c08f85d7018a0434a418105083e02ac8538b8b16ca2dbc94b8b8307be218c6829485161209c438483108baf143404484cd320606840ab811f0bae2fd40ad80ab021e107c29d88552596375c3d6817d090e04d4ab08cfc92f3045400d82a12d0a5aac0c5835d21c208e4071986704f5175e2668b6516de4a5c5ba83df0846218cadb98d910aa0e6cac445a7834202242668157082215642ab8555054205c4c8197d711fa16342eb85870b12162c09580150036116408a81dd07ca25e42d383c1021a26545f2872c9a0b2e2c5a08b6516de0f7cbf44d03ae06538cb004bf9949a2b3c67d8ae097eb02bc24094ec8e5b04341f285330a42140c39696e701b52c5e2158aae932b0cf406d46f58dea14344ca8de51b6a372cb0d8de08b4f13340ab811508b216e41ea841f095a169c5f29939162d2fc6284970297cb0c6c3a64b1788b212b436c85330a4225d43b096910a1a5c0c58b49798a5e37ec32c89791cfa3b047628ebd0cd62fe24bcc4f309ce0c6c3a9441183420224266815702e20a84b1481cb08220e941ec83d50b7216ac20f8bf117ea58842978dfb149225e4283850917c92fd622c812a97e316ac2dc850d02561164b1085310a5e37ec4bc8b1797f6573c94b4979b1065c0a208c1a10396022415084cd02ae05c4c81812b002a006c208831b06ba5a444bc8af181b6520a3f5c1350fd5262635d914c92f3068404482a102e2077426681572c52047c2f4886307ae107c47f891f81566622485cc0917d62fd4bf08c1091ff25d429989788823068404484cd02ae05c4095801503ba045c08a84590036072c15096293206047cbeb88fd11fe02ac208827b123e205494186310bd2626c1eb83d9083e038c25384a30316242a48fc1a103960224266815702e204ac08b86d12c2d10460d08089054213340ab81712c5204ac00d8459022a045c47f801503ba072cc8197d70a6623f4132891f088e520cc0f84a31312148420849958a1a12c4adb80af10ae2d045c4939f2b61104634c860708221e6411c49898d32181c33194230471247e13280ab0342022415084cd02ae05c4b14811f2fae14cc47e85e910c60f5c1ec841f01c6129c251818b123e25d44bccd050deb143437a815b2bc125d651b98f71491247e40a890b0da61d32485c5670d560f9435685030a0a242c48f936f17f5247e25c95ff0dba02bc573490b946e2924c5a8a4291ff072c0d08089054213340b899032fae23f4c8282831b1a17a430083d907ca15c431a84a709461c7435587430a0523f60b881a1011213342ae8565001e008416e839911de04ac0ab48ef81121334254969d32ae17a246ec6dd2a8d05c648f82a10342242ca4180c5320a02ac223808902e20b744ba88dd11fa0c5418d88ef12ce593c4c448fd8ade06d40d8855d036e09ec31886cf1d3123be36e8315063623f4477954711fd23f60d881b32d0e64e448648dd930a23f446e815b026a1434aec817c92eb256c06b82a1067a15bc2b581b5036215942ae8b1704f618c436789750dba2bc44ca4975931225d44bc86b50846486a58bc33d0ad6159418d835d04ee5a4c34c85010cc659a436c8b17132b26544cc89a70846633a58bc56f0ad615942ae8af1aa8e257a48fc1a102e264dc4a9490b81120a840b882dd034264dc48581b1036615942ae89130bd2218a485c171036206cc2b2855d036e068404482a1099a0b742f494af10c62444485891d121e245c21286dd0a1257fc35686b5123e0c6c74c417182e2225616e97d687e739e40de417183420224a598453054213345f880ab018202fcc15932d285e04ec08f82dd31b205c418d94690a3e624495897bb15e218c444a83f32fca626c0628ae5172628d409a94ec87e7627c0ed856107e5225615080bf099a02240d0942f018204ec16e98d90636147ca34989125622bc4318993708a622545ce83c7313637e4c4f4af184f61d4c94c871f0471225609d80892966114c26683db26ae1584b1083f385763a020b8c089034252cc5f8982b05ba50bc08f80c1017e4cb4055993707e62bc458b889514d2068404494b317e202ac06080bf265a60aca17811f05ba0fcc5788b17112a64dc0b884058a2e14646dd4171834202245f880ab296660aca17811f15e2056c0bb879d0f46209c41181a1011264dc5f880ab2966030405f932d305650bc08f8b1705ba0fcc578889502e211f466081a105420224a598bf10156))))) (q (q (q (ReplayFast.packedGroup 6 0x32fcc7e872c8daf08bc1828b0907ca1b5c273852110c65884b8b46d7abf2140c3688e808b4f002400a812b285d166e028831505ba5f5c47e81710342022415084cd0b4e1b5ca178157026e0aec2ac85610ace23bc981839904f2002c2cd46d781120684150817111fa0b74beb85a7021e10ec082990500a20cf4266811724ca15642b085e92c520f641d397ad0255169e06093290de90616212967a80a30684150817105ba23f4beb80510dea030408f80af0156169cb318185194a1b5c65f41858342598c0578171030a36e467c8ab316c234bc3f88db2830b0684028817111fa0b74beb86f5023e022405780ab0b4e13343d681848deb0224266942f02ae04dcc1546d7899a02240d0942d02725b9c09595fd002a0454208818b01c632cc28786b92cbe16e4c338c30830b598c06082a1030a1bd4b55835d0fd657f4b06873b1a690616b3180c105425b9c401831b260e09dc36b850f10724474c7e8761030a16e4c4e48399e5246f40f8911e90071fac39d8cd52c1234d239dcf33239247dc0f882b10e751fae88e91f68ec363f43b046d78dae2dc23b0c50f2c1a061436e8d108deb1d8437a95fd2c1a342469a95ef1bbd1bd66898d3f1be21fac56946d79a12376c6ee96891a69169e26681a105ba59845fb8be7180629145e0850f024651cc0ae92aa80a30b7405782a103420224082810f018a1114028831b0b4e1bd40d082a100a20c6c1b6808903420a8416e9905020a014436b831b0b4e0d3236bc31b099a1c6cc5690e11c8651ec36b47ad856e4f7408c81568ec32cbc5be8b6116e22e0436f960c8e77344c53e87e71a111b5e1ec930310c5169e15081a101120414870942c80a302240d082a1021e111408280c5320a0b74beb80af11fa13342d3942d285e51ec0ab81370dea0144c6c800b3311014602881d910c501461e386d700a2571c13e46f595ea1bd460145a781120684150810f088a0414c8282dd2fae02bc47e8171099a047c0a185a701a6033c20890e106ba5aacb49804b09f61cecc8c8bf717662f9cb048c028e771b4413182390cc2155c2af85e910c6300460198fd2589169e08f808903420a840878445083e041406280af0b4e02240d082a1021e1114c8282dd015e2db404481a10542043c2229905020a0b7420f80c5099a5c22208c1dd316e1042396ce971e62471c0fb81eb2446459cb1081dc8deb2eccb438bc08daf622c9ab45a796fa37bc6898d3f066a301a0c2c4b508c6314c41d86dd114a34549e78cd4815f0b7447e81710342022415097d7015e04b409c8137027660ac2eb818514da2c7c087841f020a03140be41858972068404482a102e223f4beb80af027604dcc1585d7021e10ec20f8105018a641409c812d0b4e14dc42a885710b24b2c2e4884f0dae51cc25c8185145a285c4018a1c830b03140d08a6b14b612e436e818510066284a118a388daf12e436b94f11592290c4018a7a8daf2bcc596880316e5175e28385090a1a2ac22d3c4b90542043c20f853710b2213c2d385d7166a2bec4018b848baf043c20f84b90a6e21644278855104e175c37a88030b7a2cac59686d716511bd625c853710ae4e7c5798bf50d661cea2ebcb7332aa2cc22d3c859109e12e41508105018a53c42d385d714fe655456445d790b2213c2d38855104e0a842eb8a3714f229dc53d85bd0daf0f7c35994fd32d5175e42c884f0dba200cae98a428b4f2b6c5258803150505f60ad94ef0a7502be0b881a101120a842668157015e002400580c100960134c828105021e107c21d841102fa0a0c13e899506360d7404484cd0342055c08f82390cc2155c2af86090bd21dac43185d712e905f62668089034202bc004815705420304c82804b001605f49ab855f31160c6c2cd827882fb022426681a102ae02bc02683d9094e0024208804b0542218c0b8811f01826414087841f087605f400585a7062a0c6ccc493f30baf175cc408c0f17da2ff4b1f960c8baf143448594e309722ffc4998bfc8b4f022426681a102ae02bc004804b0542030400582790c02166e0d0808933120cf411c4411a63607742d583d882fb05f4431989b0b0e4d5c274845709f2622c369831b0e9d05f65248a371486582451f40af82e2022415084cd0822169c057817d0c665ed4c49862f07ae0f6420f849d2636626c4ba4401814236320bec0af0b4e10442ab85550342022415084cd02e2640c0ab811f2fae23f409580150036116408a85d703ba0f9457882a10b3605f43ab86d70dea1cb42008a3719f629ea396ca29144a143c3d646f588622c5a200c40129c62ac2200c33b026a1b6c25c87570a125ba468188550b7a4ee4c028a41314210043af46d795022adc5608a2f06761b7c28483df08621914c38417d8b3614cc0be872f0a422fe429785030e121c9c36b9649145229ecb448a888daf20e4565417d8dae2b840be8ade8daf166c5fc817d30d663dc541459b95b229fc55a9609159105f65f2943716dd02be04481a102e223f4beb84cd02ae10442ab85a70256175c150990300360f942aa801503ba045422c811f0a6602bc29786d7313a05f4431943726062f941eb8521083e140c393891f0de905f604481a1054205c420885a7099a640c2ab81570256006c1f288fd2fae175c057852f0dae045422c811f0a66166ca1b930317ca0f5c290841f0a06) (ReplayFast.packedGroup 6 0x78c3e08eeb048260149668edb1fbf41bc0fd90869db7082c84147c18afa1f04bfd87c6841b078c8098eeb048e0904c028edb1fbe08340798f5c9fbf3d8c06e8fde9db73bb476480e11db5404e2d083b5005e15f4a49885f0c325d02775d881212e15f4c02906d0c1e08ecbfe90130422082c1098eeb2d3a424484c98672d324cac8425013a13a07140e3800d009615648499012a65721bc809804730d500e601c932ab1036014836949b809e08eca4d586b901a61aa849c2c50576424ac35c02f076a0e1c22d812b00364d62c33c23b300a41b4307969d2d32011c8489633213a15ecc33881110e64212c34c58d2b4942160f181fb0426421484c85a1076a19d42e25867805608ecc02906d0c1e5a74b4c80472c6642742bd932b076a084c84c5851842208ecc0fc041038953de2d0805929ed503e101940eb00b091484f57fd847646e42cb95a52ffa082cb4e57fd84165a62bfdc80d109a0e1430c85c4afcb117486a53558d1e4d52bf0c5a129ed5f5e84f824321055eee2538706af5b1c1c37082baae2f08ecb8b57918ace1b52bb0c59716615c5e10596f2ae171d14c43863aae13082c96b56e98476012c10581c49ec35ba47b0823d1eb95ba6124823f20d95ade2b3863aad3b5a74126824721215a7684d823f21555a667b18f6b04823d82b43c1a300b54a564039418890f4b5c23b4485890e121494a448991621eac38a848927395a162c283872b2f565c0de567bacf650d2aa0c31b2ced540ea6f84ac9d2f3a5cadb4ee9899e51d26d8c6e31dd1134e25c842709a636c4413882d10aa22d429b84d52a05134e25c86db09be134cb0944918a4655045768490acf720dc4139524acc31b8ca8f4825904a1cdab2fc1670a0517962f29578ac931b8ca90563f8a3e140aa04c15b2811514ea298882ac774b2cac3560d8f3a4dd49dc88570eb611fc29c560982ce580609c8195031957f609c81952fdd57e6b4c9364abdf048ca20430f86120c3c0b49338abc318141f255d9868e42f2ad7c481326156262aa85a50daa1c1aabcc4cb07b555ce207865eaa57165cc55544b8dc6512c95e55118aee55e2485c5a30bf2242aa87d3050f924b342a88874a9fb08642f554f783aa5cfc2e15007a00e40041da8ee09da700bc7694d2f8c6234baa77c343296953b62c38634a9471b6ca5154eb889e49943548502a9b358dc13c8c18a9535fac4ea54a38d7254baa45c32f0656335a95fd2bf1a91515622b82be87730fc433383b8a87b04e40c547f78e1e1ad415886dd0fee135ca279455113e1204a7247f78dba0bbca1e98f30fed522635d8e989b6b1aec6da4b75a9122e2435d8b74a9131ad435c8b76a90b21945868329161d520e409878500e151fe96e80baa8d31aec6075445a88a41ba87cc24721f1511684882431ec5508ec198d8f0d7635ea6f0d8c31bea1aec6f053e78d6a1ae465c49c198f22c4419a8c6485d30ba41678c628c0712b430189c0a4eb04e41a241af826e06ba610cc2105ab0b54527819915fe0694a454c238666056c38593af091e4daa16ad94305a93076062951085ab308c16a851d183a309a913d22724ea48543339216a44f48649108673244d44a607b80e1031543f687e963b29ee460287ed10b2252090487e53e582b651fc9b092c49e631a247985377841e24b29b3c33f12454d36012931930d14ca622385df30ce218a98dc07b0112051cac252ff82b6311c962848127ca1e72962c51329114a860ca8c44a52314349b1521b82a605142564b3184162cc28bfc26722fd47d62bf824f2e59471e41393b92726122c3ac4c558c36185462a5167886214ea896c11f26ed00fe01f812aa2334e3cb2d50e1a5465ba2853c715066e231615888c5294d3a8e751989f22dd42963879290a1030d741b291d0a0a311fcab950478dbe0cc41d0502b80d20772798d37d0e46553a3fdc70f0ff53a6638782b10ff53a5e20388549d0312e4a7597fc91471ffc451889d277211fca874dd7a6ce529a6e5d22b225e09148ce4db3a9464b7c42a4d2f8e420c643a84d11a7c22202682d2ff2add340e21196e92ac2215267ec2910fb21dd4bac4cfb8dc61db2673d87708f24fa425f952c98a7115422b84f709f24bda603c5f72ec12fe61f483b3070920263e4880897eb13242a54be78bde1624a5d86a50bd2588425f86d297cb08ec31b4b6f8cd20ffc21a4b6d85820b148404b3184ce071a595c093162f17dc1144af1a636077403384ac95630f344774a7fa9b20d2a520ca41205644b416291189483290482382c320a1290616382c123e92656335979092f319a4bc84975805e0fcc039491f8f8e1f44485c1d5000a089a47fc19d2cc523f632994332b5d02be15581a1015e51f2477c58b0bd920e60d182d481031334996802501020f52401c33b26991fc61a089228fd7035c22096ec8ec3058c0c5473b834a0b52396c43f28891bee09d819501a6062a37ad0cf2e1642ea36bc245265d169e0f381f122b9166e81082c1217510468979053058247da200cf33076a484a0b8c5890df61b3a06dc66f0cea4972028c08903420a840b882dd00a20cf418a80db020a10042d399888803002c20040db80a20684150831506da598c2cd833d05ba5f5c05788fd02e2022426680c1017e1bd4c81812b0b4e050c20880db08b20454a418b9d0dae0c4427987210da2)) (q (ReplayFast.packedGroup 6 0x5b44a588bd02c20cac0088023003e006403c8519090a6514bf544858e1e0584292898f090a0f7c4bb48bd8e6a4ea40b640318e1e1464af293db0e6e00c404988b5816e4bb4bc644898e6a05b4244897f26da236239ac489129622f439a881d116a28244bf967111b1233e35d93a6916b207409c80110046007c00c8199274a23cc47288db11c201e422192bd29f64edc46988cf09de107c45a83df073a062c41694c691e720740cc93a511e614940ae88f911f60f7c28b980506ee283463893a7276e1ab445897dd102e27e247dd32b13dd23e6c028a0e91e71c543878a14917b0cb4194881d131d1cd63328489129615a42b1881d0cb21cd4504897f294e22e4403948f05c6245239ac81d03324e940088023003e006439a898f131601e428c988112ed1cd60cc93a505ce20741a788bd142a2394387815d0a3223cc08f93db11f21cd2479d3a5142a0ddc17688f313fd23e69ba87a7100222ac1ab866b0e6d22f60cc82e7103a0d3c3228735868e432a0b6c489069e0b9c4a5801106f61154011801f0ac6006447c852b302e0ca499588fb0e6a14740b690991dd61c6c4f389048e6b122439a88bc93cf0d24322923a8e6b006400f80110046605447c981706521cd447b815d11e71444a44473586ee5f7445e86ad02ba146474c448992961cd4479837709122404b7b88f724de21549dc89e69b670c9c9e149e7869e0b9c0088023003e0064a8995b1120912264a5873511e60d3c173848927821b8cbf5812d273a4b2c42a926f13ce642cc7549e78a1a62da244c32b12961cd44798db32b5210ac4f3850709114f0619593c331a923ce285991d27820044011801f003223cc4828855277256c6a539816a7835fac09680110046007c00c95b1302e0ca49e088f38a16568429d95d711e556c619593688e6b207439a52958846558442a946a8e6b252c94a850b0e1e14c426781391e1663bc42a885727724dd49cf98c30e6a529c35698d12b6227fac68c37708ee634447258ef899e142cad0853102723c2c36c870f0a76107cc77832d275d63bebe689e4a52b4a5450a898b294e22dc9f098eb0a1a141cc5b58eb929656844f1853b2baf107cbe65295899e14c409c8f0b0db20ddcb7b9295131e25ec38a832d2bae49ba94ad29527f2635294ad26f252a218240ec1392fd512261bb89f92dee2832221c4432ba112161968489090a2072c6cc4472ba1579eaf390deb1ab0ddc4ff96f71429632e9ba880106a9630e36c898f065a1d6ac5bc3770022008c00f80190c265bdc47055b382c256ca4e9c72113a51dceae986b30ee622424e9c53102ce274ac5ac51b2fb562b638d9098b143057428695dd02e5626e29584c71e155f6610a97d8b12713e427984acb0b3139c27496209f4b3e94124824323053e967d2823d1f2945262779148b0635b6cbea56dd84ce46e2b52c51f27c5536e18b83150c71524e31798588ffb14742a147d18ffa1f42764c5f51d914b3e263870698af0e741bf92ce987b096c17c983098530844a1b4c2594c2298c1bf8a6686c70d8cb6e4c17856242ea49cd93108fe536a49bd6a50395231617088c5067a308460b88dd184923160cd8c270fe224dc6148a4f067a524c60b815d0e2a231249bcc21149e309c3d48c2918320cc409c82e328ca4f0c9d689371272315c38a989318793a5e21586451d2d624e8f984c32502059c93986fb28b556e6adc88b6b123062c27f93eaa7670e749d9588daa92087a9ebc6b90dba4f5a003c0070165620621286150e1633dc32291c7113d211e423965aaa5304e41a3818c890754a424188b0b0d712d43599906b0d3211c39b58678c2a4972c02c19d2ae15ff6421883732295fee21f9076ae8317ecc779538ae7f5b6cb19407789660dfc210839d00ed4dbe091936ea6c3056cab3936102fd5c7e258914cae131ae416556f5a51e0c4ab69c6a524c95aa6276860caa231a74acf869aa4ff1fa493f5493866e305a165d47302460b2aa41c02f2a214f362979793313e13e4aa7537985560db2995c1a32ae102be22380ae8b67076cbc985b30ed94ad69bc953ca17f06440c784ab0a0259a284ec1db1c8607642b180092d51426600f802302da274a842c6dd2109425ea4f815d0ff21e9496250938ac217b2842c12321094246b7991b90e99421628996f48a93069c2a4507783462fd2836c3292799404e3dc81bc9fbf147c38d96d29ed30bcc15c4f678bf65c7a775c5030e364ad2417c58b2a5908361068eeb048e0904c02823b105e41cc85f9709214520be8418f691ece20bc96b4f69ab4a4c1c2cc90769db7168476d4f5f8b4207bc76dc5c52e7e4b32764c6690b460ffc06686490ffa1e5a106ceeb048e0904c02823b218e08348418ec91ec661a48544ec984164ddc9838f688f830154017857d0766520c5fc420da18e3bac1238241300a08ec10683b507623b6c3e09307038a010476447c184161f0276dd06f1db63d72778c4c327c53b6e07980fb1de108368638eeb048e0904c02820d1db641bc9838f629db708348638eeb1db6091c11d9307038a45fc0e380091d9215540ee8f5f1dcf07bc809420d9dd66014106802f1fbe41b410b8ee6a0db082c7efc24120de1f061088eec841b3bac1209805041a16847ef820b300a08342d081ff20d508367758241300a1f041068fdf04163b6ec0290828f83) (q (ReplayFast.packedGroup 6 0x2582096c00712ba252c096836f080e100c9d2980512b2258445dc5153101101e0ce8403800e255a1b7c19512ae4e944f993fb12ed04b64ae881d12c9001e4ae8007025a119cb248964825b119c00389491296108c28483df025a24f436f98710c8a057c25b84230a1214dc42a882701925fb20afc9591e26251a096c32726be24f4198819b1289032606295fc818f03142034007929205b44a0895d12e6256420188e9117a4e24371894b2db255b419389610c2a108c28483df06de14ecb0d885510ae21849658821100e04b41f88945117624f401a980d330a49dc06480c702be001a201c9590ad2158c32c896512961914299894b08460ddc1bc840321ca492492980ff01f2112c7ec84cb07de238c1ec497391d205b44ae89ef128227b44b2895d31b227644f889d712e614246a749f1b1b22764a9888552a1a24f24f7c94931b227644a5863f24da63644a34735896e5494413873493db1b8cac649e98a120f7ca1491c70eb2215423f853693c325244efc37f128d277626583d8925f19144ac48d78c8a1b7c3ac446782da2502096c15b02fe04b4bf5416d82da119c4ae48a1a7c25b9244ac4cd06ee0de41e983d5011a62fa233c8a102da2254497846711ae14cc22549018a5e2402497c8a11296235c497842b034243624c7c7152a3124be233895891af255c23388a102da15b42ad88d72cda62d4497898e91af22840b6894b13ba59b4c5a88d713fa057428c966d13fa069471f884713d1277645089dd2cda15a42b685630ab6257a4eec45b0ada05b42ad88a12cda1b344c3c6b3130d263e3668987834a439a482c36306d924063f898ac88cf2304450894b02da261c23389010dba1b6c4c74901929605b478988a1130e14342338947084e12e44b2893d0e2a0cdcb094467834214bc23381390fe2549cb358f0b2fb61b6448295472bd6262a233c1a11e260b9c2b68023057e119cb2882b12c9e42cc48088db86ba248a233c15d09720044011801f0032605c4b9842728ae119c4bd811f0986236a4c3c98712ad276e1a09692930f22844bfc1a5328524be4fc86b3141924164fe88dd12f5236610998aa9143228478988d891b70ddc23984770a3e1ab461c898a91b32364450894b0022008c00f8019120a24bc46d842b00f21b741bb8379099a02241ec88d30b722fc2497c4b902ba515c4a7850d02ba220442b937502e6047c1bb84bf08e611dc28f86ad18722582482c16d114243d44ab48df87be27b246cc8a1128a05b44a588d913f6237c50185071e26282c215853b10c2201ca0c898691f70ca4ad948df82da22847898a0b0cca43d246cc8d911be280a479c51927b61e9c45593ce91bf146ca4848d9897e236450889f1084651ac42b939f1e26596c50548d986ee237c286851f08e64f8c08f86ad27b21e843f1927b130d22860b688fb11422364479851f120a24bc50189e1096e0ddc26188df08e6143408f8c370fd924be0b688fb1142236447989050a3e0ddc261847327c6047c356892f097225fc62086f10b7625ca4bfc0110046007c00c889111321f849f0888124f601e2497c8d911e6147c1bb84c327c61ab4239811f02da23ec45089dd0de225fc44887e124f5241628f8a0b14020ddc26188db08e60574440850d225923ce45088fb11e624144ef8a0113f261744f74905914223ec4fb844b11e605b4c5d894706ee16ec91f894906fe253a479c16d12b90ee621595b710b2206442b88210a0e12dc1ce83df06fe0ee493648d991f622844ac816d1296236450189e1142210acaa28857273e596c4f848d991b205740b698bb1296112c4fb8ead249e27742dd89e313ae1c3c94a48d982da62ec46c892f13b2112c92748a182da23ecc5d894b120a2284173856d0ab623ccc5a86cd13b6237c50889fb02ba144c22689f1108f1c3c29283df108d276e17388f31e7e278c4b9995913b53cfe2dd8fa51e7e253a7d2c2e711e62582450c2e713be282c25d88f3316a283463888a113f127969b68c70920b23ec4ac816d12ba25144f28c5d2d0e24124f2c56911f6158c32c816d3176252c1bb8fa513ca16ec92190cb833a5b2cbe04fa58c8a06748724eeba29e3f5c12191ae9d33257402d88e893cf4e3c67b48fb91f6270e224907691f7251c4a2895711825f9c25b91f091f346748e48241245523ce297851d0e3651e484c48f1896253d245ed6d92aa11cd642a986e89233e9488690ff047e3de2195d5532b0d05b6195894b02da0b841bb89c3117a2734b7b89bf089a12c4283873513625f34789841f136a271c1ef97e92b6e52a44ea885510b204b4a5a871b0fd2209c248896d064e122c93e473586ee22f44e696f711e64b2c9dc88f90e6a23c247cc13912da529ca5448f39386109cba289be91c314043a548bd936a270c466815d117a1c3c4e1847b096e55844d8889f1e26596c4e348bd8846142c38788bd11e204e44b694a9066e585245ed86f10aa4b2c39ad53d12d90cae0b6894b0a4a0b840d1932b10ba26d44e389cd07be1854466870f02ba0cac9d889be891359c44ea432b8a2a1134c34416d82da0cac244885d131505b619584890e6a05b40b082e71296149409a88f307be238493b94d3117a1eaa470d36d11c123ce4f981350a560584173851d2132534c38d89f4917b14ac28e90990e121c6c40b98d4890b1b8cc84432b8e6a) (ReplayFast.packedGroup 6 0x506449e446792c225644ab800706f60de423388e901ae4fac20b8947083e55144a48857273e596cafe894088cf25242ad856912b2255c4b08023128a119c4a384332a8a216c44388552596001c1bd83790c2a18d4388841d0c7e19ec2df89091c760ed40438f449c7718541bb92468e230314cc2893c88cf119c0034023800e008c233c43b2f99008e01188e912ae251c25b846712ca252428496d51279119e4a3855b0ad225644ab800706f60de44a4982f10aa4b2c71f89610c6a119c30a8415083a03b487144678c7e25644ab8949305e216c4438857273e10cc4b08615137625749c48e3a8047001c1bd85690ada008c1bc801f0ac6156c00c80d703360d8c20e8a092d3e078415f87f104722584b87871108cd38fe9b387f1128223a4a9e893c8bcf25744ac800706f20dec20a85630ab65c3c4a490f50bce49344a34711800e0dec1bc871112b218544a44e3b92ae142cb2c8940870f0ed41c348a38666228a4e0d485138136d60cd96e6987b00bcc21417d8a1a05f24d4c03b135130ee014977a9873096c7364901a6ce240203bc50f00ed30a61a090be980f00ecb424bf98afa2fe236bc57f0dad2fc6124902e91e3142447849d9848e27624e9c58513a528561208c069423560461e4a0f8dc64b3a506c06d1da500e62c0803882e31a840b844058a1a1012505c51d2be928268ba8006940b5bfc0034a03808230a2500c2692f9527fe13a94cc93fb029cc7a49fba21e001a4fcd159000d27de96c855f267927d6003941093070c5c4c149f389d64b0a4f8c21d23a527be261940c86e712ec1b949e38a1e539a4ecc5f7254d1fb625b87ec93af022cb5f49d58a3a59da4e9c03b071127360a8821e8657143419549c7827247ccb5549bf826a4d824dac213286d121e8dc848693531614b4681bc93430d8c1a3499780925edcb5c958e9323262cb2291f4931700cc1f680b6857b0bec08d82bc92f7092c1268f5c92ef0b04162915292e756548f5494b8c024d3a497c5572f21233eb7e90328d9b1b34b8988ce91cb1ad46da48e38afe5cca46fcc3b11be19ac33790da91bf42ac33390a8919f0d8c366818f02ca08c2466cfcf24a2093c8a248c78f221e1a366c6cd062a0d8cba4818f02ca198245ec35d2d211b3612a8263062a096c130823b211e0d8cb4888bd21060d3c0f288c71eaa1b3480e48c785820d8cb4882b7217522f680a906f05820b1c8509339215d1b3680d91f50cd621da233d0c9216e426c174908c86df439486c866921c50c362ac949c82db0654b76412da8ba342a003c16d1182001c4a28011a6da24f2003c16d11820dbc003894b002204b42b4856d0ac6156c4af815b0342119c37698c51102215c9ba837711925174385946f061a27fa233c6ed318a14945028a090a321c2c35a93651c76227c46f8844861b130c979412d88ce4e1c36c8007118204b44408859109e215c9ba850d097205b40ad856d0046068437982bb290e42ea096c957002315b41b7855b000e1bb400898b50d99004600386ed002204b487a401186ee5f740b688c102b60dbc2338007002215b401181a5117a27f44bd93ff13fe1c9c19f854709de0c3409582bb203e513485c831305ba578c5b648bd9182252c003816d06de149422684b5117a0e74463898b0dba04d4421883728e5231e4c38006917b12d40ad8c4713c522e625a844d0a4a0e74bfe47b3862e1c84376856d0ab618c4b8e95408c27147441c436f88ce0dbc9b386130f6605b21b7c00702da22e41b789569173184c0b680072cda016a3d9c05b000d196624c93d28c2705b400381a10c265a1c4ab4613834205b40038945323624f21b7c93d2be225920b6c8e90a62001c376813902da0dbc26498bc86df0dbc4ab416d91d24a84474813906de14c400386ed02da15a42b6855b134213240cc8f0b0db2184c9b996cf118e26a4c5a8519133a1b34af6986b096a1acc08f96652aba51dc277818b132e03741f78fda8c27001c09c853109923c2c376856d0ac61baa221c5130246528a186c56d00460aecbf18721062e0c321b7c8e908ce0dbc9508531000e1bb409c84c33179100e28f89d286df4a8400384b912960dbc4ff89f530de215c2e4947311c90dbe00386db0022008c00f801906de4dc4309436f9192253a096c1a52cad001e00388e912ba100c09687b3088619644ea932b06dd1966201895d2cda1964414c1a72ae119663d9895d2712110c201873b142a283c1bb85690ab6146c4fa86350c2a069cb3197c121a5110e201895d08861d5c4a585690ac6069cab88659125e439240bc1a72cc5110e201812d12ba252c4da8817084a10844e384431361205e09684031172146c4df88cd02b6252c292851d139a1c2c4da83df102e22c4414895d117a4cac4e348bd8c8a4e4c245951c917320e420147b392ba05b409682e1132104b6096893c86df25742b485630dc61974ac6412d92ba04b44b2836f1181101e28888ce86df0ddc2b4856d0ac6156c94287b311724edc4af96f72f8a253a096c16d1282257420185690ac61b8cac6932b0cb9001e003895d025a255c0b6836f080e22f44ea9649132122f60ce93a50ab615a4c02863512960ddc2b1819f0cb2283c50a9663219643c430a9244880f27d40cf89b486df60144a585690ac61d5c32c8949300a06749d2855b0ad218d4497895930ce)))) (q (q (ReplayFast.packedGroup 6 0x14044b2960116a92596096871b0e4e0c7c3b1872312c92dbe3b1812d0e461c6c39384ed12c20c7ca3b8b5512cb34a415c8ceb05620cd48f6496189da1cea40ec12d0e36325a3bdc39d0b7e1dea096c71b0e4e0d3c18f8961025a052439387230572207438d84ed05c62944208493d97660ac45e0481d899e1b8c391872509f214bc38381452fd624f2096c9650e361c9c1a7831f025a116c35d8864825b20744b0812d12ca1c6c39387230e1213b40a48355031e1ffc4008d3915961fcc9ba939f02ba0bbc52cc519290e530a40ec961025a259438d87230e1213b4c1e86b506aa20049cf944f0a2214640a48153269220724aec95d22c923b6a218156915f16bc1d6487b881a0eb2432c6d1245d20765148acb03324dfc563418f89864d22096c32712ca1c6c393834f063e1c8c280870909da0ae4432818f20da207409694b9143a2ccc35a937f2fe223cc5978b2d023e13249a4412d903a1c6c393834f063e259439182b9064e063c836870910f622bc4768a59025a048c479412d825a342252cc6b50d76342a457c71b0e4613b42618d3690f71c9c43d481d903a1c6c393834f063e1c8c15c8327031e41b4636818f0e12259438d8727069e0c7c39182b9064e41b452c88af18dd23b653e88af14f52076193850109da130440e93e916de04e40a4818c903b1c6c393834f063e1c8c15c8865031e0c9c836893b1c7620744764e3b8d921304371832727de2dbc09c98930b5e33ea52cc72709da4af443dc19929091db609c81990319063e193850116de063c09c8192831f2964393872305721c6c1a7831f031e0b3c8fb449b80c65af20c7ca59093621ec5b7818f064e1c6c393834f063e1c8c276876d1a6f05249a4476d8dc634da0c7c7270e460ae4193871b069e0c7c280818d031e12ac3b6817921660b3c8444b6f8e4e521243dc86512ca1c9c3848b6f143e2cec43d88af167921ee0d187270e1213b495e8b41096a21ea5b7c3270a0252e44b287270e1206645b788af18fd2dbe3938c7c89370c9c280849b16de054c0c64d378eda05e48b44b6f8e4e259443284c3095e1c2450f887b167529663938c6290cb1c9c4324a51a606165cb03493d8e02588452081b11279277e02597d492cb1c9c1a789df068a259250cd0b3202e0b148624a0b8b265ab24f0cd3723ed277e0ca896092cb1c9c39182b90e360d3c18f89650e3641b463a49658e361c9c64249618e4e1c6cc99495f8fe61ffa3fcd2b50ff125760fa90ec92b31164a2a467f8c2a19fcb2d49578e2a0cb44a7c355275e41444024949974a0cec57247dd8ef21f722fac66b0bea0fbc30f494794a2296419d8a18928b07b4ba5494183da63ecba5493d8b1a15c2492c453093a124cbda990f00860f6a22ac45708aa567a484d2ed016d24061f78c3c91d31e0c3ed828e9183114c22c839e9167010cbda48958af207a42d085c49127040407a827c8f6716943d948338206150a3f7c45708a6162438086d28f67115c22a85872b391c4634285fb0cb91bbe02a80728c930114be4448f8e8a123a2f3c49330f105f61f4817c8adb168cbac998d0c9115a68e28fa3048e46022b1c5630492093411f91028ac7158c7bf823d1f35158e120824b1ee11506975952b27c5123e2c7959088cf15542ab865a887b45f492d81ef1e9110562599438860b0c147e6924107da491a182c30524a20fac7eb430587d20fbc7e743038ef2188a113c3af2b1d06062fc976525e2089a0afc3050605016602c815e82fb2fe41d992db10662dba0afc0911d9105067b094448047564caa840118022001c2208141002227ec4b2802312ae057c4a2800706f20dec20b80c5129214240be895d097214dc42a818101ae23a20bec0110ada156c2b4856302fa257c4a483772dee57444a789df248105f600889fb12ca008c4ab815f128a001c1bc837b082a18fc0be895d2ba2251caa2885527724edc49e417d8a1610f20afc01113f62594003837906f6105431f802312ae05040af89610a1605f44ae843d8972588ca85417d802227ec4b2815f12c21c2c01189570282001c1bd8379082e035c47484150c7e0314ae889472a8a21549dc8759091e05f4460415f828200441bb894902be2574b7b95d1129e251c1bf81a121a1057e011895700222524284800706f60de420b80d711d205044fd8965112643644a080df0f663f3c46080b112490506008802312ae19944a4842d02bd008e0d1800706f20dec008843d082a18fc2a089650ab653ec505863d12ba25844a786db2a1612d43598511116222cc2e4884f08be1bbc2dc95bd13c100464a480110bce1c44233802306ee1b8cc4d8895128e1fbc4a7814105d92256003837706f64a7407298ec8fdf256400889610c2a156c2b4863506ee560a008c7110046147423388c1120206644a2801111d11c4623380232f4a1c442f3c95912c218540118007087e179a388c023000e10fca7d4467940a008e4ac800706f615a41bc856312ae008c4a284670cb628244b28415018a035c21d88e9128e06043f74467800e1c4406b88e9018a255c011894508ce2564460890912ba3a6444094f101da21642478895109e50544a3490986ee5bdc4a797c512791c464608959004625144ab871111d20dec003980f128e1fb442a92cb250a24f2388c957000e0decc0789470fda218440392a11282) (q (ReplayFast.packedGroup 6 0x60a27b1c20d2135307e11e907c92f7307c4bd907d04923daa60fd06f30063d8a2b1c563183d45661189713187f02940c54b0396160cdc19d8b0296172c2c61f512d8a3e5304b9f96a488f3147c23c51199102335287fd73f27c5438628690e0a1f308f4120914e9f1f08f41248f9e9ee743fc88b4c1f983e3dcc12790f89ee73dcc1228f8ea1b7436c886510f801a030a818d025048240c27c8c71d297a589a585cb0b186a0ac47c851038496419287fd18b04863ec287ad1e721e3093c7d850e1abba05d286dd1cb048a460a869c00b2e01434604d9358a1973e0c88b823f220d43268649137047a467a864c2412d3542fe2cb95a489a31c540b0833930ae5c1c458822109a1410e15c82b70ace006c11b503989ce13cc3a55035848a410a812d039206a092c81250b9850a4fd412582491fad3146871836923cd196632c8c50a16f302c2dd8be29a332e4c5ca833717492f1eb4984ef28ed2efe37187090ed125264a48b9295e74464a534897859660045d090bf17390b2e1658ae48ff7142cb2d84312ac90b2e5ca872f02f61fec44b82cb1805225e5c987fb278e142c0b08a492a7a1eac9659375273e21540ba993b0a161c3ca35873707da2faa3fdc17b05c22bcc3fd889695e728dc5d98ba70a3256a45dc84858e12121244bcd1914711fee9b693a917750b2e37682cb216e42e2165cbc705962e9c5748a3926da2eec0d285190dba1ad4b658bbf024654ba165c2cb146e2b9c28c9451115220fca398bb10a361cec44b8ba885975a2450b96890d6a0ac41658af30a36057428c87fb06521cec57550b7a16e42fc5e3cbc715f659445db50bf89721ad4c98933f10b265f45d350b997663014c398af4a16f2be45e28bb52752303a73fc39508ed331626694ae996310ec32e440985ba068c26484091342648cbd28087068a0b8c39687ad19625b2c36893e721cd32c618f8c83194e31cc6648cc5196229b4387965b0a2a0ac429283df02ba227c73f88448813068c2648c5105ba068c85b90b905c627042048c83163e31cc66587f78e2a05846774409a17e10243fb50bf9622016c64a50b98346512c85b82dd0fee5a1c5368c9526da31ca3fbc9c1161e2c3459087f7163d42de3b684ef107142be0ce93a4a1434f2c80a508d8e4e0c4a60fc5632222461c1218faa901f144438586db0d66307cae946238afa3d744078622a0f3522c5998329168130de2868c3724dd41b611a95ab046605ac281505186164b527e3d69d2d31264612789909f2b41ac83a82cf20e13de67e38f9521fe091c7bc4f95849e09147ca4fc79f8e44dc121919ea05f49ac9ac501d8652519280ac4cb0dc652aa7d2c6a51ed13e8e28c94d69f37048c9628f71a55250d27b0c36721613d762be80350709327e64f833316253d562bc81f524c53cfe02b81e700e53c3e00483989ca715547294f0b83de1efa0c0c09303ce090c0c04ead9cde388c12382431ca938ee35f86aa8f7f00a43df4c2bab221c1a50ccc9113c32c6c6598c6f2f8a29a24b2c1b52aee5ea24b0c20d1ed6426c121907c904b1304256481d83fa5cea3aac59304e61d523e5c241142a1f2c14944e18a1a41e40b743f789c2138c41283f686d70dac863472593c24832042c7230e4a4f2404247f98f3a1204b1d403b80765342384cc2b0a0204b44ed8961103a259438487f911ba0b8458f47f98e1214044ed82e114311c2638487f928ba0b846394c2b825a38ec17084ed0e7614044ed8b7d165e13b439d850113b61c6c3938c2a9c7720744b293a9025a13b439d8c6e94a36104a614a19ac9e2cca432c43121c2596a096cf0b10ca133c371871b0e4e0c7c4b0881d12ca057409687230e4a13e4276852f1d5a25ac15c8ce512da311c6718e3b0ae23c3cc4982e32436050c50c8a512d293c3e37185a9074a1c1c66e86ad096e4cfa528d52b14a13c2e27688389da7596c018495d92ba3c3a623c4b1188d3b2630a8d809d5b2594393872305721c6c18f93d09c7f1beca5048658e121c9c38d8723025a20744b2831f10ca0ae49e88ce528ba33a2432c71b0e4e0c7c4b0881d12ca057428c812d0e4613b4a3b8865031e047c0b987a7115651445a993a919d12196a11886492cb1c9c096896518f138ee2608e3a92cb2594276873b1c7d259640e82e112ca1c9c6414e99874a486a71fc72718fd38ee5b786c90e0d33ee174908e92c3258467d4d3bb2ba310260bc8dd14d9258669d8961103a4ea460b8a812c9e29f260bc2e1182d34ee2808c1713b6258440e8a2b2c9e0b84517496192c2305a69cc149148134dec0d94d89a33285c9d48a3699f71c9c52e4c17825a297a4b2c6b50e124dfa40ec71b14de14044b289db1039259638d8965025a325c38d84ed0e7633024b2c71b12ca2c825b7c58b0b124f8a4b2c96516de305c67d871b0e4e34643ce93752596215ca9f84810972561c6a483351a35346667d87230e361c9c38484ed1a31305e391871b0e4e1c242768327182e0b8468cc15b2ace4b1408f818f1bca34eca1d8d0c982f056c3ce92cb297e31d25b7c71b025a1c243938d2919d61fe619a87f9282d25964b282e10ec62594280969316de1c8c38d87270e1213b469b850d182e2cd468d815b0972515c6868d19031d305e393871b190a1c9c4b281a10e460ae460b4d379a822dfc6f7943b1a2925963b1812d0e36) (ReplayFast.packedGroup 6 0x585a2d4c1a105560d3423c868d0942043c17082dd231218b42f685610c624bc22adc62d0c621d0c39e855b24f9128623c823705c20b748c4834d0c5a17b42d48561280a020c0a5814702aa6164c49956f0941226e36e970288f30b741a68631113611e415581a12322472a44dc479069a18c411b82dd05565bcc7794479869a18c411b82dd05565bccaf984788fd70b8416e8be1252e2fac5fd8a4902b6226a38fc4c3029634122adc4c30a5b114cb58933a88f34a9c7a1434d846e0b8416e81a105560db43a684790d3a1a5c2209793000e0d3429684e709d2147cb4b855b0e3e12440828663067e1fc46bc97af1b1a15a4c0d98f88e3f1d94351c6a10dd5156e11b874d05560684170852d0a3e5a5c1b684790d3a1104003834d0d2e0b74c63855b1e8658ac86e93670cc5156e11d95c121f914b615581a1046e0db417084790d3a1104003834d0d2e1d44c30871f0cc512460aa931a869b1a5c3a685550ac2159432786d30a3e130c5ac8751069a04e43514479846e1d3417082dd23125714a0285ed24fa16a428f84c330622d643a897053126050c208423788f20c5c18d835d05ba052c491897127ba08dc5c787eb0ab63ce484081f1227908de15581a1062e11e418d82dd12e2052c1708491046e4d6404d8c1e846f041411b8562892311e418b831b23120aac313934f0e82629c4f790d3046a4d649ee84911f3a3e82248c1a1055611e418d8627269e46243a089ef21a64d640a5810f0d1a04141ae892305ba464460a447988f24624313831b269e1d0418b87490a5a0b7415581a12de61244845903126a64cfc9b888bd171e2c041ae892311de04e494081d92886218a45ec31b05ba0684b798b0305ba5bcc0d09037117a08f481e82c7237522f6b799070892311e4313831b05ba5bcc18b88bd06ba248c49382dd05561242581cb6d20220b0c80f449184663464248492786360b7423c96f3117a189c9a7892703762c2c5818e291c960b1472c4b0b9c9a38ac1628e5a960722f418d82dd0556068423c96f30c4e1d0418b874920a20502493c8bd062e11e418d82dd05560684b799043028122f618b831b034259b449382e1117a550a493c2ab23122c0418d831708f21d243a0852d05ba0684b79835d124663fc47781392d2223149409191124e510c87d447985ba0c5c18d82ab03422c0c34b84792e1a39b4bc9924c88f30aac581869708f20b7418b831b06ba248c585930701ea4cfcbb1886321f63d8c5c74b0b8556068418d847916061a5c1ae892308820b7418b8b0b020a05e460a923f0ac530561558b8f247e218a585c1470106055407481c50322158c477844f05725c14353856120724c6a581d18916060c5c18d82dd05c260a41194b038556068418d831705ba24b48c48b01160611e4220800705c2158c884908b2062038c07a947b234a0d747b197512f4643acc139027058a441439f87470b1249ac2f6802524fa130cb584b03a0864dc42b14b0186360b74496831706ba0b8449187eb11de0ae44a3c559212523be2ad98fe8fd7231460a455b96162c0c580447985ba0c5c18d918905560684b36869d0d32443c922892d05c217b4c1488ef0ab2156c2ae858908f20d7449192a9057242645c79819128e068415587eb0cc5251e5818947186630bc4648c2ca3130b840d082ab00a2460a45ec8bd056d3ebe87382c720413e767ce8faf0486432a7d7d0cb058608f47d74f9da1960b0c7ce8249058646227d0cfa12df143ae160902505d208f487551d38c5a5bdca00804d295a563a8c8ce432f0e041284cd10523a64422296c0071f1214b406b9098a1f7218c68c5037a1f646441639036a6e340c415b5351b0da58cc3a65349a4ce5d2a99fc0090026030a8bbc0570b4259fa7a1c2ab171e4d247a191e103d207d48ae933f1e493d0e15581f303e207947a1933f22ed4d26155914b222e07dc0f68f0921ee4cfe07a805f29921a6a978d03105751a8e39e86a30d2e16bc2d69892a5db0f942f343118e420c427c4c37b1f114b5627584ef01514b3e1da8f0aa58747247c9cf9323394ad606692ab8f2a1f6a954c5ab2f324b6408652a7a33a63948e4529d81364d44b138750a52b2f6c5978b3d066e2e0293ec5610b961b4a29ec7210a79125e24b97ba94f329dc53a8a7900ee29ea936d5fb0391493e7d48570a49b25ec8e552458d32541cb86810a96b30c5cbe7450f8c7e2d6439a8b6a882b143c20a50dda1ba35e412e8a03020926860cd89a106d9466e33090dd001650da8c3c8790a7a1d42887c6990b4a1a727d4c51f0e3a1b0c3a74f8986f2461c0034f8588462b0276ac42d06553b3676681ed03d63b52766cecd03ee3e22768ced11f0a07bc7d44f93847e3f122b4c5691f26443c11f8fc0a21f466c7c9c24d04823e4a818c01b221d409e8189026a47f5bcc49681c70d2e5b8c2aa85570cc547b6229963ea3a70b0c1629032a3972e3c858908f026607b449690de826704cc85851c5a60e07140208104a33f462c12591aea2eb441c87c9116a0df1d143a09174846f0284ba4989920de08da8c3c441082d008600780210255460e223947ca303048ca3992a92aad45d63558c1aa25b0d7c1b390cea1b70054004812aa193307c04d897aa157048c28992ab28e5426e261912c9ec7432486d4c1f841a3d8c60f90aaa0df1a647b5c697088e))) (q (ReplayFast.packedGroup 6 0x30405f852107ca06bc28197c902ad30b611d95210cca14bc5fb8c2d050650dc2cb80092f5e56441d6921b21823f848449725214530b634e852f01f203d4060852116165f248d24b07869e0c948dc892726ba1dbc9e18b06924f249c614c151218d30761a7812d2a9e2efcbc98653000e175438086810d1236c4179830117fe071c87e8b8f225e47240f2916897ff09ec53f827e97fb005409b95848f33001c2908b0b17ee0bdc3cc83e5001602fc0e5827c97ef09ecc63827e93db1b8c4f695210c9627e45d7c8e70ae10f761ee988c975b0cbc9e14bab975e2eac39a8bac92ab4e84c984951824659ea3fcc15b0ff1044e4a881128ff34b143fc8f0292a31b8c1a7812d0ece116c4a882e310ba25545fb47fb8ac21fea5fbc4cf0dc61b54ac481a3141e598c2f549558ac2159c47d49518aaa155c47dd7fb0cb920ae1468ae48e2f4fbcaa746bd91f631c21a9caf318e9044e08986bd0e2e12c42898353296a0c9c8af4717a54231c425885130a722184403941919011af665e811382260d3c09686e31b661da21a9c4b10a2614e442a92cb06a6056c93b8c4718e90d4e5798b2083a713ec0c541d1856249ecaea87df090211fc93f4113977e20ac19382e331c2048c289895112aa31fc5ce8c6f02ba523c15883530ffe200438b87190fd21fcc9ba87e105a60bac0bb927b059207440e980930d7a00cc3bb8131022520ae1a792a1105528661a7882b88b62862178c70f02ba0d5c3ff88010fe64dd49cf82f110563b4a5facfa310012e6e1658c0497230b2c57d4b77965e2bcc59a4b3b95ea2bec579c1232d1d2966b2490af033a64ca4c7d6d70bd51fee2b3865c806305743fd832900621c3c178495f8a425fca450c3dd043d19fe65a8185996e0cac26d88a12d0e13240d1867f030a1cb421f895f0a3a15120c2d6870cfe328c65d8cab1632396460e81848cff263c26481a326e6328c6558b1919721094950840918fa2e6c14685bd0cfd263e3968b1892bf2de4651851716ee41dcc40843f16d5229e0b196f09143136c65988a1110221549658c6d250a2c649508f42914331b480e8c7c80d7034c0354527a92a05ba241c7150a4e120a44bc19d1889211e3fa8a5889b7323c195ca67065630bc26d832b108e4d9c1708dfa908f0cac19e8b190656136c4238c2d1975211e9c48c3318d9136e26d897f1965151e98b955489b7211c170854706560cf426d4865b24a04323f5c619184d151e651886505ba225c19585470e4e0cfc3b4985f0dd22fd41959663087e1fac95c96c08fd70b741958ca3062a536c1b287eb0bde378c6f28c2717fa229c4c747eb86ca0caca6d831505ba17bc368833d1946315492b925f23ce2e446f086b5051202c43f548979bb237746ed991317ed21960d28cb2865731f4195823705c2225c4328c29114259c463648b780225aaa450cde91a1e23746f3489790ca1dec659486590ca08dc195486598fa0cac0d0994305c232cc58c8cb918da4f1c65b432b996a0cac63e477b86c62f1a195c77b0656328c42382e1207a342c45b84b91141211eb368cb28ef70cac6518af319710cae3bd832b0fe232ea3bdc32b032e328c4239663033e1cb416e8da31bd243746e68bff085e1dea423c2e11946211c65b88651971211e44b8dda865731f458c88472cda0caca528cb2865732d458c8cbb108e328c49183272cda32cc6368431026a0cac25c82e1196d211e63e8cb503422cec686966305c20b745fa843f197217bc651851712be3acc4238caa90cb12e44324d0d9946145c65984310a76215442b92cb273e596c68644db9972136c58c50dd9976437465550eb862a431a86ec64519692bce5798c6ca16f1b8cb7797be9677056c0ae8b3aa14b040c07b8fce89c302c4270509989d613f43a74ddf82ba653226dc15b19764ffc6364085810a136a44bcd09158e59c46ef8ddd05ce63f452885bd05ba225a4afc8a7196d0d4e19482b106a6257c1775095832a649a849c195218d41c6286991ca0a352946bf4c298272065c1a089db18524fccb4885010dce0afc3b597490de9410e2b58024a07b529c6364d0bace2342a81bd18721293436686953d16ed407e42a88570fe64dd452cd39f14b1404626a853a9f431c24aa74f9d848a479a7a1ccbb196e3964a32480b8f92202a72dcb79165a4fec5bb4e59866231b2726c1210856392eab188049bf731b465b95f1197536369b68c6c9a0b3bcc662d5f3254d30ce9b38cb932fe32da617c33d163130b6286815b2c064e2c3858cb8982b215ca9f4bfb865247c4a0c848108fe49fc3ff4bed8112331252cc15d14b242925f0d0b7181d2d665ac8c0b0c322fb25b6d21f224e093c7df4b598c36185c5ec8dbe961727f40af47318c8a1c2c28a861507be471c40f889f0e612c0e4fe85028a835b6c2a0943709b9263e30c987c8907263c1ef848293a7565c4e94b018a620aec15b844f0d52597a53fc0472fa929060db81b11481249e43190fd171d23be2169530917b2e3c2d4cf33225e07d4912455b9f8a48ac123919c89434dec3a6441b81ae065409c841b03220d8c3298a7e807b043401e810a80fb3e24154807d021911e622086988837035c2208419083613fcada434da0625bc211bc5a903420aac11b834d08f21a34250810f2be60b7495482e1231218b42f686312de64a9c5c78dfb0ab6) (q (ReplayFast.packedGroup 6 0xa1e216948c84a305bc018800f265609445c88b23050e1f4c2ef84b1099e02242239579094e1c1c356914c8fa7056cbe28bea850f5f1466d4251971a094442e8b9084a30b8c5c68b2302b612c428981232f8a4b147818bb90f421e8c9ba86ad10761f4c42b892708c214dc6808c3507d20fac0dd828704a12e369958b9118b62bcc5c64c5b98b62bcc5c84c5baf8a347a4f5c6e50dc2524a35ecb7f27f62cba1a9c33106662cba0b7c031001e05bc1a943518d7a31da174c331065a33520b7c16f069e0ba20b7cc2f05c657f4b04832702ce1bec09c8195250251e42678531198e4f0c1a787a9064e116cc2d835110024dd40918c8102de316c05889ea85d304e42678531032a0b8c1a394b903225a4427784fb0a02390c15b82e90c620a94643874a85d30c7481b90bd21120ba48594cc78c6234bc49382a509d2321e37e8701313a12b4980869699030bd49779091202e41cc861834d049e3d9262dc00718b6189c316940119020bcc3a2946d20dd32061888e35202e5b4c4fa4c5b841a406c9ac897112c10d4e018980506a531564b18c3f80220092619c5c72cfa000260ec7010e9900c6018885d183930be06b95fc983b30740078cc7160e31c2616d67118dd30760078c1d185a49bc4308807160e04841718b92985b2c1c6374c1d998649bc430880702420b8c5d24bf7869e0cc4bc78b0c97eb1b7c9494beb9a023e6c67a4b9197025f1468b4b7b86664f0a59bcb07165d27b625685b520551fe609187f88d7b0ca464344099bae523a178c5bf276500c600789ed00621a240d1834f06922d1418f90bc806327b401882f10d12321420494a52a463452204cb7f166a4eec93742f18062003c4f6868905e210249cd8c7085e31af4289832d05e20a3461182e317211af635e939b2812335235ecb3d24de21549dc93b7164900c600789ed006237cc34495cf171900c600789ed16f61a240188ded0d7a2e1a018c00f25fe2e04937885510ae1fcc9ba939f289200c459b4b7b95e6350a231d60508c527b64f68c75001e27b46668b078246411a4f6c3530a262c1c4f6870b275a31c4586872d18d662046344b07801e2c1c59dd36d18ed2c1e5918935064e048c35d8a4197ea0d521a9c00f0246290482383530246411c68a840718dd29066618af3199927b635d938c88132dec6388b87170a0d0e198941c801f003c520834308b60d3c0d197a50da20c7c86292bf02ba10244f64a41801e2904be28c729483003c1a18897163d27b696287a711564dd440087a11076048c22d800f0686068cbd286d11386144c4f68f9b148237846fa8da90e66119422290d69483048460786bb307127b66df812117d5249e18c965c86870d0c00789272b9e2c7a4afc139032a4a040c584ef02c61d3c3a5944304da0412493c00f25420d0c9378861100e04b41aa48a78bc662723fcc6bb1f451a260ca99328abb194ca314455a6da2c7a1a1c00f197d08ce1ce842118b504b60968c82835f02c45b2416da5120aea096c32918e5044e9e9862b2865023e1a181670625003e08989c3001d007684390a903de3bb2007c11305c6133c371852f069e116c0968bbf2a9e194c325864f011e00840d7990924ea05b4380800f0d0a0a941a7831d0465003e2b7845b0aba1b540da81b1001e00741a789270ade116c2ae86d5004206d40d8834f0d3a1fe40ca889302ad05b60da80170e0e27d4340868909d21d2c18f8bff02d906be22d80210ade15741a7812d2a9e192c3298bbf064e0b8c267852f0a2606bc36a88a70d0a257c17b874706320a141a787a906a220049ba89ed015611524f6c1b5036200741f28ead0a05257e8a497aa914f06d40d8800f003a229c493c6310e8a030cb1b87a8914f06d43fc831917ed1fe60da81b10ff106be0da81b1069e04b4aa786e30e0e1a0434481af0e9a0c643fcd08b0ac61ea20d7c34f025a553c37187070d121a042b781b50362157432789ed02b605b413e80ab02ea1e749659285127505b61928a40811f044c1a7812d2a9e2efc17197930ca6001c327864b064e133c371852f08b606bcc8492750f321c1c35693cb063e05b414286850d1608cc1a888a706fa023ca1b859714060024ac883d72b09023e19387f901560d3c18f808f050222f63309749187d023e1a7831f064e116c0c387f901560a043058661011e14842818e931cce393c74a8e9103d22642453c8010b92144c09184648ff30d44400937508ab048c0b74233846646e40ca845501ce074c2484455832a055c45e9715114e44a20b6c34f063e5e4c32980070c9e192c096852f0ff21154c57816d0312257a3fcc7f923362fda3fcc2332372249a3ccc007099e1b8c29785df0e024df46d8845717fa0ada0d7c1af0226133c37182e3183a1c1c3568bbf064e1fe20d7c113099e1b8c1718c1d2a422efc0d78285099e1c1c356832706a220042e495ef163506be08982e30dc654841a7812d2a9e194c2678c1d0e0e1e64c63943714065ebc0d798af02111e6608982e30dc654841a7812d2a9e194c00384cf183a1c1c9e58b3b2f26193c29788630f3206be08982e3099e307434e8447035d1e6622a8490835f044c3719521069e04b4aa78653000e133c1718c1d0e0e4f2c5df97930c9e192c193852f08b62c1c61682f505ee06bc2cb95910f3106be34e812d0a5e09f400380f901ea) (ReplayFast.packedGroup 6 0x56c8d698448a4f00c458f44c18062320a242c031197d102636394030a3e501c39091d30e950d5e6d881218dc61b24360812086a7133c15c97050f5a4f742ac80891cfd0cc6198840882431b8c38498e88063048401883518a3620e2018c00f1b1a00c40078b18824300c41a8812106ae500c08f8353098210144159291131a1212260d403023e10142428903208e23aa242d6f70d8e0b8c9818377098251b428f940728060d3c8e9814928b240e427e85010e4253ac1a48b450a1d0d4ea01811f080a0d4cc6e879f0909143e8669075058642d2242d403023e345c6de936286a7101436382e32806047c260834f165e2bd45c083530292052c29387ad069258b459e435786a20484018800f13c214341ab848523de1ebc4f0835716d61216267834f0dc652d4aa8960b05c6642c325864f000e25349bd947521421c1c179931d0e990d5e651850d165a0d5c5bc86df275a0cc41aa84e30ffe200440293b926ea4f843af994d0a7618fc582841f054a18c434c435791ea23dcaa8960b2142143a090c03106a2003c1ab84850f62500c08f812110570ccc5b841218a1a1014a01811f105631c4ab393751002215c090853b0fda2ee42158cf529d2341a415c50d2806047c9b147b18f62211c58647b1880a2c8a242c4052806047cca584848f3f056c3cf4485965e411c5c04405adee500c36384c108a614bc37195512b761c1c171814325764c721abc35712d21434651840502b647bc4f2889d086214ec42a92cb250a04841718bb0880b2cb45bc833108090d5ea5a832713c20d5c202cca30a1a2dcc2188e4b06a90d5e65a850d194610c429d885525964a146364351890a0d441ab9409329d0d5e6118cc086a31214018835106ae101459d46c989821b242ea8706890b00c41a88357080a12140188b230d7a2c84286870b129d1ebe45183548d7b2c341988b22890b1af45c04405880a2cdc7d082e32f2631bc0ad8bbf064e3e8494287b10f5e0a1441684848e1f177c5bb448585c618fc3329911173a3294a928c9b01124ca2202cbbf064e3e84327864b13f22c6c2868355100a4f8429c84b71626405436086c9175d0d5e0188351133a0d5c4f284c1329e1c3c9b68c6886af0d5c2428b87080a2e12242cb2109821214387c50d12c512165b493fb16510d5e58e8b21069e121426083570e1e2dec044843b0e024e8a387c4c10e1e2c521abc2e3105614345c686ad2cc20c9c1ab8801273e60e45af4b8d8a1a13043878b5e96f759841938b1306aa4efc3f64b5f96be3934577499d80621f4eca58b1a8e1f1434218853b10ae4dd4410939f0fa50f9e387815d0a1a148c1f3835486a300c4007899d12d236341a84b71aace4d849ba848118292dae9b68d0e966f056c2868bbf064e61121a8cca30a1a396c7d08bbf0ca60c9c1a88b6a933b003c0188cb5194632e46598c6d163210c4c04946a92d32dc49b68d0892731fcca4f4405a7f631c21d0c19927610cb6b388d4085d3194caa74031801e00c4174819d215e6014b65872d194632e428b8cb5310232aa174c031001e101426083a105d21b1ca0196f7023e0ddc0268847127214341968139032a049c9408967138e009419386fb06aa52544cd4939908e5bdc1bb83a10eae0d3c0ca897d1271255e0ca8939868e271a196c32d0a1a1c54b0693d8908f500c08f904685d310141d0893905d21434423895719b1211e2868139032a47cc385884712d2259cb558327129d0ba61a7831f032a1d5c1a782e92bb124e60ca834f063e1d5c19895d8908f1c2c286832d203e583449c884711610e861d094032dee0134229851f07cb100c09383e487432674286819526be0c9c1d0894f0e1631d21d0d3fb0dbe14341aa83a1100a047c9f0942d0a7212dc64e499d832a4d7c19383550ffe4ee463793b71981266e2778159290110166368405166e0d3c3ab834706621b7c2678139032a4a04b48850d12ae0e844cd899d023e23b259bc40527f234d2202cc6d0662328c6598c2f0a2e32ac1a8c40506a900c6018835114b30674b65468988a665e497e43518062003c52c8cba8063003c344803106a11396b78810480631cbcc6a8cbb08a6147ca0196f7009a0654093803107cb04e40ca92810a62059c3908c2f0df6140c82183e4880b108c72543518d12003c1a7840506a10f9e8f88801100e11ec9ba939f09ca0f9caf24405880a059c65d8cc32c1230bc37d8327195204e40ca91f325020d5440293e10a7214ec25b84231b423154583c12728592866093811c92c710c429d885726ea20849cf89628d13003c3448a190e361b8c298845309821b1ca0196f725921c1c9c1813925752866a778c6d19662fec63e4963b0721ab43e9c6150fa61cda493c417000d1f4ec6b946f06fa4bca1c5c38b08ed0d4618f8195069e0d1c1a890bc8d1359243444031869e0d1c4b196aa801f003c583803118e50f7604382a913ae59042f183dc8687632c9ec425186662c7a0b7c15b02ba2d02007c031001e332a018c03126560944007803102de0d0c50c8b7b04a10d0e1a18b4527862cf484b8b2e86870d0c59b47a98bbe52b42538b7686870d0c3e98b8d1431149e0f1834f124e1ea45b0990d0162149a5c6c1e3069e49bc430880731be1ea449386ad27292dde04484472af12cde1718b0715cd1f4e5838b3486871cbc5bb8343166d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120a46bcc930c8a3232441cd1b2ce23522424c00f191d211e0078c968e631094398412f825e211c42488831635033e6f880cf1a7d220e6618c2d067a31fa424c12f08e6211eb36800f28f22c423fcc00f192504be0978c208ef7267c4be9671140d1db635d86b91bed1bd635d88828d834e3c46b4641801e3252097c12f0c8231bc5208cc28c831904097833d163519060978473801e3242097c12f08e61dec59186c10c820b8459946418ef62c8c3609631034a59c43208b428d8358c40c28b352ce206145a14641ace21464320954d065622c435d97de8c834ec464141858d6a0612239c00f08e6122e5938b392ce22d5a239c347001e1db40ac8c9918ca429c63c435bafb23cca0c2c519287d04be1ad812f001e06145884449801e32621f3d54d0ff222c20c2c935064e06640078c65192e326464a954d11621fe49d88c8e825f1bb409781a7062a5fdc36890c5067a2dd2097c6ed001e04bc0cc818486b70c54145c1a5218d0616b659833030904be0078b10825b22f437a40318cde4542007c00f025e211c4308807089204b2007c12f108e218440380312afe04bc423803107ce047c42a92cb250a0a2c3208c71025e211c42a92cb250a21844038859109e003c28684b911ea0d6c63684c30a3e11d49fb84730d5a319c1be86f30de2122c2dc866f0cf219d46348bed258e31aa320c28b006204bc1f3811f108e2154965928511da23d459d832718da21244fc893b292e11d2145c12f108e00c442c884f001e12e44768b3b064e64ac38494270db21da2018c12f108e2184403844906aa2fdc509812f108e2184403800f08920d5442b85c900622c8ca3986410cfe2c3428f84c308a61124097884710c2201c007835b0a5e1c841aa832710b2213c42b93750a1a12e436e8c410dee1ab458e85b913360a2ca09850315fe2c4c18c8bed0d811906591832713f2190458c4a13801e11240978b2132fe2c32473c0f701e6055a3e9d1bd0582445a097c449025e1f4a224c4491426239c4238861100e003c2868e8128e2318a196c32d1a292906b388c7e9427284c2244a09800e035c7c48a08942704bc5098757069e0d1c0ca94b902b231bc8538c7e9427059c00786db027204bc018834f0022254ca8a819525021bec65989fba4e227ce8f9997293d350b4093932c8f5b114c98f91e5095911263d68449108e215c9ba850d13d24f6408f8bfb0b92003c018834f0f6251cc2618c6c93d324fc008884710ae172400788ed28e60c9c4ce8c7c93cb65fc6424449a5421eb44238861100e05ec22448e791ce58224f0cb6f0bd11eb60978c6f13c204bc007819500620d3c172808718fe0ac4af590bb1966130c3d649e1825e4a8466148e7864e23b2271c5130a2e328a231c4b50d66118a224c35516460c9cb0441858332592a097c00f069e5a1c0078351006211240978185091a54542dd84e30346147436e97a5292233d2271c00f089204bc0188351030a51cc41d88a52a2a1b7424685bb096a144c09186b92baa0abc3f384e3166a60ec59444e38da206e41a784e3063e585a271c199112e598c67a4449801e0d4401886db2a2a19fc0d1844928362c6426481a30a8a13bc651876d064e4e4465c412f8c2600c41a889e10da20d3c271819911ce04ba4f0c9c31bc1138e1a8800f0062278428994732cea20ec27188a5289e270c5c249e1938619fa473c4c906a2003c09c8199112e24d419388e728e6583c42048e7801e00c41a78de924e61ad408f8a408c832c8c4738640938f208c1fa499d832a271a4c8c42313d11b0627f86c0914f0aa4453498d86ca3d82183c3071f2105f6017817c870f15dc1c3498b81222642243c971090d130612784c0930b19b4bc5496983de5932047c727011d258e13090d092b700b47aa494f87de3d724a6c6e11c75252e131894a920700bc5fc406580c6019247bc57917e123d6c8f800e91db519400748eb86562a5a44ec0492989211e440800e80631bb4018464faaa2192c327960b000e4dea416cea51d452006288986a8f5f1c045f346c983c65fd2360c4f713e515b64fd96ae8a4f192498744c18122262a242c1b3213911562c7970a87cf57340074343ad0e2c82128c5bd17c105be1ff856c825b52141aa400f90021b2452c800e819f59c4689400f890a00c40078cb700620944641834f0062094409680cf098614343d8811f0685033e1f3834f04a20d1401880cf02de27e4260416f84a21154018825102de04b428685272b4e1b023cfd4cb10551b060188bfb16651156018879f19ad0f9e1f3907108a90f9e22a8251006241e45c483e716c91156018825119ae4db45a04251806220b442382510d82143422a87af1665115622a8847905a1d5c40084c300620d3c298813902ce065494087b1317a1bec8f9811f024e00948238984905b2004018834f0d92130c298813902ce065495092810f6262f437d91f31426516a415c139032a4a0447648018062003c65b44c192b61902067c6c900620d3c26080cf068e04b40ca90ce819f003c018867f069e059c26181390a6262f4afe81950f621bec06791f3024e256c012452780622e2c9b68d1c8983149c26084848f6304e40ca9272898300c42608bfb18e51e7e018936d17f62d02364c03118e6115601884548a4f4a8401886c10a1a149a360c03116fa4db468945278a4e) (ReplayFast.packedGroup 6 0x431a112c1991646472411280ff2d9653fc58e4225a43a08941c98ab5245619e4338922508c648b20ccc1990c6b068cb31439387da19dc55a41999e6606647e28b2323920e4c29fc0f9218d0e4e970921d0726484c1d98aa70cf219c433b9225245a48ac231c5870b4a638c2fd94f90c6906665918199015614fc231851d0e421d3c3a882d50b1e4b94961453f9e6600a459191c903320b9c11d853f233a024c05989f90f0d14fe59480ab164614fc07696cb14c62c54c878b1c8a7f10fc59181991d3a3a7c082819d034e14fc585920d143664f452f4b29844a298a591d68120ed2c4e58983eb245622cc9094b1d984a484a58ac0ab24560a0c1f78a4096270fb41f7921d0792484a582c3ed14c52bfe0c09168952f07a491245198dfe2bc2112d2e10a324872111d3050f9257dc11182251ffe00142a885f903aa48b4b9d916894a357cc4ff92a694834bac9094a139ffe543c8b44a0597ee5dc24fcc7c910a5271e04596410bc65a9a28cc3ed07d614624bec1ef244923d6b988ffe915b1b7c45648ed881e4ae244ad8dd1b0e0cec672488394c629942108a608517079c5c74199851629a40cc90c69053297cc038a5c8fd71004912477b9cca29c2304c6091af110a62148d9d085e36ba3adc1e30432085c10581ff244a3ccc89791690af25cccb50889486b707b40f281eb244a0d6c8974759945a28bc2dd8a228c8b0cd4503428b8c8a0a2c53446c187ce3612322c34513824832296c8bb1581118e31c846324551466915990f2425134628a8cf688c7118c52b8ab50c362b6a231c46305aa186455c44638c2e566a0c2c1851bd61fac6dd43f995aa648455943e79d92358a0c2c18518b21854624432d801e145c28c8d68835f409c812823d2069069628c95f8830b185c30d8db6825f07ac87b40cf835e0b841968185035e06944be812f0476033c36d82dd2a2a0f9c19581bb0986121c897432d825e06bc11d8185064608dc0d2897d019e1dec36d82dd06ba0d94a8a832b07f219140ad84d117b60cb45e0828921010fe62618531027262f44ce43e7978259c45d94185835e0b840d781a512fa04bc0c2823b07ce426c1fc43e787ce0fe61958443197d0f9e261851f067a1c8418b823704760b741fc83e708c6572c845933f206214b4b588025013639aa231c23b14250fe611d8af516c206ec0588e510a5a3dda1f3c3610eb506160d781a512fa04bc11d833d0d820f9c195882908c61d6416e83f91f725c440c24759898608ec3ac847309da13bc7e294c12b4a42fc584855931b611da3acc361225e3f148e492a7049657cc9154185a24206ec60281851805118e4be81a5035e0cf436083e70656130c097823b08c60b742434463825e06bc4be81a5067a1b041ae8759105208ec16e836508c6220c19d8d151a262ecc35a861b0376454c22a914e91075c1c4b182f931fd144e2ac96b688c73f247c1833b03762eca1f3c5130246118c36f951506760f9c6f744639a2a118c689482992fa06940d7833d0d8204bc05887588eb70fe490647599b7633e44768db88deb395c95346c1834a2c6a322cb3d2ce22cba239c4c307ef530487f43a1823e11d20d7c473034b25f409783a12cda0694170815b2fee0cac2718123102e25fc0d783f7088637146d680b11a3610bc1bf943506761b7cc5943f782463584ae18463115212cc3d295571b3506be3228dc1230237d20d2d66d2fee069417081af0476199431c832b02461b441fb8b7516ce02c430c9063069a3f521fbc33d13f106be11d86650c720cac09185130d76185c23182e104761b44914906306460d3419e81af1fa90696bfb81a505c20cac11d86d107ee25fc5c243f7867a0c8c44186b9245d0696bfb832b0246144c0d2870b2b861bd4231847f0966227c45493b90f4a1d6c19386c129f62f1c20f882916c602c430d83f68d8306945e38b832cae2d72322c1230a26570c23184b31b510e864be83a10c2623d2232c9c70f45045e08b96f0874325f40978a4110ba0e8400786c116aa2d3428c870b2b861aec37a812308fe12cc44f88a9168e4ee441f875908ca0df49958b510c8a2d2c04498ec8d8308ec19284c7001e4cac502872d0c72296436080b114a23f02360c00f1ad2328c6b28d5f19be1c2c36086f494b3296430b86191ad129666c5861b1ac90e8600783a116212906097861306a208ec007832528461b4452090c494a3422c818834d10552906007819916a62d54bf88b4c94271dbcb1b997925c925f6097897d19861124170966d2fee0cac0ad81230eda25fc50991812aae37dc3d388ab3095284e6e48dc71b8651cc9c28d6092fb04bc661844905c225f42248a13065659b4368966d0eda08ec191922e94275fdc22443f787ee555a4bec449067a2c8a479c36b23910cb669e90a718e104be4be82e1184225f4479812f14262f6c52080cf17b6613c0c2832c94830c6c5034a1392fa04bc4798cc3062a0fe4503d863241925f623988f38c2623ca49ac33b19dd23ce097897d11e60b8409797f705aa069449a49f98886220a49ac32b02b624d486383152cea220a49ac15b126923ce097897d05c204bc4be81a5025e056cbfb832b0da2048c3b69675218a37dc630831511e6352a4cdc5c114a125f622488f5801e23d464b49358d76514c96248f582b6003c9ff8c6491db0cec0c24483884a)) (q (ReplayFast.packedGroup 6 0x295c38992128a7f3ccc0b4846b1f8a103c90e8583239200a40be8593036208ec12f853f166e46743c3921301261f241bb95492ebe48b434085a52e1e3ea49414583a5d6484c1f583b31545103e79991c908d63f14014816902fa103c1d78583244a07dc22390ad258629022c1cfc502fa1a34856919d2586024c05987870f924a1cbaf85f3245a1694658440f9e6647242358fc5005205f40b4859325d6484c2079225080215dc59d878b0a7e2ebc916866f163914fe11d825f0166024c8ce440f9f8a05f404585330d1a42b4225919d2586024c05987870f925d7c916931d081e078c0fe8a1288d705a4b08817c884f164c0d8924f0c750f2e529842314a905a68e48f3302fa3a7474f912f03e2109c1d7853f1f8a3bcc5978b6b24261eec1bb859111ee5cb49128583079648bc9588411036e1a9438094bb0da65884235857105765c140b492fa8a7f3ccc213853f075e44bc8e487af244a0f5c02487cb0476507c95347cb83e200b43e5895a8f5f14fc8e4817d011633141d7912f03e200b474e8e9f16f62ddc5c6921306ee1f2cb998583245e4ac420881b70d4a1ebc38085d3250662123e5c7bb0f062dba29fc3af239244bc0f8802d02fa14fc7e28ef3165e484c1e392250af223dc59d87bb0f162d8a29fd1c9225e07c401680e31ffe1bbc3bf87850f6e213429f92250af2256cbae823b17024a9a29fd1c9225e07c444e8b7d242608ec0de44279e66472489781f10a7e48743e58fc51de604242139225076e23dc5b587ba884f3bcc7e291c9225e07c4045842715462dac218881d8fb60a4a213c17d0b0e07c4016808b085a109c21983b311a2234c51f80bd14a62abc55a92130f1a18a431880d70b9e17849c187db11fa2ae45128ab720a60b1c14c8abb0a1660423e5c53f243a3ccc2318a608a7f3ccc8e4912f005a05f404585330f963f14779881d244a14fc47b481d811614cc0be87cb1de63f1479991c9225e07c401685870d1a14fcb9681bd0b06484c917990f2b1e4e0c6cf800d057610423e5cf33239244bc0f889f901c6484c7ff80550f9648942008b89047625d23e5c05513f2484c8e4912f03e21a345be844b047609941fd81bd233a1ed404a8e4882fb05f49158fc50f962072582c0eb218d1f2eb40817d1f8a48ac3e5881d960a48723e5c7cb16523cca10ac68704291f2e20f817d1f8a48ac8e4824d0f9620741d78b3524260f1c91281f714830e4c5b48ffe903b05f47e2922b164629023e5cfc5005248ac8e4824d225e07c48fa853f8f761e349938fff072703b4863417da4560e4c07d80e101e648747ff8f3302fa2c241348a01233a48942ba8673076e3d7c8b481f925ae484c1eb83e9154505f6799912f0eb608ec122919d01364b44061922d009205f49094393872647249158f3316e62c248ce853f243a19dc40e922503ee1f2c0cc481d96e6011c40e81e32fa9207691591c91e662dcc584919d11f214fc90e86770f963ffc5ed881d22d2015c5bc8293075e1f643ea87810f9201cc001978c97b748ac8e4921d0cee1a645354b739e664724915912f005a07c412588e30f761e0c29f8b73075e2dba5e3d75f0006498a5d8c5fb0d352e46799921308022e425d7c6832a712e4601785770dde59f4bae4b778b0e48745bd86372a7217fc91695690ce22dda5c6c1f112ea01540cc4b89a25e15e47998055239207c4016921308021bbc4ba8785254e2134bae8b81a6ba48b25bed12f2392161c346889d0c6e54e49098601245a16148ce92a72f2a58e25bdc3af03e200b433286810bc648b45c78265233a5cac14980052e8526a61f489a896f34bac2319213005e5c844814b779896108c6274b73a43a118c5b7c6ef033125a6333975a8eb744bc7998e9d1d3e2dbc909875b03c616a40f3882f0796627c8b4475b9e6600b447187bb0f7a1e0c4268b730aaa162c91283b70ce625a4039916900a61d6c0ee4b739e6654b41d7807300aa03847ff4b6fa25e3ccc1d983e91352078c2d481e72f4645a25b5c0290f1a2d8a5b4c029264e54d43774b659f8a3ccc2c883af16ca2d9e8978f330476090c7b3919d245a1804b9897c726aa3ffc33292250b5215e42cf96df2cfa17125b2cfc511ea44bc01480b30f161e1c3dc87810f92256c9128b651ffe4d1479f916896cb1a3cbe3919d225e3f14b6f934703c6079c916979322d12d8e3c180b316bf00140394b4381222c5259ec03528fe0e1259dc1f710e21e04bae80730dde48b402b8fff27e245a259bc3af166a48ac01a837d243a0f5c1f580bd0f161e1c96d87c9070a153c943919d215a178c4944b35806a09341f7894f25ba02f2597cfc5239200d48978ef303e206f44ba87bb000a5daa596c26b06fa4ddc1eb40b587d602d2594c0ff218d08562d2821526952c8e90e8029011614cc126857d07de02f43c587870f1e4b6c3c88779290617d4912922d0d0e112c1fd840f1ffe015404880cc963b07dc700919d0c020ed42bb975d10de21cc3db878311ee5b7c8978fff04be4cf258ac3b107d615dc05a4b138476256a47ac093012223d48ce4b0bad024872112d21d24561a741f4822493f31644a964463876e0ecc9128225905e484a0cccfff01be431a045ca6913862c8c8e48199044a5244b3184450116146c0d380f1243a3f145898ab515260a3451f4225833208947e2839381e2) (q (ReplayFast.packedGroup 6 0x48ac8e481e3225e0f2c10e8f32879715fc125808b001e11aa1adc21900510a2e310854f0c49089693396a28393543c98941ab896e3b520afd8370ecd0296281815f014a19820bec02d2f2e238a0b7c7f914d500a61459169044a05bc912802902fa472491586752e4a0f2c7ff417d851645a4112816f244a00a48e4922b02fa010411d88f9049a0724ad18fc482fb47240f6922b0cea022c007912f04962e3c14182910fb203743ba89451ffd00a68e481ed245619d448d808b001e2f4c48b85751e6605f41ad8b8f07d248b40d58fc504fe00a4303972522ee3ffc1db84012e9248742cc957328664e1a0d5c1ed171e015c9158675123215d42d081ab008e0974a1b919d0e9a48bc2fb891f18161abcbf0435ba39248ac11d88f9049a0a667e295a31c3d05f6799922b0aea472433a8ab082df0a2c8b48225239248ac1ad82991e6605bc5cf86770cd648740be922c82df0a64799922b23922d94112835b171e44bc141816f01ea48720b7cb650cee30040b783af079a26a4909416f8cee2f7c06e842d02de3ffa14cc225011647241ad922b16ca003c59a8299243a0fa49168a57075e0f1c9098a7f1f8a2cdcb8d894e85330d6c5b2800f0cee1c4c14c922d0fb2295c3c083af00012cd691591c916ca022c1ad800f225e238c3e5c7b70fae0a3a1f4c66b0e2508968e4922b0cca0fa43768225244a1a742d0857503da53dc2e18fff10da4c14074885f1e6508968e4922b0116003c2ef8b6506b62e3c59a8f330f961a1c11297d90505089690e91c9245603747ff822502dd2cd61ad8b650cca1c4c9168687243a0a643ec87b925b6238c4818215225d0fa633291c924560fa4912869d0b4207b459a80f51f8a09340748dfd1ffd2cd68e483e9244a07b491585750cca3ccc5b1989d25d6484c2008b3496c73ccc915857523922ac6045800f225e092c235c02d29a10fa68e4922b0116003c5b18b6508d63ccc3e585a50d0e2ac490e921307d205bc7ff922b23922d94bec8b8f01ba0a0a3e5d22b23922d94332808b001e1a649168cfd01d23ffa235cb65171e199402b8713245a0a643ec87d50f721e043e488e3225e1f2c1d7846b00e63f14001825d2f1a46725b2c23b049a092c7e28e45225d2d8e1ad91c896770104a1b4b35805e45da597d2f910bd22d608e944285170a2c91591691f8a22d459a8b3b225e2cbc1508b8f21222d8c30b8ba296c73f1404582a1171e02c45f44b3b8116003c127803323ea2e3c3dd82a10f062f4c5e88b3b1e66039c0808fff1316487259dc05700e610cc5854b35916a022c007828b166a3f1259bc0572d912cd615282ab183202c45e64b2f8116003c5cb48b5a45645a41458fc5081e079c0f78029225e48942c690c7020603ac90e8fff07da024402c922d0a7e467412388b494ab56ac32f935b2a0e2952594c1c7038a155cafd428b96520a2c2318257245648b407080fb1ffe4874ad583ff0cd21064657428b9652038407d80f3245645a48ce8fff243a3ccc59782a1051644bc50092d7244a15d40f7867308023b6a145c24505152cbe8b4808b001e03cc799922b165e44bc134987f18321d3452c4b2f83ce2e5a596cbd3001e291a594cb2908c6095c045922d001e038407d82ab1ffe4874ad583ff08323232594cb2904d25c42594c36b011648ac8ce912f001e0914591c2a518312c766488b15801e29a252bc58d26151816231985f2661119e2d2865f0cb6119c3029501261529562d78416947b28f490883b71e5528f61d883b31e5d284e51e921e931f263c90b495d94262572529cffd1e9e093c7f34a4183b2076c00997a6947b449c12291989427284c0f481ef1df9284e8938f2f03ce4592412c4531049263e8cb82452249242e21f898e91fb038c34e45ad8ac216b4ac448d3866e0cec59f48d18a62540a0c9d4df032520762d6866280734b6c01c47cb8b4a16342f640bd8596292a05cc0b9000602f23d7c7c912151c4e97c96a28a3316ac38285188c3f000c0664583875e0e5205dc61f10fa02ea29fc2530c0e49b205dc093048e02ea235c3af0f025b22231c60707a1109e02a80cc881f30a479943d184ae57021e5c0e5218d0856981921282fb0f4410a416f8cee37f414993092e4505a61fd865c811730a40be8f3302d2022c13580b51f8a0f2c90e8583075e2cb490992d7041e07e49128f0b22d102d62c9826b1ece48b458489ff140203ec8ce80e103c607e4912921d0bf23ffc8b4866d02dd022e0b48f3302fa44bc1e5921d01163f1447a8427244a103c1d78b652426161405a44279e660f2c90e808b1f8a05a40be88f5225e0edc58a8377242616445b3440f8d1e161ca0797c722d246740c0922d27be0a7498e408b87964874799912f005a05a40be826f01c23ffc02a840f075e022c91285a907ae01cc02485910efa030c7b3884b013648b44c2919c81173ffc90e817d01161a3c9ef922d253e0ffc5578431157d103e0be816907964874799808b08c62a8c2188aa70d1e0aa42d48a3c87975a040b44377805a5dbc4ad41699e6605f404591c902d211ac7e2840f243a160c29f922507ae07dc33c83772a9212fc9d183db074a1c4c21383cb0c023e4a389c583075e08ec5b5881c8a7f11ac207817d2392042429f87132a963e4a389c40f243a47240be853f27be48b43388f3302d211ac7e28583166e) (ReplayFast.packedGroup 6 0x89620082ab080219948b48f330116003c8e481eb0fa2089491647d1a2d23ccc20091c90fa248942d081eb0cca015c045800f00524d247ff87f903a91f460f5808b001e00a4340868d245a1c3490e47c7805203ec7e288f51e6607bc02b885f0f7e1f141d787950ee303341fd844a88030dac16e91691e66022c0078029239207ac3b887d1245a168cb51870d0f8e48744268867244a19bc38988510ae61644200975c90cf47240f580570116003c014858703aa21460718215842a00a23e8d16905ba1dc479991c900521f4491285a10ff207ac02b808b001e075698a81d48ff308eca8387d7a54e58447c947d1a39207ac02b808b001e00a42c3931d075e1d8447487b380525b240398fc5005a27fc89747719e6647240f5808b001e00a47ff87b3244a161c3b8922d2d461c343e29305243a1e0c3ea86af051e17ac3e5c23b1ca5085696182151de51ece8e48f3303d6022c0078029128a1f1498287830faa0a3c528877584763ccc7e28ef32dbe4b5c2004771805217ec7ff91c91e66161cb3c931d0b4a1dc432e829b099617ec1d184172a725c3c1ea90990c4a1b1cbdb98968ee307ac045800f00521abc3c187db051e1d8e11d93de8ec300a43adc23b2a711c8e2c38f668e1b19c411246af875e0f1c377802f24250726045800f233a3e4c0e4440f947a103a34ac25f2a9518862aa862080335e0400c85ab26ae161c2f584cb036617ec3d9975328022bc2312d37b213118862af863a8c3b3fcc1218fe68227044c21684231aa10e1e01783868777322c1dd8c90814b115c39180a50ed117d66c4800f15b117166c48b512ca23492235cd971b4a36dc2108dce885319fc56440a58a5e1d8c052411982320ada20cc895169d103e90a8f2d076a483a1f4c8150d564a0a1bdcd9508510de62bc846a827b04f43b0429b86f20dec493405f8b0e017a0afc60102be21e214cc00f1add0a4600682b6842b097c300926c8413178449441ad9c9e39cc1248e1482bf1c8483641139aaa10846b7405fa866057a01dc633022500a6014803b03f600a4bc9805e833301040e5405fa45600a40cc803b25c64724916808b001e06b412e8fc500be08520d6d2e32392022c00792d724260a6402fc57d0cd609342fa9309052900ee01d82dd0076078c897922b035a4724125802904125324029805f02fa3cca104c1ad0116003c91591c9245a19ac649922b035a4724916866b0076078c897824b0116003c014869704123ccc43b88e2807744bc91581ad2392092c0148291171e0a0c01d91c92f2648b43358b9e807748ac8e4857f04965e4c916866b0116003c01d4291852244ba01dc6970d32227401d9212852347240f881f30d2906b68978199005206b41f48291053621a2148d22b03320fa42318fc5049e0a421f4c2a70052080c912922b0332022c00782a907d218847e243e9a45a199c045800f04ae56ac07080fb1ffe487420c83ff1ae106b61b581ac8797093c7e241ad8116003c5cb80292f465e1c2d44199a45600a40cc81ad0796472433a922503fa5e8a1e5c1ad033248ac01481f92f4648943398b0a835b06648ce922b005244bc12281ad239209ec33a9225040e2e3c0f897991e650a46045800f32d106b61b5919d245644bc12281990116003c0148c19050206b4916820101f61d6c90e41ad8cd20fa20ccc029035a07ec0d681e3033248ac8ce808b001e00a489782450afe0a9c8e48291079648b2148c2910fb21f543dc87c9178d000e001975e8797078c1e581791ffd088e3ec87b92c7106b68ce808b001e48ac0148625239223e40d6973b1ffe28543b887c9244a1f5414881f7081d06b6312922b233a472447c86af0bee06b4045800f1d3648b43b892250aea167c3ba8c011232187414887d90faa1f5c43888671096088c42885c50e1a4a2c0ae8995096e340a3bad1c91d3e3a7401481f71e66017c0a3815531811dc6bd180288d5f189447c91c90eea4674045800f245600a43b887cb0d5d1dc68e4922b0116003c3e592d7242648ac34b8e450ee23f123bad22b233a00a489782450c4a472413d8b8f03e207cc7999799244918961b581998116003c014862503c61dd40fc88f918320f2c0cc827e8eeb1894915919d0116003c897824518320a7413d4625a33a022c007922b005218948e488f90eea1f2eb9d8fff2f0a28523bac08b001e189447c8c190d5e2f4c8e490c702a23ccc0fb8bff24491abe5ff86968d2b4894bc18f328c4b00a4bc98625233a05bc045800f24561a547e2824716451a5650080fb0d291896045800f1926022c007919d245644bc1228c19054a09ea1adc7d1130903ce11d8234805303cc16e802881e7022c0079169245600a40f1835b244a03cc8e486750c4a3f141268c1905060844045800f165e3cca312cc2906b6489407991690052078c799821f161248ac8e486750116003c47c8b2e81e700a410580f31f8a022c007922b005244bc310c24f32d103ce1ad922b005203cc912857522d2078c0708fff0c42189433983e88c4b168476d85c5233a21b423193052eb248b2310cf33076e0fa607d921c87974724045800f2456467447c85f72e510d6e045800f06b6472491583cb1f8a09340148c1904260a0a1e5c35b239248ac01483cb0cee4874109889d24264724045800f245600a40f1912f04961f2c0de43cb8426)))) (q (q (ReplayFast.packedGroup 6 0xcbcc1e4297801e0a5c53b9447051a0b8c51f4297801e0a5c44f93b9072509be0078a7104de0a3c396800f117629921c9d3b714b50de61be8821273e635a1b5c2ff16050a6e35a9906852f1854268428f801e298a137c00f14d508ae38586db126108964078a66844714546514215801e29c2104c00f14d907f60078a6e83ab003c52d41c99d963b5c1228ece82d3003c51a40b5801e2982045c02d03ea0edcb97895a805305a458280b502d200641568f3303aa48740459225076e05a47ff8055016a00a411d826b225e16a44ad8e790f65022e045922d1e6605a405a8019055a00a413781c91f89022e0ea80b500321694014931d2cf217ec2c3829b0116003c233865d0dc6603cbdf89430c490726014825904d64674bd18aff225d02d605a8b0502d102d60b480191e66022c0078fff016a45a41019225039248b40ea921d0cda0edc1ff8d57253e35c20ead68102d107260b480b522d2080c91281f9225e3ccc0168fff00aa078c01485fb0b6219741fd81d5233a02540e4921d076e01cc724877c83ab096443441c982d2022c07d8fc50032003c1219968816b3ccc7ff805503c605a40e49225016a48b4bac96810f8a48743c18795076e0ffc30f8072816b3ffc0b480191e66022c007802903aa487405a919d04b2118c60c8fc5016230f490985912f8d02d61db85a100aa00a496687bf0f8a3f1405a8783225e00b403941d59ffe1f1c0b441c9843205a60b491c900323ccc045800f039248940fb8b96839305a4bd18f33239245a40f580190116003c5cb816982d2078c8e48f330116003c01481c9243a07f4912867910be07540e4921d239207f4912867903c63ccc045800f03f644bc953837883ab00a40fe81c9243a472491286790032022c0078f33076e355c1eb859103c645a410f870d245a1d8460c81d504be46720fec2070052161c0e4921d03c6472400c8f330116003c8b480570e1a48b43b08c1903aa08248ce41d580ae022c0078029051e07543ec87d50a9a15443dc87c92c725cd489782751f8907261c98169839248948e48f331ffe01540f180190116003c0148169245a19bc5c8859f1b020a5c2c887d90faa1ee43e487911096219c8ce85f9012a08ac32394a5019505a60fe91c91e663ffc02a81e30116003c0148169296e57cc43483fb0fad05a62d880290bf601540f181690bd107f60e4922523923ccc7ff805503c6022c007802922d2282c9a485a10cde07543ad922c83933ffc0f191c900323ccc045800f039248b410a81fd044648743388c92844700a411186010b0e08941328636844b472402a808b001e3f14779828f0fa21f641fd87810d5e112a10ad1c91ffe48b401485871e660154045800f22d25d6438685a30f8a48740ea87830f2a08ec35792e5233a02543b841c99e663ffc02a81e3003200a40e4916903fa085411195f30211088e89791c90116003c8ce92a72e520a3c2a78222842b00a48e4808b001e0854a5b95f307f63f1477987d0842b44bc8e4808b001e5364953889d051e484c80987d8839300a48e48f331ffe01540f1822500524724045800f233a072410a81d50aa25ca2112d3df0413022c00780290476099412f81d5051e3f14897854d139e1f6200cc36b044a3ccc045800f0052472400c86650ff210040f881f7225e48944ff85ab0d021a347e2922d243a08247ff8695233a3e4c2fc9785250d08264ff85930cca003c02a809107fe03343cb8791106a1f5414a8f930162082421a83af0bd910063fc82250802390c7ff44018ff2006433291c91e66022c00780290fb648b420082970fb21f543dc87810f2221449128b9110e244bc016895b0dde21dc3ba487184be4b5a428c0550052161c346921d07fe1ecc06683af07660244909952d1f891f6e02a86650116003c01486830d02487491283b70fb61eca3fcc8e3245a21440f180190cca4724799808b001e00a43fc92250d3621c470080e31f89238e4288179044921460f180190cca47241128f330116003c0148fff040e4894428922d17220a5c3ec87b90f0207ec897802d11ee1bbc7e28877875e27e23edc7830fb60a5a428cfff2392081c91280290d0648741db81e30cca022c00782970fb21e04377802d03f644ba00cc22510a2390c42891c91e66006491281f7044a022c00780291ffe5e4c916866f17220a5c2c887d90f721004433c867005110068e48029233a100470089ff1f8921468e48f3300324894112808b10a205e49168877243a0edc33781f7001e0a5c3ec8781000121de1c9885090e3467442fd54b0d2a08ec1bc912e90a347247998019244a07dc1128fff10a248b45c891c903ee022c007866f052e1f643dc80290b22217c433c601215a18dc589912e90bf07ec20048519e663ffc00c82250b6200a42fd91c900aa48940fb808b001e19741fd85e92be621a43ebcfc504761f4604892b5051d17a68e4808b001e00a48ce8095019a1e443ea87d7051d0856b0892a68033089474f8e9d005216ac2c3801903c614642f44019844a16ac7998019042a1f4496c87f9840e08923e8d1c9245a487433880290b0e16ac7ff83ff040e2fcc94f85ea842b16ac10a8fff040e4b6210ac019245a00a42c385ab2392022c00782070bd61abc3c187db051e08ec10a89ff0c6e1804200d1c90116003c8ce92a72e9d006601482070031) (q (ReplayFast.packedGroup 6 0x17bca1684cd06191f161b1833d032e04e48ac81c305c214c4b4996910322121427784fb018a035c32f87b90f8a053c18688631a322e3cbbe91cd234208f489c430d8bde0c34b1089e10dd65bc41e7810e8f8b065c09c942d02ae17bc261832b1d2e218c5cc47b98a0213bcc1247b382721eca366c66723b1074e2988e4303a6627a355d52b2606012cb7d41c385c2070c0f5c36303d515be09c853102c6532c0c582b901ae1584353862283d7020c5048197027214c4b4981912d5613ec06b85650ade1bac24841c3832e14cc19e800f0f720a8448282dd00a217bc150823b0272065c940833d06ba5a440c8848501a6035c32f86ab029e07ac68c88633156070cbfc41eba46e20b479c9081247619bc0f546ab832e04e40c880d70cbe034c19e9691056e5a4c28084ff090a01442f782a114124a040ab955d0d9a51ec26185b70da21aac3e281b104e65fe40e192f68f8b17bc4318d19219d1ee619180188f67062cc1392b28f331b94a58479782461e5444686b91a911e560918c368ca3194432684a08f23177cc4e473b886616ecb8147138682066c9bc454d8cca15320f5c1eb0e251466103851888d70aa44e3437b86f611aa39cc57512d1189619586248e5701dc4ea470d8e3a2532359c0772b911abe2e587988cb3181c4b2462388b22ff22f4c1ef22ed171639596f48b47003c4c145499d9a3b42296c3ef0c450e7625592750ed10cce199839c8a5328cc0078b5689bf4fd485c90f118a1134611d84b310f212d685c90f527e912ce7b98f8f21950c8611d832088bf3e7c1279106889b2d3c0078a2a882b01dc58e439d8ffe228c96593b909ae1354be9438ba5022824a21434389625dd218ac50b12a90bc6caf8ca284df01dc58a4251841a438a0cfc23f235d067625f838a80ef09bc0ce845f04de59b413780772fee0cac40b819d033e270c26882512ff641dc16e841f06860c546d68dd505e2303a1a1c709089a2e0c6f08da918e2374429481230966105409a839d2cf620dc5768842862b41dc20f819d04de094403b89c309a25fdc19584e3102e067c30a84b5062a0d0c5ae81230bd10d0e30a86bb02460d0c69693a919e512d603b89c304de134430a97f70da20cac31c953684a3067403b89c304de1344bfb832b102e067cbfd84df04a237846388b851b5612d46e9425189be270c137881705ba17bcbfb86d10656094435c925a89bf09bcbfb86d104de5fdc4c3832a89a3329cbfb86d10656205c16e85ef17b213448428cfe89a3239492d44bb8dba5452137c61304dd119e2e28c708843003c632426f80ee067438489c3001e0cb418f826f2a9e18fc41c97fb0c6a41dc28d841f19161084647800f08ce185435d812306863222233c00f1aae25446b84421801e35f4091842084df225c00788390c6a41dc28d841f0cfe09bcb438d891ace1d846ac81230d5d09be13787368843003c3ac967b1ab510067ee8ff905823fba137c5a316a101de0ce87090802069cbfb80770a3a0c6c11b8659274a1524ba0874b2d2e19742aa963480ef10040ce845f2fee0cac2268817033e1cecbfd89c30a0a108423384b306fe134426f852900ee2b7c25d8a81158218549c381350db209ba03bc6b9307e16ec03b8ac289bf28c4c1f8a2e89a328b46388ad91bc22afc25ac6dd026a22e2233caab155229d455386bb096a65ea210cab5144a29dc55b8aa3155e1b7409a84668803184c0ce8709063e270c52d8401177e553c193863f084229bc2688a93153620e4bfd86350a362a545488c5711d5134653181350a2a4ff453544019386225c200968714d910065128a21146228bc2008a2c89772b7c5178a8f27522a0222fc35d177d10860ce831f112e286a112cfb1044a479a1f8c3ef21c50d0ea1a89e31076137c39c41fd82c24e5a0cec1fd05c206720fec70d03f90a5e41e884110461e9ca8b41fd833a217453881fd14bd09be1ef839d0842210c40f83f083fb06740d189c32ff65b2cb3181fd04de1e541a1829704562b22137cab915b62a0c5188ac310062aaa0fec9c304de07f2203d05b247a0b1c89e422b8a2a08aa1a1caa5080e29d2112c3ef23a90676386819d0c262adc56f851515c2089440b97f715522b2c115c37f09661aecb02845e844b2b7c2968ae0833b0674b36819d2fee06741958817044a2aec5718aad307e270c56e4225902e0cac3598ab90976270c56d419d8c2606741a18351044613441129687146508960d1966300b608aa0cec8ff033a5b2cb37822519522b3ca308aac844b23fc0ce96cb28f21e440ce96cb04491e566518a93080e29da3c8caab15c62ae4c108acc8a5b270cbfd852d0be91ace1a788eb0d6612d41119365115220fc612845e8eeb4084bf290e68457003c1158a2289770b6c555422b897608aa3b8c161150d1d8656f800f1b1d1d66561800f1ae51cde5aa800f14611cb65a297668e1b14cc0674511a9ba553467442238a22088a357c6150bd11a564f393b68c8f003c52e46378cfe23aa2d1c5a3169118965a6800f1451187e5a3800f144517a628a943513c620ec26f88a50e6d168e5a38b53307e2d322a8c15b1671153e2ab96b28a9b235c64c43818e2a0e02292cb55067633aa268d6871441119e2928d988803185428a800f143a1ad4c1d86dd10022294b418a29109e12ec28d86f12922003c53a87590727) (ReplayFast.packedGroup 6 0xc9c0ff8c950316134c25d8cdc846704c461782d3000e04c4096800f2bfa08cc04480c503fe323474b8c9305d7111c9da42d382620b4c08f812d001e07fc64494e119150b4e003812d001e08ce2678139032a0b8cafe96090f3e20ac0ab82f30602003407380dd1a6d009609c81951c7d005e0968a09002e0094098819782ce04e40ca92810df627ea00bc12d004a003c00b8d911afe12ec6764017802e04b400781ff032e1d8425d8cea832f04b400795b90465005e00b812d001e349c69084b9032d08ceb0483270a2107fe0968848804b04b40078c99025a282400b81ff046606540ff812d001e212417181670df604e494097ef26be47cc4f980dd004a052c07394cb05e60c0469b4233801e28244ab8d2083ff04b40078c970962570a0cbc00f2b8634a20bbc12d089104c6007812d002e31e203ec4cf0c9e1b8cb0586af0e0d01aeb3d97bd046500861528790802f04b40078943032a04c420d80070042130c00b84b90dda04e4940815d025a143417287b1010e0aa408f812713e6034c03e8105083e02ac29b953310ad008600b86ed026204b401084cd07ba0b92010c12d109204c420d8017025a003c64584b90a1a14cc00781130911005e09c8195250204c4096800f002e3c4c266942d011200848f9812702ee27244f4806b13ae074a0bbc139032a47cc044942d088e4a04007870f0bbe27a41eb92b112d64054b3889d0804304b409880170c820224a1684471e260ebc0ca866505ce0b8c2ef802107ae013498196ab068e428418f8f33244a16a46194017825a003c64a8195026204b40bb841b000e04e48f984c305ce14c41a980172d560d5c173812d068d005e00780170aca25ac1d69671104a1b8c4e84177825a003c0bb8d591af6048ca708d6682ef04c420d8007025a003c1a182e70a1a133c0bb819705e2338c6a98ca31ada14dcb3888551afe209ccb88fa0832f133c098841b000e0b9c096800f1312065c0ff93dd05a6538466e8d5b2ce23ba46ae42d3801e337c6b496711dd235aa0ffc1950ade20aa0cbc9ad29c226ca0bbc195001e047c091856f137a20aa0b1c3a9095a1d9420e4131826204b40b741318262058c25c86ed02ba04b409c85310a1a003c0ca9281285a0224186811f000e0b940cb867f02ca14dc42b885926ea213c16986f70b7205dc05581ff2dc226cc14e896e83ff50b40938139032a47cc186800701124a044f9806b01a607fc08242d381121b6436e931f12d627ca0cbc163026250b408f8139032a0c34096818b0856538a0c5c00f097633820b2c4310856357a098c16309721bb40ae812d02721434299800f032a4a040b2818b010e065c33f84c323e6147ca5987b1023e136429b885510ae21643f487f326ea1f844279667135626bc4d889ad19ba00944ce8c410d621adc15886dd00a60c9c0bb82c905ae0bbc16982eb0dee00cc09887190b42024c3bb419782c612e4286819709134abc29b4197825a003c26c418b8dda04b417241658dda0b9c007831f0052021c2f79225322e659c6ab4163825a003c0b18c9480d70094996806a82c7065c0b282e7025a003c849831d1286003c09684cf0dc604e41719551080a4f34bf582e70a62058ca16808927ba062c386823b2c3a45847948799278a015c941865d240a155cc55911f03ce05f20b1c12d027214c40078163095a58740c5c2b118c9058e09c8195250216bc980818b02c6510c41596f121b621ec08342a38a6a10cc2df867c82cb04b4007816513a259c44b54165825a003c64a8139032a4a04173812d0a62003c26782e30546108427784fb09fe058c580944310561aac0b2967105622f5c794911f03ce627c8b04421832a54a2186c0d731210a8e007848912d9065e173812d21290596210812d861a065c09682a313b614041a0876b0ca659a436c98010fe20cf4389832300a205944c998cf134d0a8e19e98011905065e096819702720c341a081910fe20cf406b800705461c5436e84bb065626744d189a7133210acc674715832e04e418683410322035c003812d30021fc419e89a51a8a34cc4ce842b06564afc9b742a3832e04e418683410322035c003812d30020cf46388cd712ce334c4ce842b0656048ca714165832e04e41a0819101a60a8c4ed85010ed6194c003966b02ca058c19e8db510560214c1597d0825b065c09c830d0682276c0b1850109fe13bc19e8b01025a1daa241c98d11e50d8e4ce832a861b070c19e823705c20c3464187b9046e1c52186c1c305c208dc1868483046e0d8a186c2e1061a332a3dcccdb32fe353238ac9e528be3362241cccd32fe31da1b1c50d0e2a0c34444945d18e90c36b388c7283d74064160907483870b7417081eb0a661f1c299833d05c2120c63887c51412070c02885ef06c6065c09c96910322121406980d70fa2218a0e1c19705c20cf42418c710f8a070c09c9159118a1f5cb4996910f7213bc27d830c8faf0d7484892a68f73065cb4984850f72218a3e2cc0d2ce22f0a241c2dd05c207ac3e282e103861434299836300a217bc18d82a114120cf40cb81392d265a440c8848502b2034c06b87d110c6590cc15890f1242243448e848312211f460d8982b0897112c08747c585c207ac29987c50f8f0d9400c47c583860b843e28363032e5a4cb48848509de13ec3dc830d10c62e92186c1390a62))) (q (ReplayFast.packedGroup 6 0x1206693800f151d11ee7318eb703ea3812230caeb001e285a228d75723d2496433c925288930544720443582923902201c2612b8105a60b48b9687fb005c58e43cb879619cc33691e287971b348eb437583e63bfa1b9ce111c150d8eaef994c8683398cbcf8e24803b607c0e296f3125a011c2b4810513ee00742a4824d21850c36b79830c86371c2c4c84315849a3db2188c24723150c369838fc6815f120c39780af0a16001c8638311095e12fcc9885ef10ae437c9ba85f102b605d412697a1061a438a188c007090e420c12594db21c50c36b799082859748ac1e5912e8543420c871824f1ed9069637a84d0815b056c28585230e160694465996f062a02b444f88a908f611fc25b93b927c22114a8e946b07fa0dd4418843484671ae4a3441ff82d608b418841c38a3e634a0d3c4c326065b6ca1b8ef08337135449a40bd8ce6470a028cec31d5211747184019973602bc05e400785ba001c0d3807705422412003c0070032033c0cd40078032066c003823703860b840288403063607fc5e2856f0b4d07fe28684b903fe08cc57e967115cd08ceb28858083ff2e9c5e496d515d101460cd8019000e08dc0e1831b080601440d085ef03fe08cc1658d1d294a2cca165c6452ce22e2a119cd4b168234b4bb68cd683ff07fcc738c712ca208ca0ffc4b903fe0b2c37c8d472ffe2cfa165ccdb0a222c9200cc19b059605dc5ce82a10032066c16581770656001c11b831b080601441868341223a048c33e4341868257ac638434197ba1232186ccd51a7e07fc84242cb800e08dc18d851f080a014438f80288337296c0cd800706360a8420189a108a2297453887f71435066e0cd8a6885230a4449b419b8806001c11b87f114ba248c19382e100a2296c53684b91df6286ca4c813529ca223a003c40306e6001c05780ce800f100c1b980af000e3014165834130022f04186891512262eccaf58362800f100c1b980af03363454224800716fd112620180af1a82345417080511bde369c2a394248337100c1b980af089260040288461000f100c1a0819b0272064406b8007300212041588cbf12a65c241b14481833604e40c880d7000e267c69f899d09760caa224c40306e602bc150801908920144230ccd51a2633c435a899a80331c245df954f06ba5e4c00c444988060dcc05782a118fe32fc230852f0dba1dcc195845309861122230c33516351126c4f86c906ba00621b9c2e106e500668e4801922d207940f6912f2fb248921b9c6a7080601441b9844914fa2a042448a828893134c2b28a6d08922b542408ad6889312e446e8ae313022aaa1b9c4030aca068402886a706e604e41a0819101ae001c53484611502230c5418a750d6a26742e08a7886e7100c2b280510d4e11241b98a81150629d435a850b32c10dce35384030892159453680510dba23745558a312f860dca353c40314b919f68fb93dd20a5190605785648b4f0b845da458195ce52945039855177115be3228af88acb0b8416e8a491472292c52288dd146d07fe0f181fe8a6b005c06745118a221b6c37b84b9019d144644788992a1a4f8488c4481866e57a4240943089a7114452d4489acde551a230cc1714dd114652e833714e111265158ad514fa2a2cb448ad28807068487543e588622aea097c40307ca169c097444383b65e8cc4f85550dca30aa201c3e51e12079478b43e59e4a169c88b43ada866547a1d4c55905750de6353926486af076c0ec8561002a0aea1a9d787231d0d0e0678a68861b300c00b8a4885e32b642188ab68263300c0bb8a48803f007c009800b003604c2175cbb309762912098c451269904b62998018815f02bc098812d015e0bacb288c7485d704b405782e11b8a346c19a953d026a06ac3d58dad26ea377c0288c26825b3214057c2eb2c9e02bc09642eb802e2c3c057c0af05c2593c9d48c72815f0bac1708017190664ec42c884f32fe1ad429980af199e55f416e82ca85d70b840bb84c305d60bc4c9d8857273e60ec06442f1b2fe3342175cd311a8a0b4e218861528d6215c9ba939f2ace1ccc356811f06f211da119cc712ce22e1a0ffc5c1177904b6170812c83170cac09181ff0a1a2bcc44686b90316332419584b1271231d4b6a8ccc82ef05dcae7832a83ff0cac579813083170cac0c582e103fe056c623879683ff005c5a084bb1649062e3ca832a82ef0b841958017161a12ec58f4131802e2c82096c017163d033646380cc819365fc6384017802e4a840984017802e05da04bc08905d650b200bc0c9012e04c43ab812d001e250c00b851f2ab2100c583894302ce0092064c757025a003c4a1818a818f048ca704097826230bc096800f128604c40638007012e1d5c096818b0812065a063c757025a003c4a18016812f04c461781310eae04b4286800f012e03244dc89ad138a5684afe854d018e2152064c0c903fe147c0988453025a08ccb7b9403009a0f92119c007032d07fe096800f012e1d5c09c850d002e26e44d689c5139656840ca953b10a903260988757025a003c0c589b9137a27140648e96831708cc0988c2f031613341d7812d0a1a003cb04942d01120c9c0ff82e5023e12c40f183dd11ae197c7a380010efe203416986df2c4a1d7c45885c908c251042c0802f24f2614c1c242d3801e110c674418b825a003cafe9609018a) (q (ReplayFast.packedGroup 6 0x12423b9887003902b62618007090e068415580ad000e0b5486480c312f502b6008836106ba26740aa8237000e0c8c26184870556199400d81a105aa020c09491f32aba4e1c25a80cf009211dc35694bb21c602b46098bb715f60cecc7f40ad8c36184457780ad17dd05564bf823700360b840a0c00705aa292c5228a3f146e2924285861b01bb12e414d403d973a006e17080dd007a006c0f180291e663a7474f84c90c6a627c2f7897d22d1037601e81e30342001c16a981f2c3d0176792915d03de478201ec01b054d007600395c08037004415581e30342001c16a8361034a0cf400e803d067e4e1c94d865306da03740a0801b0022068415581a5067a00f49c3833f2536194c0a0800703c60db406e8361010a16cc00e805d05a90506255800d01065ebc8f984e52ab9017643185870d0e158c43280c2803701ec98c908d3016006c02e81410a8e158a0a0c007206103760e297af238900f601e8235003a0aac2b4403d846a0aac0a0836b007a0374097403d802208d415582e1034a05041ae800705aa00740f182370342460c1b5815508e23d8c8188947057620bc99f833d06c2137c01e84d3263217b4189858909da4414778830c89bf03d409744d385c2007411a814103c60dac0aa8007055608dc0d09183221e11c631095ac82ab06841558007230625fc11b88630296055404180f50d3a563c22a847706561484269847086d7001c99f9772828308d400e8140861b137c3584235803a0aac0f181a1000e0b54186856e803b0aac0f181a1000e0b541b5801d06d60b8415581e3000e1adcaf9809b26ba15d411a46b78556001c77982d48d630cac5ba876d0d760cec54146058022052c45a436b834a0b840f1800714820aac0d0800703c61814b458b2905fa25fc11b86b125de002c050810b020a1104346814b02aa252cac78e6908ee0cac290805106d51ac60f18007165212d416a46058806026caf9935d0aeb3dacb5a45478d06042a0a0c00705aa06841558140834b151c15581e3000e0694736856e834b0aac00381a505a9151e0038237064514de968828087f32d240078a24830b06141fc8007001e1b02291c3af0bd5031e03b800f0a1e2f445e780c71795143e03b800f17a2003c65195cf15d5138603b8a171476293452593ab1489137e0bb80ce8493398c71282491cf9134e00382d5044212cc673832b12e608f48a9914108ba40ca238d1b3207611748d344659cde39ec11f8e228743433c67d90ba87173f448a5824323550da62ba85e8862f327c6444315ad220bcca6542a7862e0d9c00382a705aa0834584800705aa0d9418a90b086bf3b641268f24862f0e2c1b390e2854f0e2c00382d507420c5c153846506be0da418b800705aa0d7416e82e1096a44f48ba933f05f2258c7da903312ee0b3cabd81dd21ed0da6232800705aa091412584b506d2462a232c00705aa453c25a91e7047a46bc1b4c2f912c611947da435f98e2186430b8cfe854f0e2c1d0912d054e0da41af800705aa151c070969f308e001c16a89490c0a0942101c2032f450fd600382d50a46158a1d0c38b0742001c16a836506ce307a1d0c3f507411196160910320890e861b283a087eb001c72b43a189be0e2e00394db10f2001c16a836505ba5bcc25982e1000e394c16e93572de60d741b294db0c72236c1d0836706c201dc818933f03ba0fd494a8139071643ea1fac0072e0e0b521d0c0070c72119419583a10eaa53041b387450ee90e86a6d800710f20fd423283a129b6001cb2a82b90c720d341ae892309a663fa232c3a1000e18e43a287490e82394c22986b708ea27bc232902f01120b741b282e126ae37e451a4465800e18e43a487450e8227bc23886010d6e0fd600382d506ca12ca1d0c6b1000e0b5431c87450e92536c30780b102ee005c1d08c7108620fd4592815d08ea3bc408f837d08ca555a1fac0b10a12056cca687a326ea208c42b83f50a6e0df425796a48743001c31c874502ee0e84003863929b61d14358965505721d240bb86b70a1e10c427082d48a1f0d9c1ae8177000e0b54491850f07421ae2287c0171a8e234c28746b9802e057415895572c5e1e7449c8b868d6f1d5426e46b198d2001ca6d965505721ac41588c7a8d630d9c85d46ab80ee4f52353c6e3068d18c631882d48cfb427c84182431ed9191684190bb0586439a2f8c1ef1df10d860d9800f117d06ce0d98942861325dc467427b836a06c4c4b963705a906de13d90fd05a906ce16e893b0612001c16a81b1036606dc1b0890703760d9c7ca436186ba0c26184800705aa06d40d88361254d0c262f881b5036e0c2449f45f1836a06dc392459b8aaa5b5a0c1c7ff100a4b2c9f095af0305160600881b52b8d15beb7981c5008e09fa2b4c007254e0b522b2d54b020915269a198a50d521d4a2a3c00705aa137c1b482a0835704d40d54539844a25cc65144df800e137c16a452386d22582174c70905d109fe2b4827f05a91446132941e85030a04b8a82d486530cbc78f42ef8652506415887ff100a1fcc9f082ef0a71134625c8d3a86670cccabf43818b36420a16aca4f001e30641708a4f09a2293c16a800f2a86306219cc33907025412177c4d709aa0bba268c01718410a660b2842b084a0a6455e442b9ac6003c559416588560594218800f155d122621584311941) (ReplayFast.packedGroup 6 0xcce136827702110cbe03b8b610242358a194c1210d790bc65938a2109762d4a16bcfe922621f0477f41d583aa44041278f9883ab09141238f7c824304840ea426f8e5e0c7a090c26f02420ccc10a426f824204d40078077115a2b5a0c1c127187d04861ef800f00ee04840c18ad30726594456a83191515060e09083df026a0cbc007991b03060c649b48a8e8307646c090832f001e0d3c3b0850b06aa576c4028183096e4f840628aa90a760bc455b855d1f090486137832f026a0d5440293e10ffe1fa49b584d70a760ca41b095db095e0cbc09a847f05ae0abc090800f14d610c41474329865e04d41aa87ff0fd2576c23f82d7055e12bc40293e126d6135c29d93c307be4da41f2800f06c22b3419486ad031629ac2188ca287cb003c03b8319080a2a2c9e18a8887bf0cbc007834f04de1e8c1ef8325080a4f0c53343df84de0ccc1ef87a3026a0cbc007834f06c20c949b583552786135c4028acf27c20d7429d83e50add1e8e137991b04110f7e1a7831c824304840c5406b87be278c307806a8f3f001c0b4479d815e1da237acd23001e2a2a2e2c5c50de91e662be932e867f133c19f479795aa2b5c9fd8a7c8f2b011c02081088eef01040e64775802e32423b9c577076a17a2115c0771ac635dc6c28d87045635523b6cfb71eb60b147ed475fa08a46f416291ea8eaf65e426f4755810e04222b7c01902dd14dea01811f137d08ee11d85368a7b08ec29e42d5847615ba0ffc1ff05a9070e0e182d487ef08ec1fb402180420b5200fc01f05a9001e00382d48e4708ec391474184762952395c23b16510fa61f482d482bf08ec0af446b847611aa239c23b08e51ca611d9710867b0cf416a432b86560b5201dc03b05a91c9611d92ee8e3f2ffc16a471984764cea38bc23b26a10d3611d834c8e2b08ec81847138476422a387c23b267d1c2e11d929c860f08ec18346fb847640ba37cc23b217d1bd611d906c8de708ec72b46db91260b5214dc29b05a91b3611d89708d8308ec49646b98476552a35bc23b26a91ac611d933288ab08ec22a465984763d9a329c23b2371194611d95a48c8308ecb13463b847656aa31cc23b2c6518d639582d48c6708ecc36462f8476629a315c23b2ca918a611d98a282ab055416a46218476609230dc23b2b31184611d979a8bdf08ec72245edaefe0b522eec23b213516ce11d95068b4f08ecb794575ac7a0b522b8c23b26b115a611d935c8acb08ec96b403d807a0b522a3c62b05a9148611d926884e709cc16a427584ea0b52135c26b05a906fe0df82d4839b08ec0e6426d84da0b52133c26705a909de13b82d484e309c416a431986320b5212ec25d05a9098613082d484d309a416a426584ca0b52185c23b0615098e13182d484bf097c16a425b84b60b52129c25305a9096612c82d484af095c16a422f845e0b5212ac25505a9071e11d81c6838b08ec0e242ad84760ab2118c23b0461144e31482d4854b0a9416a429f853e0b52272c23b0c71137e11d863a818708ec061428385060b5213ec27d05a9134e31982d48383070416a44c98c5e0b5213cc27905a90c8e11d8322864b08ec192431d84760c7214ec29d05a902fe05f82d48183030416a422d845a0b52106c20d20f908de11b82a686734c143d7416182c20ce2250d02d20520b3c81144878c0e0072008c0111899070e00881c2890700443cf4025802200921d6c011075911c600887b2832f00440cb445f802219421f4c01107d1017e008805e88130044b75438f802223420c9c01103250db6008871686d700444f9435d8022102219fc011105504860088120867b00444af432b802227aa01dc01100750c3600884a085d70044a0042dd80221962042c01101090aae008899c80470044011429b8022524a11ac011183508ce0089510834b00447ef41a18022537a0c5c0111b6105de0088f30810300440404155802260aa0a0c011263104c600885dc825b004440a40dd80224ab2064c01126f502be0089432815b0044394403d80224a0a00ec0110ae1006e77589b7048a117a00cc2dd003628d4056803d0032006c0bb80170a1a007405784b901922bdc63896d51819032600d8019015a00f40bb8017003a02bcc4184b9002e2204241885510ae21649dc9375109e1bcc37b86ad0cde11d408f956728de542457e40af8a1a005c17085a718122be46088bf5090619c46a740ad807a14cc17080190036068400382d50c820cf40568177019202bc60740c98036006401e80dd0192302a06ec03d0032006c06e8bb70dba50845f18089054e04b206ec019007a006c17080ad000e0b5435a993f1a2222a2056c00705aa291c5258a371492185c28580dc807b02b4170803d2fee1b441958007003218e440b807700360b542f7823324522d6491140ad85c2006cb368a451806033c9b387f1003a24f4b84832a803b2e4c202936715ca2e84b288b9480330b8400c897f046e006c19581310282062c17540198022068415580072306130c4bf823700360b841b08487003a02b4ac781550a262674b62801908ee3bc40a5926509da13bc18985110ac90556155800705aa0d7468240ad803a130c003848705c208dc15582d5001604a405692ef254d02b600382d508aa11dc1c780490c761804259401d8986001c24382e1046e0aac16a80ad21fa1dbc04d80c326b2))))) (q (q (q (ReplayFast.packedGroup 6 0xc2d740678f6a5cb2001c14d00de000402f92b100ce15e40d4863104c609dc136800301021ed43de884d03025b1434f81bd231647548f485f906e2154a0dec0010c6215e41368277256202043de884d03021b4422d8683037a301c8ea41bda3aa0ec48ed41818002199437685c30b3a0602001c14d00de017c00092b100ce15e4318866504c609dc0de81d70b3a55ec2d886ed0b8621b443787c90f6e5cb49318f9700063f2a0ebc001037a0534037805f2562019c332826304ee076c2bc91a71f9a081404980331e7653440078376837b0534037800100ce15e40d4863104c60dc40de87bd109a075c2cf93112eba1bb41da957b2d8a1a7c43585f930923c620ebc06f037a1eec408814d0002019c31883390dda55ec368845b03b6301c1c381d707620b0a19cc06f037a1ef4426814d0002019c2bc86650b86171c2ce83b50762076c0eb82c38d06081479e41d7840a3d1a0c0c2e303b5053602f827300ce16e41368fb300de1e7a085c007063d02060de972d1f4d01be000805f091e019c139826d03e607a48ae81e30c620eec1a9406780be0004318826304da001c037808100ce078c085848f03020eecc4f410b83c605341618e871d0a042a0a6c1e31d5e477c75881f1313e05347a0406780de020403381d70586496a0ebc06f0102480a033c48f00de020402f80010c62098c1b080070f3e060419c806900ce075c14d86a1095a0eee38184690da10ce6037879f000218c40f082e32af50606298852f09e613d41a583132ed23a82040c00106c216ac14d845700be09cc04087c7040e042e0a7989e8103000431885ab0d1a017c1b092b10e02081c368958b02925e240ee846d2ab252cc009808080df017c000826304ee042c20f806f0d020604000805f04ee0ce40a4995a86731c04195c00705c906060a58180821701bc000826d0d1a476c8b980010d021a3402f826304e60794b23925323524ac419c92410f6a5862037c05f0292437a02fc06f06c2042c02f870309050c6e5508a9f15262a6418d8a94832f001c0008631063d042e02f806f000218c400386d106c2065c18f405f84e60e04003826d04e601bc247800100be1a3408586310da262c4b6286a105ca130c90d8145139a01a4b5e410b8002017c346806f091e09cc1368007094a133c17180ff0fb205a202fc05f00de123c000827304ee09b41b0800705ca0cac38087030d365e4c085886302d1042ebc9814702a202240858169260239a4256405f80de123c00085130c6209cc13b826d000e0b8c36884c306c201dccad8755028a017c1a584af316263fc24d89cd0bc60ca41dd405f8a5e126c4e6868100bd023e1a289c1006101be139830880631af43444001806200040ca83de80630004037826304e6001c2ae831f011e15bc139806f0612163c13687c10a6a157413182770fb61c04b8780310dd641843379066806300c48a546eb806e0b048c98fb72406024cbb788f68abb1d141844409a2964184163925a87e75dbc931419da20e067481d43df800201bc139818d0975067616391b2831b52ec35282bd1ed20632000c27304da001c000819d010e05a20cec1e302a25e1c099400180de09cc136800103c604bc1ab830931621d14247989f0e06130c3684001800209cc03783090e8a001c0b482e33109000600380010e8a163c06392f48003001c00080c785c605a2000c26d04e601bc19980070ff21ffc0a9826304ee0d8406383af02d20fa41f982e706320bcc00087d727d211dc0ce987531165c3c20486eb09ce486c95d88a0800346cc7ed8f4900021f344294333a22e411416391ea818f001c3ff815300de098c06393e908ee11d4c3a84e709de16441ca831f1ed200341ef40c7800e1fe43ff806f04e6031c1f983190aba0ccc3eb90688abb1f5c8a943f3868a1572199c27307d2054c13682c71d8a3d241f983330936273450598b887e709dc7ed80ed321e403c92583f318751ffe037827309751fe60378273028a1fe4a5d84ba8ff301bc25240c7818e06423fbc12f02d11fc652f87e18242286a0c8ca17024228ea037c14f0292052c0a1826304e609dc136800703221d14247831f05ce01bc08247db8e8a6212037d09f1c823db484190b11dea4b0424d80330126423c02b806f264906460a481910b5e61d493245af84e619121f4c7db2c3906460a78149028609cc1b0800706324f743f087c707d20d1c3d181910a6a035c3fb43e98a8e134c01d80af095a16bc1f441818fe21fe416191931f6e3ca40c091608ff346cc7ed917d03023d223fbc56f0cbe1dec8a887f1a40e0b0c93047e192b23a2c3edce5f05863b0a1d0c3a1213d1f661a9886288bb117465147d7a7ce59cc65b47d39d8219bc75b47d19cc6274c75547c79d1a398c1618ec482370bec08d82b68f8b1cb41a4923320aa0b1c89947c18fa641123dcc0a32d751ece3969900894b09cc1c04495892a12940ab47af86120f960a4864486130c2488f83e524111e8e3968349247a44f416191fc8eb347e416192348d7b1af489d82c522351af616382c123f51a26824902d058641622aed3dd2e0a5b0c396840689773ebc84144afa28a417c160920088ff451492a82c720bd0f96163904a87bf61d434482bb32a10e4e3ac8393001e35d45a5939b19c10e4e54a8121144d0d5603b8af502422f421a7d5cf1945) (ReplayFast.packedGroup 6 0x39dcc4f915686474a6c3b485fb015d042e191810a8bb706ec2e545258e4219021d5c5251b250c2e1d5982683cf0c2c8b581e71e690c2e0fa830a8b9f173c89a45d183de41aa2e7d0ef03de3bfa2e6c4eb2d5108c61188bd08b97452c87b81ef1e11171e1b0832506ba0c72123c76d048e497c2d7d205058a4192175d19320760b148d941d586c20bac0eb41c98b5e07240ea82470be243a22e1d1512362090c7ec45afa1e6451c0f78f0483933df47b781ef0391152e1da88730f062cda296c52d20f22d4c19a8ce88a5b41e4693439f8136030a16ec077073d08661a897fb0e12270c42e821905ba553a1cfc51d30c10b763fd859b0da908661b089c3098e01dc3598a0f216e086416e84ed2a9e4e040d1854b2cc6242a16ec2dd098e20cc95e42dd9f4201dc1b08a0f098e270c35990b704320b740db839f04fd0b7650789c30c0e169447d42198dc6084c10c85d10bb61c245df8283036e0db404d82dc873f631c53f8a0e84d3083c156405180a209a40c2c20b0e510146105818500a2099cb6e86cd0a5a0e7c22b84590576173a296c45708b20aec2e6439f80a2082c13381c500162cc42ab824701e639ba028c20b030a114c22c84f9073e014227cc4f909d2165c2e34051841601440c2c5a704d50146229818525d201420c2c1850927114caa4445d801e2ae218fc68d21590146229805119463aec70a83ef1d1d06160c298510b5e061418f8a0311820544000845c863f06140a88e34830b061474e42bfb28e23aa0c2c493093a0f642c683d5118216bc1d781b108a601dc2f1800104b639bc2e187ef057e0c6422785cb0b9a173c2be83ef0bee06140498ca30a5a2bcc59e42bf8002001c22b8459063e0afc39785cb0b9a173c2fb852c8bc716340e689f10d81173e7038e21058a384a2e6ce2f1d720b1474445cb9d4e38b41628e828b871a1c2e68c5288bb382471c8e3707de11722d7c49d0926170c1ec858d0ca216ba2e3c7512b21170e24e84932fb203d41e9445d88a638dc71e845d1c4d16be1388e9c8b57397c73185028b3f002c39241198e0a0464256434380ee0d0a2cec61d1e9d144e03b851d0a25158e00580f2875307140e3800d075113d627a92a68aa71c9400595748a2714f43a844fb8d261a3414144f591f2584496144e193fa5aec0db44a58a12459a143c4b7050d123e5028a5e88430064210402f805e1dca1fac3f505010eee0da83ba83ff0c640ff44878ac609f203ec71b28ce193c0c5954f0dc61c1c340874d05e601f2234c3610d5d029637380a488ab00643d843dd899a0f721afc77b0add09e6961827885071dbc141430b83d23c42153d16d226e079c79b4231802e28ea0cfca9d002e360a0acc30b064a0a9c37c863900160104329815903f6084c39f87470462067c8f386f9054e18e400580410ca605640fd82130e7e1d1c118819f1f62091c8c586f90c72002c020865302b20a9c0fd82130e7e1d1c118819f1cfa39ec31d8502833f067c508845506be3d1222ad49b033e0bd422a8fd722f2495c967924688ab115423485c488d73b9c7c64469849a386c70b8ee71c1911561268e0f1c323b9c70e42318c72002c11882a70df2067c7d88311054e526c37c8fb1230a194c10981fb03c618e40208f2122b647741da87be833f0f7c126819e87bf3e7c1208fd686170d9c37c82a705e33db4871824d21610b7e95097ae854f194c22a82df0d61056627781590e8a194c23982e30da105660ac846909de11cc32986f92d2e0c2c10986970c72165c36986a109ea13ec00481fb08d61a7422088af24363f1a0acc46909de165c0d886ad08e65a5c18582a707be056403b831d05ee0eb4b8382f10242225431b812109623c0c9378aa12b7e29ca178c5290c4a2fdc178446985c6194a1efc16706390eee2d2848684ef09dc37d438799ca005c539437185fa17121aac6b902110ce617f864085870b9c13742778a3e0d32136c007192a65fc63241eb89c2003c5ea8aeb17524e6c5eb41bd899e0b8c3568007063e1b1c3808345296a1cb40f5826d037a608c13386c884e707bc0f68f1c84db073c41641eb800e0c7c1a294b50e5a05440a582e316765c140f590b4837b06441aa800f17765c7c5e7419780ae05f2099c0fd01e209f2042c2630671000e64c8c6516224e6c64b4001800218c400180852d8e0b8c099408586c2000426481970c62001c04282c3026606f4001827304ee09b4171837124ca15840a4808102960784031810486e3101c1a9c329067332645888c9718ca4e6c52f42c3832e000431880072c120c7a14dc0770f2d098e00787e08267000c1ab81bd04e609b4003816910c60544136827300060d5c003813302d1075e2678706832f000c1798196837b000c00381bd03ae0bcc1a341d784da098c0008681000e09dc1398631000606f41b082c305361a3433281d70672046c352816905c6178c1a983170652297c06784b7192e32644998c9486a701dca5c8535029211fc5318b1d085a298219cd1d124763f2470091a283af078c35281db025e052c0eb42c3800e00042e785cb05c9075e0a884ba837b000434080030992144c1b080af010a1d9c3548f68835344fc1da8f0680bf050c0a785b48007017c0014181815e563202fc14900bd05360a49082800709cc001908281033ecc172406f8296218a001c05f0292)) (q (ReplayFast.packedGroup 6 0x4bc0dd823700ee2efc89e960902ca106404b814c82cb04845fb8528829b2a84539833b1441025e0358319025e06ec89e8bbf046e003c0a680972b9e5eca04bc14d001e01ac18c8237025e06ec0188bbf0ade0a2488b9609227a398c7308e5d07d2133c3128529164e12c409186df2066050c0a590db012e077c2ed90f70dfe0b3c16884ad05920e6c42187de829b01ac18c812f03760534a01412f80d60b8c11b80770b9e04bc5df96090322118400795cf2f722ea429b8bce825f0bcc3d74119a85a0d12035c237063a0fa40188001207201ac08c812f02720c2404b82b90ab2159c0ea942d29f904be0a493dd0c89046611b95130355025e26785550abe58840ea406b8f5e000481c83e900620b8c11b84cf00ee0ae49ee85590ac2159c37081d502322bc42f583a307860f04097847f0b9e05945964031846e00c40f28361099e01f4a3682e3046e0c641ae80970c4e18b411a81d50e1a0ad435b82f905e65c1c259834d067e252403587f0812f0d841ae831903ca133c03e823703e20d3438a87a9067e0c241798407091e025c18b41f186320794267946d05c608dc00d82f90612076c0b4814930250796171930703ca0c642d383a90d9a091c39582ea83cb08dc018c31d006106ae1a4872d0f464f742034113801e187c6a98cdd27ca3572058c0770856005c0d5406b801e08dc18e85c706c2133c03e946d00ee01ac0d580970f52187c6a98d55024602c40dd800f06c25d1c3d087e305920abc38682350f22322204bc1ab09c60c7408980968357003c65183f919be4f946b54113801e02c421681130c4a338c6bf833b0355044e091837f052e50d204bc00f00ee2d3c6bb832f02b6048c7b885a280d7003c11b8077002e30bc04b8d771ade358c0898d55024601aa08dc829001e005c1c38d87066e1bd206ec4ef11c100c6000903906320d84267807d28da0b8c11b82a5004200c42ac84570ace1c34370871d15e2075408d829127ba0adc08c874b08420034311918d0e5a0d2422081690f8a1a6498080dd221a473c163904081bb03740a8875520e9037615382d703e20794788403186c2000401082a50632133c03e82e3046e0ae406e869d0d2e110431f803100f609cc08f90db13de147c2a0850108421cb41a48479236e0dd43ac913486eb07dc1ba4273806201ec152800101ba1a7417181d7093e12ac24b9039099e055c076942a80630a9400080dd0d2e1a742208361099e01f4a368031280e198a018c2e3099e51b40ee82a50002037434b863f0d3a110418c82b906c2008403e823709de1084396834904e61af4018806f08f109ce18c8361099e01f417184ef0842147c152800101ba1a74220930704e605240a590d3319111e603b85cf032211844df8baa84e70c641b084cf00fa0b8c11b842106921cb4a3681dd054a000406e869d08821a5c15c903920ae198c2ab81cb02d2010413985e303ee3c4206ec3190572000401082a520720d84267807d28da0b8c11b86ff01ba175427484eb09da13bc28f801d08421cb41a484790c46124432689f502aa05140a1810f00621a1c61c860c8c9b002486d97d5006111e632684788ed31d2497d46cb83d2456a33bc6c30d96007205ec7690cee02f23b4d2150cea47023b0c0410c651d5680c82c721990cd658c8121191d07b60f68168839306ec0e4404b8096121a0c9c0df017e03040c941fdaa7a0cd43d592cb0fea215480881fc8e77003c03b8b4f167262845a9452d801e14b2394c121001e287c5198c5d145d1ace0078121143e28cc50e833105c60642245c0cf0a6a1cb45b8848a8baf01dc4758d211aee14d4359428b8bae0a2a382c00f032a28aa30ece550482391a1a7c00f019e067c1a7861c8bbb187c0908a9089af135c079455185f60c7226bc5dd21a5066e6a784d70335135636e800f28261cec44784d709aa1fcc9cb8a5c82d703dc12840a782d649ac28180a700350eee648801714bd05761dd815d0aa10eee3b88a2083071cfc3a3858906c2029424f928f015d02969e983bb0c160292094c1290305175e43e80b888976334225416195422a74543816114410d8e03b8209163a175ca71889b0d490d3e1a7815b06c5067e54e819f1af51bee09c83488de7113421883f88dd7048c6bb46d5953a2a4447582db15251b0600780770ee91ace0ae86b3169a49bc95292c48d67573c82846af96a652946c844d180ee003c0908a2f089a1cdc2688a1c8c6f01dc6c1826d0ec114b631b861c833f003c03b819f0a5a2d4a354cacb001e35ea352c67f14f510a603b8cbd18e217d49eb842887bf0c9c131c07704c6324452f8b711621073614290b9038a0f7c7eb8fc502b2526c35486a51f9a07342c68fd130a207ec2358ed8838b0a14126823f245646bc0ac925f038a012cac085ae838b0934a4d9247039a07142c6925730a207ec7a292cf22f11a9602586a48d53071436686a5ab021db2350cf532e4a3f4234fc36706491a2628185ab058e38c2320c24705d518de03b867f02b6573cb3a8d828c3b01dc5a78b531442232431245f980ee29cc0cf8a9927ae23aa296d5cf1b05141e00b800f16a633a429689be83a301dc2e78a37147628e4521850703a117c675e8e7d0496398a2e7cbd1001e29121b8c6f30a7a0bd417c83708a9300144ba430ba532152202fc05f0615079e0f385ce8bc7) (q (ReplayFast.packedGroup 6 0x96c042852109ae0c92042c12f04b6154c09b82f9038a02143af4137825e0be4584876c825f0be43d741238a5e05240a580810936041208ecfb71f060b047ad40db81b6479c333867523d1046e7458e5f058238c208bd2a32dc9044e2998219019d031e134826a81531264ab5408584161caa041c0830a26020c9958601010a1b145f2408580ee020c355852500161c5c1838d392749020ea7c93a5020601dc27a407b888a0e52035c67f0d521a943128ac7323623aa018c1cd2391008e035802300620b8c26797052da64ce422782f905e6005400681372cc250dc03d8745046e0c64041870111ce3de41b9816531825ee40dd81c901fa0832041c715090d01ee01880232e0a0bccb30806b00320212037c2a50d3901ae0118031032a0632013c345138263fa011c06f099e0d84035848300460b8403d8083010a0b8c0189437001207640138597038e0004ac8825b2dba4c0c98382e70e021bf4297958d0152486c0638795081a22bc1d780b3022e046c08991af1e3246ac0fb89008237490c8b88119248e0da479d41179f1a064435040c7ab1a104c16f40a9ab1a0414c6682de8107133c1b0806b09060b84041834b31fe123c00782e1099e0d8403584830106008c001408385c22efc0358361064e133c17193cd006201ec2418701010611840908b968107098c2e582c11e1901ee03784cf06c201ac241802300621bf417082e31676020c03d8147028204743028325000205541168487054a039c05492d509ee13c427e83e30626180c3b3834a80df008c085406b804600c408f86fd05c2042c0358bbf2a420f7a035c2e1064a042c0a1814b029200c4171952b0e02133c03582e100621ab417181eb02960524a958701099e11ec221993880d70004b0495fd185e074c17a806b0cbe14d41af915122f63d1c92e8f15032d01ae15288fd090d008e018870105c21ab417183610d8e008c32780c7068e045c08f952b02920c7403582a5090a01bc0974117899e0b841b08123018f0d8401880230c9e1b1c17086ad05c6133c18c8653018e120c05881bb0236045c3f8411b869601dc7148e2b059a40b4c4f87e502ca053420c84a10f4a559c59340c780620b8c18c865306c2193c3a287010d8e0b84356811f0296050c86d81d9016206ec03782cd0fca1e9441f80c702ce582489482f50391031e03b834b03ce05940a684192ace510431240b185c2031a011c0310e8a1b1c17082e3099e008c2b7811b0632194c0d590d30ae202c20d5c36109060d2c15698ff0f820a244a4411b80620b8417184cf06c2046ca958123890601aa08dc03105c2008c1a386c70e021ab417180770246047c0a5806b025e046cc114123899e0b84011836109061eca011c0310d7e1b14363870105c21ab417184cf06c201dc2979551296a008cbc9832702460d14241811f2a56052c0978863050a1b0420a8a5d1e4e0ac41c38a7b12565102097c0770b9e005c0e841238e7e1d143a382f705ea0c6432982ad090e4424091850324d65782091c4871cde19240d782c10c39045e091833481630ab425a406b80620c740de403185c202c4018806b07c902c6018806b061100c6035803102160b8c26782f905e6598405881d72f5a1b941bc801503ba58241928001080e0594bdc8117026612ea08bc4090b9610f416381f51dc902c6018844f064a000417184cf022e15bc05892650ab215842b386e10bd605240a193c50cba0dbc72083ce816301ac01880b10215045e0188325054a177c018810b05f201ac192800104fa20bc03584cf089e0b8c08b92e727c6139c28c814b0fed045e018832502160be4035800104fa045c058c2f32cc2101c085960906a501ae018810b00d60bccb30832504b60b8c981930705ce0004b0483531f9248e491880ad234501ae018832504b6099c1719303260e042c173800100d602c44ef81d70292052c372856f020a4b640598119025e044c0c8cfd70cea3f42097d1af0cea46aa08cd2470cea490a089c0ad22f23d1496792568167479c7d891d5015a462a058c031064a096c1719303260e042c173809780020bac3b680970b5e02b482e82c523fd02b601a809316560fbc48440978126000492f924b20d2202c595406b80620c9412d826705c64c1c08582e7099e0d84332946d00d616344ef97d5015a0bac3b6875f004e557c049801d0be608a43e787c90f1a1f54059800f052901ae018832500020b8c0eb8361099e062c332825b26064c1c08582e700d60bac3b6809702a243544ec90e2812f00c41928267099e0b8c1b0818b03ae125c035930308ee000434b863f0d3a2774aae836100ee120c220809704560c6c1c980b10e6a044a04bc0770242059438293c30c4901ae192826700021a5c98398ab0292052c2ab98cd103900c6171806b00620c641d4872b012d00c60188119296a15bc171806b26065bdc11b807718720a4404b800104ce40e406e812f0322046c3964191a47a47f4162905a825f0b8c267811f0292050c46090db2972630439686b30d92122c51d411985c601ac11b812f0232277c35381d682330b8c035812f046e0d1c03582e3006208dc26786e32aa21c1c08c8a56812f4c1c04b412fa60e0c6417982f5012f169c366864080d700c4171823700d61c8418c83e9025e06ec731809705e60bd418482ad04ee12ca04bc06b0632) (ReplayFast.packedGroup 6 0x43da82e71012438a049c15102960104c9a84ba808301040a88f6c80cf004c25980b68083019c00080930082004c09990e280cf019c02080ab002612cc00d836504361a3c1564067815a0104055801300ce12cc12180fd210502ee01182e480cf02b404980410156004c000827d0db6453c92b80e724a215e480580bb24ba08048bc81e92a1e019a05dc35b268d02de000827c815b024c02080ab002646bc00084b301fa19f2049c0410156004c30784870036039c08082a5015a024c8838ff5235215fc4c583ed09821e3c3bc8979236208048aa81e92356162c1e685a529f9024e02080130156183c243801b020204cc04983ed21b1024e2fb80930082004c055860f090e006c07383f5016e1e1c3c787c90ef22c5c17380bb04de1b5a05dcfef268e21d48a8820121ed02de02080130156183c00d8133016e00cc84140ad8082004c055860f090e0404073801b02660c1405d8035015a3d6405b80931fe902b600980ab0c1e006c1fa909f0f1e1de405682c30f3102ee02080130156183c00d8487234e450480185f700663d643c387c9268e21d4924820122e101060a880dd22fe5f64055804101b600041089303039615cc08c90b121c6437c86a85f70cea00d41f780ba823303740208211039615cc9819437015645fc06d80012fb204740918225060a046407f83f08247003c0498001000e01dc0918119006a02dc3c5878f25b61de41c2838908b604bc92b85bf0462143a097c5f70cea1f0c92d412381260004055801323ce475405985f7006a0b9c05b810b0f1e1cbc181411d815645fcbec804101b6001c00082112606003c09180ff2162047486a41238d3a0c146b2411d801e03740208211260602ac8bf80db000200d408e83ef060a03fc871411d812621fc05b40dd8026054484f40db8c66021204dc2110331023e009917521f23e72042c013039a479c1888fb081030bac3b6823f0ebd018600080130fce42ac0dc80ab04f9004e08e80130046026c03083190002098412a800706c20214040821d011e108408283471af203741559696811f06540424081813601840428139063202040ca88bc810b021404780130046026c0308319000e033c06d86af0901036e042808f0026033c286809b00c20c64003815d04b659d444085d710ae4dd40b9811f08ea5c143d9408f8026008c04d80610632001c1108160810b004c011809b00c20c6439440138136008c00382e50026023c04d825b04aa021c10f401381b6155404d806106320214330801303c1036e04d80610632021433080132992018438d809b000e0c64042839d0c0e04bc047802304b609541a288bd139a0b92047c0850c0e026c0308319000e036c08e808f068a04ba08ec09b014b008c195408f8ab2026c0308319010a5d241308255043a0ae4082809b04b6036c03080a50632001c0a4808e81b7026c030871b014a0c64042974904c20d8419e40a5810a181c030809b06320d843a38589015e0292042c0610e36008c04d800705ca021410e83190ece1b9c15c876b0a5e096c1a280db061255740c3818281b7026c0308319000e1c6c3b583450c16008c1728085040e08743b386e7094e12ac29783610292036c28f91ed2eaa049c0c4847081b7026c03083190572008c12d90d304725a5c322408580c21c6c011809b000e0c643b5800104aa01dc34b80db0bea32f463884b9068a005c54682ef1535020604d800104aa01a634b80db0add0186091810b0136001c01180850da255ec08e86a305ca01a4040821d03c60bf417c8a1908a6116c116825b0002098412a8361029211bc094810500c23af471287d107de3aaa091c10b05ea026c0038023010a1b44261811d05f2096cc7f8455000e0ca41a1826d075501a6085809b000e008c04286d1098655ec08e86a305ca114c17c825b04c2095410281e10276018c0348105095a0524c5840818136001c01182e504b6095404089cd0285047604d80070216021417a951f02e212ac01186d10986114c35682ff05fa096c130825505ca048c0a189cd023a04fc26841438136042c17c825b0701047604d810b045e0bd494d8007010a008cabd811d0cba1b44a8f86e704b6098422984ab02e2130c12a8123031e141427582e50db2129c29786ad00ee273431b849b082e107caff8b1c823b026c003810b010a0bd401186d12a3e1b9c12d826108a612ac0b884c304aa048c0c78505045e0d841d685951eae0be43e0811d05ca078c2b986d92af61ab400080770cca08cc20f845509a218dca6895ff229e45041f7842a826f10c46b340db81b6496492b866b23c1046e01983f281e7508c0908b74814f3b142d582c71c65026e04d8143063a1ac4042409b826e051c04d83650109026e0a382ff05fa18ec04d86390b2e002c079856700461b3c36987470bce0fda04dc63b028e0bfc17e8137029a1d1c01185e7014e026c1e896972d62030a053c147029a008c3a3863b05fe0bf417c834123da5a5c07990d33162046c053414d82860c920a3c31d02870d9409bc14300321ac40a18159026e12d20a1c019028504de00c81370287021418e4137826e008cb4b8402826f04dc00c814306420be434f81590701050e22981590e8a1d1c2f88370826f114c0ac809b0672006419292d308da1d1418e82f505fa17c42e2412f86c21c243ce4085825e)))) (q (q (ReplayFast.packedGroup 6 0xbcc15b80bb027a229c071847f163a005c441404b832a009a020c361031a3e9415e81928023004400d800700a2007408f8027032a1f040c683328023009c008801700810046011802700360a1403380bf06c203040d0801d023e001c01b80bb032a055ca1688b709860c9c008804b004e007408f942d0046006c0038077163a05bc5368a5b09aa2982025c6d515350076011801c805f3d149239257005e45e201cc01b0002004c8d78f9f234e0fbc145401d8072006c003801d00be012c18c80b68097009c00d8001000e0d8405d8421053a04541a382ab00950046013819500360d8418c95fd062a0bcc3688011037e0c2200ec0272542007402fc027032a408200ec01b000e009c01c80370e12042c02f85f90272065494080bb053a14c4000801306c24f740a790db0096003422c8115027a035cb5e80612d221d2c00e8767071e22bc1d783dd0852166c8c6806f04e22364087841f06c602040598225237a0ac453b40818cea06447a28f0b22f101be01380d700ce038c5329647084a298a00ed3bd004e035c00d829d000200dc009836100ee1d9437485cd003a0704033821f01c604c42ec837b2c8d01863a396972ca5012e00996f1009604aa02fc0070272065494080bb053a14c4000801306c201dc22995bb0556130ca5991f306d61154012801100be13fc08686770c1a058c32592b70f59010600d8007082900e600d800700ee0ff4013c023004e286c00d8007004e048452f40278036001c03b8b1d004e12e4007801b000e09b4440885710b21724427947300722d3439b83190e76047c23a86ad18822c9a01cc00f003609b400380390632211a01cc0271102215c2e49473001e006c0038c8f021612e41c1811f02b6006c003888110b2213c42a92cb08ea1ab4a8d89c102fd009e00d802704ce003c000800706c201dc0cf8b531b0618dc18c8d27294a3644add8ce903fa107c09b856d1b11009e007801b0002001c03b8039033e2d4c6c186370632349ca528d912b76141cb82811f004d00e6007801b0002001c0098077007216e402082a5090e0184226806f04da1cda037c0770036001c226800f01560c640ae90e080c3006c05582a5091a001c02d815b01f20184870800f0002001c1b08077019e35dc2b695ba80c3003c03b832d02ea1e849ba884f10ae1bc444086b51b09010601c85b9091a006c003867f0082019c028c29d0175010600d800700ee02ac020805b02b601840a484750d5a1bc4448889926ea4f840ba88810a2e10aa020c00f0036001c03b844d16a21434379889b164d00e6007801b0002001c009807700720a7424380ab00a2010418c80610e6e11341fc8b510972045cc1d40618036001c196800f00ee056c0ba93750f4e215c45588811b0a0f9c35a87328083003c01c801b0002004c14e848700a2010401b80c10156001c03b810b0a3e018402d814902a603e423a956f2746119cb828299095d0186007801b000e057403b844d07f22d4428684b9222a5b92028c01b053a0004003807700de229c32186970882016c31f8b4b089a0fe439a8b468083006c000801300720a7424381e3001e001c020831902ba0184312867f0c86016a020c01b0002001c01b86d101e63d2492f915324b647ac01685790cea534201cc0a50037010401c8013003601040a48039002618bc33e401b80365ba40424041811e01040478019063a020417d8039064a00dc00980ad01b6041c34880510bfe2f942c9867c80a3023c00c831d01020c9401c82fb015a1d143a48721014e014415940db80320c9401c831d01020bec04780ad0e8a1d2439080db014e18cc02897b10a05036e00c832500720c7404082fb011e02b42ff80db0b4e164c1548be481b7023c01c80130cf902b601b801308ca5e74087810529e6102c3dc408f80320c7404082f300460bec01c83250e42004c1b0808f0e921d1405684652f3a12ccb83876929e6036c2c984dd00160c8c5f296bb08360d3c24740ad803202b415480ba815b0064192808f0e8a00dc0409717015a040c23f801300720c74390874905f6029c2ff86b707160edc07582f300462f94315859130ee05b41eb852d0bb9023e04080390026006c1d480130036082c042408180720064192831d0e42004c040801b010a5d84009864081031d243a2855d0c42082c04040418026094201cc0390232023c37c811d024606143af8041048216ba091c08f0ca2156438a82ba823b046404786f90ca2156438a801305760baa047c0390026023a08cc0390e1e0064192831d0e42004c1b08649008a09dc1a6814109ce13c47388ebd08e609142d54039803200e421a85268073006419287450e92584418e872100261574056819d19ce1544bdb80a7013a5aec1fd8119023a037c07c80f708fe0ccc11e8fef228240cc04a8427076600e43c9411d80320c94b0887450975046600c83252c221d14009819d22a608f419980f70975029e05385030d123b0a047c16b011d037608182508103004c04040b7816e29c4536945f14dd02de03b829b153102b601b8f091dca0b1c7a4409381e20942020c0132366497c12091ea806f0104c9a8037000e0d941b38092811f004c8ba808f233d024e009909f210608f4858403780460b940208151012664d40a5801303c6085c10e909f2162437c8109083070200dc11e94cf2e0a) (q (ReplayFast.packedGroup 6 0x4fc935411782da0af44ff807d0ade000416085d30b4a02d415981168583000403e82bd0582131426398e285830af403e87fd09c901f615e816d00fa02d422380b7000259042f742bd82da02dc584802e82db05b4003426f88ba09ba15cc51d00510ad65d884de830f13b42fe812d0ead05b615a81d2827f04fc0b683b5030d0ad615a90ad00c10ad615a82b9088e02d405b92eb00f90ae608485b30d350adea488028856b161c30086b902121a345f242b380a219c405242b1886e02d2157d5e7006105660ac80b501e6006c1db8050854f03cc00d81ef01c505661d780010cca0a94154856501e6056400d82a701c50ab62cf97b485570ebc97581f0854f15e401685e8853703ac0114299aa560a5e0d5858f05210a562d081e9266d0a4e141842d046501f603e81f080030f5c0004249888e02d20d6c63d2a91057e0cb8249035a057a148c1ab311e065a147c3a301690a2e36880da8513131405a426384c6003c5134267958a003c1334283851e0982000c0010169006600c82e48503006437940c78032031a13fc0190df501ae00c806a84fb0064423427b8032113213cc019085509de00c848e84e70064396427180321532137c01914b109b600c942284d300646b54267803235d2131c0191695098600c8c8a84b70064648425580322c42128c0190695093600c83488497006464c422b90c607d610f812a8397317c0fa85d0838f071c09541a1895227b20b4c019191900861718631004e1b141b081a100420a940b481ab2a56072c59d8009001a0cfcbd78105004e08ac37e80ad243622bc34b40218c620082044c0890169091e1eb80b4848b13ac27e8164800700640014241811a02d2104c20903a908fe11f90a52da108fe85890d901f63db20f6d5690169016e00c805a83cb0d840d241d5803232520e8c0190c8e31e2042d3f10109062e30a8064816b02d400c8c8882d31104152863103aa1a62095c01902d101f6346807c822f04ac08b83b302e505de00c83ba80fb05f400d83b300a101065df8fa105d2010426786e306c201f4383818b0bc21a042348301029e07940e8407d85c6006438080f30082025c1b084cf00fa14bc22181ed01c501061b084cf0dc605dc3838fa105c61a141528653008108f600c8c648477006415642378032325a11ac0f7004504ee09d930c80df006426c8431086601ba119c0191639085611980190ade08541ac81688467021c01442318032297a05bc0a7012e02dc0ac422f8bde001a116c06501e6199c05241cd839a3ec2000c001081d02f600080bc8457000427c422980021672112c00112b906b600081ac84430004185421b800213ea109c00114a5083600084e0840f000450942058002263a0fec0010e1507c600087ea83d700042ba41e7800208ea0f2c00105a9077e000827a838700040e141d780020c3a00fc001003d0756000845e83a7000496141d180021c7a0e4c00116d9071e00085a8838b00047d441c180020c320dfc00130c106f60008d388377000413f41b9800245220d2c001034906de0009226835f000420841ab80020a0a0d0c0010bd9067e0008f74833b0004621419980025c9a0cbc00104f1064e000939883230004827418f80023e1a0c6c00121d906260008fbe830f000474941858002449a0c1c0010e9d05fe0008fba82fb00049094175800246520b9c001237d05c6000921082df00048b1416d80023a3a0b5c0010ea50596000875082c7000490c4161800248820aec0011f850566000912e82ab000489541538002448a0a8c0010501053e00081b6829b000481f41478002482a0a1c00120a50506000904c827f00046ff4137800246d2099c001238504be000910a825700048e0412380023ef2090c0011ec9047e0009124823b00047f841198002422208bc0011e35043e0008ffa821b00047f3410b80023d3a083c0011f8903ce000922481c700048b440db800248ba069c00123ed032e0008ffe8177093403240b784960192059c0011d3d02be00097188053000401440ad80023072053c0011a090296000922c812f00048e4409580022a5c897408f847202bc9f64085800216c407188ed050102061ff842680ef0ecc1f598352dbd01be0078aa280cf32b42128ca480cb0004915406180023bca02fc0010a3e47b42f383f71cd5014e0008e9c80a3000490e404b80024a9a020c0011b9615a416540398002206a01bc001218100c60008eee805f000447c402780021d32011c001218d00760008dca80370004799401380020b2a008c0010ab5001e0188001806e004c00d8007004e007408f801104e2008c0ca813902ae50b426192e9008200bc00082e706320bcc3688096805f01dc00780170dd5000601b801b0002007408f8027032a00441388267020a557402080650272055c261942d25d2001c05d821300460d1c384876700ee112c332802f2502035c0c4810b009614e40f1872f21ce00e42bd87dd2519012e39f87472d2e4bb2020c361032a008c00388b7037e0b92008c01d023e0104013801b00220a94033836129960554069840100a61f04332817b000e02ec0f1804b012a0a4c95580ca8097006c00882a500ce0d8400e811f004e0104a65815500a6000401b8013235e3c640be91068083006c00882a500ce030400e811f004e0004003836100ee0104025841b116e) (ReplayFast.packedGroup 6 0xe9412f827503f605140178195004d00be29786e90959009e36180070e7a151c09883af004e09440eb4027849a09cc79c92371f923c2c8b7402582925524958804f0b3246340d392eb0362006401381fb0306049c03d84f309fa140438d872129d618240124027aa92013c2cc918d034e4ac40d88019000e04a40fd820b017e049c08280a1013e028c0c184f30e361c84a758025804a09341d040198086009c958859529aa0e6404694030031009e01388b3029611d2003c0370096001c0b2872100b207f4017405980b2012e0088761006e017caf9804b0021016601b800700b206ea02fc00702bd012e02f803700950186010820880b314f40b2400789d61474003841f00de011c2b7806700c2603c9f583a301d6039c02c823b0bca0822037c0990a3e01bcaa480070106024c05380b501520ec40bf80bb02e502a609980bb0311029e003809901060044275851d01260bc4072841f301e019c34e856e8127026403780111612024a041c0070a3a020c14980b4810701bc30880990a3e5524003841f0a3a13ac0539641268215bc10480672ad2603c9f585b301060162053c06f045e026603780070a3a13ac04c80a90422164c05381d3083e0d52054c51d00de026427580070b26029c49481d2814f107c02386590ade019cab48060813301bc4ff8211002101be05b8007083e1474275806f008e15bc03380612ad2603c32c876301ce067c1eb406f800e1474275841f008e15bc03380612ad2603c06880e103cd018605a806f085e09e2003c051000e0404008400781320184055800680c3014404c80ab00221d840808060814b011c11d40998132004407a8050813302640e6851f1f9e074c030831f2a9242b42c98fd11f9a111c05a83b50eee3b6204cc285047d020e06f81ba810309f4537407b874e609a03bcf7d1e9625147b74021808e01dc056869d0102008403d86c70f22190c07a80b52ab60aba040c07700f6011c05b86f9000d01ee01380778c62011c05b96110aa6074a038c4cd0169017e10889fe80b7180411c87250992060202cc56f00b60a02023c2a5006f008c07e8010803b3b8c80183b5201100460088235008d004e532800f02d1004600e801b00222834009803700b2017c03b8153021a01ec04180010332161c3ad85c30766024402a80810f261e040384083802201ec02c8083008d01de03b807b806e004c03d40778026011c05380590036017c0088229048600740ba8585141a011c03b81990107040cbeb405f806e011cb988059002203acbeb4059808e016408580eb0241016602380590036004400e817f006e004c50680470002048c1d980550476080c0f1818f00e61c8c3be977902b900de009801b003a0044506804700ca00dc02f8001119a240c1d988130f0a020c04c821300aa029c0394099a68a08ec0c781e300ae01ca041c0651206204c3c283b3049e020c1099345047606340f18b36810715f4053807680bf0044041804680b3040c090403782fe093c0a940138022004c00e8059008d004600e8047002200dc02cc6910d1e000201bc1070036026400e804700b20004081805f02323c2c01b405f808e007402f800080b3004406380468023006c04c801d0022011c032800100b2017c052817f02de3c2c0b840a581de02944a788130f0a02a4087811d03de2cda054c94f10261e14b6f80a783c608ea052c46b0311017e08182ae80b300740088001008e1a2c032809900360a9c155817d01e6041c07180a50a961ce2008c01100ca0264023858d041e14fc02f8693020e038c052805100b20a6c065405f80be011a04cc04725c6026406e8047003a186c0004099808e07e400e823b0c361a44000407b808e00a427298a90a7a1aaa02fc20f0475007602f804700f60aa42b2809900920e7c00e4099808e01ec154856500be004a03dc05f008e15bc03d804901f603dc014863d035a607403281b708c60814339820680f7017c03d802700be01942b786190c2e09ba03dc05f00ca15bc30b861904de526c02f807b05ba00a2041c103054101ee02f81510b2a15bc0148083041201ec32f843f0e8101ee0a88065014e01ec4668669013101ee222807b0a9e158a053c1c9036e16ec04ec445016902660ae824f02a9017ea4d8591013a2f9405480a70132017c2b780c3009a0e34a0180b50a9e08242dd838a8187027405482b9056e563a057c35f001e09c2054c09d09c9029e2c88047013a5f1a04cc5910722026404ec05f008e1a443478925013a0ab4aa480ae813b1a44347815901e602cc028801b076e02d405484bf055206841ed405f808e27e402f80990d221a3c4cb409989ca0ae415b405faf6e114c4fc80490b22011c25183a7074a0efc1de805f09ca18a415c812d0e31017e0ac82a903b9011e0b682bd008e01244fc85912f6e12fc38980c30a22026404e805f022e029c25183a5077e061c8f682b480bf13943e5812d00bd029e0b682bd008e27e4bdb84bf022e275c4cb85ef014d045e0b682bd008e111c4fc407d87b202d2023c07d008e00a2033c48900cd011e03e82bd09ca01f415e87cb008e53e415e807d05720004a4898e2808f011c03e856f057a05b407c844509ca4e943e580b50412638c2dd95f30339011e295807d057a05b40d880470b26045c07c844509ca4e943e58be5018602d415c812d0a9e))) (q (ReplayFast.packedGroup 6 0x4663f6801e822f0b6c00f4113acce007a041c083003d01d603a801e80df01bc00f406380c6007a088d74d003d016602c801e8097012c00f410dae7a007a081c66f003d03f6146801e81f74c8c00f40f9884a007a07bc42f003d03c633c801e81c719cc00f40dd8cda007a05ec431003d010e021801e817719ec00f4087a642007a03dc5bf003d01b62dd801e8073007c0508038807700ec00f4023893a380c754807d1d69008625c806d0112021c477842d025621642e0881928165c0a00fc023008e065406e801f0412024cc8d80d0803f03740108081032a02ec075825101c603c400f8267017a01ec216814681e3034401093fb0101038e28580af0506108c29d80932b7e034203dc08900f503760d18232813f0a2404f40c38cca030a069c6652eed01ee03d856e804f199401340c78cca41ea062c66505310086010856e8157199414b40a78cca0a42051c66504290216332808480d7199403540a18cca02aa04cc66501ed00a63328028812b1994476408f8cca4bf2046c66529d9020e332988a80eb1994c4a406f8cca61d2031c6653109016ebf781d080b31994856404f988a0742025c665296d010e332865c8077199432d403781fa010c05185448063025407140178142012c78a805903b90036078802280171a6c07d4009802e0024041808d001a006c00580310255005e00480170016076406281da802f002c046808300de006c229812b08f6627a005c00900fe0924046808300360a7410f800b029e52dc034400b802e1654004801b0106092403f800d053a023410f800b07325b8401b970f0bf616c433b4037853a0024006808d049261ec2b74015a9764ce400a96bc801716540058049041a065c0d58105052e52dcb9b98890c025ce439e8743011e059c0138ebf0a05005e00480830036023414e821f001a09242b7807f002e12ec01b8075029d00de32297b724ca0714c3a4017832e06ac08289fd0b222d6cb9c973700c60a44390816703c247b42b09629006e0c22006c01b01f2040c0048249009e03b403f808d010606ac0ef8197045652dc00b802724b23d1c8a8900d018e3f62004c01b004603e408181ab044e01342c880a70012013c00681c5057606ba004c01b004603e408181ab044e002c0cb8591014e0024341805b01fe03e422981950986051412880eb1d4a086c01d96bd045500ee14f812b0132034a018c03b0061034e09581dd0449031e04880e680eb52dc46f404f81f2040c0d58591052100ae12582610e6205a2012c0f30cea025a00dd303018e008c9818599009e160c120954908b6009404081e30dda1ad40fd814901b6050c00d80e3309a00ac02b80d300ea04443bf879b01b9042e10485bd01e503ee228856e8007000c08d40f780060afa075c00304ed039e001837681c3000c5a14079800601e206fc003264d037600181248173000c05c40d18006296a067c00314f5032e00188d4816b000c56740af800629c2056c00314cd024e0018a1a80f701ec04980b481470a2425e80a2813316d4112407180720202030c14b0001011e0018230806f0c040c9400f8b7e1704030856e8007000c1a88037008e15bc001800f0226082433f947310762294c1d8260808f02043098002806f000c299800f0226033c384803704da0a2a020c4eb09fa05aa001c00f04c2003c0bb825504b6010420f8431085a108c044856f00e2004c023828f013202841be807b03aa220400184db015e55241f08049015a0202063c2e304110106007825b0a1a031c29d40038ade215c9cf8855001e000c0e892df049601040f281d5150a08da063c00f04b605dc12a88552596031c26d800303a254f411e40c790ae4dd40ad92c4818b1554787404b80960282061c5a50a4502fe14e812a817b11042b7407d876a01f205dc0410add02de147809e816b00f414780a0815f0284c0e809880b706d402d408f836a023a01dc06d0395005e003803a8007005c00140ad800e07aa055c00709c902a600384d2814f0ebc1c840a3875e0e5a050c3db0169027e1e980b481330f5405a4093887202d2046c3c70169020e1e480b480ff10ec05a407b8bbe02d2037c3c50169017e03f80b480b30e9c05a404b874a02d201ec4cb0169007e134800f1575000e286800f036608f412a813502b6130c00182090972220436e95f129e265fc42a885710b2092c062808125961fa49ba884f0e4e001c28f81a5297e310437b856f064e1ab4a4385bb003e3bc49f482d9016a006409481cf00f5000e0078255047a00f4001824b0042066c2b78431050500f600784c3080a0104040856f05a6098201bc0070c6900be05e8064804f02bc2b74025aa92013c2cc918d034e082c00c804f092655249758599231a0094013802f09e60592017c0190362013c2cc84932a924bac8c6802509ba009c0178037037e06ec36194030096181c568803c80970064027859909265524975918d004a137401389b500d100f674c8676806f001c26e89b50362070c25f80f9266900be00c804f092655249758599231a009401384bf034e13740d88007285e52cc0ab9339187e07ec10581ff005e0974c16827f074100be0dd85810209009e26e86c3034e06c4003854704d609d439e803d02620e940138495285e52ccaae8105187e07ec04f97f30b6d009e26e86c30362001c01e84bf034e) (q (ReplayFast.packedGroup 6 0xa0a01bc0a3008d00d6143828280672eb402340318246011a017d91b008d00b6090828280570474023402991e20a0a012d85d0505008e1bf8282803f1424141401d81fa011a00dc0f70505000e00180810a3e130c00b82092dee1b1ca01801b037a01341138220802f0a0c07b81128027005c009401980060a0c040814905c611d4104811700d5005e14180f700a1004e0098015811200a2009c00301021474158828301ee068c86c401181aa6192006c1310505002e06481c10e0e183c2dc80ba800b034c86c40038e5e000600080750101000604080110142005400c80010b2609ac35d800500060b8cc554005802a0074040400380364b9c171812b0132000c1ab809b00b9000e04c814d058a04da000c001003203ca000c0150006040c00c806f00220004002800b025d001616387af24ca002c0a640018006037400280150032047c163800102960502002c0a100120142001c019002a02840408003000a00242c881110d6a08240b08163014216440888009053a04ac03d803d0072005c03388b30a3600da002c019001a001414180f701f202f400f8012801b000c00c800b8202028414e81c6800b000c050829d0256006400a808301021ad4006820902c601ec01e80b70e21000e00c80150106028404080110016099405385730b220284132860f0d76008c20f800501762214445882727c200940c48133030a058407e80950006043a012c41f04c2136cbee82332a8a5b3403f847d272605a2011c005001b01840c8400b803202840cb800b0032008c00680008047008c07a80288047020400a86b504121aec05080110432008c26d802b2fba012400482270071008e04080150d6a082426386bb0142183c00880232fba146c00485428047086411180b50d2a033a005c0090b22002a00fc09f0465006604685fb0102183c04185870ad6006400a801d8d6a082200cc36d008e0a0c05780d10a2a1a5200ac0db002300540088589003255ec0634019802a006410e80110da200a404e92e08033004400a85892af6021a00ac015002200640318071053a00bc07a8009003e0074034401f83e201fa00ec011310e55ec0214019802a0044031957b310e01c414e80ab140600bc0148069087e010a00ac011003e04aa005c1110015004600a87010e0600444978019026a16b401d82190051004600a801d002200d400492e10051005600a805314061c043818217025602ccc4f8030803b1c0438192b1004a007422c8453007e008a012c4491d6e3aac251807d1c0900761718701002a1c0c00e989f006204aa00ac3610dfa1c0438180250b1e01bc088959101f634ac00585fd005a00ccb08801508da0114047926b022a03d461f813b045500563808703035e005407a822a8067009405087010b1e0444005800900de34ac0558a03006600d6176802880670b8c062402d825a39f2012c701004a019200ec20b2a5500662c780fa800b028401a857900be07cc002800304ca041a001c09100050016002801901fe03a47f140058142006400485b900aa0074050826500be040c01a81f30032002402a80590af201fc025802d1d8e3b7c0198003000a0a52016c57912b600b43dd8783021601cc02b8f4c80b316e47709001200e3d442a480e680ab028402f803503e6040c02c82590b72021407690e480330064050826504b204242dc80b90015006600c8055200900d602c8019006a451202ac0e521b100d601a80ff00b2420a01ac05f02060284132805904b216e401a807b00ee00240d480850116012c1fd8f09076a28347bd8feb01be024402a80cc811716e41154085a7e207d203bc05f02060284132805904b200642dc8076806b017c08180a104ca016412c80190b7200d403bc1090172450a01ac05f02060284132805904b216e4004807f010a022c0258c3100ee3b747808ecb1dee00d44a080de80ef16e450680771e963f949678fea80ef1bbc3be877f260a1e2406f80768117040c89f8f071fda3e0401a81f70dde54d406f40858142016412c80ed0456021483f405f8142096404b401981e2017c05280a104b21804045801923a9022e05280a104ca016412c80f101ba107c2dc810901723eb48898f2301ce001404540b980b2028412c817904550296071806480bf03c4071841f027e017c05281290b663fdc07085691f5502962dc837d083e0ec4123805f0482029202fc13f0b720df420f83b1048e15dc06e80e30172017c12b82531fa63dfc1008f8b03d202fa02fc13f01c603c42bb83b101723eac12e9111083e04a42dc837d048e017c120812b2ec61b2a09fc0a104ca03c402c82590aee0ec409f40b987d600d405c413f9f62445c01983eb01730e1496e80b8813f0a3c04f40198032164407d410b96be000a03ac13f050500e62c88075022207b2003c0070072020200fc10b003d030e061801e827f062c00f402b8056007a012c025003d034e069801e80e301c400f4027804e007a017c02f003d031e063801e818b031400f40ab8156007a053c0a7003d019e033801e826b08b400f40a38146007a042c085003d01ae035801e8263129400f412d8fa6007a050c0a1003d026604c801e82530f2c00f41278546007a092ce75003d00a6014801e812b025400f41238662007a047c08f003d04861dc801e811b023400f411da91e007a08dc9bb003d) (ReplayFast.packedGroup 4 0x680390002024c0ca813900b6013c06b8027021a4392000c015000608cc00380010272065408c885b110e001400980d7001e0364004943d027a13bc27f8501002e004426782e32dee04ac065800b016a00c40674011800e000408c885b110e216442784b7003e006c104802100da526408280c1002218fc08d860f02c900460088078802f001c000801f050a0a7409581250c1e06e2002c01b032a0012001c0150036000c00280070002005413d811910b2004c004800f0c4a147c26196f7002e0822007c0070002004c004811910b2206400f802300521ab400c812b003a003c0938125006a18fc307839b00821074077817280330b8c01282088007005413d811910b2000c3128029005a1ab4131801301da00ac00c812a8057000408c88591032007c00e800f024e049401a863f0c1e0e6c122841c801b00e40198233001a00bc104400d8056003442a817b015e03ac013875c80570004a5a8327001a2184403802b016100ce01c80070002004c004803b006e0824b7b8233015a00cc068403b807a133c01d8208807b0004009807f00760824aa886e306c2195432b82e30192070438380a9018500ee119802f805e0342005c0010026107caa886e30c7e195432b800a8073184c00040218042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38412 : (runProg 6 (evenMask 217) (s38412,get4 s38412 0) p38412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6347 := (m.poolC false [17, 63] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h30 h64 h72 h76 h78 h87 h90 h91 h92 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38412 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,Z7155,(R u1 Z3 1)⟩,⟨Z1021,Z4696,(R (R Z7722 u64 64) u128 128),Z1021⟩,⟨Z2015,Z5408,Z2015,Z2015⟩,⟨(R u113 Z2714 113),Z6012,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3818,(R Z7305 u16 16),(R u76 Z176 76)⟩,⟨Z1146,(R (R Z5135 u78 78) u91 91),Z1146,Z1146⟩,⟨(R u43 Z2214 43),(R (R Z5538 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2867,(R Z6500 u30 30),Z2867,Z2867⟩⟩,⟨⟨(R u72 Z398 72),Z4248,Z7418,(R u72 Z398 72)⟩,⟨Z1503,(R Z5210 u91 91),Z1503,Z1503⟩,⟨(R u109 Z2327 109),(R (R Z5686 u91 91) u102 102),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u92 Z3093 92),Z6786,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4497 u91 91),(R Z7569 u30 30),(R Z748 u16 16)⟩,⟨Z1743,Z5306,Z1743,Z1743⟩,⟨(R u49 Z2530 49),Z5779,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3353,Z6943,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,(R (R (R Z7187 u16 16) u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1042,(R Z5063 u78 78),(R Z7788 u30 30),Z1042⟩,⟨Z2050,(R (R Z5426 u23 23) u87 87),Z2050,Z2050⟩,⟨Z2758,Z6094,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R Z7332 u16 16),(R u65 Z232 65)⟩,⟨(R u72 Z1241 72),(R Z5156 u78 78),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u107 Z2234 107),(R (R (R Z5559 u23 23) u87 87) u102 102),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2921 113),Z6612,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u26 Z476 26),Z4310,(R Z7453 u30 30),(R u26 Z476 26)⟩,⟨(R Z1569 u78 78),(R (R Z5233 u23 23) u87 87),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R (R Z2381 u78 78) u102 102),Z5711,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u109 Z3141 109),Z6825,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u76 (R u72 Z820 72) 76),Z4536,Z7609,(R u76 (R u72 Z820 72) 76)⟩,⟨(R u43 Z1793 43),(R (R Z5337 u23 23) u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2579 49),Z5801,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3454,Z6971,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,Z7230,(R u65 Z64 65)⟩,⟨Z1099,(R Z5081 u78 78),(R (R Z7822 u64 64) u128 128),Z1099⟩,⟨(R u72 Z2085 72),Z5476,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2790,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2790,Z2790⟩⟩,⟨⟨(R u72 Z285 72),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R Z7365 u16 16) u30 30),(R u72 Z285 72)⟩,⟨(R u26 Z1315 26),(R Z5175 u78 78),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2271 107),(R (R Z5579 u23 23) u87 87),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2975,(R (R Z6708 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4380 u23 23) u87 87),(R (R Z7473 u64 64) u128 128),(R u76 Z592 76)⟩,⟨Z1608,Z5265,Z1608,Z1608⟩,⟨Z2479,Z5745,Z2479,Z2479⟩,⟨Z3193,Z6876,Z3193,Z3193⟩⟩,⟨⟨Z922,Z4570,(R Z7654 u30 30),Z922⟩,⟨Z1869,Z5368,Z1869,Z1869⟩,⟨Z2648,(R Z5833 u102 102),Z2648,Z2648⟩,⟨Z3500,(R Z7005 u30 30),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R (R Z7286 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1129,(R (R (R Z5106 u23 23) u78 78) u87 87),(R (R Z7852 u64 64) u128 128),Z1129⟩,⟨Z2177,Z5507,Z2177,Z2177⟩,⟨(R Z2838 u87 87),(R (R Z6347 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u72 Z382 72),(R Z4184 u78 78),(R Z7392 u16 16),(R u72 Z382 72)⟩,⟨(R u92 (R u76 Z1458 76) 92),(R Z5191 u78 78),(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R u45 Z2310 45),(R Z5665 u91 91),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3028 107),Z6745,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4416 u23 23) u87 87),(R (R Z7521 u64 64) u128 128),(R u45 Z634 45)⟩,⟨(R u92 Z1656 92),(R Z5287 u102 102),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2512 113),(R Z5762 u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3250,(R Z6919 u16 16),Z3250,Z3250⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z4612,(R (R Z7681 u64 64) u128 128),(R (R Z988 u87 87) u91 91)⟩,⟨Z1913,Z5387,Z1913,Z1913⟩,⟨Z2672,Z5857,Z2672,Z2672⟩,⟨Z3564,(R (R Z7059 u16 16) u30 30),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R (R Z7166 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1025,Z4708,(R (R Z7732 u64 64) u128 128),Z1025⟩,⟨Z2021,Z5412,Z2021,Z2021⟩,⟨(R u113 Z2725 113),(R Z6038 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),Z3830,(R (R Z7311 u16 16) u30 30),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1214,(R Z5142 u78 78),Z1214,Z1214⟩,⟨(R u43 Z2221 43),(R (R Z5542 u23 23) u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2873,Z6518,Z2873,Z2873⟩⟩,⟨⟨(R u72 Z402 72),(R (R Z4260 u23 23) u87 87),Z7423,(R u72 Z402 72)⟩,⟨Z1513,Z5219,Z1513,Z1513⟩,⟨(R u45 Z2331 45),(R Z5693 u91 91),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,(R (R Z6792 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z764,(R Z4506 u91 91),Z7576,Z764⟩,⟨Z1756,Z5310,Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z5783,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3373,Z6954,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,Z7191,(R u1 Z36 1)⟩,⟨Z1067,(R Z5067 u78 78),(R Z7792 u30 30),Z1067⟩,⟨Z2055,(R (R Z5430 u23 23) u87 87),Z2055,Z2055⟩,⟨Z2764,Z6174,Z2764,Z2764⟩⟩,⟨⟨Z244,Z3878,(R Z7338 u16 16),Z244⟩,⟨(R u72 Z1246 72),(R Z5162 u78 78),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u107 Z2239 107),(R (R (R Z5565 u23 23) u87 87) u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2937 113),(R (R Z6650 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4324 u91 91),(R Z7457 u30 30),(R u76 Z500 76)⟩,⟨Z1573,(R (R Z5250 u91 91) u102 102),Z1573,Z1573⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5715,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3150 109),(R (R Z6838 u64 64) u128 128),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4548,(R (R Z7622 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1828 107),(R Z5353 u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),Z5811,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3460,Z6977,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,Z7240,(R u65 Z68 65)⟩,⟨Z1107,(R Z5085 u78 78),(R (R Z7831 u64 64) u128 128),Z1107⟩,⟨(R u72 Z2095 72),(R Z5483 u102 102),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R Z2810 u23 23),Z6304,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z318,(R Z4149 u78 78),(R Z7373 u16 16),Z318⟩,⟨(R (R (R u26 Z1328 26) u28 28) u30 30),(R Z5179 u78 78),(R (R (R u26 Z1328 26) u28 28) u30 30),(R (R (R u26 Z1328 26) u28 28) u30 30)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z5584 u23 23) u87 87),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2986,(R Z6715 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R (R (R Z4392 u23 23) u87 87) u102 102),Z7480,(R u92 (R u76 Z603 76) 92)⟩,⟨(R Z1621 u91 91),(R Z5269 u102 102),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R Z2485 u128 128),Z5750,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3204,(R (R Z6883 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z932,Z4578,(R (R (R Z7659 u30 30) u64 64) u128 128),Z932⟩,⟨Z1876,Z5372,Z1876,Z1876⟩,⟨Z2654,(R Z5837 u102 102),Z2654,Z2654⟩,⟨Z3517,(R (R Z7015 u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R (R Z7292 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1133,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1133,Z1133⟩,⟨Z2197,(R (R (R (R Z5524 u23 23) u87 87) u91 91) u102 102),Z2197,Z2197⟩,⟨Z2843,Z6384,Z2843,Z2843⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4200 u23 23) u87 87),Z7398,(R u72 Z386 72)⟩,⟨Z1477,Z5197,Z1477,Z1477⟩,⟨(R u109 Z2314 109),(R Z5669 u91 91),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3042 107),(R Z6765 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4472 u91 91),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u109 Z663 109)⟩,⟨Z1665,(R Z5291 u102 102),Z1665,Z1665⟩,⟨(R u113 Z2516 113),(R Z5766 u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3260 u128 128),(R Z6927 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z993,(R Z4628 u102 102),(R (R Z7686 u64 64) u128 128),Z993⟩,⟨Z1955,(R Z5393 u102 102),Z1955,Z1955⟩,⟨Z2676,Z5862,Z2676,Z2676⟩,⟨Z3572,Z7074,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R Z7173 u16 16),(R u65 Z23 65)⟩,⟨(R u92 Z1029 92),Z4724,(R Z7777 u30 30),(R u92 Z1029 92)⟩,⟨Z2038,Z5416,Z2038,Z2038⟩,⟨Z2743,Z6052,Z2743,Z2743⟩⟩,⟨⟨(R u1 Z195 1),Z3859,(R Z7320 u16 16),(R u1 Z195 1)⟩,⟨(R Z1223 u23 23),(R Z5148 u78 78),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u43 Z2225 43),(R (R Z5546 u23 23) u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2882,(R Z6578 u30 30),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z414 1),Z4286,Z7430,(R u1 Z414 1)⟩,⟨Z1517,(R (R Z5225 u23 23) u87 87),Z1517,Z1517⟩,⟨(R u45 Z2335 45),(R Z5698 u91 91),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3117 45),Z6798,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z775,Z4516,Z7586,Z775⟩,⟨(R Z1778 u102 102),Z5324,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2554 113),Z5787,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3382,Z6960,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,Z7198,(R u1 Z40 1)⟩,⟨(R Z1089 u87 87),(R Z5071 u78 78),(R (R Z7802 u64 64) u128 128),(R Z1089 u87 87)⟩,⟨Z2063,(R Z5450 u91 91),Z2063,Z2063⟩,⟨Z2775,(R (R Z6230 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z267,Z3882,(R (R (R Z7342 u16 16) u64 64) u128 128),Z267⟩,⟨(R u26 Z1255 26),(R (R Z5166 u78 78) u102 102),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2243 43),(R (R Z5569 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u26 Z2950 26),Z6684,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u43 Z528 43),Z4346,Z7461,(R u43 Z528 43)⟩,⟨Z1579,(R Z5254 u91 91),Z1579,Z1579⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5729 u102 102),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3179 u64 64),(R Z6854 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4556,(R (R Z7631 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1849,(R Z5357 u91 91),Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R Z5819 u102 102),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3465,(R (R Z6981 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z87,Z3741,(R Z7263 u30 30),Z87⟩,⟨(R Z1121 u30 30),(R (R Z5090 u78 78) u91 91),(R (R Z7839 u64 64) u128 128),(R Z1121 u30 30)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5491,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2819,(R Z6316 u30 30),Z2819,Z2819⟩⟩,⟨⟨(R u72 Z330 72),(R (R Z4158 u78 78) u102 102),(R Z7377 u16 16),(R u72 Z330 72)⟩,⟨Z1377,(R Z5183 u78 78),Z1377,Z1377⟩,⟨(R u45 Z2298 45),(R (R Z5655 u91 91) u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2995 u90 90),Z6719,(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R (R Z4401 u23 23) u87 87),(R (R Z7487 u64 64) u128 128),(R u92 (R u76 Z608 76) 92)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5273,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u49 Z2495 49),Z5754,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3208 u128 128),Z6898,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z944,Z4586,(R (R Z7666 u64 64) u128 128),Z944⟩,⟨Z1882,Z5377,Z1882,Z1882⟩,⟨Z2663,Z5847,Z2663,Z2663⟩,⟨Z3525,(R (R Z7030 u64 64) u128 128),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3795,(R Z7296 u16 16),(R (R Z163 u8 8) u12 12)⟩,⟨Z1138,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1138,Z1138⟩,⟨Z2202,(R (R (R Z5528 u23 23) u87 87) u91 91),Z2202,Z2202⟩,⟨Z2850,(R (R Z6448 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z390 72),Z4216,Z7406,(R u72 Z390 72)⟩,⟨(R Z1490 u30 30),Z5201,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2319 109),(R Z5675 u91 91),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6773 u16 16),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4479 u91 91),(R (R Z7551 u64 64) u128 128),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5298,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),Z5770,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3318,Z6933,Z3318,Z3318⟩⟩,⟨⟨Z1001,(R Z4640 u102 102),(R Z7700 u30 30),Z1001⟩,⟨Z1964,Z5398,Z1964,Z1964⟩,⟨Z2680,Z5867,Z2680,Z2680⟩,⟨Z3579,(R Z7086 u30 30),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,(R Z7180 u16 16),(R u65 Z27 65)⟩,⟨(R u92 Z1033 92),(R Z5058 u78 78),(R Z7784 u30 30),(R u92 Z1033 92)⟩,⟨Z2046,(R (R Z5421 u23 23) u87 87),Z2046,Z2046⟩,⟨Z2750,Z6076,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z225 65),Z3863,(R Z7327 u16 16),(R u65 Z225 65)⟩,⟨(R Z1227 u8 8),(R Z5152 u78 78),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u107 Z2229 107),(R (R Z5550 u23 23) u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2890 u128 128),(R Z6596 u30 30),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4299,(R Z7435 u30 30),(R u65 Z446 65)⟩,⟨Z1554,(R (R Z5229 u23 23) u87 87),Z1554,Z1554⟩,⟨(R u45 Z2339 45),(R Z5704 u91 91),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 Z3125 45),(R (R Z6817 u64 64) u128 128),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u76 Z810 76),Z4526,(R Z7600 u30 30),(R u76 Z810 76)⟩,⟨(R Z1782 u102 102),(R (R Z5333 u23 23) u87 87),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2558 113),(R Z5792 u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3401,Z6966,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,Z7223,(R u1 Z44 1)⟩,⟨(R Z1094 u87 87),(R Z5077 u78 78),(R (R Z7814 u64 64) u128 128),(R Z1094 u87 87)⟩,⟨Z2081,Z5459,Z2081,Z2081⟩,⟨(R Z2784 u102 102),(R Z6278 u16 16),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R Z271 u8 8),Z3886,(R Z7351 u16 16),(R Z271 u8 8)⟩,⟨(R (R Z1302 u90 90) u91 91),(R (R Z5170 u78 78) u102 102),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨(R u43 Z2248 43),(R (R Z5575 u23 23) u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u26 Z2962 26),Z6694,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4360,Z7465,(R u107 (R u76 Z545 76) 107)⟩,⟨Z1588,Z5258,Z1588,Z1588⟩,⟨(R (R Z2458 u16 16) u64 64),Z5740,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3183 u30 30),(R (R Z6862 u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z883,Z4562,Z7639,Z883⟩,⟨Z1858,(R Z5362 u91 91),Z1858,Z1858⟩,⟨Z2628,(R Z5829 u102 102),Z2628,Z2628⟩,⟨Z3491,(R Z7001 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,Z7270,(R u1 Z100 1)⟩,⟨Z1125,(R Z5101 u78 78),(R (R Z7847 u64 64) u128 128),Z1125⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5499,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2834,Z6342,Z2834,Z2834⟩⟩,⟨⟨Z341,(R Z4172 u78 78),(R (R (R Z7387 u16 16) u64 64) u128 128),Z341⟩,⟨(R Z1384 u28 28),(R Z5187 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2306 45),(R Z5661 u91 91),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2999,(R (R Z6730 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z618,(R (R Z4408 u23 23) u87 87),Z7507,Z618⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5279,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),Z5758,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3232 u64 64),Z6910,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z4596,Z7675,(R (R Z983 u87 87) u91 91)⟩,⟨Z1887,(R Z5382 u102 102),Z1887,Z1887⟩,⟨Z2667,Z5853,Z2667,Z2667⟩,⟨Z3547,(R (R Z7035 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3811,(R Z7301 u16 16),(R (R Z167 u8 8) u12 12)⟩,⟨Z1142,(R (R Z5131 u78 78) u91 91),Z1142,Z1142⟩,⟨Z2206,(R (R Z5532 u23 23) u87 87),Z2206,Z2206⟩,⟨Z2859,Z6476,Z2859,Z2859⟩⟩,⟨⟨(R u72 Z394 72),Z4236,Z7411,(R u72 Z394 72)⟩,⟨Z1497,Z5205,Z1497,Z1497⟩,⟨(R u109 Z2323 109),(R (R Z5682 u91 91) u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z6780,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4486 u91 91),(R (R Z7563 u64 64) u128 128),(R (R Z697 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5302,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),Z5775,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3328,Z6938,Z3328,Z3328⟩⟩,⟨⟨Z1016,Z4680,Z7707,Z1016⟩,⟨Z1969,Z5404,Z1969,Z1969⟩,⟨(R u49 Z2694 49),Z5972,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3595,(R (R Z7127 u64 64) u128 128),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R (R Z7157 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z1022,Z4700,(R (R Z7726 u64 64) u128 128),Z1022⟩,⟨Z2017,Z5409,Z2017,Z2017⟩,⟨(R u113 Z2718 113),(R (R Z6026 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u76 (R u72 Z178 72) 76),Z3825,(R (R (R Z7306 u16 16) u64 64) u128 128),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1147,(R (R Z5136 u78 78) u91 91),Z1147,Z1147⟩,⟨(R u43 Z2216 43),(R (R Z5539 u23 23) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2869,Z6506,Z2869,Z2869⟩⟩,⟨⟨(R u72 Z399 72),Z4250,Z7419,(R u72 Z399 72)⟩,⟨Z1506,Z5211,Z1506,Z1506⟩,⟨(R u109 Z2328 109),(R Z5688 u91 91),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u92 Z3094 92),Z6788,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4499 u91 91),Z7570,(R Z749 u16 16)⟩,⟨Z1744,Z5307,Z1744,Z1744⟩,⟨(R u49 Z2531 49),Z5780,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3357,(R (R Z6945 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,Z7188,(R u65 Z32 65)⟩,⟨(R Z1063 u23 23),(R Z5064 u78 78),(R Z7789 u30 30),(R Z1063 u23 23)⟩,⟨Z2051,(R (R Z5427 u23 23) u87 87),Z2051,Z2051⟩,⟨Z2759,(R (R Z6098 u64 64) u128 128),Z2759,Z2759⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R (R Z7334 u16 16) u30 30),(R u65 Z233 65)⟩,⟨Z1242,(R (R Z5157 u78 78) u102 102),Z1242,Z1242⟩,⟨(R u107 Z2235 107),(R (R (R Z5560 u23 23) u87 87) u102 102),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2924 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4314 u23 23) u87 87),(R Z7454 u30 30),(R u26 Z478 26)⟩,⟨(R (R Z1570 u78 78) u90 90),(R (R Z5234 u23 23) u87 87),(R (R Z1570 u78 78) u90 90),(R (R Z1570 u78 78) u90 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5712,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3143 109),Z6826,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u76 (R u72 Z821 72) 76),Z4538,(R (R Z7611 u64 64) u128 128),(R u76 (R u72 Z821 72) 76)⟩,⟨(R u107 Z1815 107),(R (R Z5338 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),Z5806,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3455,(R Z6973 u30 30),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,Z7234,(R u65 Z65 65)⟩,⟨Z1101,(R Z5082 u78 78),(R (R Z7826 u64 64) u128 128),Z1101⟩,⟨Z2092,Z5477,Z2092,Z2092⟩,⟨Z2793,Z6296,Z2793,Z2793⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4142 u78 78) u91 91),(R (R Z7366 u16 16) u30 30),(R (R Z298 u78 78) u102 102)⟩,⟨(R u26 Z1316 26),(R Z5176 u78 78),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z5580 u23 23) u87 87),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2978,(R (R Z6710 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R (R Z4382 u23 23) u87 87),Z7476,(R u92 (R u76 Z594 76) 92)⟩,⟨Z1614,Z5266,Z1614,Z1614⟩,⟨(R Z2482 u128 128),Z5746,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3201,(R (R Z6877 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z928,Z4572,(R Z7655 u30 30),Z928⟩,⟨Z1873,Z5369,Z1873,Z1873⟩,⟨Z2650,(R Z5834 u102 102),Z2650,Z2650⟩,⟨Z3501,(R Z7006 u30 30),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,Z7288,(R u65 Z126 65)⟩,⟨Z1130,(R (R (R (R Z5107 u23 23) u78 78) u87 87) u102 102),Z1130,Z1130⟩,⟨Z2178,(R (R (R Z5521 u23 23) u87 87) u91 91),Z2178,Z2178⟩,⟨(R Z2839 u87 87),(R (R Z6348 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4187 u78 78),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u72 Z383 72)⟩,⟨(R u92 (R u76 Z1459 76) 92),(R Z5192 u78 78),(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u45 Z2311 45),(R Z5666 u91 91),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3031 107),(R (R Z6747 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4418 u23 23) u87 87),(R Z7532 u30 30),(R u109 Z657 109)⟩,⟨(R u92 Z1657 92),(R Z5288 u102 102),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2513 113),(R Z5763 u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3252,(R Z6920 u16 16),Z3252,Z3252⟩⟩,⟨⟨Z989,Z4616,Z7682,Z989⟩,⟨(R u109 Z1931 109),Z5388,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2673,Z5858,Z2673,Z2673⟩,⟨Z3566,(R (R (R Z7067 u16 16) u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R (R Z7169 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u92 Z1026 92),Z4712,(R Z7770 u30 30),(R u92 Z1026 92)⟩,⟨Z2026,Z5413,Z2026,Z2026⟩,⟨(R u113 Z2726 113),Z6044,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3831,(R Z7315 u16 16),(R u72 Z186 72)⟩,⟨Z1216,(R Z5143 u78 78),Z1216,Z1216⟩,⟨(R u43 Z2222 43),(R (R (R Z5543 u23 23) u87 87) u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2876,(R (R Z6530 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u72 Z403 72),(R Z4266 u91 91),(R Z7425 u30 30),(R u72 Z403 72)⟩,⟨Z1514,Z5221,Z1514,Z1514⟩,⟨(R u45 Z2332 45),(R Z5695 u91 91),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3108 45),Z6794,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z772,(R Z4508 u91 91),(R (R Z7577 u64 64) u128 128),Z772⟩,⟨Z1771,Z5311,Z1771,Z1771⟩,⟨(R u113 Z2551 113),Z5784,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3375,Z6955,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3683,(R Z7193 u30 30),(R u1 Z37 1)⟩,⟨(R Z1068 u23 23),(R Z5068 u78 78),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z1068 u23 23)⟩,⟨Z2057,(R Z5443 u91 91),Z2057,Z2057⟩,⟨Z2769,Z6176,Z2769,Z2769⟩⟩,⟨⟨Z247,Z3879,(R Z7339 u16 16),Z247⟩,⟨(R u72 Z1247 72),(R Z5163 u78 78),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u107 Z2240 107),(R (R Z5566 u23 23) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2942,(R (R Z6652 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4326,(R Z7458 u30 30),(R (R Z510 u78 78) u90 90)⟩,⟨Z1575,(R Z5251 u91 91),Z1575,Z1575⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5721,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3151 109),(R Z6849 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4553,(R (R Z7626 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1830 107),(R Z5354 u91 91),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2605 113),Z5812,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3462,Z6978,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R (R Z7247 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1108,(R Z5086 u78 78),(R (R Z7832 u64 64) u128 128),Z1108⟩,⟨(R Z2096 u102 102),(R Z5484 u102 102),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2815,Z6306,Z2815,Z2815⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4151 u78 78),(R Z7374 u16 16),(R (R Z321 u8 8) u23 23)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),(R Z5180 u78 78),(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨(R u107 Z2276 107),(R (R Z5585 u23 23) u87 87),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2989,Z6716,Z2989,Z2989⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R (R Z4396 u23 23) u87 87),(R (R Z7482 u64 64) u128 128),(R u92 (R u76 Z605 76) 92)⟩,⟨(R (R Z1623 u87 87) u91 91),Z5270,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R Z2486 u128 128),Z5751,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3205 u128 128),Z6886,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z933 u90 90),Z4582,Z7663,(R Z933 u90 90)⟩,⟨Z1877,Z5373,Z1877,Z1877⟩,⟨Z2659,Z5840,Z2659,Z2659⟩,⟨Z3519,Z7019,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,Z3774,(R Z7293 u16 16),Z139⟩,⟨Z1134,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1134,Z1134⟩,⟨Z2198,(R (R (R Z5525 u23 23) u87 87) u91 91),Z2198,Z2198⟩,⟨Z2844,(R Z6416 u30 30),Z2844,Z2844⟩⟩,⟨⟨(R u72 Z387 72),(R Z4206 u91 91),Z7399,(R u72 Z387 72)⟩,⟨(R Z1487 u30 30),Z5198,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2315 109),(R Z5670 u91 91),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3047 u91 91),(R Z6766 u16 16),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4474 u91 91),Z7541,(R u109 Z664 109)⟩,⟨(R u92 Z1668 92),Z5292,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u113 Z2517 113),(R Z5767 u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3261 u128 128),(R Z6928 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z995,(R Z4630 u102 102),(R (R Z7687 u64 64) u128 128),Z995⟩,⟨Z1956,(R Z5394 u102 102),Z1956,Z1956⟩,⟨Z2677,Z5864,Z2677,Z2677⟩,⟨Z3574,Z7075,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R Z7175 u16 16),(R u65 Z24 65)⟩,⟨(R u92 Z1030 92),Z4726,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u92 Z1030 92)⟩,⟨Z2041,Z5417,Z2041,Z2041⟩,⟨Z2746,Z6058,Z2746,Z2746⟩⟩,⟨⟨(R u1 Z200 1),Z3860,(R Z7321 u16 16),(R u1 Z200 1)⟩,⟨(R (R Z1224 u8 8) u23 23),(R (R Z5149 u78 78) u102 102),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨(R u107 Z2226 107),(R (R Z5547 u23 23) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2885,(R Z6582 u30 30),Z2885,Z2885⟩⟩,⟨⟨Z429,Z4294,Z7431,Z429⟩,⟨Z1518,(R (R Z5226 u23 23) u87 87),Z1518,Z1518⟩,⟨(R u45 Z2336 45),(R Z5699 u91 91),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 Z3119 45),Z6801,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z776,Z4518,(R (R Z7587 u64 64) u128 128),Z776⟩,⟨(R Z1779 u102 102),(R (R (R Z5328 u23 23) u87 87) u91 91),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2555 113),Z5788,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3385,(R Z6962 u30 30),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R (R Z7201 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R Z1090 u87 87),(R Z5072 u78 78),Z7806,(R Z1090 u87 87)⟩,⟨Z2066,(R Z5451 u91 91),Z2066,Z2066⟩,⟨Z2778,(R (R Z6232 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R Z268 u8 8),Z3883,(R (R Z7344 u16 16) u30 30),(R Z268 u8 8)⟩,⟨(R u26 Z1258 26),(R (R Z5167 u78 78) u102 102),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u43 Z2244 43),(R (R Z5572 u23 23) u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2958,(R (R Z6685 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u43 Z530 43),Z4350,Z7462,(R u43 Z530 43)⟩,⟨Z1582,(R Z5255 u91 91),Z1582,Z1582⟩,⟨Z2435,Z5735,Z2435,Z2435⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z6855 u30 30) u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4558 u102 102),(R (R Z7632 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1850,(R Z5358 u91 91),Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R Z5823 u102 102),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3467,(R Z6983 u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R (R (R Z7264 u30 30) u64 64) u128 128),Z88⟩,⟨Z1122,(R (R Z5094 u78 78) u102 102),(R (R Z7841 u64 64) u128 128),Z1122⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5494,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2821,Z6332,Z2821,Z2821⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4160 u78 78) u102 102),(R Z7379 u16 16),(R u72 Z331 72)⟩,⟨(R Z1381 u28 28),(R Z5184 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2299 45),(R Z5656 u91 91),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2996 u90 90),Z6724,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R (R Z4402 u23 23) u87 87),(R (R Z7488 u64 64) u128 128),(R u92 (R u76 Z610 76) 92)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5274,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2505 49),Z5755,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3209,(R (R Z6900 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z945,Z4587,Z7669,Z945⟩,⟨Z1884,Z5378,Z1884,Z1884⟩,⟨Z2664,Z5848,Z2664,Z2664⟩,⟨Z3531,Z7031,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3799,(R (R Z7298 u16 16) u30 30),(R Z164 u8 8)⟩,⟨Z1139,(R (R Z5128 u78 78) u91 91),Z1139,Z1139⟩,⟨Z2203,(R (R (R Z5529 u23 23) u87 87) u91 91),Z2203,Z2203⟩,⟨Z2852,(R Z6458 u30 30),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z391 72),Z4220,Z7407,(R u72 Z391 72)⟩,⟨Z1493,Z5202,Z1493,Z1493⟩,⟨(R u109 Z2320 109),(R Z5677 u91 91),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6774 u16 16),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4480 u91 91),(R (R Z7556 u64 64) u128 128),(R (R Z694 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5299,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2522,Z5772,Z2522,Z2522⟩,⟨Z3321,Z6934,Z3321,Z3321⟩⟩,⟨⟨Z1002,(R Z4644 u102 102),(R Z7701 u30 30),Z1002⟩,⟨Z1965,Z5399,Z1965,Z1965⟩,⟨Z2681,Z5868,Z2681,Z2681⟩,⟨Z3589,(R Z7098 u30 30),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3656,(R Z7184 u16 16),(R u65 Z28 65)⟩,⟨Z1034,(R (R (R Z5059 u23 23) u78 78) u87 87),(R Z7785 u30 30),Z1034⟩,⟨Z2047,(R (R Z5422 u23 23) u87 87),Z2047,Z2047⟩,⟨Z2754,Z6082,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R Z7328 u16 16),(R u65 Z226 65)⟩,⟨Z1238,(R Z5153 u78 78),Z1238,Z1238⟩,⟨(R u107 Z2230 107),(R (R Z5554 u23 23) u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2891 u128 128),(R (R (R Z6597 u30 30) u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4300,Z7436,(R u65 Z449 65)⟩,⟨Z1560,(R (R Z5230 u23 23) u87 87),Z1560,Z1560⟩,⟨(R u109 Z2356 109),(R Z5705 u91 91),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3134 109),(R Z6820 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u72 Z811 72),Z4530,(R Z7601 u30 30),(R u72 Z811 72)⟩,⟨Z1784,(R (R Z5334 u23 23) u87 87),Z1784,Z1784⟩,⟨Z2574,(R Z5793 u102 102),Z2574,Z2574⟩,⟨Z3413,Z6967,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R (R Z7226 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1095,(R Z5078 u78 78),(R (R Z7816 u64 64) u128 128),Z1095⟩,⟨(R u72 Z2082 72),Z5460,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R Z2785 u102 102),(R Z6285 u16 16),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z272,(R (R Z3918 u23 23) u87 87),(R (R (R Z7352 u16 16) u64 64) u128 128),Z272⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z5171 u78 78) u102 102),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u43 Z2250 43),(R (R Z5576 u23 23) u87 87),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u26 Z2965 26),(R (R Z6698 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R (R Z4374 u23 23) u87 87) u91 91),Z7466,(R u107 (R u76 Z547 76) 107)⟩,⟨Z1591,Z5262,Z1591,Z1591⟩,⟨(R (R Z2459 u16 16) u64 64),Z5741,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z6868 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u26 Z894 26),Z4563,Z7641,(R u26 Z894 26)⟩,⟨Z1862,Z5363,Z1862,Z1862⟩,⟨Z2645,(R Z5830 u102 102),Z2645,Z2645⟩,⟨Z3495,(R Z7002 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R (R Z7271 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1126,(R (R (R (R Z5103 u23 23) u78 78) u87 87) u91 91),(R (R Z7848 u64 64) u128 128),Z1126⟩,⟨Z2155,Z5500,Z2155,Z2155⟩,⟨(R Z2835 u87 87),Z6344,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4176 u78 78),(R Z7388 u16 16),(R Z352 u87 87)⟩,⟨(R Z1385 u28 28),(R Z5188 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2307 45),(R Z5662 u91 91),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3005 43),(R Z6732 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4410 u23 23) u87 87),Z7508,(R u45 Z622 45)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5281,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),Z5759,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3234 u64 64),(R (R Z6916 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z4600,(R (R Z7677 u64 64) u128 128),(R (R Z984 u87 87) u91 91)⟩,⟨Z1888,Z5384,Z1888,Z1888⟩,⟨Z2669,Z5854,Z2669,Z2669⟩,⟨Z3550,(R (R Z7036 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z3813,(R Z7302 u16 16),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1143,(R (R Z5132 u78 78) u91 91),Z1143,Z1143⟩,⟨(R u43 Z2210 43),(R (R (R Z5534 u23 23) u87 87) u102 102),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2861 u64 64),(R (R Z6490 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 Z395 72),Z4240,Z7412,(R u72 Z395 72)⟩,⟨Z1498,Z5206,Z1498,Z1498⟩,⟨(R u109 Z2324 109),(R (R Z5683 u91 91) u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3080,Z6781,Z3080,Z3080⟩⟩,⟨⟨Z724,(R Z4492 u91 91),(R (R Z7565 u64 64) u128 128),Z724⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5303,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2527 49),Z5776,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3337,Z6939,Z3337,Z3337⟩⟩,⟨⟨(R u92 Z1017 92),Z4684,Z7710,(R u92 Z1017 92)⟩,⟨Z1996,Z5405,Z1996,Z1996⟩,⟨(R u113 Z2708 113),Z5976,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3596,(R Z7140 u30 30),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R (R Z7162 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u92 Z1023 92),Z4704,(R (R Z7729 u64 64) u128 128),(R u92 Z1023 92)⟩,⟨Z2018,Z5410,Z2018,Z2018⟩,⟨(R u113 Z2719 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3826,(R Z7307 u16 16),(R u72 Z179 72)⟩,⟨Z1201,(R (R Z5137 u78 78) u91 91),Z1201,Z1201⟩,⟨(R u43 Z2217 43),(R (R Z5540 u23 23) u87 87),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2870,Z6514,Z2870,Z2870⟩⟩,⟨⟨(R u72 Z400 72),Z4252,Z7421,(R u72 Z400 72)⟩,⟨Z1507,Z5216,Z1507,Z1507⟩,⟨Z2329,(R Z5690 u91 91),Z2329,Z2329⟩,⟨(R u92 Z3098 92),Z6789,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z750,(R Z4502 u91 91),Z7571,Z750⟩,⟨Z1754,Z5308,Z1754,Z1754⟩,⟨(R u49 Z2532 49),Z5781,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3359,Z6947,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,Z7189,(R u65 Z34 65)⟩,⟨(R Z1064 u23 23),(R (R Z5065 u78 78) u102 102),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z1064 u23 23)⟩,⟨Z2052,(R (R Z5428 u23 23) u87 87),Z2052,Z2052⟩,⟨Z2760,(R (R Z6100 u64 64) u128 128),Z2760,Z2760⟩⟩,⟨⟨(R u65 Z237 65),Z3876,(R Z7336 u16 16),(R u65 Z237 65)⟩,⟨(R u72 Z1243 72),(R Z5159 u78 78),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u107 Z2237 107),(R (R (R Z5561 u23 23) u87 87) u102 102),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2928 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4316 u23 23) u87 87),(R Z7455 u30 30),(R Z481 u12 12)⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z5247 u91 91),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5713,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3145 109),(R (R Z6828 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u76 Z822 76),Z4542,Z7614,(R u76 Z822 76)⟩,⟨(R u107 Z1818 107),(R (R Z5339 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),Z5807,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3456,Z6974,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R (R Z7237 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1102,(R Z5083 u78 78),Z7827,Z1102⟩,⟨(R u72 Z2093 72),Z5478,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2795,Z6300,Z2795,Z2795⟩⟩,⟨⟨Z300,(R (R Z4144 u78 78) u91 91),(R (R Z7368 u16 16) u30 30),Z300⟩,⟨(R u26 Z1317 26),(R Z5177 u78 78),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2273 107),(R (R Z5581 u23 23) u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2983,(R (R Z6712 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R (R Z4384 u23 23) u87 87),(R (R Z7478 u64 64) u128 128),(R u92 (R u76 Z597 76) 92)⟩,⟨(R (R Z1619 u87 87) u91 91),Z5267,(R (R Z1619 u87 87) u91 91),(R (R Z1619 u87 87) u91 91)⟩,⟨Z2483,Z5747,Z2483,Z2483⟩,⟨Z3202,(R (R Z6880 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R Z930 u90 90),Z4574,(R Z7656 u30 30),(R Z930 u90 90)⟩,⟨Z1874,Z5370,Z1874,Z1874⟩,⟨Z2651,(R Z5835 u102 102),Z2651,Z2651⟩,⟨Z3505,(R (R (R Z7008 u30 30) u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R (R Z7289 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1131,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1131,Z1131⟩,⟨Z2180,(R (R (R Z5522 u23 23) u87 87) u91 91),Z2180,Z2180⟩,⟨Z2840,Z6356,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z384 72),(R Z4188 u78 78),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u72 Z384 72)⟩,⟨(R u92 (R (R Z1461 u90 90) u91 91) 92),(R (R Z5194 u23 23) u87 87),(R u92 (R (R Z1461 u90 90) u91 91) 92),(R u92 (R (R Z1461 u90 90) u91 91) 92)⟩,⟨(R u45 Z2312 45),(R Z5667 u91 91),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3033 107),(R (R Z6763 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4420 u23 23) u87 87),(R Z7534 u30 30),(R u109 Z659 109)⟩,⟨(R u92 Z1662 92),(R Z5289 u102 102),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2514 113),(R Z5764 u102 102),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3255,(R (R Z6923 u16 16) u30 30),Z3255,Z3255⟩⟩,⟨⟨Z990,Z4620,Z7683,Z990⟩,⟨(R Z1939 u102 102),(R Z5391 u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2674,Z5860,Z2674,Z2674⟩,⟨Z3569,Z7068,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R (R Z7171 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1027,Z4716,(R (R (R Z7775 u30 30) u64 64) u128 128),Z1027⟩,⟨Z2028,Z5414,Z2028,Z2028⟩,⟨Z2731,Z6046,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z187 76),Z3854,(R Z7316 u16 16),(R u76 Z187 76)⟩,⟨Z1219,(R Z5144 u78 78),Z1219,Z1219⟩,⟨(R u43 Z2223 43),(R (R Z5544 u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2878,(R (R Z6532 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u72 Z404 72),Z4270,Z7426,(R u72 Z404 72)⟩,⟨Z1515,(R (R (R Z5223 u23 23) u87 87) u91 91),Z1515,Z1515⟩,⟨(R u45 Z2333 45),(R Z5696 u91 91),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 Z3111 45),Z6795,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z773,(R Z4510 u91 91),(R Z7579 u30 30),Z773⟩,⟨Z1772,Z5312,Z1772,Z1772⟩,⟨(R u113 Z2552 113),Z5785,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3378,(R (R Z6958 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,Z7194,(R u1 Z38 1)⟩,⟨Z1076,(R Z5069 u78 78),(R (R (R Z7795 u30 30) u64 64) u128 128),Z1076⟩,⟨Z2060,(R Z5448 u91 91),Z2060,Z2060⟩,⟨Z2771,Z6206,Z2771,Z2771⟩⟩,⟨⟨Z255,Z3880,(R Z7340 u16 16),Z255⟩,⟨(R Z1249 u87 87),(R Z5164 u78 78),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2241 107),(R (R Z5567 u23 23) u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2946,(R (R Z6669 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z512,Z4328,(R Z7459 u30 30),Z512⟩,⟨Z1576,(R Z5252 u91 91),Z1576,Z1576⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5722,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3153,(R Z6850 u30 30),Z3153,Z3153⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4554,Z7628,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1833,(R (R Z5355 u91 91) u102 102),Z1833,Z1833⟩,⟨(R u113 Z2612 113),Z5814,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3463,Z6979,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R Z7259 u30 30),(R u65 Z70 65)⟩,⟨Z1111,(R Z5087 u78 78),Z7833,Z1111⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5489,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2816,Z6308,Z2816,Z2816⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4152 u78 78),(R Z7375 u16 16),(R (R Z323 u8 8) u23 23)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),(R Z5181 u78 78),(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z5586 u23 23) u87 87),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2993,Z6717,Z2993,Z2993⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4398 u23 23) u87 87),Z7484,(R u76 Z606 76)⟩,⟨(R (R Z1624 u87 87) u91 91),Z5271,(R (R Z1624 u87 87) u91 91),(R (R Z1624 u87 87) u91 91)⟩,⟨(R u49 Z2490 49),Z5752,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3206 u128 128),Z6887,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z934 u90 90),Z4584,Z7664,(R Z934 u90 90)⟩,⟨Z1879,(R Z5374 u102 102),Z1879,Z1879⟩,⟨Z2660,Z5842,Z2660,Z2660⟩,⟨Z3521,(R (R Z7021 u64 64) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3793,(R Z7294 u16 16),Z141⟩,⟨Z1136,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1136,Z1136⟩,⟨Z2200,(R (R (R Z5526 u23 23) u87 87) u91 91),Z2200,Z2200⟩,⟨Z2846,Z6436,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z388 72),(R Z4208 u91 91),(R Z7402 u30 30),(R u72 Z388 72)⟩,⟨(R Z1488 u30 30),Z5199,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2316 109),(R Z5671 u91 91),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3052,(R Z6767 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R Z665 u78 78),(R Z4476 u91 91),Z7542,(R Z665 u78 78)⟩,⟨(R Z1675 u128 128),Z5294,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2518 113),Z5768,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3262 u128 128),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z996,(R Z4632 u102 102),(R Z7697 u30 30),Z996⟩,⟨Z1959,(R Z5395 u102 102),Z1959,Z1959⟩,⟨Z2678,Z5865,Z2678,Z2678⟩,⟨Z3575,Z7079,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R Z7176 u16 16),(R u65 Z25 65)⟩,⟨Z1031,Z4732,(R Z7782 u30 30),Z1031⟩,⟨Z2043,(R (R (R Z5419 u23 23) u87 87) u91 91),Z2043,Z2043⟩,⟨Z2748,(R Z6066 u30 30),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z206 1),Z3861,(R (R Z7323 u16 16) u30 30),(R u1 Z206 1)⟩,⟨(R (R Z1225 u8 8) u23 23),(R Z5150 u78 78),(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨(R u107 Z2227 107),(R (R Z5548 u23 23) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2887 u128 128),(R Z6586 u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z437 65),Z4296,Z7432,(R u65 Z437 65)⟩,⟨Z1547,(R (R (R Z5227 u23 23) u87 87) u102 102),Z1547,Z1547⟩,⟨(R u45 Z2337 45),(R Z5700 u91 91),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3121 45),Z6803,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u76 (R u72 Z808 72) 76),(R Z4522 u102 102),(R Z7598 u30 30),(R u76 (R u72 Z808 72) 76)⟩,⟨(R Z1780 u102 102),(R (R Z5329 u23 23) u87 87),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2556 113),(R Z5789 u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3388,Z6963,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,Z7215,(R u1 Z42 1)⟩,⟨(R Z1091 u87 87),(R (R (R Z5074 u23 23) u78 78) u87 87),Z7810,(R Z1091 u87 87)⟩,⟨(R Z2072 u8 8),(R Z5453 u91 91),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2781 u102 102),(R (R Z6258 u16 16) u30 30),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R Z269 u8 8),Z3884,(R Z7345 u16 16),(R Z269 u8 8)⟩,⟨Z1299,(R (R Z5168 u78 78) u102 102),Z1299,Z1299⟩,⟨(R u43 Z2245 43),(R (R Z5573 u23 23) u87 87),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u26 Z2959 26),(R (R Z6686 u64 64) u128 128),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u43 Z531 43),Z4352,Z7463,(R u43 Z531 43)⟩,⟨Z1584,(R Z5256 u91 91),Z1584,Z1584⟩,⟨(R Z2456 u64 64),Z5738,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3181 u30 30) u64 64),Z6858,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4560 u102 102),(R Z7634 u30 30),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,(R Z5360 u91 91),Z1853,Z1853⟩,⟨(R u113 Z2617 113),(R Z5825 u102 102),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3488,Z6988,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,Z7266,(R u1 Z89 1)⟩,⟨Z1123,(R Z5095 u78 78),(R (R Z7842 u64 64) u128 128),Z1123⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5495,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2827,Z6334,Z2827,Z2827⟩⟩,⟨⟨(R u72 Z333 72),(R Z4166 u78 78),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u72 Z333 72)⟩,⟨(R Z1382 u28 28),(R Z5185 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2300 45),(R Z5658 u91 91),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2997 u90 90),Z6726,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R (R Z4403 u23 23) u87 87),(R (R Z7500 u64 64) u128 128),(R u92 (R u76 Z611 76) 92)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5275,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),Z5756,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3210 u128 128),(R Z6901 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z959 u23 23),Z4588,(R (R Z7672 u64 64) u128 128),(R Z959 u23 23)⟩,⟨Z1885,Z5380,Z1885,Z1885⟩,⟨Z2665,Z5850,Z2665,Z2665⟩,⟨Z3545,Z7032,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3800,(R Z7299 u16 16),(R Z165 u12 12)⟩,⟨Z1140,(R (R Z5129 u78 78) u91 91),Z1140,Z1140⟩,⟨Z2204,(R (R (R Z5530 u23 23) u87 87) u91 91),Z2204,Z2204⟩,⟨Z2853,(R Z6460 u30 30),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z392 72),Z4230,Z7408,(R u72 Z392 72)⟩,⟨Z1494,Z5203,Z1494,Z1494⟩,⟨(R u109 Z2321 109),(R Z5679 u91 91),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3076 u28 28),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4482 u91 91) u102 102),Z7558,(R (R Z695 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5300,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2523 49),Z5773,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3322,Z6935,Z3322,Z3322⟩⟩,⟨⟨Z1005,(R Z4648 u102 102),(R Z7703 u30 30),Z1005⟩,⟨Z1966,Z5400,Z1966,Z1966⟩,⟨(R u49 Z2682 49),Z5869,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3591,(R (R Z7106 u64 64) u128 128),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3661,(R Z7185 u16 16),(R u65 Z29 65)⟩,⟨(R u92 Z1035 92),(R (R Z5061 u78 78) u91 91),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u92 Z1035 92)⟩,⟨Z2048,(R (R (R Z5423 u23 23) u87 87) u102 102),Z2048,Z2048⟩,⟨Z2756,Z6084,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R Z7330 u16 16),(R u65 Z227 65)⟩,⟨(R u72 Z1239 72),(R Z5154 u78 78),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u107 Z2232 107),(R (R Z5557 u23 23) u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2892 u128 128),(R (R (R Z6598 u30 30) u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z455,Z4302,Z7440,Z455⟩,⟨(R (R Z1566 u78 78) u90 90),(R (R Z5231 u23 23) u87 87),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u109 Z2358 109),(R Z5706 u91 91),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3137 109),Z6821,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u72 Z812 72),Z4532,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u72 Z812 72)⟩,⟨(R u43 Z1789 43),(R (R Z5335 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,Z5797,Z2575,Z2575⟩,⟨Z3451,Z6969,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,Z7227,(R u65 Z62 65)⟩,⟨Z1096,(R Z5079 u78 78),(R (R Z7817 u64 64) u128 128),Z1096⟩,⟨Z2083,Z5461,Z2083,Z2083⟩,⟨(R Z2786 u102 102),(R Z6286 u16 16),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R Z273 u8 8),(R Z4124 u78 78),(R (R Z7362 u16 16) u30 30),(R Z273 u8 8)⟩,⟨(R Z1305 u90 90),(R Z5173 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2269 107),(R (R Z5577 u23 23) u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u26 Z2966 26),(R (R Z6700 u64 64) u128 128),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4376 u23 23) u87 87) u91 91),(R (R Z7467 u64 64) u128 128),(R u107 Z551 107)⟩,⟨Z1601,Z5263,Z1601,Z1601⟩,⟨(R (R Z2460 u16 16) u64 64),Z5743,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3189,(R (R Z6873 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨Z906,Z4566,(R (R Z7642 u64 64) u128 128),Z906⟩,⟨Z1864,Z5364,Z1864,Z1864⟩,⟨Z2646,(R Z5831 u102 102),Z2646,Z2646⟩,⟨Z3496,(R Z7003 u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R (R Z7277 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1127,(R (R (R Z5104 u23 23) u78 78) u87 87),(R (R Z7850 u64 64) u128 128),Z1127⟩,⟨Z2175,Z5502,Z2175,Z2175⟩,⟨(R Z2836 u87 87),(R (R Z6345 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4178 u78 78),(R Z7389 u16 16),(R u72 Z380 72)⟩,⟨(R u92 (R u76 Z1456 76) 92),(R Z5189 u78 78),(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u45 Z2308 45),(R Z5663 u91 91),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 Z3009 43),Z6733,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4412 u23 23) u87 87),(R (R Z7511 u64 64) u128 128),(R u45 Z628 45)⟩,⟨(R u92 Z1652 92),Z5282,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2510 113),Z5760,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3235 u64 64),(R Z6917 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z985 u87 87),Z4604,Z7678,(R Z985 u87 87)⟩,⟨Z1889,Z5385,Z1889,Z1889⟩,⟨Z2670,Z5855,Z2670,Z2670⟩,⟨Z3551,(R (R Z7052 u64 64) u128 128),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3816,(R Z7303 u16 16),(R u72 Z173 72)⟩,⟨Z1144,(R (R Z5133 u78 78) u91 91),Z1144,Z1144⟩,⟨(R u43 Z2212 43),(R (R Z5536 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2865 u64 64),(R (R Z6492 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u72 Z396 72),Z4242,(R Z7414 u30 30),(R u72 Z396 72)⟩,⟨Z1500,Z5207,Z1500,Z1500⟩,⟨(R u109 Z2325 109),(R (R Z5684 u91 91) u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u92 Z3082 92),(R Z6784 u30 30),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4494 u91 91),(R (R Z7566 u64 64) u128 128),(R Z746 u16 16)⟩,⟨Z1731,Z5304,Z1731,Z1731⟩,⟨(R u49 Z2528 49),Z5777,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3351,Z6941,Z3351,Z3351⟩⟩,⟨⟨Z1019,Z4688,(R (R Z7711 u64 64) u128 128),Z1019⟩,⟨Z1999,Z5406,Z1999,Z1999⟩,⟨(R u113 Z2712 113),Z5984,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3613,(R Z7141 u30 30),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3619,Z7164,(R u1 Z18 1)⟩,⟨(R u92 Z1024 92),Z4706,(R (R Z7731 u64 64) u128 128),(R u92 Z1024 92)⟩,⟨Z2020,Z5411,Z2020,Z2020⟩,⟨(R u113 Z2720 113),Z6034,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),Z3829,(R Z7308 u16 16),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1212,(R Z5138 u78 78),Z1212,Z1212⟩,⟨(R u43 Z2218 43),(R (R Z5541 u23 23) u87 87),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2872,Z6516,Z2872,Z2872⟩⟩,⟨⟨(R u72 Z401 72),(R (R Z4258 u23 23) u87 87),(R (R Z7422 u64 64) u128 128),(R u72 Z401 72)⟩,⟨Z1510,Z5217,Z1510,Z1510⟩,⟨(R u45 Z2330 45),(R Z5692 u91 91),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3099 u128 128),Z6790,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z753,(R Z4504 u91 91),Z7574,Z753⟩,⟨Z1755,Z5309,Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z5782,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3372,(R Z6950 u30 30),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3680,Z7190,Z35⟩,⟨(R Z1065 u23 23),(R Z5066 u78 78),(R Z7791 u30 30),(R Z1065 u23 23)⟩,⟨Z2054,(R (R Z5429 u23 23) u87 87),Z2054,Z2054⟩,⟨Z2762,(R Z6170 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z239 65),Z3877,(R Z7337 u16 16),(R u65 Z239 65)⟩,⟨(R u72 Z1244 72),(R Z5161 u78 78),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u107 Z2238 107),(R (R (R Z5563 u23 23) u87 87) u102 102),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2934 113),Z6646,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4322 u91 91),(R Z7456 u30 30),(R u76 Z489 76)⟩,⟨Z1572,(R Z5248 u91 91),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5714,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3147 109),Z6834,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u72 Z823 72),Z4546,(R (R Z7617 u64 64) u128 128),(R u72 Z823 72)⟩,⟨(R u107 Z1819 107),(R Z5352 u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),Z5809,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3458,Z6975,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R Z7239 u30 30),(R u65 Z67 65)⟩,⟨Z1105,(R Z5084 u78 78),(R (R Z7829 u64 64) u128 128),Z1105⟩,⟨(R u72 Z2094 72),Z5480,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2809 u23 23),Z6302,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z315,(R Z4148 u78 78),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z315⟩,⟨(R u26 Z1327 26),(R Z5178 u78 78),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2274 107),(R (R Z5583 u23 23) u87 87),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2984,Z6713,Z2984,Z2984⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R (R Z4388 u23 23) u87 87),Z7479,(R u92 (R u76 Z599 76) 92)⟩,⟨(R (R Z1620 u87 87) u91 91),Z5268,(R (R Z1620 u87 87) u91 91),(R (R Z1620 u87 87) u91 91)⟩,⟨(R Z2484 u128 128),Z5749,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3203,(R (R Z6882 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R Z931 u90 90),Z4576,(R Z7658 u30 30),(R Z931 u90 90)⟩,⟨Z1875,Z5371,Z1875,Z1875⟩,⟨Z2653,(R Z5836 u102 102),Z2653,Z2653⟩,⟨Z3506,Z7012,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,(R (R Z7291 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1132,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1132,Z1132⟩,⟨Z2195,(R (R (R Z5523 u23 23) u87 87) u91 91),Z2195,Z2195⟩,⟨Z2841,(R Z6366 u30 30),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z385 72),(R (R Z4198 u23 23) u87 87),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u72 Z385 72)⟩,⟨Z1466,(R Z5196 u91 91),Z1466,Z1466⟩,⟨(R u109 Z2313 109),(R Z5668 u91 91),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3037 107),(R Z6764 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4470 u91 91),(R Z7537 u30 30),(R u109 Z660 109)⟩,⟨(R u92 Z1663 92),(R Z5290 u102 102),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u113 Z2515 113),(R Z5765 u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3258 u128 128),(R Z6925 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z992,(R Z4624 u102 102),(R (R Z7684 u64 64) u128 128),Z992⟩,⟨Z1953,(R Z5392 u102 102),Z1953,Z1953⟩,⟨Z2675,Z5861,Z2675,Z2675⟩,⟨Z3570,(R Z7073 u30 30),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R (R Z7172 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1028,Z4720,(R Z7776 u30 30),Z1028⟩,⟨Z2032,Z5415,Z2032,Z2032⟩,⟨Z2734,Z6048,Z2734,Z2734⟩⟩,⟨⟨Z194,Z3858,(R (R (R Z7319 u16 16) u64 64) u128 128),Z194⟩,⟨(R (R Z1222 u8 8) u23 23),(R Z5145 u78 78),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R u43 Z2224 43),(R (R Z5545 u23 23) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2879,(R Z6574 u30 30),Z2879,Z2879⟩⟩,⟨⟨(R u72 Z405 72),(R Z4282 u102 102),Z7429,(R u72 Z405 72)⟩,⟨Z1516,(R (R Z5224 u23 23) u87 87),Z1516,Z1516⟩,⟨(R u45 Z2334 45),(R Z5697 u91 91),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3115 45),(R Z6797 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z774,(R Z4512 u91 91),Z7584,Z774⟩,⟨Z1777,(R (R Z5313 u23 23) u87 87),Z1777,Z1777⟩,⟨(R u113 Z2553 113),Z5786,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3380,Z6959,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,Z7195,(R u1 Z39 1)⟩,⟨Z1077,(R Z5070 u78 78),(R (R (R Z7796 u30 30) u64 64) u128 128),Z1077⟩,⟨Z2061,(R Z5449 u91 91),Z2061,Z2061⟩,⟨Z2773,Z6218,Z2773,Z2773⟩⟩,⟨⟨Z256,Z3881,(R Z7341 u16 16),Z256⟩,⟨Z1254,(R (R Z5165 u78 78) u102 102),Z1254,Z1254⟩,⟨Z2242,(R (R Z5568 u23 23) u87 87),Z2242,Z2242⟩,⟨Z2947,Z6682,Z2947,Z2947⟩⟩,⟨⟨(R u43 Z525 43),Z4336,(R (R (R Z7460 u30 30) u64 64) u128 128),(R u43 Z525 43)⟩,⟨Z1578,(R Z5253 u91 91),Z1578,Z1578⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5727 u102 102),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3158,(R Z6851 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4555,(R (R Z7629 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,(R Z5356 u91 91),Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R Z5818 u102 102),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3464,Z6980,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R Z7260 u30 30),(R u65 Z71 65)⟩,⟨Z1114,(R (R (R Z5088 u23 23) u78 78) u87 87),(R (R Z7836 u64 64) u128 128),Z1114⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5490,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2818,(R Z6314 u30 30),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z328 72),(R Z4156 u78 78),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u72 Z328 72)⟩,⟨Z1371,(R Z5182 u78 78),Z1371,Z1371⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z5654 u91 91),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R Z2994 u90 90),Z6718,(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R (R Z4400 u23 23) u87 87),(R (R Z7485 u64 64) u128 128),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1625,Z5272,Z1625,Z1625⟩,⟨(R u49 Z2491 49),(R Z5753 u102 102),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3207 u128 128),(R Z6892 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z936,Z4585,Z7665,Z936⟩,⟨Z1880,Z5376,Z1880,Z1880⟩,⟨Z2661,Z5843,Z2661,Z2661⟩,⟨Z3524,(R (R Z7026 u64 64) u128 128),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3794,(R Z7295 u16 16),(R (R Z162 u8 8) u12 12)⟩,⟨Z1137,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1137,Z1137⟩,⟨Z2201,(R (R (R Z5527 u23 23) u87 87) u91 91),Z2201,Z2201⟩,⟨Z2847,(R (R Z6446 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z389 72),Z4210,Z7403,(R u72 Z389 72)⟩,⟨(R Z1489 u30 30),(R Z5200 u102 102),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2317 109),(R (R Z5672 u91 91) u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3073 u64 64),(R (R Z6770 u16 16) u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4477 u91 91),(R (R Z7545 u64 64) u128 128),(R (R Z692 u16 16) u30 30)⟩,⟨Z1678,Z5295,Z1678,Z1678⟩,⟨(R u113 Z2519 113),Z5769,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3263,Z6932,Z3263,Z3263⟩⟩,⟨⟨Z999,(R Z4636 u102 102),(R Z7698 u30 30),Z999⟩,⟨Z1962,(R Z5396 u102 102),Z1962,Z1962⟩,⟨Z2679,Z5866,Z2679,Z2679⟩,⟨Z3578,(R (R Z7081 u64 64) u128 128),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3653,(R (R Z7179 u16 16) u30 30),(R u65 Z26 65)⟩,⟨(R u92 Z1032 92),(R Z5057 u78 78),(R Z7783 u30 30),(R u92 Z1032 92)⟩,⟨Z2044,(R (R Z5420 u23 23) u87 87),Z2044,Z2044⟩,⟨Z2749,Z6074,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z221 65),Z3862,(R Z7325 u16 16),(R u65 Z221 65)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z5151 u78 78),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u107 Z2228 107),(R (R Z5549 u23 23) u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2888 u128 128),(R Z6594 u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4298,(R (R Z7433 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1549,(R (R Z5228 u23 23) u87 87),Z1549,Z1549⟩,⟨(R u45 Z2338 45),(R Z5701 u91 91),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 Z3124 45),(R (R Z6805 u64 64) u128 128),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u76 Z809 76),(R Z4524 u102 102),(R Z7599 u30 30),(R u76 Z809 76)⟩,⟨Z1781,(R (R Z5330 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u113 Z2557 113),(R Z5791 u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3390,Z6964,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,Z7216,(R u1 Z43 1)⟩,⟨Z1093,(R (R Z5076 u78 78) u91 91),(R (R Z7811 u64 64) u128 128),Z1093⟩,⟨Z2080,Z5455,Z2080,Z2080⟩,⟨(R Z2783 u102 102),(R Z6266 u16 16),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z270 u8 8),Z3885,(R Z7349 u16 16),(R Z270 u8 8)⟩,⟨(R (R Z1301 u90 90) u91 91),(R (R Z5169 u78 78) u102 102),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨(R u43 Z2247 43),(R (R Z5574 u23 23) u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u26 Z2961 26),(R (R Z6688 u64 64) u128 128),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4358,Z7464,(R u107 (R u76 Z542 76) 107)⟩,⟨Z1585,(R Z5257 u91 91),Z1585,Z1585⟩,⟨(R Z2457 u16 16),Z5739,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3182 u30 30) u64 64),Z6859,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4561,Z7635,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1856,(R Z5361 u91 91),Z1856,Z1856⟩,⟨Z2626,(R Z5828 u102 102),Z2626,Z2626⟩,⟨Z3489,(R (R Z6991 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,Z7267,(R u1 Z91 1)⟩,⟨Z1124,(R Z5098 u78 78),(R (R Z7845 u64 64) u128 128),Z1124⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5496,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2830,Z6336,Z2830,Z2830⟩⟩,⟨⟨(R u72 Z335 72),(R Z4168 u78 78),(R Z7386 u16 16),(R u72 Z335 72)⟩,⟨(R Z1383 u28 28),(R Z5186 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2301 45),(R Z5660 u91 91),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2998 u90 90),Z6727,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4404 u23 23) u87 87),Z7504,(R u76 Z613 76)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5276,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),Z5757,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3211,Z6902,Z3211,Z3211⟩⟩,⟨⟨Z972,(R Z4592 u102 102),Z7674,Z972⟩,⟨Z1886,Z5381,Z1886,Z1886⟩,⟨Z2666,Z5851,Z2666,Z2666⟩,⟨Z3546,(R (R Z7033 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3810,(R Z7300 u16 16),(R (R Z166 u8 8) u12 12)⟩,⟨Z1141,(R (R (R Z5130 u78 78) u91 91) u102 102),Z1141,Z1141⟩,⟨Z2205,(R (R (R Z5531 u23 23) u87 87) u91 91),Z2205,Z2205⟩,⟨Z2856,Z6462,Z2856,Z2856⟩⟩,⟨⟨(R u72 Z393 72),Z4232,(R (R Z7410 u64 64) u128 128),(R u72 Z393 72)⟩,⟨Z1495,Z5204,Z1495,Z1495⟩,⟨(R u109 Z2322 109),(R (R Z5681 u91 91) u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6779,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4484 u91 91) u102 102),(R (R Z7560 u64 64) u128 128),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5301,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),Z5774,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3325,(R Z6937 u30 30),Z3325,Z3325⟩⟩,⟨⟨Z1008,Z4656,(R (R (R Z7704 u30 30) u64 64) u128 128),Z1008⟩,⟨Z1967,Z5403,Z1967,Z1967⟩,⟨(R u49 Z2688 49),Z5872,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3593,Z7114,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3671,(R Z7186 u16 16),(R u65 Z30 65)⟩,⟨Z1038,(R Z5062 u78 78),(R Z7787 u30 30),Z1038⟩,⟨Z2049,(R (R Z5425 u23 23) u87 87),Z2049,Z2049⟩,⟨Z2757,Z6088,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z231 65),Z3873,(R (R (R Z7331 u16 16) u64 64) u128 128),(R u65 Z231 65)⟩,⟨Z1240,(R Z5155 u78 78),Z1240,Z1240⟩,⟨(R u107 Z2233 107),(R (R Z5558 u23 23) u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2893,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z459,Z4306,(R (R Z7443 u64 64) u128 128),Z459⟩,⟨(R (R Z1568 u78 78) u90 90),(R (R Z5232 u23 23) u87 87),(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,⟨(R u109 Z2361 109),(R Z5707 u91 91),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3139 109),Z6824,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z813,Z4534,Z7608,Z813⟩,⟨(R u43 Z1792 43),(R (R Z5336 u23 23) u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2576 49),Z5798,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3452,(R (R Z6970 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R Z7229 u30 30),(R u65 Z63 65)⟩,⟨Z1098,(R (R Z5080 u78 78) u102 102),Z7818,Z1098⟩,⟨(R u72 Z2084 72),Z5463,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2787,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z276 72),(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R Z7363 u16 16) u30 30),(R u72 Z276 72)⟩,⟨(R Z1306 u91 91),(R Z5174 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2270 107),(R (R Z5578 u23 23) u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2973,(R (R Z6706 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4378 u23 23) u87 87),Z7471,(R u107 Z556 107)⟩,⟨Z1602,Z5264,Z1602,Z1602⟩,⟨Z2476,Z5744,Z2476,Z2476⟩,⟨Z3191,Z6875,Z3191,Z3191⟩⟩,⟨⟨Z921,Z4568,(R Z7653 u30 30),Z921⟩,⟨Z1866,Z5367,Z1866,Z1866⟩,⟨Z2647,(R Z5832 u102 102),Z2647,Z2647⟩,⟨Z3498,(R Z7004 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R (R Z7282 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1128,(R (R (R Z5105 u23 23) u78 78) u87 87),(R (R Z7851 u64 64) u128 128),Z1128⟩,⟨Z2176,Z5503,Z2176,Z2176⟩,⟨(R Z2837 u87 87),(R (R Z6346 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u72 Z381 72),(R Z4180 u78 78),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u72 Z381 72)⟩,⟨(R u92 Z1457 92),(R Z5190 u78 78),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u45 Z2309 45),(R (R Z5664 u91 91) u102 102),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3018 43),Z6734,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4414 u23 23) u87 87),Z7517,(R u45 Z631 45)⟩,⟨Z1653,(R Z5285 u102 102),Z1653,Z1653⟩,⟨(R u113 Z2511 113),(R Z5761 u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3236 u64 64),(R Z6918 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z986 u91 91),Z4608,Z7680,(R Z986 u91 91)⟩,⟨(R u45 Z1892 45),Z5386,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2671,Z5856,Z2671,Z2671⟩,⟨Z3563,(R Z7056 u16 16),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3817,(R Z7304 u16 16),(R u72 Z174 72)⟩,⟨Z1145,(R (R Z5134 u78 78) u91 91),Z1145,Z1145⟩,⟨(R u43 Z2213 43),(R (R Z5537 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2866 u64 64),(R Z6497 u30 30),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u72 Z397 72),Z4246,Z7415,(R u72 Z397 72)⟩,⟨Z1501,(R (R Z5208 u23 23) u87 87),Z1501,Z1501⟩,⟨(R u109 Z2326 109),(R (R Z5685 u91 91) u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u92 Z3087 92),Z6785,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4496 u91 91),Z7567,(R Z747 u16 16)⟩,⟨Z1742,Z5305,Z1742,Z1742⟩,⟨(R u49 Z2529 49),Z5778,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3352,Z6942,Z3352,Z3352⟩⟩,⟨⟨(R u92 Z1020 92),Z4692,(R (R Z7717 u64 64) u128 128),(R u92 Z1020 92)⟩,⟨Z2006,Z5407,Z2006,Z2006⟩,⟨(R u113 Z2713 113),(R Z5994 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3614,(R (R (R Z7144 u30 30) u64 64) u128 128),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38412 ok38412)
