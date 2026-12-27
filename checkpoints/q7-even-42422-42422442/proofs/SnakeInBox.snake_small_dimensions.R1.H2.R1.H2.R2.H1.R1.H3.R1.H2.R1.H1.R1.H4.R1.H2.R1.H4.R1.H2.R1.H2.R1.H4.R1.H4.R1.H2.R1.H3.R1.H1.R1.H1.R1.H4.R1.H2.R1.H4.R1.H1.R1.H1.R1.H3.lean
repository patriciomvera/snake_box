import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s22131 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13825065000) (lf 90117) (lf 90117)) (node (lf 126455045701766) (lf 116009617686566) (lf 126455045701766) (lf 126455045701766)) (lf 8412634141899923931268) (lf 1693418338862694456)) (node (node (lf 7379382255801213173892) (lf 13825458254) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449485327) (lf 134154579509352) (lf 7449485327) (lf 7449485327)) (lf 1728707) (lf 3162407)) (node (node (lf 10805715087) (lf 9298023806540972556346) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730989123407757334) (lf 87970460073998) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 2056413) (lf 3482023)) (node (node (lf 7969822190145161576596) (lf 116008007041038) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389091373) (lf 765702099828031524) (lf 8389091373) (lf 8389091373)) (lf 16443547813) (lf 100065222246416))) (node (node (node (lf 1597587) (lf 100067638165556) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 122606955888682) (lf 57728185999397) (lf 57728185999397)) (lf 110514274869385) (lf 14020088513050675347548)) (node (node (lf 1155085) (lf 9297978755151535980574) (lf 1155085) (lf 1155085)) (node (lf 32439284441139) (lf 828750301493657608) (lf 32439284441139) (lf 32439284441139)) (lf 729111) (lf 3277117)) (node (node (lf 46732801155093) (lf 950350789967396872) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 828743699055116308) (lf 1515577) (lf 1515577)) (lf 8389369941) (lf 3441023)) (node (node (lf 10551960982613777367054) (lf 116008409694228) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956087) (lf 828753594659766310) (lf 69823350956087) (lf 69823350956087)) (lf 16846250155) (lf 86871619387416))) (node (node (node (lf 11074183301) (lf 123157516910646) (lf 11074183301) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 14966177840) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 13758980293) (lf 3260675)) (node (node (lf 918828891447050372) (lf 954865381221548072) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 74774173057032) (lf 1482805) (lf 1482805)) (lf 2023623) (lf 3359055)) (node (node (lf 954862087250813060) (lf 950340894631034892) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825639449) (lf 91270203375654) (lf 3825639449) (lf 3825639449)) (lf 1843297) (lf 13087703092)) (node (node (lf 1008894837821472912) (lf 14161281128) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115691372703) (lf 93465736970282) (lf 106115691372703) (lf 106115691372703)) (lf 16443662515) (lf 1134990677302902808))) (node (node (node (lf 13356032135) (lf 138551351017536) (lf 13356032135) (lf 13356032135)) (node (lf 95119232770189) (lf 122607895429176) (lf 95119232770189) (lf 95119232770189)) (lf 1695945) (lf 3326229)) (node (node (lf 927828394321764486) (lf 1135030259721961512) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 134702322573477) (lf 747674510937079820) (lf 134702322573477) (lf 134702322573477)) (lf 14564368537) (lf 3490145)) (node (node (lf 31337759285257) (lf 122604942639116) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228341803) (lf 828760198708920370) (lf 4228341803) (lf 4228341803)) (lf 1892547) (lf 16912769148)) (node (node (lf 88255274414894044227608610) (lf 1004407181514620964) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115624272032) (lf 7382827056) (lf 106115624272032) (lf 106115624272032)) (lf 134705544077493) (lf 100066161770526)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1032232) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 116009885630506) (lf 31338833174565) (lf 31338833174565)) (lf 98531217785703672605851654) (lf 8389615675)) (node (node (lf 900803498022609028) (lf 138553498501216) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7449600039) (lf 720652915320127496) (lf 7449600039) (lf 7449600039)) (lf 64327135043605) (lf 3211569)) (node (node (lf 10805715081) (lf 9298086860234290741312) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669491) (lf 828740400520232974) (lf 135802102669491) (lf 135802102669491)) (lf 1728715) (lf 3408249)) (node (node (lf 2080595987) (lf 116008007090190) (lf 2080595987) (lf 2080595987)) (node (lf 8389042221) (lf 90166933192740) (lf 8389042221) (lf 8389042221)) (lf 7449944167) (lf 112159850332176))) (node (node (node (lf 1409392645) (lf 112162266251316) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 1099000916034355242) (lf 57727649128457) (lf 57727649128457)) (lf 14564270217) (lf 14093884496544902529118)) (node (node (lf 9887797121270329483268) (lf 7600923336363444011038) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 92487031319405306755432466) (lf 6125057697579801018376) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 974871) (lf 3375425)) (node (node (lf 99516071190675) (lf 122604673695752) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655861) (lf 9002839851673342902292) (lf 3825655861) (lf 3825655861)) (lf 16980386013) (lf 9664225296)) (node (node (lf 8191210140627843104918) (lf 116009618112550) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341815) (lf 828753597881057318) (lf 4228341815) (lf 4228341815)) (lf 68726792233005) (lf 100065759117336))) (node (node (node (lf 1006706695) (lf 109963645616186) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131661) (lf 1004403883919212594) (lf 26941055131661) (lf 26941055131661)) (lf 14832738445) (lf 3293449)) (node (node (lf 43432789811215) (lf 900825483422728232) (lf 43432789811215) (lf 43432789811215)) (node (lf 7852171315) (lf 639588119879991308) (lf 7852171315) (lf 7852171315)) (lf 6510288981) (lf 3375445)) (node (node (lf 3691241495) (lf 1004393985764278284) (lf 3691241495) (lf 3691241495)) (node (lf 3825541145) (lf 801734202898137130) (lf 3825541145) (lf 3825541145)) (lf 193520556818524) (lf 12886237248)) (node (node (lf 1008911880453030032) (lf 14966587502) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 105565935583390) (lf 97863514603568) (lf 105565935583390) (lf 105565935583390)) (lf 8389566549) (lf 7084369463003828371480))) (node (node (node (lf 40133852274697) (lf 116561655005256) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611226252) (lf 122608298033214) (lf 11611226252) (lf 11611226252)) (lf 15101173961) (lf 3490073)) (node (node (lf 26939175854093) (lf 9298113870836938735660) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025301) (lf 828739301008605196) (lf 134702591025301) (lf 134702591025301)) (lf 1007709) (lf 3228003)) (node (node (lf 10330573028832560988168) (lf 122606285078542) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001260109995) (lf 101165808074808) (lf 138001260109995) (lf 138001260109995)) (lf 1990851) (lf 1597566)) (node (node (lf 125906229502117) (lf 122606553235492) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 107759522349124) (lf 1630403) (lf 1630403)) (lf 1103514964915290292) (lf 112160789856286)))) (node (node (node (node (lf 1335429) (lf 105564659515436) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 950360687853895722) (lf 26940786663433) (lf 26940786663433)) (lf 8486430125394151096454) (lf 16980599027)) (node (node (lf 9597722763) (lf 837756396002148382) (lf 9597722763) (lf 9597722763)) (node (lf 4362477609) (lf 630578721870413832) (lf 4362477609) (lf 4362477609)) (lf 134704470204565) (lf 3309875)) (node (node (lf 3422724115) (lf 1135023662786642004) (lf 3422724115) (lf 3422724115)) (node (lf 105015642841255) (lf 78072574181390) (lf 105015642841255) (lf 105015642841255)) (lf 1663131) (lf 3506553)) (node (node (lf 10671579275) (lf 122606285127700) (lf 10671579275) (lf 10671579275)) (node (lf 1423205655862738988) (lf 9002812838871671652388) (lf 1423205655862738988) (lf 1423205655862738988)) (lf 16577781927) (lf 9664708624))) (node (node (node (lf 4630683653) (lf 138550545711156) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 122607894986800) (lf 1400875) (lf 1400875)) (lf 15772262603) (lf 115457101795695841518534718)) (node (node (lf 95117487743109) (lf 864791188308672552) (lf 95117487743109) (lf 95117487743109)) (node (lf 133603213615283) (lf 747672308155727880) (lf 133603213615283) (lf 133603213615283)) (lf 2023641) (lf 3547567)) (node (node (lf 117108257235077) (lf 1004407179635572744) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772715033) (lf 828752502127525924) (lf 31339772715033) (lf 31339772715033)) (lf 1135030266232471756) (lf 107212585287704)) (node (node (lf 88521357598865) (lf 14161281072) (lf 88521357598865) (lf 88521357598865)) (node (lf 8523341883) (lf 882798990016774186) (lf 8523341883) (lf 8523341883)) (lf 8523735143) (lf 112160387203096))) (node (node (node (lf 9597689991) (lf 123157785346106) (lf 9597689991) (lf 9597689991)) (node (lf 3288703013) (lf 122607492775986) (lf 3288703013) (lf 3288703013)) (lf 12322848423038629232654) (lf 3293453)) (node (node (lf 87420906365063) (lf 105561572507688) (lf 87420906365063) (lf 87420906365063)) (node (lf 7852204085) (lf 87970325856268) (lf 7852204085) (lf 7852204085)) (lf 6510288969) (lf 3424599)) (node (node (lf 12282175639) (lf 950360685840629772) (lf 12282175639) (lf 12282175639)) (node (lf 106115288703129) (lf 97867272699952) (lf 106115288703129) (lf 106115288703129)) (lf 942187) (lf 13826023502)) (node (node (lf 417827) (lf 950352990869733412) (lf 417827) (lf 417827)) (node (lf 4362592313) (lf 1098979471933243440) (lf 4362592313) (lf 4362592313)) (lf 68727329169461) (lf 7822284261949826400280))) (node (node (node (lf 79791760605864921497911300) (lf 113263388508236) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228259883) (lf 1098994320306765886) (lf 4228259883) (lf 4228259883)) (lf 1679505) (lf 3490079)) (node (node (lf 1224988445433233416) (lf 9298113875234985246772) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1098979476296319124) (lf 76973062094860) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 679963) (lf 3342697)) (node (node (lf 88520954912905) (lf 950352989393338382) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998013082) (lf 1098982773421408318) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7852597349) (lf 116561319805012)) (node (node (lf 1026919682161262724) (lf 122606686961702) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 46734412128261) (lf 974903) (lf 10604232734)))) (node (node (node (node (lf 1597575) (lf 116559775957036) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 950367284923760682) (lf 57727112241161) (lf 57727112241161)) (lf 57729259970569) (lf 16846250171)) (node (node (lf 11476787339) (lf 1134993975837786142) (lf 11476787339) (lf 11476787339)) (node (lf 35737416605713) (lf 747685508200841224) (lf 35737416605713) (lf 35737416605713)) (lf 9002984002601856041108) (lf 3506487)) (node (node (lf 12013756563) (lf 950340894362599432) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 6567779561946705330196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510321749) (lf 3416479)) (node (node (lf 1302559) (lf 116008409235476) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 90167202086948) (lf 35738356244511) (lf 35738356244511)) (lf 7047028777) (lf 1134986279256391696))) (node (node (node (lf 13221568645) (lf 109963377180726) (lf 13221568645) (lf 13221568645)) (node (lf 129204227498123) (lf 14160822320) (lf 129204227498123) (lf 129204227498123)) (lf 59928551710789) (lf 16913268928)) (node (node (lf 774698310208405636) (lf 1135007169977434152) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8929061901273753084066) (lf 765686710691774472) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1728663) (lf 3424585)) (node (node (lf 954846693886673028) (lf 116007604437000) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953542169) (lf 91270202916902) (lf 35737953542169) (lf 35737953542169)) (lf 778271) (lf 548904)) (node (node (lf 123705863954577) (lf 116010826072120) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823216672799) (lf 7010564482205951082538) (lf 69823216672799) (lf 69823216672799)) (lf 7986896947) (lf 138548666662936))) (node (node (node (lf 10134610055) (lf 112163071557696) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416781) (lf 116010825613368) (lf 59926672416781) (lf 59926672416781)) (lf 999912930287337614) (lf 3178773)) (node (node (lf 711647915559436422) (lf 1135020364117164072) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101716973740197) (lf 738667307924226060) (lf 101716973740197) (lf 101716973740197)) (lf 5973286937) (lf 3375457)) (node (node (lf 12282224791) (lf 950367282910494732) (lf 12282224791) (lf 12282224791)) (node (lf 105565532897432) (lf 10738270256) (lf 105565532897432) (lf 105565532897432)) (lf 1990885) (lf 15033720928)) (node (node (lf 1466531) (lf 950357388916310052) (lf 1466531) (lf 1466531)) (node (lf 106115691389089) (lf 107759119401008) (lf 106115691389089) (lf 106115691389089)) (lf 134706483601589) (lf 9298167903037351002136))) (node (node (node (lf 84122371432581) (lf 13691240524) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288653839) (lf 14160855144) (lf 3288653839) (lf 3288653839)) (lf 1843345) (lf 3227941)) (node (node (lf 79724190736521) (lf 864791192469504054) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638441930803) (lf 882782500026875916) (lf 34638441930803) (lf 34638441930803)) (lf 104576584825608356753915930) (lf 3260781)) (node (node (lf 101715631349897) (lf 950360685974847502) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362559533) (lf 134151156957288) (lf 4362559533) (lf 4362559533)) (lf 7315693637) (lf 86871082516496)) (node (node (lf 88859811120682653817520134) (lf 1004407181648838694) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 125908377215173) (lf 135805928259766) (lf 12482723880))))) (node (node (node (node (node (lf 155653) (lf 14227767336) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 116009617702950) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8412670170696942895236) (lf 1693418338057388088)) (node (node (lf 900799099506311300) (lf 123159530176596) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228210727) (lf 14160871532) (lf 4228210727) (lf 4228210727)) (lf 1990867) (lf 3424553)) (node (node (lf 88520417976457) (lf 864793391492759610) (lf 88520417976457) (lf 88520417976457)) (node (lf 105015777091763) (lf 828750301896310798) (lf 105015777091763) (lf 105015777091763)) (lf 1810587) (lf 3309941)) (node (node (lf 7969822186296669536392) (lf 122605076807694) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362510381) (lf 765702103854563364) (lf 4362510381) (lf 4362510381)) (lf 15369543845) (lf 102264245534736))) (node (node (node (lf 7158066364012550996100) (lf 102266661453876) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 116009886138410) (lf 57727112224777) (lf 57727112224777)) (lf 13490512009) (lf 16980599029)) (node (node (lf 42334217707533) (lf 819742002056183838) (lf 42334217707533) (lf 42334217707533)) (node (lf 92484965266054652776169490) (lf 87970057879560) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 778263) (lf 3309885)) (node (node (lf 10182836929063844724740) (lf 1004393985495842824) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953558581) (lf 81371108605972) (lf 35737953558581) (lf 35737953558581)) (lf 8389369933) (lf 3473791)) (node (node (lf 86441664369572064459407374) (lf 116008409743380) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 855775192826642470) (lf 4362592287) (lf 4362592287)) (lf 15772246187) (lf 10200875032))) (node (node (node (lf 13221666949) (lf 138550679928886) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578863022218) (lf 134154579509296) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 13758980237) (lf 3285391)) (node (node (lf 918828891648401540) (lf 1008908577555300392) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3825639475) (lf 828737105206640648) (lf 3825639475) (lf 3825639475)) (lf 1630359) (lf 3440975)) (node (node (lf 1237015) (lf 116009215295500) (lf 1237015) (lf 1237015)) (node (lf 35737953443865) (lf 91270203408422) (lf 35737953443865) (lf 35737953443865)) (lf 1585320401457348696) (lf 12215148598)) (node (node (lf 1008911880453079192) (lf 14966587496) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 105015911309471) (lf 1098971775352274986) (lf 105015911309471) (lf 105015911309471)) (lf 16846315699) (lf 7822194189957278826520))) (node (node (node (lf 1122313) (lf 12885934144) (lf 1122313) (lf 1122313)) (node (lf 95119165653132) (lf 1098994319904112696) (lf 95119165653132) (lf 95119165653132)) (lf 1843407) (lf 3375385)) (node (node (lf 927828394254614662) (lf 123153758814248) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702322573461) (lf 765688905688498188) (lf 134702322573461) (lf 134702322573461)) (lf 15101272217) (lf 3514795)) (node (node (lf 10330428896601853558792) (lf 1098994316951322636) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3959840811) (lf 855781796473192498) (lf 3959840811) (lf 3959840811)) (lf 1892515) (lf 16912449603)) (node (node (lf 88255274378863047984037892) (lf 116009483436068) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 134148204068912) (lf 565315) (lf 565315)) (lf 1135041812513980628) (lf 102265185058846)))) (node (node (node (node (lf 1106053) (lf 98967589650476) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 122606955397162) (lf 22542605918217) (lf 22542605918217)) (lf 15503794375) (lf 8523833459)) (node (node (lf 1138699) (lf 15033417824) (lf 1138699) (lf 1138699)) (node (lf 7449600015) (lf 6124949611188743929864) (lf 7449600015) (lf 7449600015)) (lf 102762974726248130400632900) (lf 3244337)) (node (node (lf 720655664502898824) (lf 1135012667670364224) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 105015777091751) (lf 855761998687109134) (lf 105015777091751) (lf 105015777091751)) (lf 2056403) (lf 3424633)) (node (node (lf 2080595979) (lf 122605076856846) (lf 2080595979) (lf 2080595979)) (node (lf 1423172670513905708) (lf 90167201628196) (lf 1423172670513905708) (lf 1423172670513905708)) (lf 7047274567) (lf 116557896908816))) (node (node (node (lf 2483134469) (lf 113261777895476) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 116010422517808) (lf 57728185999369) (lf 57728185999369)) (lf 972888033719779464) (lf 14093884496544902398014)) (node (node (lf 95117487743115) (lf 864777998329970718) (lf 95117487743115) (lf 95117487743115)) (node (lf 102816619602099) (lf 738665108900970504) (lf 102816619602099) (lf 102816619602099)) (lf 103367511432038938879508502) (lf 3440961)) (node (node (lf 117108257235091) (lf 950357387037261832) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558569) (lf 747687708834709540) (lf 35737953558569) (lf 35737953558569)) (lf 14832804045) (lf 13087408144)) (node (node (lf 8191210140627843104910) (lf 122606687879206) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 34638576148511) (lf 801734195516145706) (lf 34638576148511) (lf 34638576148511)) (lf 13429788191944845590572) (lf 102264782405656))) (node (node (node (lf 2617319431) (lf 112162668904506) (lf 2617319431) (lf 2617319431)) (node (lf 3020251173) (lf 116010422960178) (lf 3020251173) (lf 3020251173)) (lf 990904631520952460) (lf 3178765)) (node (node (lf 5301739535) (lf 918839882200645672) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412501) (lf 666609713886167052) (lf 64324987412501) (lf 64324987412501)) (lf 5973385289) (lf 3391829)) (node (node (lf 10268893331) (lf 950352989259120652) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719541) (lf 855777398426681386) (lf 106115288719541) (lf 106115288719541)) (lf 193520556818520) (lf 13087801408)) (node (node (lf 303139) (lf 134154579869812) (lf 303139) (lf 303139)) (node (lf 105565935550622) (lf 855785088431358000) (lf 105565935550622) (lf 105565935550622)) (lf 8389566517) (lf 7822239225953552613400))) (node (node (node (lf 40134926016521) (lf 123158724870216) (lf 40134926016521) (lf 40134926016521)) (node (lf 95119165653132) (lf 122608298065982) (lf 95119165653132) (lf 95119165653132)) (lf 1679561) (lf 3359007)) (node (node (lf 26939175854089) (lf 7527136372163099492404) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322458773) (lf 855760899175481356) (lf 134702322458773) (lf 134702322458773)) (lf 761883) (lf 3342691)) (node (node (lf 10330573028832560971784) (lf 1004392886386851854) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 855786745484361882) (lf 104464342908990) (lf 855786745484361882) (lf 855786745484361882)) (lf 1990819) (lf 138546787147816)) (node (node (lf 810742502000967812) (lf 122606553251876) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663171) (lf 7382859880) (lf 1663171) (lf 1663171)) (lf 1135041811574325428) (lf 116558836432926)))) (node (node (node (node (lf 1597573) (lf 109962706092076) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 1004403883382341674) (lf 57727649128487) (lf 57727649128487)) (lf 1646665) (lf 16980599019)) (node (node (lf 10403029131) (lf 864777994169024542) (lf 10403029131) (lf 10403029131)) (node (lf 3288670225) (lf 720654014831771656) (lf 3288670225) (lf 3288670225)) (lf 9003002018649834406084) (lf 3326259)) (node (node (lf 3422740499) (lf 1004379691844468744) (lf 3422740499) (lf 3422740499)) (node (lf 100617327796375) (lf 747685509006147604) (lf 100617327796375) (lf 100617327796375)) (lf 2056347) (lf 3187075)) (node (node (lf 12550660251) (lf 950349691261059092) (lf 12550660251) (lf 12550660251)) (node (lf 1423205656265392172) (lf 828752498369429540) (lf 1423205656265392172) (lf 1423205656265392172)) (lf 15503777959) (lf 711647908646338576))) (node (node (node (lf 9463472261) (lf 12080627764) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532266470469812234) (lf 116011227922480) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 15772278987) (lf 2072801)) (node (node (lf 112709673787525) (lf 927841584031383592) (lf 112709673787525) (lf 112709673787525)) (node (lf 102816619585683) (lf 6789149491433807593480) (lf 102816619585683) (lf 102816619585683)) (lf 1777815) (lf 3227973)) (node (node (lf 117110136316053) (lf 116007604387848) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655849) (lf 855774099891798052) (lf 3825655849) (lf 3825655849)) (lf 794719) (lf 13087522846)) (node (node (lf 106113677910169) (lf 14966587440) (lf 106113677910169) (lf 106113677910169)) (node (lf 69823216705567) (lf 93465468076074) (lf 69823216705567) (lf 69823216705567)) (lf 8523735119) (lf 113259898847256))) (node (node (node (lf 10134560903) (lf 138550948364346) (lf 10134560903) (lf 10134560903)) (node (lf 26941055082509) (lf 1098994319501459506) (lf 26941055082509) (lf 26941055082509)) (lf 12322920488879339945998) (lf 3375377)) (node (node (lf 113810124972175) (lf 1135017065582231592) (lf 113810124972175) (lf 113810124972175)) (node (lf 3557072917) (lf 87970326315020) (lf 3557072917) (lf 3557072917)) (lf 794713) (lf 3490135)) (node (node (lf 10671546515) (lf 1004403881369075724) (lf 10671546515) (lf 10671546515)) (node (lf 105565532897460) (lf 101165807632432) (lf 105565532897460) (lf 105565532897460)) (lf 106994141370981130044981282) (lf 14228414548)) (node (node (lf 1351843) (lf 1004396186398179364) (lf 1351843) (lf 1351843)) (node (lf 4362592305) (lf 882809985133166640) (lf 4362592305) (lf 4362592305)) (lf 112434676543674628493180980) (lf 9298059816646293913624))) (node (node (node (lf 84122371432583) (lf 116561923440716) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288686607) (lf 1099000917376532542) (lf 3288686607) (lf 3288686607)) (lf 1843401) (lf 3522847)) (node (node (lf 1225005488064806924) (lf 9297996782744185028662) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1098977826827436180) (lf 1098955282677366796) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1007691) (lf 3178861)) (node (node (lf 101715631349909) (lf 1004396184921784334) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126002723126591642) (lf 107762877792324) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7047258181) (lf 123158389571680)) (node (node (lf 8412526040113556504708) (lf 950357389050527782) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 97926681079912863791333380) (lf 8523800631) (lf 11543085096)))) (node (node (node (node (lf 1204363) (lf 123156845821996) (lf 1204363) (lf 1204363)) (node (lf 31339370061861) (lf 116009886089258) (lf 31339370061861) (lf 31339370061861)) (lf 12101532535098123534404) (lf 1135045111048913082)) (node (node (lf 11476885643) (lf 86869874638878) (lf 11476885643) (lf 11476885643)) (node (lf 35737416572945) (lf 765699906710355976) (lf 35737416572945) (lf 35737416572945)) (lf 9003002017000365523092) (lf 3522871)) (node (node (lf 7748434236364146507923) (lf 116009215262728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 6789140490831622602772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510321741) (lf 3359103)) (node (node (lf 10551960965571011592206) (lf 122605479002132) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956091) (lf 6567806593440074252326) (lf 69823350956091) (lf 69823350956091)) (lf 13282128667113555558440) (lf 79173293244432))) (node (node (node (lf 10000375941) (lf 112162400469046) (lf 10000375941) (lf 10000375941)) (node (lf 837764100167843978) (lf 14966128688) (lf 837764100167843978) (lf 837764100167843978)) (lf 59928551661581) (lf 3162371)) (node (node (lf 918813498284261508) (lf 100064014286888) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929043885775664726162) (lf 828737101985349640) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1827015) (lf 3457353)) (node (node (lf 954862087250813074) (lf 122604674203656) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362543157) (lf 801732003874881574) (lf 4362543157) (lf 4362543157)) (lf 1843423) (lf 1597480)) (node (node (lf 106113677861009) (lf 122607895838776) (lf 106113677861009) (lf 106113677861009)) (node (lf 8523341855) (lf 828755797172748330) (lf 8523341855) (lf 8523341855)) (lf 8255332403) (lf 10201579544))) (node (node (node (lf 11208351879) (lf 113262583201856) (lf 11208351879) (lf 11208351879)) (node (lf 3020201997) (lf 122607895380024) (lf 3020201997) (lf 3020201997)) (lf 1695949) (lf 3227925)) (node (node (lf 7600770206283894702214) (lf 113258154016808) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716973740181) (lf 738667311682322444) (lf 101716973740181) (lf 101716973740181)) (lf 729113) (lf 3408225)) (node (node (lf 12282159239) (lf 116007872823308) (lf 12282159239) (lf 12282159239)) (node (lf 105565532881048) (lf 10738303024) (lf 105565532881048) (lf 105565532881048)) (lf 1876163) (lf 15033172035)) (node (node (lf 1351717) (lf 950360687451242532) (lf 1351717) (lf 1351717)) (node (lf 12953575609) (lf 107759387836464) (lf 12953575609) (lf 12953575609)) (lf 139104664461525) (lf 10603528222))) (node (node (node (lf 110511187370117) (lf 116562057658446) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449485351) (lf 14966161512) (lf 7449485351) (lf 7449485351)) (lf 1008919579920498832) (lf 3260709)) (node (node (lf 88520417992845) (lf 9298059833138968330294) (lf 88520417992845) (lf 88520417992845)) (node (lf 31339772796967) (lf 76973062553612) (lf 31339772796967) (lf 31339772796967)) (lf 1827037) (lf 3309933)) (node (node (lf 119309428007049) (lf 1004403881503293454) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389140539) (lf 747687701318516772) (lf 8389140539) (lf 8389140539)) (lf 7315693605) (lf 9664004112)) (node (node (lf 127005875298439) (lf 950367284655325222) (lf 127005875298439) (lf 127005875298439)) (lf 117111478853765) (lf 7852597305) (lf 12885426216))))) (node (node (node (node (node (lf 155655) (lf 15033172008) (lf 155655) (lf 155655)) (node (lf 1035927981061849222) (lf 122606687469606) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8412670172895966150788) (lf 1693417238545760312)) (node (node (lf 900803497552822404) (lf 138552693194836) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4228210703) (lf 134154579509356) (lf 4228210703) (lf 4228210703)) (lf 1728659) (lf 3457321)) (node (node (lf 9731940489) (lf 9298113878533520130106) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 855771899660582926) (lf 101717107957927) (lf 101717107957927)) (lf 2056415) (lf 3252619)) (node (node (lf 7969822190145161576584) (lf 116008007073806) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389140533) (lf 828752495148138532) (lf 8389140533) (lf 8389140533)) (lf 134155788124324) (lf 105562780467216))) (node (node (node (lf 1409359877) (lf 105565196386356) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061833) (lf 122606955905066) (lf 31339370061833) (lf 31339370061833)) (lf 13490495625) (lf 16980549853)) (node (node (lf 9887652990688889487364) (lf 7084387480700872769566) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 92487031319406406334308386) (lf 87970057912328) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 974919) (lf 3326269)) (node (node (lf 83418980840614172431630340) (lf 950352988990685192) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813353) (lf 6789203541226405904404) (lf 31339772813353) (lf 31339772813353)) (lf 15101305045) (lf 3506559)) (node (node (lf 105014166282383) (lf 1098994317488193556) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523358271) (lf 91266444820518) (lf 8523358271) (lf 8523358271)) (lf 137454725709994) (lf 94568200896536))) (node (node (node (lf 13221798021) (lf 12214845494) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 134155384815664) (lf 1417261) (lf 1417261)) (lf 14832738501) (lf 3318163)) (node (node (lf 1171471) (lf 1135009369000722472) (lf 1171471) (lf 1171471)) (node (lf 3557187621) (lf 1098953083654569992) (lf 3557187621) (lf 3557187621)) (lf 2023575) (lf 3457359)) (node (node (lf 2080579607) (lf 122606285062156) (lf 2080579607) (lf 2080579607)) (node (lf 4362543145) (lf 1098969579281874982) (lf 4362543145) (lf 4362543145)) (lf 1585320401457348696) (lf 13087719478)) (node (node (lf 1008911880453079184) (lf 14161281132) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 864796144299327646) (lf 828760191729549360) (lf 864796144299327646) (lf 864796144299327646)) (lf 9224480056519836713138) (lf 8264916047727113371672))) (node (node (node (lf 13745036271623) (lf 112163608428616) (lf 13745036271623) (lf 13745036271623)) (node (lf 11611226276) (lf 1004410481794383934) (lf 11611226276) (lf 11611226276)) (lf 15101190289) (lf 3408153)) (node (node (lf 1187857) (lf 138546921832488) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 765688909715030028) (lf 101716973625493) (lf 101716973625493)) (lf 14564270233) (lf 3539297)) (node (node (lf 10330573028832560988180) (lf 1099000914021089292) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015911276715) (lf 97867273142322) (lf 105015911276715) (lf 105015911276715)) (lf 1990891) (lf 16913031292)) (node (node (lf 88255274414894044026257412) (lf 122606553202724) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 134148204101680) (lf 581699) (lf 581699)) (lf 1135041812513980596) (lf 105563719991326)))) (node (node (node (node (lf 1138821) (lf 100067101294636) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 950357389318963242) (lf 57727112241189) (lf 57727112241189)) (lf 13490512007) (lf 8523833451)) (node (node (lf 1006739467) (lf 16912466044) (lf 1006739467) (lf 1006739467)) (node (lf 3288703017) (lf 630578717843881992) (lf 3288703017) (lf 3288703017)) (lf 102762089264516544363790356) (lf 3162419)) (node (node (lf 1204243) (lf 8265096218100487585864) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 828740403741523982) (lf 101717107859607) (lf 101717107859607)) (lf 1728667) (lf 3449251)) (node (node (lf 3959676955) (lf 1098994317085540366) (lf 3959676955) (lf 3959676955)) (node (lf 11658900736126495391788) (lf 1098968476816900132) (lf 11658900736126495391788) (lf 11658900736126495391788)) (lf 7047274535) (lf 123154966773776))) (node (node (node (lf 4630618117) (lf 116560312827956) (lf 4630618117) (lf 4630618117)) (node (lf 89462576903014139050622984) (lf 122607492284464) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5302231115) (lf 14093884496544365527102)) (node (node (lf 112709673787531) (lf 864790088797028392) (lf 112709673787531) (lf 112709673787531)) (node (lf 133602945179827) (lf 738665112659066888) (lf 133602945179827) (lf 133602945179827)) (lf 1777875) (lf 3506497)) (node (node (lf 117110136283283) (lf 950360685572194312) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558553) (lf 90170691289124) (lf 35737953558553) (lf 35737953558553)) (lf 16980353237) (lf 13087473688)) (node (node (lf 8191210140627843072142) (lf 116009886548010) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823216705591) (lf 828755793683021866) (lf 69823216705591) (lf 69823216705591)) (lf 13429720636300764741676) (lf 105563317338136))) (node (node (node (lf 4764803079) (lf 113262180548666) (lf 4764803079) (lf 4764803079)) (node (lf 3020251149) (lf 122607492726834) (lf 3020251149) (lf 3020251149)) (lf 1695823) (lf 3244301)) (node (node (lf 5301854223) (lf 954868679756480552) (lf 5301854223) (lf 5301854223)) (node (lf 3825639461) (lf 666609717912698892) (lf 3825639461) (lf 3825639461)) (lf 729173) (lf 3473749)) (node (node (lf 10671562903) (lf 116007872364556) (lf 10671562903) (lf 10671562903)) (node (lf 101717107974297) (lf 93469226631210) (lf 101717107974297) (lf 101717107974297)) (lf 1843361) (lf 13423370312)) (node (node (lf 319523) (lf 950350791846445092) (lf 319523) (lf 319523)) (node (lf 105015844192414) (lf 101162049536048) (lf 105015844192414) (lf 105015844192414)) (lf 7852564565) (lf 819738703521300504))) (node (node (node (lf 40134926082057) (lf 138551887888456) (lf 40134926082057) (lf 40134926082057)) (node (lf 11611177100) (lf 116011228315710) (lf 11611177100) (lf 11611177100)) (lf 13758963857) (lf 3440927)) (node (node (lf 26939175837705) (lf 7600923348458071916596) (lf 26939175837705) (lf 26939175837705)) (node (lf 828761849185206420) (lf 882782497342357516) (lf 828761849185206420) (lf 828761849185206420)) (lf 680011) (lf 3211625)) (node (node (lf 84122774184073) (lf 950350790370050062) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004372998078634) (lf 104464342941758) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 8929278100447367282850) (lf 107214598553654)) (node (node (lf 1026919682631049378) (lf 950352991003951142) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1613893) (lf 2023543) (lf 123155906297886)))) (node (node (node (node (lf 1138823) (lf 112161729380396) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 950363986388828202) (lf 31338833174537) (lf 31338833174537)) (lf 57729259987013) (lf 16980598971)) (node (node (lf 11476770955) (lf 927828389891735582) (lf 11476770955) (lf 11476770955)) (node (lf 4362477585) (lf 666607518621007880) (lf 4362477585) (lf 4362477585)) (lf 8117540287063797563540) (lf 3359031)) (node (node (lf 10134659219) (lf 950337595827666952) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 87970862727188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9224371956932425629850) (lf 3219847)) (node (node (lf 12550627475) (lf 950350790772703252) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 9002839860469435924516) (lf 1564735) (lf 1564735)) (lf 135255433986214) (lf 819734300642836496))) (node (node (node (lf 10000343173) (lf 102266795671606) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431499) (lf 122608297689136) (lf 102815948431499) (lf 102815948431499)) (lf 8634004080183119200394) (lf 2072769)) (node (node (lf 112711552868493) (lf 954863182198259752) (lf 112711552868493) (lf 112711552868493)) (node (lf 133603213631667) (lf 747672311913824264) (lf 133603213631667) (lf 133603213631667)) (lf 1728711) (lf 3260741)) (node (node (lf 117110136283269) (lf 122604674154504) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655833) (lf 90170691747876) (lf 3825655833) (lf 3825655833)) (lf 778319) (lf 327715)) (node (node (lf 123705863954585) (lf 116010423418930) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228309023) (lf 93465736511530) (lf 4228309023) (lf 4228309023)) (lf 1990771) (lf 116558433779736))) (node (node (node (lf 11208302727) (lf 12483280954) (lf 11208302727) (lf 11208302727)) (node (lf 3288702989) (lf 1004407182856798264) (lf 3288702989) (lf 3288702989)) (lf 12322920488879339913230) (lf 3457297)) (node (node (lf 113810124955787) (lf 1135019264605519912) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852171301) (lf 87970326347788) (lf 7852171301) (lf 7852171301)) (lf 6510288921) (lf 3391835)) (node (node (lf 12282159251) (lf 950363984375562252) (lf 12282159251) (lf 12282159251)) (node (lf 864792845495992472) (lf 104464342564912) (lf 864792845495992472) (lf 864792845495992472)) (lf 1892581) (lf 14228676692)) (node (node (lf 1368227) (lf 116009482977316) (lf 1368227) (lf 1368227)) (node (lf 4362543153) (lf 104460852903984) (lf 4362543153) (lf 4362543153)) (lf 139104664576213) (lf 8265096191712208519192))) (node (node (node (lf 110510650499207) (lf 123158993305676) (lf 110510650499207) (lf 110510650499207)) (node (lf 7449485355) (lf 116011630919748) (lf 7449485355) (lf 7449485355)) (lf 15101141137) (lf 3178789)) (node (node (lf 1225005488064806920) (lf 837769594705231926) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1098979476296204436) (lf 828739304498331660) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 614427) (lf 3195245)) (node (node (lf 101715094446217) (lf 122605076348942) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227823600260169882) (lf 10738303080) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7047258149) (lf 138551552360572)) (node (node (lf 3691323431) (lf 1004400584578973734) (lf 3691323431) (lf 3691323431)) (lf 97926681115943859833552900) (lf 16577880247) (lf 12080021544)))) (node (node (node (node (lf 1335435) (lf 138550008840236) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 122606955855914) (lf 26940786647049) (lf 26940786647049)) (lf 12101532535098123534344) (lf 2072701)) (node (node (lf 13624500363) (lf 6863008537417445982238) (lf 13624500363) (lf 13624500363)) (node (lf 11215908654132547092496) (lf 87970057420808) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 729159) (lf 3178813)) (node (node (lf 1220629) (lf 950349690455752712) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 9002749779680795328532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389402717) (lf 3383707)) (node (node (lf 10551960982613777399830) (lf 950357387842568212) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592311) (lf 7010528451209908797478) (lf 4362592311) (lf 4362592311)) (lf 7449976939) (lf 9297978747454954586128))) (node (node (node (lf 11074117765) (lf 113261912113206) (lf 11074117765) (lf 11074117765)) (node (lf 1053944578930204834) (lf 14160855088) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12249124504285601153092) (lf 3187075)) (node (node (lf 7527046280383705464964) (lf 864793387331960872) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8929061900174174208146) (lf 74773770403848) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 2023647) (lf 3391821)) (node (node (lf 7822230218758660702340) (lf 1098994316682887176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638497305) (lf 828753601639153702) (lf 31339638497305) (lf 31339638497305)) (lf 1827023) (lf 11544059948)) (node (node (lf 123705863905425) (lf 122608298491966) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691405495) (lf 855777394937020458) (lf 106115691405495) (lf 106115691405495)) (lf 16577896691) (lf 819738698689347608))) (node (node (node (lf 13355835527) (lf 116561118134336) (lf 13355835527) (lf 13355835527)) (node (lf 7315234853) (lf 116010825646136) (lf 7315234853) (lf 7315234853)) (lf 13893214353) (lf 3277077)) (node (node (lf 927820697673220230) (lf 1135023662652096552) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134702591025331) (lf 738667311950757900) (lf 134702591025331) (lf 134702591025331)) (lf 15101272277) (lf 3440993)) (node (node (lf 1253401) (lf 116007872856076) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 10738319408) (lf 1531963) (lf 1531963)) (lf 1925351) (lf 15033983072)) (node (node (lf 29140078370853) (lf 1004403882979688484) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575585) (lf 107759522054192) (lf 12953575585) (lf 12953575585)) (lf 139104664461493) (lf 94568603549726))) (node (node (node (lf 110511187435657) (lf 123159127523406) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228259855) (lf 14160871528) (lf 4228259855) (lf 4228259855)) (lf 696403) (lf 3309861)) (node (node (lf 88520417992841) (lf 9298086854736732602422) (lf 88520417992841) (lf 88520417992841)) (node (lf 93696104730989123407855638) (lf 76973196771340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1810643) (lf 3342701)) (node (node (lf 6789122479188201341064) (lf 950363984509779982) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959857197) (lf 6789149506826970382372) (lf 3959857197) (lf 3959857197)) (lf 7852564549) (lf 94567664025616)) (node (node (lf 100066766635142) (lf 116009617653798) (lf 100066766635142) (lf 100066766635142)) (lf 117111747289221) (lf 1693418338862825560) (lf 13422362664))))) (node (node (node (node (node (lf 155659) (lf 16912449576) (lf 155659) (lf 155659)) (node (lf 26940786663461) (lf 1098994318696153126) (lf 26940786663461) (lf 26940786663461)) (lf 5302198343) (lf 8523849851)) (node (node (lf 900803498022609030) (lf 14228111444) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7449436175) (lf 134154579509358) (lf 7449436175) (lf 7449436175)) (lf 1744981) (lf 3162411)) (node (node (lf 10805715085) (lf 9298077853035035983936) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 87970460532750) (lf 101717107957911) (lf 101717107957911)) (lf 1826971) (lf 3375481)) (node (node (lf 7969822190145161560200) (lf 122605076840462) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8389140525) (lf 882795691481890852) (lf 8389140525) (lf 8389140525)) (lf 1892455) (lf 109960827043856))) (node (node (node (lf 2483101701) (lf 109963242962996) (lf 2483101701) (lf 2483101701)) (node (lf 57728186064937) (lf 1098994318964588586) (lf 57728186064937) (lf 57728186064937)) (lf 119310502109321) (lf 139105000128732)) (node (node (lf 9887797121270329483274) (lf 837756400565698590) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 92487031301390908245950482) (lf 1098966279136378888) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 581655) (lf 3350935)) (node (node (lf 10182981059645083369476) (lf 1004396184519131144) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772813337) (lf 9002812830075578630164) (lf 31339772813337) (lf 31339772813337)) (lf 15101305037) (lf 3539327)) (node (node (lf 8191075032088930599054) (lf 122606553661476) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823350956063) (lf 7010564480006927826982) (lf 69823350956063) (lf 69823350956063)) (lf 68726792429645) (lf 98966247473176))) (node (node (node (lf 7231862348606289805445) (lf 105565599039546) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288703019) (lf 950360688390766642) (lf 3288703019) (lf 3288703019)) (lf 13758931085) (lf 3350935)) (node (node (lf 2080514063) (lf 102263037575208) (lf 2080514063) (lf 2080514063)) (node (lf 3557187605) (lf 720654015100207116) (lf 3557187605) (lf 3557187605)) (lf 9076798002143725928598) (lf 3539279)) (node (node (lf 3691192343) (lf 1004392886252634124) (lf 3691192343) (lf 3691192343)) (node (lf 4362543129) (lf 93469226172458) (lf 4362543129) (lf 4362543129)) (lf 1585320401457348696) (lf 13087752250)) (node (node (lf 8265006124671624741008) (lf 14966587500) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105565935583414) (lf 855781789896425520) (lf 105565935583414) (lf 105565935583414)) (lf 2007157) (lf 7084360455804573614104))) (node (node (node (lf 22541666230281) (lf 113263120072776) (lf 22541666230281) (lf 22541666230281)) (node (lf 95119165653132) (lf 116011228266558) (lf 95119165653132) (lf 95119165653132)) (lf 1695889) (lf 3424537)) (node (node (lf 9346855575561) (lf 8265096202707324796972) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 801717702841729036) (lf 134702591025317) (lf 134702591025317)) (lf 761931) (lf 3162467)) (node (node (lf 84628054252196339615170568) (lf 950340894765252622) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 102816351084699) (lf 101165808025656) (lf 102816351084699) (lf 102816351084699)) (lf 1925315) (lf 1335422)) (node (node (lf 99517413499013) (lf 116009483468836) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 9002839868166017318962) (lf 1614019) (lf 1614019)) (lf 1135041812513849524) (lf 109961766567966)))) (node (node (node (node (lf 1204357) (lf 102266124582956) (lf 1204357) (lf 1204357)) (node (lf 31339370061863) (lf 1004400584847409194) (lf 31339370061863) (lf 31339370061863)) (lf 15503777927) (lf 8523833403)) (node (node (lf 2885787659) (lf 819741997224230942) (lf 2885787659) (lf 2885787659)) (node (lf 3288702993) (lf 630578721601978376) (lf 3288702993) (lf 3288702993)) (lf 102762974726248130400632852) (lf 3227955)) (node (node (lf 1812111379) (lf 9298167936022699835476) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 882783599270068238) (lf 135802102669479) (lf 135802102669479)) (lf 2056395) (lf 3473785)) (node (node (lf 10671579283) (lf 116009215361044) (lf 10671579283) (lf 10671579283)) (node (lf 1423205656265441324) (lf 6789203550022498926628) (lf 1423205656265441324) (lf 1423205656265441324)) (lf 7449927719) (lf 138548129792016))) (node (node (node (lf 2483200005) (lf 123157382692916) (lf 2483200005) (lf 2483200005)) (node (lf 89464347826477860678582280) (lf 116010825220144) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13893214411) (lf 14093884494345342271550)) (node (node (lf 112711552835723) (lf 900818886352863272) (lf 112711552835723) (lf 112711552835723)) (node (lf 102816485367955) (lf 738665112927502344) (lf 102816485367955) (lf 102816485367955)) (lf 1827033) (lf 3522881)) (node (node (lf 99516071190661) (lf 1004403881100640264) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543159) (lf 801730904363253796) (lf 4362543159) (lf 4362543159)) (lf 16980353229) (lf 900827138058944536)) (node (node (lf 8191210140077751713934) (lf 122606956314666) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341791) (lf 855777391849898026) (lf 4228341791) (lf 4228341791)) (lf 13429788191944442740780) (lf 109961363914776))) (node (node (node (lf 4764852231) (lf 116560715481146) (lf 4764852231) (lf 4764852231)) (node (lf 7315234859) (lf 116010423009330) (lf 7315234859) (lf 7315234859)) (lf 12322920488879339946054) (lf 3260685)) (node (node (lf 87420906365067) (lf 1135012667535654952) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825639445) (lf 747685508469276684) (lf 3825639445) (lf 3825639445)) (lf 5973385241) (lf 3359063)) (node (node (lf 10268893319) (lf 122604942131212) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719513) (lf 93469226663978) (lf 106115288719513) (lf 106115288719513)) (lf 942183) (lf 13691805772)) (node (node (lf 352291) (lf 1004393987374891044) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 101162317971504) (lf 1581121) (lf 1581121)) (lf 7852433461) (lf 7822257240352062128152))) (node (node (node (lf 79790579942186610048679940) (lf 13422805064) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288686631) (lf 122608298082366) (lf 3288686631) (lf 3288686631)) (lf 1843405) (lf 3473695)) (node (node (lf 10035244958226898321416) (lf 7822284277342989189172) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1098979476296319140) (lf 76972793659404) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1007699) (lf 3309929)) (node (node (lf 101715094462601) (lf 1004393985898496014) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004372998078618) (lf 104464342958142) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7315726437) (lf 954875284275494988)) (node (node (lf 1026915284114751620) (lf 1004396186532397094) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 46734412161093) (lf 1040503) (lf 138549069316126)))) (node (node (node (node (lf 1204359) (lf 113261241024556) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 1004407181917274154) (lf 57728185999399) (lf 57728185999399)) (lf 57729259986953) (lf 16846315707)) (node (node (lf 13624254603) (lf 1008893184392364062) (lf 13624254603) (lf 13624254603)) (node (lf 26941055115281) (lf 738678308946083848) (lf 26941055115281) (lf 26941055115281)) (lf 9003002018649834406036) (lf 3424567)) (node (node (lf 12013707411) (lf 1004380791356112904) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 87970863185940) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810525) (lf 3391869)) (node (node (lf 12550627467) (lf 950352989795991572) (lf 12550627467) (lf 12550627467)) (node (lf 4362592315) (lf 882795694166409252) (lf 4362592315) (lf 4362592315)) (lf 7047274537) (lf 837748699420753936))) (node (node (node (lf 11074084997) (lf 105565330604086) (lf 11074084997) (lf 11074084997)) (node (lf 129205167038635) (lf 116011630624816) (lf 129205167038635) (lf 129205167038635)) (lf 1679437) (lf 1843393)) (node (node (lf 112711552835717) (lf 1008906378532012072) (lf 112711552835717) (lf 112711552835717)) (node (lf 6863008549520194945170) (lf 765686706665242632) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 2023635) (lf 3293511)) (node (node (lf 810731505810817156) (lf 116007604420616) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953542185) (lf 90170691780644) (lf 35737953542185) (lf 35737953542185)) (lf 1040479) (lf 1335336)) (node (node (lf 106113677910161) (lf 122607493185586) (lf 106113677910161) (lf 106113677910161)) (node (lf 8523341879) (lf 1098971775351783466) (lf 8523341879) (lf 8523341879)) (lf 7852679219) (lf 123155503644696))) (node (node (node (lf 13355786375) (lf 109964048269376) (lf 13355786375) (lf 13355786375)) (node (lf 7315267629) (lf 950367285863284792) (lf 7315267629) (lf 7315267629)) (lf 100949364644899552838074382) (lf 3522833)) (node (node (lf 113810124955783) (lf 1008919572671741992) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852171285) (lf 6272631652368769122316) (lf 7852171285) (lf 7852171285)) (lf 729161) (lf 3318163)) (node (node (lf 10671546503) (lf 1004407179904008204) (lf 10671546503) (lf 10671546503)) (node (lf 101717040857240) (lf 107762877497392) (lf 101717040857240) (lf 101717040857240)) (lf 1925349) (lf 15033172003)) (node (node (lf 1400995) (lf 122606552743972) (lf 1400995) (lf 1400995)) (node (lf 1441187619047669808) (lf 104460987121712) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 139104664576181) (lf 954846692342661144))) (node (node (node (lf 110511187370119) (lf 138552156323916) (lf 110511187370119) (lf 110511187370119)) (node (lf 4228259879) (lf 1098994320709419076) (lf 4228259879) (lf 4228259879)) (lf 1646737) (lf 3195173)) (node (node (lf 1225005488064790536) (lf 7822284278442500816950) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 1499191) (lf 855760902262603788) (lf 1499191) (lf 1499191)) (lf 1007643) (lf 3244397)) (node (node (lf 119307280490633) (lf 950357387439915022) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362559541) (lf 10738319464) (lf 4362559541) (lf 4362559541)) (lf 7852630117) (lf 83572547584016)) (node (node (lf 6912663591) (lf 1004403883113906214) (lf 6912663591) (lf 6912663591)) (lf 117111747322053) (lf 16577781943) (lf 12214255656)))) (node (node (node (node (lf 1597579) (lf 11543756844) (lf 1597579) (lf 1597579)) (node (lf 57727649128485) (lf 116009886122026) (lf 57727649128485) (lf 57727649128485)) (lf 12101532535098123517960) (lf 8389566573)) (node (node (lf 7453250302387237781643) (lf 8264961087021922041886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 801728703729385480) (lf 1466419) (lf 1466419)) (lf 974937) (lf 3244349)) (node (node (lf 46730922074117) (lf 1004392885984198664) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653868811560468630) (lf 801722100888240148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6241820749) (lf 3408255)) (node (node (lf 10551960982613777399822) (lf 1004407180440879124) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356211743) (lf 801731996492890150) (lf 35738356211743) (lf 35738356211743)) (lf 7315742763) (lf 1134986279391297552))) (node (node (node (lf 13221601413) (lf 116560447045686) (lf 13221601413) (lf 13221601413)) (node (lf 1053936882281627786) (lf 14966161456) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 12249124504285601153036) (lf 3252619)) (node (node (lf 918828891648401546) (lf 927843783054671912) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8929061901273685835922) (lf 74774038839304) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1826967) (lf 3457357)) (node (node (lf 954862087049461892) (lf 1004380791624548364) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825639465) (lf 882796797167697958) (lf 3825639465) (lf 3825639465)) (lf 1826975) (lf 13087637548)) (node (node (lf 123708011454617) (lf 116011631378500) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691405471) (lf 882798992701292586) (lf 106115691405471) (lf 106115691405471)) (lf 16846332147) (lf 864774695634141208))) (node (node (node (lf 11208417415) (lf 123158187999296) (lf 11208417415) (lf 11208417415)) (node (lf 7315234829) (lf 116010825662520) (lf 7315234829) (lf 7315234829)) (lf 15101190345) (lf 3293461)) (node (node (lf 927828394321764490) (lf 116556688949288) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 99517816152213) (lf 747674507178983436) (lf 99517816152213) (lf 99517816152213)) (lf 14564368585) (lf 3473761)) (node (node (lf 31337759301653) (lf 122604942622732) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228341811) (lf 134151156957232) (lf 4228341811) (lf 4228341811)) (lf 1990887) (lf 16912449571)) (node (node (lf 88253503491431971867082756) (lf 950363985986175012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953526433) (lf 7248609328) (lf 12953526433) (lf 12953526433)) (lf 139104664330421) (lf 98966650126366))) (node (node (node (lf 684626317392527492) (lf 138552290541646) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449600049) (lf 14966177896) (lf 7449600049) (lf 7449600049)) (lf 1745107) (lf 3326245)) (node (node (lf 9731956873) (lf 1135007170112225334) (lf 9731956873) (lf 9731956873)) (node (lf 93696104703966975552176150) (lf 1098955282677858316) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1810635) (lf 3285391)) (node (node (lf 7969714099905612644488) (lf 1004407180038225934) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8389091381) (lf 747687705076613156) (lf 8389091381) (lf 8389091381)) (lf 16443547845) (lf 98965710602256)) (node (node (lf 126456052375714) (lf 122606687420454) (lf 126456052375714) (lf 126456052375714)) (lf 7822338331541218279556) (lf 1693418338862825528) (lf 13690830888))))))
set_option maxRecDepth 524288 in
private def p22131 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6d46324cc9869a04cc6644d138a7205140ce4d1198ce0f5a687c11d1929343608e81809a17184c308856c9a13140c28986268d731c3435c4d079946058a67cccf902d134161ce83d68e3b180c383871b8e3a14dc38d862a8d1f1c143474d0398d6180a680c60f0a6e0eb42f9862a98e3134c30783b318e133fe1998cfd8be2180a67dc59900d60fbc20f4ca789c2329a261c60f0a6e130a059c0b30045123623e848c8ccb173c3324cbf8a7232fa335c53907ae1aa4355871d0e1a19ac385819d19f312a43014cf7868a0f5a66ec179157913161d385ef068a14e40a284db19ba1312339c5390ce5329e2ef8ca699eb05140b2449788fe14b424b4cf38dc21b8c356834519c133c6033816899df0aac1774bf38a720ee45f946b188fa047424746578d62195a360c71d0d8133b630a8c8a99d700cc05c416b8786322a0b1c16b0942058a674c3b719b5339e34a86a899cb128424f830087ef11fc1fb4c6188fe3182671c59909ae01ac203841c89270fe42494c4388fe14b42ef8c4299c30a441d283d699bf1a5436c4ca788fe14b46534c05974a08ac6024cd9868a336266ec71d0d521c1c33183d70c0608a40b44cdb83ea0c0266cc29107ad335e297862699ab11fc6534cd387662ffe29b8bfe862f136c18b4cd1997a1802667c53f02b2064c0d744c3876218aa260c4c309820c62666c52d0c4d332e2698bf50b9e31b22a3c5330a3a181c2a344c58cd61c6c0ce84f70c550c5e0b28c5b0c010c5618a84c5062d2ffe5ff819c99930544663c4e1030133161a583e099871404281836e998311f42e4848e98f314fc63c4cbf833a31a663483d6981b01f46064cbd98121c2265dc07900e6008a65cc33b196f173c3004c63869e06140c0803518c51a5638e86949893312434a4cb599021c1a367c71d0d9e12aa639cc7307ad32ce27b8c7a892f138424b46af8d621aba658c29507ad32be39186c58e021b12656c06902d1327e29c83b9193d32ae2e5860097f717c41948bfa995314cc2f8860f075a151e3158c830a8d329e0998496994b181c63d4c878a7e3292631c53f0782318c02881ac98c714fc1e08c8718c6063c0114c9f8c0e327c5f9454589a21512652c3bf17f9323e35486ad0e3a1b8c33586e1191e067262cc47f18b119ce2a181450dca067435886728d2f1c3434b4ca38dba3286386866698ef183c63b8c9f86da31ea64ec6a90d5a1c74371866b0dc20674275854699370b2438e869505f9319e633871a991332243354c998a66151264bc47f0a56125a64ac47f092d0fde1fb849298ef052463b4c9388fe124a044c6e30dc1021e043800b0111324629c80c70341323e2508546991b0aac1b54c8b85560dba193c32705f931c629b8c7099131c7436c4c878a7e0f040ac81a898e3151c36c871d0cd61c6c6384c858322033c0d34665899e11f4332469b8d621a6a639c6e10dc61ab2365cc730d95320e36c8c818e3a1c6a63fc2ab063131f629b85f3074218aa63dc5370be60ee43154c79878605645fe47178e321c5a63bc539073206340ce4c7588fa13242478c0b17e931ce38c871e8ccb123c0b286cb0e321992638c19d095218aa637c151030119c6371867098db1804635c6e10dc61c42634c66b18cf1c743544c65829a2ff2631c1910351318629583f70929317e1a384db02d1164e2c98591098d080e0ea85930405317601d80c098b71c44334c6e30cd1030e04a80b8817f02fc00680c2878b07641e246a18dfe1a821e2c11705c6309a0d2c1a50789316629284968cf319e438286f70b55315e04c823e98ab0f8c21d83f498a7076416e85c10575314608b803b026d313e2ce85aa989b023407480a49897137c263468d8086124409f420380c2080a31ec68d0c7a1a741c54197832e06540114c498e3a1c1a31dc63b0011311e2d08514988b0f8c2be848907e9310e26f84968e071c4c34646f38ba6049c322c6450e051b9e2ce85890b56154e2a986f30e261b9a359c38d18861a32202c3e70809190e37c86430d420e4a31fc6b30c7e1bdc2d74c438e261a72620c437017530fe02d82008dfb07f40ff80150aba090a323c6470df91a063898680987b074c022858303e11bae2a986470dd530ee2b6802303f615b401185f702b60c7261cc01b046a0af261bc1d30b0217040f9800f057530d6005800d0402157411f4c3382220a8a618c3e7008a160c200465f87ce01142c184028c8b191432f46878e261a1a617c4b3063930b637d86518dae1942615c64d18531c143594c278b820af2612c1d3008a160c0f74c238dee30863828678983f15ec01781e48dd318fc374855281c31c7433540df81be00540704c1d8b820b842f447bd868a0cbc1a387bc8f930ccc1a487c8983717bc3018c1987ae1c2c38686aa982f1c3c35dc7010d752ab61098207155925564aa8957098d30562d0823e9827186430b856c982306440114c0f89ca060a606c4e50309302e36d8c098e321b2a251c4a9094618aa603c6150c4d30165588abb042e2af2601c66b0e3a198a600c539031a183c0cf8bff8c560db633886e30e49061e2d1851482fb061c259817c86d70db4289836a97fb064c0d44bfb85420bf25fcc4db066a18025fbc39f17e52fd629984c90a32151a5f9c1490339150e26a854297e3024c04b851497df045c15d41e38396078a5f6c03b0175) (q (ReplayFast.packedGroup 6 0x36f66d38c989b7714fc1e64db9828e05926dbc5ef1b5535a62e7851f1ad136d62e58d1f8c0e347c3154d8d9b1a18023e6c5ef0be21f326d9c36f182a0daa6d8c00d047d239e04a88e69b5f13ac2748bfe9b5b08dc2b6469b8d361c9a6d5c4cd0b9214846b44da9828e0c5a5fdc3ad17f52b1e5fc8cb51a012a4e5638a9301da2c0268dc3bd1a3532460a48c909b4f1c6c36c416386920506033816282770504007813a9b4b17243004da3818e1bfa6d0c03d017133c604c802299670ec42a347c387821bb2078c8110c6e204431a80f08a670d24678448f99661b6220ac6950cc5057e1f5851481e31f0c3d288191036207423e85190a66207c3038bf50db21b6c36e86e518121c5c35e86570b9234e42f7848f0c4218042fe815f02c21b3c20a881308c211ac23b8817102a1df421d80f09adb172c6b64d9f8b02178a647cc8f18d731ac5fa4d9d8a3232626cdc1450c0e17bc6a54cf98be633e2648c3b51921366628a83711b2f168c04e823e98ff12cc25883bd18fd36561d7819e97e71a6434b86710e422fca676c19319d9364e01e81f29b2317bc30048e78aae08fa3e2cc6b17f11f0e3e287c309aa239a3e2c4cf09921f1260fc067183d34860a48d209b0b0c846c24d8f8abe17926c6c7111b17022464c4d89812202e26c3c3290c01361603181849b07321438a443f89e610fa6c0c03f07fd35fe2038c38891b146426483ef091935f62cc8cfe9af7032c2284d659aca189a6bcc2b50b8934be2f98d2e9aef160c2024d758d8a1b7a6b9c14d030935c61d5818d1a5135be1f685c7192535b61a086009ad7143c3134d6999a2123a6a7cd4f0e45066e650819a9acf148409085d1091d3596287844a9ac715340e440f1819603c2690c18d1a41020602880809ac3005c09b4d5f8c0e34f26aecd0b0a291ac62e386b09ab70d040b28d59895218026abc03b017135563608c811aa90ab62fa82ad0b8935562278d5389e618a26a8c4f70c5532ce0708c8117e732cc5f946ed83260aac667836f06d6186462b46d18da21bb26a7c6c508a5353630385ef0c51352e06383bb03420db43154d49832606ba361c55f0bc5066e33686c3033534f61dc8d3d18f5351e3078d458bde18aa687c5c71a1d33f619a8cfc9a870fbc69c4d41828e0cd40b44d3f880e114229ac03907fd056e0ad85349a7b1c9433881a09a77181c3104d398a321724605cbf51816122a69bcc83193134d622a8caf0c5912362468c090db63262699c153004534c62f78d2f8c0e18aa696c1a703260f1a65ec57f080117ae65e848a8bcf17ac2ac85e69a43183c1d58bfe99f710b42284ce98a32172464c8c0b091d32ee26f8c9498e331c42fe4c9d8c761962647c5c917f131d6022858303e531c6252841a98ab038436c82a8989f136c1544c39885a113a61ac2ab062930ce0218400983f0cc46904c01806a00e424a4aad80ae131a3e4c5c7023a126238cc041093114d60aa8022833714d40cd471589c232ea389c53319391c362998c8e8e17063463844cb899633ea382c5f319d11c0628c8c748dff0ecc60045458a66151237ec1d70df91bd62b78c4e8de315e462a46e3868a1f2236bc21115591b5600e8c388da70744619454b83ae30d20e5c1cb183d067e29c819e855314cc2a542a783a20a9a152c1d105490a8e0e882a88467074415141cf839e08ca1f9c3e307e50fd61f183f483c3072c0f041e583960792228c53508a1123e23e848e891711f424545498a661522315c5370c55068e29c81a2834314e40d0462d8a6e18b2314c5370c5118c629b863088af14d422b44558a6a1152227c535089d114e29a845283bf072c0ef46418dc6190232dc7050cb519de38a86768da31c5437a46bf8e021afa32ac7010ca91a16380868489571c3425546838e1a1a0a35ec70d0e1513e638c84f88d6f1c6435e46a78d4e1bc2204c6d70811192636b86488cbb1bfc32e463b8e2618ea27cc6d509f112ae36884aa8c831b4c25544098d6e1022004c641001134ae2f78cd38c1e063466941f9839a07e2694c149033b14e40ce4d2780360af21fbc4df0a560fda317c5370c5d2fe62f88bf897ef14e45fb44938a5a124a632c53f18c931160188c4498af075c62b4c3f83aa30fa60ec5811839309e0ec8c26986f0b8461b4c1583ae30520f9c1d303e507c60e981f088070f9c20145c58906171208dc485023507b60e981ec83df074c0f741eb83a607aa102c1d5040908ee0eb823a8403075410041ff83aa07fa0fec1d503f9126e23f849a892b11fc24a449988fe126221ac3eb08690ffe1f383fe88030f9c200441187d21042121c1d7048508f60eb823c8483075c120423f83ae08fa22cc53d08b10af60ec82bc857f076415f42bb83b20aea15bc1d9056d0ae60ec82b897df07645f741ad8a7e06b20d3c53f034d2ff629f8bfc835314fc0d441ab8a7e06aa667c3c3199d349601c807e835f14fc0d74d238816131a0cdc19b09ea1142690c14709aa150e29981691946150a68fccb50c0134760a38300892711fc2ed84928ccb04843324cf9876e151a65dc181030a04ac65d4c858a7e3212370c3c302b20c62333c4891485034629985430dc21b74371870d0e22199c67c40cf819e03440114d1b8556330a67cc4db069201b42cc8cf89a33136c1a4806d0b3205a462d86029a2f06d463c4d158a76) (ReplayFast.packedGroup 6 0x22fc52088c1851227c470e828b12e922fe06d8264916b0d340e148b3869a06123cdc8e107911e5e06d879713a6251c29e853f0f3622fc45980df116922ce1a884bf095e06ec0c289d701f222ca45fc9d30a7614fc4d381c501f622d64eb88b384e625aa44ec53f11391e6e29d853f1c4a269a3cbc0db128e275c3cb8e1d12d60a044f547978a7a14fc3cb896b01be03ec4d34797939e09e44eb40db81b6098471087970f3522561a5831c8f3714f446d853f1136033449f8e1d129209ec4b0479781b609843cb835d135e12ec25e84bf0a7e12bc3cd83b312aa0f741e4479b8a7a14fc44a85b312c11e5e06d8e2104c226bc3cb85050a0e22cc1b7853b097e14fc27d84af116a0ef445c862705ce0bac3cd86fe917314ec31c48b58a7e0f741e548b392be141429f84fb05c20d9415589650c4e255c30f88e511320ee445c47979166244c29e88bf0a7e22443cb8101019a24fa3cbc53f0a7a1e5c07580df127d22ce29e853f02121e5c459893f013238a23cdc53b0a7e04240e240db81b609a23c9c1610f451bfe0c181c281b71bfc51f80db135e14f4282853f09f61e6c45a82e10f26189c52281030c3e22643cc80c911b122d6283850506e628b41b188b3124d1e4e4948a3f0a0a12fc27d84af05be0b8416c899b0c4e291451881830c3e1e4a3cdc6ff135e14f429f897501f6037a3cac5490552139c461479382c21f0237fc9af11ae22d446087930f36237c3ca85ef0dfe2384493c1070f2d238628385051439237e3cd84f10f25230e24e84508f37041c3cd47938a7e041c3c94795820e1e52460c53b100922d646b80db124e22d446085ef0dfd23060c688c10db203841b0819e918314ec47188b789a60aa245ac5070a0a14ec27d84af116a238c463837306e20aac16f82e1072a22ec64a8149141e237a45ac5070a0a14ec27d88b511860dcc15582e1116e189c0a48d5f11c122d613888b50952068407086d91181287615583729183127c15448b5916a23044628a138a3a181c6d38548918314f445f850509f6189c2ef88c109a6146462a88dd89ee36f245ac5070a0a13ec257837305560b7c1708627192a22d445c88dd0292283e2648d9d1912068245ac6070a8e12842648d3d1169249e29f87da91af09cc06d48b38a7a14fc44880c9117d036e4d7853b0a7e388c71388b3124e036c4b980eb11ae041c0e248d79442141425f84fb095e0d440dd818305d628a4313861f0f31036e510853d0a0a12f429d84bf0a7e13ec25780fb0122036c02d81c513de0d44509818305d60b7c5148627141e0c6c30f82fb117122ce71381e70a7a14fc0818179116602bc46b8e2912e5235e235808300aa09e44f748b3820637b44b9853b0a7e071450e88b301961dea459ca130a7a12f429d84bf0a7e236c44a88d70bf613c451488b307ba0b8418c4e2980a2036a713c53b0a7e389608381c09c47282c710c261129d387e30f8806935f251413089af136609d44e4402b8056077a70ec53d0a7e386a512c53d0a7e09c413e8a251316386e04c805b01c5386670c8a5b1462087c4ee4e199c3228ec11089d69c33086c11389e489230bbc24882ec9c2f10946184b259c2e2c941698b8e9c2f0b1c1628b1a98ab032462a819e9c2b16cc3164e138b820aea6f6c03301f237b26aec52f1ab938462688de49c1f134415446e78ade1b9a6aac4d1080e16cc1548d550db1383624e84a7193232240ce4e0b82b20f040db81ac9c1335d42274e078e461c943628089089e127464c4bc789c201e4098817e977308f4121809504d92eae130803d01812e7e296852f08092e6e0eb81d503b22e7c5dc8b9b04ee2eaa558c175026d2aa6558821f042608a45544ab1978e088c1068ab0978f2f1c5554e058b020b9c2f44e0385ea045c15f4e01801a006c09c4dff8016005c09c4dfd803e004c0604dfb82e201fa0f2c57503ca0784017802b043e2b2a6fcc6570dc937de2c081ec9beb1e04051883a9be700f40f54bc784322dea5d3c1f516792e7e5d3827105062e7a5d3cbc704de2e9a6f8c03b027d37be22984e71931035e28d8c9881ab035c06a80229bdb024405d4deb812a02ea6f4c4d500d20aa46518d409bcf0f942c584090ddf1bbc2cd4daf8082126a6d4c041008a1252681cd0319313276353859a89e305242f884d3077236bc247c48f1931049e0128d13034213c40c58189009212ac09383e51939343e35e8ca11a1d318626f83f718c2171c08e8da885ff07340e882fe9bcb147464c44ed8cde1b1433685390192101c25584ed08a1378e26d81649a1f136c5fc8d0f02c936a62f88da88087324c0218c949bc3064c0e04043808604da65ac6070c0232d43144ddf89be3182608c03b007e1252067cdd1019e06ae6e881ad0356055c608443f8c42028c21f4ddd89aa326215cc5590571376e2cd86a70cfd37663078dbc9baf2d441b18b469bab064c0d54bfb9a021a6c5fd4dd38be6151a6e8c18f02a606a22e8c5d10e0101c62cd80710c921bba6e7c0330175373621684529937326c3314d3382ae34ca6e5c5f10bde2112668c5c919a2122a6e4c6710d31371e2f885ef11fd2b5e56b82510496096c5714ad795ae2b641268b8095af091c12a8ad69b8b01046e1c58103e522766e083bb076222726e0c3b507520edc45347d589a61f526dfc4e919311f5626684db0fa9))) (q (ReplayFast.packedGroup 6 0xa160e380fb0a0e141416c830b06de230434841c7838e12f425f831d06361e5c00241c781f6141429d84fb05ce1a0207dc1cb000603ec0e38207111d071e00181cb1c320f641a6834b01f60a1429d853f1356071c081826c87b3000c0e580fb0a7e190c1038a0507b20f2c33c43d98396000c07d8643040e28141ec867984fe27e2321c003039603ec44743d987b2386207dc64303fa015407d89e50ceb08a448f40fb843e087407d46439c320d2c18588bf03be278410f8a688397190c33c8005112a12fc25e81cb0f2e0c6c0eb853f079208dc11a835d01be091416088a503ce07a45168a41147e22e4100867b05060bac33a89b291730bdc2b081fb004628ec08686f504661a3c37b48a58396386400148958c8614fc1e586798396190c06f80030a0e141427d8e19146228d41e881df06de0b8431388608397190c06f82450582141429d84fb0c72189c51f82e705d2275c4cd8a410af6072c2ce86788d23077c4de453d8a7a242c2d9890883bf14fc06d81df0d211a8e17389d68c870f3c06f82450582290451d8a3f0c861bd22e2c6510d450ac61ee89ab041e26ea13ec4bd097e2252089c05b03f9037e13e80031172231c08980df12de083c4bd83db04ee25fa06fc113000609f445c88c701be22941ed88b504ee248c11489fe81bf14fc29e80ff01bd0a0e28284bd0a7e0ab42e282b10799044e001827d1172231c4ba89f11476085c10c8a311252044c04c83db14160a0c51a48c78a7a14fc463897501be016c0fe834b147628c4115892901fa26ca463c8c71306089c114897b122e0d2c07148c78a7a14fc06f805b03fa0d2c45280fd1386089c4dd48a5914a231c49a48b5926208a453448a58452089452d469181b614fc45283bb12050a1614282070422247a142c923043a273a13ec8b50d220a1413e8273142d0a1651a828514151a4645a80c50d21231e1138229125d230e51a8a55041e089411380fb13f1230629d853f038522fe2838505191522d645a88b98c3a22e245ac3db116a0f744dd48b58006230c11383dd1385153e02a820087b30f644d989a7040e087c10e89ab01f707f402a893481c701540fe402b8056038c4e7821f13fd038e109820713c900ae4eb8a3b041a27c2001c0fb0056000c2a780e313920a044d940e381f60f7401540038006028401580fb07ba14f429f89b31156038c02d89ab04f62722455c09904d1223e4e7827b13d5153e1ee896880571414283854f06de0aac447835d01f60f3c0018245058213ec1c5869f184200ac4f082e114d6189c70f8a72912313c43ed488f8a7e223c29f88909153223c448c89b076a22ea447c3bb076e223a2a7c8a91122153c537489191220eec1d788c6912314fc44d83b1112122a600180a104d1229e2f98d20912713ec25782df05c2325207dc0fb00060284136479b87a60f4451847978a7e0d941e446918d22153e2a7827f1181153e2a78a348d23262c537827d14811a2e28e870a8d1314ec29f81c48d03189c31c467d93660f544dd46758a7612fc29f84af03860714039818281f7141427d80fb0ce919ee10080190ad919de28284fb0ceb189c45c40fb8ff603ec1ae8003048a0b042838505097a12fc29f82e705c20bac1b9836f07960bdc18d8e1d0cea14ec29f8677145a26cc4cd8975022208cc0e28029011a1a440728651014919de1ea828112f519d652083d514c116ee0fd831a81f71fec25e84bf0a7e1fe42dd80fb0fb619d417282df063119d629d84af100a2024385851d0a36146440387ff1006177c64b45bb8ff214fc3ed880918ee1fda2a7c28104f625fc70e89f8853b155c12141df875e0ec445540fb8a7e0f2206dc53f074a0e8c1cb88a68007000c07d80db0a7a14fc0ef80e501d6037c4c541f98bde35520efc245000603ec06d82c10f2e009c0ef86770d120a7429d853f079e0f4c1ea89c914de29840f0c8b50795036e06d826501f6000c3cb80db048a0b04136809503f219dc344893b0226262c13c827d140a29bc0f0827d14de14f429f829d018e032c45483dd1391078629f83cf07aa0f2c1858a60822714f429f805101c503ee0018797048a0b04089854f0b7619d404a82c104f60a0413f80fb0cf6245c4c380330af6167414e81e101ca19fc3238c410b5919ee29e853f01be387407c89228ceb0b042a782450a7a14fc13d828104fe03ec33a80df01ca0a7233ac02703be19fc323853d0a76261c2bd859d053a16b4072843708f6104c33a898281f714fc1e780fb12de25fc1ea83cb061625ea07dc53d0a7e037c07d8e1d135516ee00185bb022519d62ba85891bb60782324c5890b3516ee29e853f04ea09ec14089ef12e6016c04880e28a9f09143458c2103f307842ba857b14f5044e00180db04c609ec14089491c3a24fa002c53f0f360f2a001c0db04ca22fc4a78797048a0b0451f857b03c219f432486750e0628d4089800311860012037c0550045001629f889280070b0429d853f079e0f2c1e482f706ba0d945168233000600144d981c503860394081815d00de24a2089c2c1147e15ec0f086750e061a0451a853d0a7e19ec1e783cb07920bdc1ae8365145a0a94119854f0b7216ec0028113031207e44f88e1d12ea2ffc06688da8cf70b0451f857b03c219ec3508a350a7e23641ae88d691b30b041c548d78792230e1ee89b2917f) (q (ReplayFast.packedGroup 6 0x229630388a4917717c42f788ba93bb16cc48542bf86220afa452c8a51a61275e257851493a7170435b49cf885a16cc703862e93930ca44d540bd812a02f24b7c5ef077625ba4e3c23506e126f61dd89aa935f16040f849ab8bde36d24afc3350be21af434b8bf905fa171c14f82f08ddf17bc4af45eb8b32147c1f785ea87cb0f94377499b8b96266a4cfc4d30a36173c4ba499b8bde31b24c5c3b11b79261e2588c2e927f24fc5e049838766351a4bfc5c90b5234ea4bdc4d319321b7435e8ca11ab513e62f88d8688731c5c6048523099a1724245843909f125d61f78c0a8d6f16042f246658682199221cc4390c4110fe38b86b70a4616a421f49739902130a4b7c2830c5525ae28d8ddc92d30ecc6ec496599ea328c6ee4961980205fa4afc14519a5245e1d28d111a61199648b84a90cc9255e06383a318d206824aac3a70e36128460d495387ae339c17e494f81c232044a746658a3e199238dc5ef074e0f5c65f86a909ee1c6a4a7c3a71293351427b8d128c870e6c68888d687330e640a286431806317a4a3c0e11902067c27b8d44928b136c1a3860284972e2c1258bb491f317c42f788f8927f2eec2fd8bc292770fa424084c6926b02ac05880228bd713342f542af855e052a498caf309122b2a0a5c14b023524be5c3825d17b524a62668cb6924f25ec4bc84c689f311f428f84f88ea71d4c3aa802292471d143a180229167054445945ff8bfe127c302491f8c5e32bc6e645eb8bd6181248bc4db024235a2489c53719021b3c2778d448cf7075433d490b8bde32d2299c4db0a6524262688d42920700d46fd48f5899234e2474c4db19f9102626d8d4087cb0f9420448e78c0e31f2472c0951755238604c823a91bf0d2c63f48db878633b2267c4cf1acd1bc601686f0919b053446644fb89ba13ea46cc2eb1b89124e26f849291af183c1cd8d44919b06cc64348c788fe312a227c407089d230e0c9853f0c2a14bc28a48c18326069a45cc42d1a7d22d61a883e0914b1c7c38b8620913b0e541f0489589ba1494649488f87ce15a42ad84e1092a324c09985e48f3705b426346ff8c0e147436bc4d30d4717bc6de420b9552082c36b8b7f043a2ad2348c3b30d1318ac0cec4a9033919f65dc826484172aa455e8b8904162e9233bc3471bc513ee2928494897f134c674428389d213dc339400380060a0c1ecc2770fe50a0e0028e1907be0a0a13bc27704a213ea13bc4bf13ad00160018005102209dc1ec89d709f7097451f43d980060014408827707b212fe12b89e887b3000c002825110210b764f08251146909de13b8003000a0b74408427780060014408827703de00f4020803707b226cc12a8944856323342e488ce81b708ec11e800d0d01001606d867d079e1a240838004838f015403f40db897e19dc27d80db079e07941558359038e05e4141c2831365071e15881c68cf3157411f41e58a0e141429f81e506dd19de06d80050006141c282803d05b207bc473837289f7000c27d87f28a7b0f5c633862e897f12fc27dc3cf05bb14ec31c82dd0cf2095c12889e8897f000c3f983cf0a7618e401582dd85ce0b7206dc3cf0a7e0f2406d42dd8a0a13ec31342778b0219da06dc53d097e00141e7800301b61a444de88c102f205cc498899f04ee0b744f042778006141427d84af184a0b9c6498a6514e61224313827711d11a46535824f04ba285c4f08095048200f4340c55703dd19e628284fb147e189c12e86a2897f000c3f983790ff112f604a823a871b00f40f742dd843a28d20f2c30b079507862db82a2800b0f3c29d8639071a07941e781e10006141c282853b0a7e13ec0e1834d000a0dbc16e8626800b12ec25e84bf095e00144aa867904aa28d233cc53f101e1f7440f88a71019078629d853f03c119d600a823e8c870634689438d871a07921ecc53b097e14fc25786fe871b190c1e783d90719190e4a983d5129d0f66344853b097e14fc257810907b219da2dac03703dd0e361c680031c321fca1c6c25b071914f63cd8a3507aa29521ecc2eb0dfd0e3612f89e883cb0f3c29d867d0c7225144d982550582141427d861d138e189c4e489c305ce0ba437a89a718460792158c2b1126a08744f242b1843e19d2142c83f109e0eb44434283934e087c4e1427d8ef21e043c884f10f19072e0e58a3113e2085c51d427794e6187c53541fb85be0c6a0e5c1cb13ee084c52d41cb841e089c4ff41c793ae24a41118a3a800b14fc002410d821a28c44eb820913e1043608689cf043627da086c20f040e277207dc5b702220a9a06fc055040900166e0889d01b623e2001c0030a7e072c00280df01f607f40e38055021a22d207dc0fb01be0b6400281cb000614fc08685070a0a0dbc0fd89f9042629a20fdc53f04ee370444e89f506be23d206fc0050396000c06f88c304fe09dc50281c784fe289206fc0030396001429f83cb01be001429f83cb00060ac40e5410d87b60f2a002c1cb000600141a5810d01bf231c14080de821b000c0e5800506960ac413e40df94fe089c53040058396000c1488005069a0a12002c1c705ee03ec0f481e703a6072c06f8003048a0b0429f83d9079200143cb835d046a08dc1c6869f0d1e04340fd867b0b6a0a0c15285d70a7a2942086c2010ac2008c08682331492089c52643d9917e077c52a822714d1) (ReplayFast.packedGroup 6 0x17bc69588470c2a25ac42c852f0c4e171c2ef860118d621724b5c06d12ae18cc42f896b0db232044b74955866a22c24a7c9550f591f4e08b8799808204fa38ec5c70df314bc60346a18c0219ae38387d30e210e6627887a8866f0e4435086f8855f125465e8c9480db255c157806d066e0e8c3198809100a0e6419d8e0f0db21b6c36e8c8118121ae46a284f709d238343fa8ca71006300c23887fe873320241d18633100a31542f783d71c1e1e6436c433792ae0abc31983450b320cdc62d888a866f0e8c1a2859909ae0a443358ce907ad06262f7871c80db255c319833700da1e8c3db87bb074e3154670406d855e255c0368805129e2022036c4c500da0e6442a888b09ae05140c485c701a2145c6034337868a0d1c3d142af92ae18cc19b412982520aba19bc477066d31562698cfc808f13940988046866f21ac62a8957066e21a443787fd19e62fd219bcca709a621bc3fe8827074e0cdc6708cfd8d521ab43e9cc8101121f4a676c33b0bde332a674c6ad09d6362a62ac9570c66315266dc5c714fd334e2ea8d7898ab11dc62a4cbb906604844434cb783b2075c1b54cb58a5a32ea637c5df1999315662a886a98b314b42ef8c0698ab1ebc4a7886e978717c45e1845e98830c843014bc38e0e0ccc5e14bf78776067a5e1c695174f05241da8cda970f172c27c49f188ee215a4b2ca21174d255e62084790012217a4aac3490ff5088e1118b2c87570eac33948fd8b321fea3ecc7d90e2123ee39086bd0bf922ce19f8cb4914f34c43658cb68fb3022463845d98bb20ab2339c51d0ce51f0628e89648e3701440114681899a369222fc4d71af90f8e42988a71085002600487c10d0200244038c590f820f8c1d385ef00120a441eb871b12aa1aa40a48599190223ec317845f0b6623f23e9cdbf1a890abe0ca82ae8f83002439ac5390e6a0f8c1d3800918aa0f5c38d89550d521ab42508145190202246a284e919321f041a68b528f831f643e0859908e61f4a39ac3d50e691e666408947050218ba39ac3e318b200241488bc308f21e62384c4471b011b3e14888c48d030cbc42145eb807a02541308681047d14e61a2880687c7002444642ff8522201a093c37b10a103261a2832f0fed002662c8c550582049c0ae84e3019217bc554871f0e42302435e846f05fe133429085c913e20024300811d068a062c3fb42ff85fe11cc27185ef15521c8435e8525026613ec64a8a3f143a30c42e38c0102fa0c84300826d070e135c40942ff85fe21ca1cfc37b109d0bfe23c84630f162e1c43d40c9824e057462a82c101920024422846f0b92148427188b3031604744f88c090e120bfc03e88090f220d1414d8c6912ad0bfe43c84870bd60d1440440098b921484266847d0a7217c4197839f029229bc6688dab0e0e0f8c01880e10d2a1b3c5fb81a105fe00220c5c34d18dd0326443812718aa332423c847310de21143c8846301922202093c18b18aa0b046698127098a1cd2669c46f031611e423187b10eee2e1c3d94189868e01b42cc81888bd7221c2e4886f0bd620220c5c47908c611cc3dd87911102062c4374cc180b603621fdcc110175011e1fd8c01182236a4023494f89a60e9c2f78145129e0a0c65fc6d919462ffa62ac3cf18aa18e2638c4d31bc931566388c5508de20a265bc52113e132d62cc85fe9957110428a4ca389d63262645c4f3080e382263fc51d09db134c6c640c98192135c2f8839f029213b40d0418b828a062a634c4a11ab131566388c550a4631a463f8c7118aa118c419877f170e20aa634c82f09a6326463486d898ff0f3c23c863898e30e1462acc5518e131de1d18cb098e320c4444833b08f222345e1878e98db0e144164c6999022aa44194c5b8522255262cc3cf0c7131561e78c4098970d1414d83d69883150431c4c2f87de308e266851f091510360a7840c984317dc69140bd84c202f260dc0c70776251a60ccc0103052eee26b8bba9817171c5d54c0389ae147c1f7848b0bf6106a35fc2d10bf910f635f843c978b0db46a24bc3874e0a5406383d7128e1aa25ddc48b0d9a302435d870918e12eae60c8600970f032421683a715521c8c39286c50ce2114425381a0886b168c21a4aa9874e34c248bc295122d22962e488a4860f0c1c2634a7f89ba3162539c5ef195528fe26e8c111439181635e86b90c0a35bc20d419b8d560f5a0c5c0690192101c0cd8c5e8313181462d8c5e809f0d1c26d85ef074e28fa004c04f0312062c004865d024529be2f8832f0c0129ae1dd8d30824f0d1c0a284db0a7217bc1d386070c56252439087250e0e198c338860118be05942e4812692930384640894894cb176c3134a618be2136c35486ab0d2a1af465082fd17f20b2c0b24a5b807a26ba2f2c5551b1d15a61698b948ab7156c2b485e4927715842b485f9127529562b0820094a3014406c4a4d863a0c542fa82bc949301146bb4a4585ca290602081f0947f180438380e1190235446894a3b9c060bba516c5570ab2186a514c117057928966188894944307f40ff805f0b25287626e8c59197a13ea50bc20100be0c62507c42518021002505c09d0485103620688c6940b074c0eb826293ff07641598c3a93f332046a249f78bde368a4fac2c7178927c62668cc093df12c4259831893d70cd418b49e9828a0c5a4f2c05100fd)))) (q (q (ReplayFast.packedGroup 6 0x202a4abc14712ad36be5d38dc919211b7e0ff811303fa158400581aa8ca737dc6d781ea87eb13540338293019603d432986550d821b7c6f7412182422062092c4890af2044409285a907e9382e2708c929c13093c12b8b469c07005405c41e1822207826fdcdfb10e5028e3d880a30eed37ee051878a9bf31dfc2e5878e9bdb091405f4de3891200c4379c1110b6e0b2c3794ddb853623ba6e2c1bd00d929860a38a609b8306e463c4dbf826629fa660c147198106761d3819c9b73137c0434daf808a36ba66ecbcd19ba2d6222ac40708a934d62d98d349a5b16cc6968bf49b6b146428e88f09b5723f445c4da78bde113a6d2c2951b3f0cbc6cecc5507ad347e26685c90bde347a6a9c61f14850ab630882ac8f8b1f142a4444f8a8a16cc36c86c11902354c22749738a9225cc36c49f993f21b6261cccaf187136560db83e09b1f14b428a48c1829a06c44604d8d818e2fda6c5c14318d20c840c04d87874a273a0cdcca1033519ce0c686729acb14bc6b24a418b0229026c2c1d903aa0c526c0c7f910120eec1db87db18f21fda6bec5ef0c5d35e61a285990bde340a683cd07193135de1de83e0971f305c67140e795a2039c54e44238846015c2084b1b8bde24a247ec51b11f9069e0698e0a832306440d3456996360b5c2b442d585aa2e3a6b8c2c9172935be03b807b138f008c0cb89c69a9f16cc0658d4f0c5135a63608c81187212943144d6789aa151a6afc3bb0dfd35461dd88f69a6f07041f04325864a2e9a659c4d30bde32ca030c061040134b622986d88e1b134c69b88d689471aa4251870d1902127c6a84165828e0cd40b24c0198020aba05bc0af016e008a5c8c35f06c62d2a1e5cd2d07952c9e00a800d01050b165c882d305aa0b145934b919abe0b1c16b8b909abf2c641648b1c9ab70054006807e995b16dc1534a0f865a36e2468c4d91959063e0c781a68c8b0d2c1558c350632164461f45d3941e05f2092c111091216dc09286450ba50fd609288d107e93566088812285c70b8c5f74d438a32146c4394d0389a6340a6a0c5cb0be231fa69fc6970e4229ac4454d3d987a10aa69cc5cb18fd343e05186311bf203ca67eccfd1a1d34ae242847f027d2586270813112c1335614a8d0494830bac5204add8132090a56ccadd15b12f9e2708cd4972b2e545c882cd17cd2e5616182c51729348e45b8c839906235a229c6c11902114a690c4db068e180266dc11d19b5344e00a8200814b00a40524d1185ce26ba5c9cb851726084c5be4d0f965a2cc41138b3495bb094412e825b15e12b6656e825704be2b6256ecb8b04aa2b7267eccfd043e086c5b34cfd96b208845a94b0785022c1a679c5f306012ca62d0823c8c63146c2a4445388aa114c2528d528a7b0d3c60644f78b660e9414a853c89eb1b6464086e50d5e1a541a385ef028e0e84180862f08af09ec1eb419f8342067c25384a909ea13dc22b8caf0c612c6e59482d5163533a66b88c8918e10ace15982f0942f0c542af85f5142d282e1d38946883b06840cf84a119450656337841d0d8a127422a414b832a052a245c4c90915168e2d18a0a99830cd46874c61866a318265fc4310b4932d660d86d88d23063464080e10c1e1a424b4c14912d11c4e04c8cc0833b0384640862d0c5e13dc0ce44a3874e1aa43568713190202246df84a298d71b642a44c5b808207ca620c3df170927fe15a89fe91df0cac1eb4705819a23ba228cd7508a10cc6198870492af019c4ab49f189aa05141dc85f3091e0a0c2758bfe92d317cc5ff47c189aa1f024abc33102d119ae269866a91ef0a0c0a284d30bde252465f40bd807a02f2477c3a3034123b61d18cd882bf12040af48ad915a1c92159cd9f05d9052e159814a91d7051433b48d18cba1ad2245c519091522b604482a887fb0ff424a441b831a106a35fc06901e918162e78c2e883b19bc07086c50db237ba20dc0c71b290d06159811a80db11c44ab806d068218cc42f434180da216403683410a8223dc4f8841d0836267c42e441f8b320cfc301441b89a623ac477851b091a0fbc64c811d0dba1af435c88ad0b32106c620841e883b01b442c841d00da146c2698863091e20da20ec06d10b2146c269806d068215044f889570a5a054427088f70c0a10742f78969178e1afc19f87fa8d7f134c64c86dd0d7a14b4209860309da16642e388bd1926185462d441d89a6146c64c86dd0d7a23442cc86bf094a1072302c9570a5a0d0403688ad0b321074203846711d91076269851b19321b7435c84e10c0a361420e49cf8a36273a62dca65080123f66ba8c9891ef01b442f89f100da21641a0895711ee01b426b851b19321b7435c8063194e21741f788fd083d23de03688f710b123e62cc860f031123de26b806d0a36326436e86bd18d6135c28d8c990dba1af41a08957194e01b447b848d023a05f4190834d11f2180c2cc88b091ef23dc1a68c5b02f9310603184a5188205f2635c45f0ff5316e08e8859091a2172601c5f106662e9a4f8c06d13e11afe35f860293d32fc4060496b8b8e32d24a7cc950936137c61843f787fa126a1a0c94f00da0d044ab87ad104a1fec43181450c6617bc42f8d191996215c42e896b10b2377c1fb811d0b8e27a21a0c3410f7e0cfc3e3434186820d24456494f92ae18cc03687ad10be253c431814509b6) (q (ReplayFast.packedGroup 6 0x27b207cc0f904c515d62ba820d1585099e01380350e35009e5048925004e099c50d4027924a286c10e802703c619fc35385750c92288a133cab303b61c2413341e3956609142bd81e28e1311fc3844b1d8616038a571ce2319b52b0e2c6859a957b05e44d64ab39566282255ac21f0fe52ace50d821f04a21fca4f5ca09043609440ed89ea94c30f7450a4709882610643848a18949b289c2fd8a1a947f00ec69549eb84ca1fca4ebc171135915ee2bd8a1e8e37275c4d640918066120424280910e35275e23f848502e204e24bfc4ad13ad0936126825f049e2b8a126caf1049a2ed2129c25304b2279a4bac33b07ad257e1a287f4927707a417749318032007c06c4923996a2fd220dcc8908350b566b882d48ad315a416782cd05a22c72489c117027123ae4988aec8deb172461746d18ade162437a86d10b35128e1d384a29157024445547318a421cc20b2c4db02c915f62be8de291bb146c60f488f8a3625d20f0c2cb03c11bc630b86f0801318740044435806e344204ec09d08691f3622d80dc8f930a5414788108f8b30fc2ae8c568ee7051c4af47719b0a30ea3aac32914c11d46291897e8e7717bc4894731899a334220fc4d7083d1cbe26d8d6c8de317d4669463f8a4a28fa22ac629195e11522ebc14d178e033a2b9c573087618fc37843fd8a560ff210ac2150bae301411382251569175e10a8ab3174208a45d44215842a175c10882131585175e10a8abb04322f3210ac20f042e085455e42218442175c5c9820f042e2e22110c72f1bde086c1108ba48e5f2df45bd822716fd175e103820d0bad1a060ac8a4c88f70efc0698dd485d3022470742db87ce171c2e585c90e8238ac3aa40dd85b61d94174875d01ba31c436c8c8114d61da2174c6370e960ba416d80dd0eca1d743b485ef15521c8423d83450e7511ee3b286bd19421a043aa888f11d61cb2174c2db01ba134c3a587651bca1b646408aa90ed10b6e16d86350e950b6e31980dd0eba134c3b485ef074e0b6c27588dc85b71d4406e87690bde392c1b68e5081bb037416d86370e950b6e16d84790ea21cb43b485ef068e13dc39542db8e6614fc0a68e5501ba138c68b893a81bb1d74399877301ba393a0fcc3211a19037606e88cd0e8d03763b9874705d21d4406e82db0e9a07e431a877085b71f1406ec2db036e007c00c8e4105b606dc1df82e90ea20f9c00f801901ba3524259847b192612542e389eb0e5e1f346aa873088f71504295847a8edf324c17584948edb0b7c170849a85b70efc00f80191baa0b6c06e455b86ae0f8216dc3bf1baa031416d863518f211c426985410ea21db43b786d90b66114a16dcc87096631e41df83e70042057c16d855a85d3395417483bf036e375464384b307ce0fa407f842a85d31cb417485c71caa134c1f380130042007c00c8e4518a6137c649851719321b7435e8ca10f92248a629c2e90026008400f80190ea6172472342e99caa395c0af84df0ab61cb426f83bf07ce008472c8c7905b70b6c17484951986314c1f042e985d20f8216dc3e70932324c66182db07c1396626f84d307ce004c010801f003206dc72289eb1cb212524f5c11d0e8a27ac3b44e598a2e326436e86bd17f2248a2adc3e70026008409b855b0931395e72a87c58e5a1f140db875517ea1b7472286bd17f21d123e2cc790eaa14643e287449cab1dcc3a34e4f8e661dcc727874682bf14b40af4e53874a1bfa727c5411c9e18e2728c5b3074a18ba727c74b07d6120446187690e9e17bc6c387509c9b17bc6c347c997f21f240b24e0785560d2c1594d699c122d6a635c45318d523f626888fd1afd127e28d842d1c0e35a431486d9093e32620cac0cd0b660eec0ca819e9c9703345fb4e49876e38ba722c01f0032390606e8cce916f1b6445b47738ee61d747208e450a3a391e31a87649c8b25cc3b44e43869e1dd61e083e08ee718dc72047718ee217243ba476d8eea1db43b98731191e1dc23b7c0d717ea1dba606c1b1029a3032720c74b1c820dec31987649c831d2c3ae8d230ed135ee21684071af538fe27d88d9112925d62648974972b2e445b142d5972a0b541688b9482bf18540af4e3d8c0e38ee1d28d449c73138424a415f8a7e064c0af488f8a4a223a4b9c5ef12e538ae2708e2a9c6f142c28284c68b5316a45784e358a5a324a719c107017d2a260748a889c632a6c1b18a9e998f04cc66346d78c1e1b5a4f5c1470be627aa717c4d51ba538b62cc818885730ae40f8498b901a31e41d8880e8cc711c433148d181a6205a150c3ad0be60a84680466399b6198c40d880d103e20542698c790bde146c407860f1315198e66d85f11036207c40a83b7139e1366233881680d3051c034419b8742051c46889130cc501a603484d9065a066c0b445d784122f32156c5d7055933d61b68d8c99b718cc40e48eb89b633d466d8600864f047447542a18d36051c15083269c5704cc24c4e298be6361a713c637102138960a384d505521b6436e869519420bf41638a0e96370cec58d4e2386f6203a0d4c14d078e06a2710c473102538762f9862e9b870d2c6bb43759b52370a0c3c18706e90b8e2e082e296572d041108b2a8663051c1984e0d8abe17dc15e831897db02445f64121890e04826f7cba9043e2e826e4cb2b043e2d025cec1f507520d8c5ce41218242) (ReplayFast.packedGroup 6 0x124500808b132a00a450180a10582142427e89fb089615e421d806f0dee1bec614865b0ca2311450382e1189a02a440a89f312da03b40f38d59124200bc4d4408b8092273410f89fc80df167421d85ac8093012409c82c104aa01bc07182f701d2278c11389db060a0c2c4ec808b13bd03a617b821b043e2964182830b1496299c045c35f07a60692037c06f043e0874499406f923a08a44f140498092009c045813901d2075c689806f127230fc140891480df1204242803700dd04f653c80fb8c3e2a02074c50b09fa03b4112822901f6189c0748a8081f70b9c52c40e988fe296453c82d90c3e292c2be878f14ea11c4524408b8b0e022c112822914b229f416c82e714962a040e885b704aa0296540850b09fa189c53c859d0c3e15dc2d587630aa5022e28584fd011624e44998227125a095416c82e7125624f40e885b7126e189c30f87630dcd022e024802703ae1204242803700aa008c04c808b15060a044c2408b8092009c2aa803703de120424281d700aa008c11a86fd0132142c27e808b1302089c4bc82d905ce0c2c1a589770c4e26344be861f0279022e045828114f9022e02480270aaa00dc0f78481090a075c02a8023046a1bf404582450272089c052828114bd029617b82c105b20b9c07480a50c9a1a3c1408a4f01f62a1a09cc049004e075c2408485134604e44d08229123200dc02a802301320a044b341399326087c4d0409f840e027a07ec00d048503e611087f2811f089c3fd85fb14e20f744e54049809209d407c404981fa0124138808f06ba04e2047c2310a1a142c0478373055609d41398113131104e6241848504ea293c15f8a6c81fb0d8c286850b04620a7c1b98049011f092404782c10ff20a4c14880a50b8a0e2a07cc26f1405027e10989e2810309cc4b3404984ea268a017c15d0119009e504802713a21434285847f090a12e427e84ad010200bc01e804905d60b7c1728a2706e628441ea8a1f0c4e187c07c8179013e0f740c28138813f00bc01389d1009200f438d40498102282401389d1013e01241ea8a1105ce076a024c09f0c3a012401389d101022824241847f143e095c30f8811144e07a42f1409f809200bc0408a09004e274428584fd143e095c07e8a1107aa20440bc862705c2027c50d822703c6099c49287091191078e50d802713a200f40e98481090a015449a808308261b4451141799412078c46740fd9412009c4e8802f007a020428584fd05ce189c07e89ad02f2040c03f8055143627b4109880681fb020401389d10a160b9c27e8627005e03f450d413d87a60d7c48040fd924a282401389d104521c2413388d28093265c01389d1010204f4170804901f9078e1138a1a83b7289c30f8a1e834b18f4369413d932e0124040848308fe04f430e82b2827b26b401389d1132e012404082f10b02283450883cf005e00f416081ef048a0f7450a82f906be1acc36940f9941a284425b84b9142a0c6417c835f11e501261e78081004e274416c82e7141a289c504802713a2287c12b861f0aee0204160847f0afa0e4c50c86a51492191c21b85ae805f020401389d10a1a142c23f804901f204f401782d905ce265c5068373144e069450c84250cbd069623f8489109e0d7c1ed8a14827b28245088a1b044e0124040802713a2143428589ad01fa0b8450683730ff20d7c53040fd949a284207cc94b124a282412a82691412076c3f940499412252c12a8081004e274402481e7006e1fcc0ed8924809311fc24280f90272012204fca11141a282425b84b913da0c6c10782fb1161023607e89e4809303e4504802713a2074c2868509090212144cb804914220f543d681610ff624944d6820f13da0154011807f01fa027a024c9970a1a020401389d10a1611fc16c82e7141a0dcc513813d1432197c212847f004e27444cb850d1296020416c8a0d0a160dcc1738a27027a286452484370cbe16dc08881d10052282412a82c1124a03b4054864d0c961a3c1518cad06be0bdc50a8049034a26b2024ca091296249407689710092023431d846d0e5104f6244857d109e0dec42e40f99412252c12a80810582009c4e8850d0a1612e4256815d01f2265c014813d05b20b9c1a68a0d06e6289c0888d590b6e196432e87030c9e0a8c626835f12e2285455e81a502fd04f64a58a0904aa28441ea8269102103e64eb802713a2020450482e514220f5449282250ff5020601389d108fe12143cc84850906142c286808106e60aec1b88303077a282450883d5132e0b3c41240818906121415e8a0d004e274423f808105860b2409e8a108103120c24282bd141a078c4a58081124a282450d822901f1099e23f84b5095a10ac2238a488103009c4e8803d0102099c508802713a226bc5264267943e009c4e8850b08fe13f421a802f187a289c31389971432187c131c48911e1078e2418485057a28340408a0904aa0284134880a83b708a450d41c788fe12143cc413d9c0a289a07cca1b00c6009c4e884b5095a30f450c842b083222ba040c02713a20b1c16489971482289a017c03708fe121417281750279009e0138267132d009e4d689eb1422009c0bc802f12e22acc0ed8a0904c600cc0818279038e27b2017c02f1436009c55989eb1422076c07c89ad02f2282410f81e30cfe1a9c1318033012202040ea84130aea))) (q (ReplayFast.packedGroup 6 0xaac0ac83c3196e04e40cdc6170bb1061e26d819a8273061c2fb81388093054402446e198ea38fa361c12b02951ac615586e085a308dc16846938b6631aa325c5b30c95154e1f483eb0aa5061e60981870ad906760ce8a0a8cf704c41fe464b9b9a35d42a445bb98ea1c62219c43305dd16961558c8d062a27bc18f82370b2619ea29ec237046a15b401185f70b75148e2ee893a825f04bc0f382ec833b0a040ce444981a62302221ca2f14422e82219c6b105d90186263859300c10a161ce829111dd092659c8b5904322a720fbc443089214520f0c26514b609a20dfc0d3199d01a614a84db068e0e740a385f100d20f5c1248bab0d521aac34a86bd19420c044a28a0f12ae07dc2b881e1193a1a4a059c6c30a7a06fc3f588cd109e02cc43985230c1210cc41f85f10c6e220c2698284886714f40df86810fd506fe31a81be85a310cc2d241bf8c961e2c44281bf107e0b4444341bf8df614f41a783bd07c2221c44283bb037d1bee4278885110e0ecc31b86fa8c9718dc441888508ee192c434884f1c221b646408709107e3294443470984ce14f2325c8850e1220fc32588868e132214304853d016621cc29180a5110e21a41d985ef09ae18dc6de8882837f14f40df86fb8dfe220a37bc22919fd17d61de82ab1c0e17d418c46d39bd6099203cc12f00f11a060d98e428b7332d4318453d8c6e18d444287b511061354340853d110e16e467c883e8b73135405986d1105a1b4c2dc453d910e14f444146d38dba1af4442872f0bde221a0a0c33d028109fe37f827f1a991b460ac8ccf077e1912347c50f0a220dba20ac957082a0cc2340c6810d1e18d448246c38c6a2212347c68f0d0218d405988730a3625cc48846b3836e1932347c6810c6a243a340c84f110602cc439852312e6221a33fc11d02c5196e6c6836d14d502ce31b80b28c9b0f0466240b3886e220c32680b28c9f196c3c5464d8c9a217469188868c9b221c31a8cb311090a1644382851b79192e0c68c9e816721cc059884f0c962174326864f0f160a5433f87eb110e0e9462a86ff07ae221419d88db105919fe42e878b0746221c62a865b9896200a327c64d0c9e1fac328c1b118f1193e443864b10ba0e8c62a8cd910051936325885d107e221c1ce8da508e21e2a325c8cd0c6a1fac4428d5f110d19261ce81f50656376c35486ad0d2a02246728c988c8f0b3c16b8d908aa7116406e40b390e602cc42787b50aa62174443834709aa0e9433586ff1b221c7444245538f6a135431a88850aa6379436e86bd110e333c0ac83bd0bde1cbc322882c8aa7221c29ec53d0fd502ce2a98646815b02b40594647907e1ed444284d519f2221a23dc1b708f5154e43986350c8e1f2c3e787d10a5e150460387d50fae171c19783a10aa5191e42e884f107e221c29785f30742301c2e3866b1a41096e12d825d04be2b6a12dcafb04b62e6231ec4bd15b118ee618876e835b31e40d645c583a6075c12582650e7916e66a18c988b6f135468345af8be2340a2c7c4e102ea30022c6c4e108fe30444f4407180160054060404b80961634038458995962a340b08ae88b0f18541b9424b8496161c12382571705161e5c5824f1701092e128825d049515ee2bd8ae904ae2bd22bdc25f04aa2f3a2bac615165115be23380dc8aa719ac6c8453d9aa21ed2258c4b10426084454744b1951608a4570449b951a2b7c10c8aee8903126c2408b20893727d4240c2cf05862c7a126c24d048e095c12a8ae4889711fc6c7417782ee34ac3cd43f389c20fca20dce09169d0fce2968c7506ea38d21e9c52d09350eae0a8818309620c621c9c37519250e2e47b87a68483349c120431f897212dc18c42fb806e07aa17cc5550d8508261048b2b1679082617c8b6704122cd217cc20d042e2cc217bc5930a9d0b462f986070292352a163c8970776238a15fc041145215640f842a7972a2e441b08b48835b37440ac81ad0d02383461f42a38a5a301a03cc1bb00f205f213cc0cb1a6909d61db86fe84e31f6c3fc880519d21fda133c3bd069e06ec1f04253830605f40a681c484930a541ce8952843732843b9811d02c9078e09d891305dd076e2bc802d07e507460e887bd0f7d07463de8954839b178464a41a596de09d41408b4b15ba2c120bcc00b1ac104f635b8a248273164c18f411189a6172c3ec84f881db106c63840e9831a0eaa052c1bb02a214f204fc09515b1023e14d878e80df0b44167870080930d340c1402f805e012403780a104da1fca045c55d187d01be129804984aa13f4017850b0fe607a4024806f0c4e0b9c0458a5c80df11fc40184830bc6201c2e48a84809300bc27e82c10a1611fc024832105b20b9c313808f1c3e2a1c5408a530b1215bc08888030e72201c03785b918fe1cc4402843b08de1ffa037c1d10b3a1ba437586f70d2601bc15385f10e61023e4d189a1133a26940e885b70c3e1dac3734049805e1fcc0f4809f08fe120c2f18803100e1724024813d14c60f5413f808e813f00bc27e850b08fe187431385c705c2027c52f8a59148e074440187390c661b9c40285b90a3213b204fc02f01170f5431a87fa80932a0c30f8a86805f00bc04f802f041e012413d8a5e809309540178213039a0b641738a7d14962a042c785b7014900be12a808b009211fc017865f13fa10941148920805f) (q (ReplayFast.packedGroup 6 0x1ba223dc3df0dc60c544d6834b139a13546f286dd19420d74643899d028614cc23d49cd919a26f613a87a888f70d2c2f784d50c0e14741ae847b1b0236f223dc5ef0a3a27243c0847b08ee20f422788388e5f17bc397499b8a3a1e9c269899b0a911b8e18a83bf101226b41a58157108a23343dd84d5111a31c436e86bd19421b8a4d6c8cd0f360d5a4d2c88d0fde1ee44f88842932b211408888328f971e7c40247c18f8222a44d647c18f8211dc3e543cb89a60f2a18ac9a5062a2014190879f0696265218ac3df06ba26744d28989062a0d2c4de87f10f421f844e4c331076e1a5c3908d30937b14746af89bc938f29ac34d8c02937b21143dd8ddd19be300a4c4c88d13121fba18ac315134a0c844de87f10fbe17bc69c49bd8a3a357c3dd80d108ee21ba4d2c31508ee2694402834f11520d4419089ad9012201c3fa89a989a626aa4d2c34f0f3e0d3c1a883210f971f2c3ef87ef1b9634e23e5c9a51062210c6e3886d0f960c924d2c9a50c0e26a441084d3137926a663d85f30e421a5c5d349a5908a350441949a390121e8c3ed89f10fed0c5618a8805062a0f7c1ae899d901236043ecc6ff100d0c563ec88ff06961e7c3ec88ff06960c84269841518e21b6464083150fe2265e67c87e0882b210c3c7888d082a1ee218ac51d062923fe19088ff132b1edc41787ed1112222c26d89bc91ff0c8447f87f10f421f7c3f787718bde1dc247fc8ff111a26266a887b891ff147463886d919020c5653587bb062a1e423ecc32106a20d3c3ec8891900a202444887f68fb31f043cfc7ed111234fc3ec479d91fe1e7c247879c8f83134c6e587c11312264e3f887e119f21fba4c4cdcb09a61efc36e86bd0c0237e42e58daf10851efe2698c9918e213ac27488430f7e22322a1c01f0a8526161098a988a870054006801b0a8525f6111821f043a2a8a4afc8050fea1fdc08888068fb3210460187ec8f8320843ef8daf0efd0c5603383148ee31f643974317828e059464d8316856b0ad450b45a585760b520e6c351026613841558d1b00920bb40e685b48a8732dc4e3431589aa05142a1423786921f020cdc3bd069604b61558315025a006452a412d991a08dc11a82ab0336056c17682ef026a04b42f0877082b7323411a88bf196e079c0f4815b0b4923fe64c86d901c2324460d88fe922707046e1489d8a9e301c17580488e2b244c17a469381961a4a369c6d304d906a60d881a88ad70a4c1998b5280e7227437f403580e6138438a81810ac615ac20885f9006924f60d9864c91270d6417846ed87861bb23b6c55703d219f237bcc250ed91b8e20480630dc608541ef824887eb16cc1fa46e38dee1022325c5c7023a0bd2165c4e11279049616581248c330cd437142d18c320b421f9cca707e5000e44980028a7b075c29e4187865e061a0bbc51b0c95012e10c804a806b00d40bb44b18676257a24dc4b10935055e08981fd02ae3522344c32f1019128e1d384a28a8b035c2a2887908da21ba251c6a90946038464084eb09d21a224bcc7b912e31bbc3f7496d837633224b4c4c919f1259e0a68cc692af2c8c5ed848917c91a162448b56845f0ccc22f859900d61c3c342822e92ab0a5c6874953844e083c5a043f78b8e17241fb80b29297173c33d49478c0e183c429493d82e2300249dc7b900d2210a2e9c4e30a4a04cc0e685d286531f7c19487e0927320c4194884284472a741118b588dc717c468e46b78efe133c3c543cb877227221e3ca9d16ae10645ac41d18dc60742138c59910ad06ae0968c42831f075c0d583cb04e20f1a0a9c153031d0ade00782b68b7b16f435b493784c212f233ac5550aae19d410049338016380a496c245047d24ae0818dce924b02541308da09243014c556491f848a02e248ecc3d0bbe292248cc1ed03d6155c6d8491583fe07f42aa800b03dd19e60fe81ff002a19e2488c80703ea210a07ec9af01fa0782487c015001a0212047c08f10c102a6054829505221dea138c2351a6502a63fd82930f09029e13888068003029c00080a8920b104c200425981ca0362016c02d04b210ec0ed8c2b0151238e47187b491ef032c42d48c191820e5e1cb83a510a916862d08adc91e7347c40348ef9a3e21da471c7bb1a3e1ee2469c87907de21ba464c6ef0f6d230642383b110c5168e2d18c468ba713ec26e85250ba522c617d81eb008205f22ddcdf70b7607aa457c3c11b29217670c8060909f06dc63c437589c231d41ba8e0a8faf045c6f847d18366053463147cf8c6a20723e5cc49083d1efe1dc896887cb11fc1f2479b87be31e23ccc69b06611dce1e081b703591dae1df83e08e730efc6ca473199821c82394cb8f11651c762d980cb123d1c6e2f8832f0c051c661408946824b00c409247099bee07ac27085ba841305c410443f7826a14ac1fb46fb99ea351236fc7211ca1175e0d885d680f30d4403c42bf85be0afa0edc43b03b51a6617089d28cf702cc42e466989c219ea19cc3391c49191665b8d6e8c830e946d24617877a19122b9c2590ae507560ea86de81cf2a4c07380eb1511176629284dd04da0994277c09507f50f965f883fa84f71aac390804d98fa13bc2f783a10c5e0d1c1eb81470a6e136c66c8e510b6209ec67986990d2a19a43208707081201344a28d21082e15c41f241398326149426e853b08fe) (ReplayFast.packedGroup 6 0x1b6c36e8c090d7a04b4419833f0b9628c458488b317a2180406c886f0bce17b4206412d814e0ef415a812d0556056c21980b2829318dc0c08149038203a411781ad108a27443d4899d09aa379436c8c81014e0efc0ab86ff069235341448ba0835b0524074822f04ea06b2117c7b909aa10520d6c791111a14743af4149830206cc3cf84d3132605241dd83b51089060605381ad045e06041f083c10c521e8a117c637035a029c3ba822f0752029c1e6834907b50f363c187790f1e1e343458790845f08bc0d643a9835a06043dc87bb0f6e147411787ab0e161e8432683018f4e0cfc4cd422f814e35da0d6c637035a20140d681810f46201c3fb8e49101106b60d683a90302029c2b58602835b029c0c080e907c20e541df89890dfe11ea0c0c181014e0f841ca86370347201440386ff1011060631b822f014e06041e0893d035906061178301079a0e542278609072a113c0a880a708861fb43c6888b031a34c406387250ce2068c250865b105e332405988a7075a04742cc818109ca21aa32dc33f1355110e053851d088603b44b987f08887134c1ca81510f22110c66480b3114e0eb408e8599030213943c3444f90aa214437f8852879b0f3422786098fde1e3c4fb888c889f113c3f68cb30fe1113e0c6844f0f1a196c445444f8a3a22d41bf870b1065110e3bf833f13590f3618088510fc6214c63886d9190229ac42a422f8c6e0c041178805100e1fe428e8973101108be180822f075320d4420897d108508be19983cd014e0ea43f7878f122214fc149822f089e21b21d4c0a706020f3430483330d220ea41ca8dbb052607d4221822f09c213940598d1f10dd0ea61d486fc8d231de44ed877f0752259c4e980b28c130ccc3c187e3052607d429f822f1092113e2728442879b0c040538199079a0f82217c33f066620821edc29316a50c060538d77119a029c31b83e1072a0c041ed889b11321bfc44b43db814e233431b830107c20e541ed88a1113e1bfc45143db814e0f6c270847f066626ec4b243019122029c1f0839502931f2c3df86d90d2a32040a4884314d621120a4cdcb02920ccc27889d706010f6e0538d7707b602cc46680a707c20e5431b87f10fde224468f83330fc10f6e46680a70c6e0f841ca8891016613343e583db085e1bfc2b58844885f1e444e38780842f085c59c43db8a321e721d6c5ef0b9223ec69842b9885e116215bc51b09d908b6149822e814f18dc31a80a6834f1e8c37787da82830adc15c40a7845a0eb40d38351069623cc07480a70f72201c421888d0f32351a074c6e91009029e11683ad034e0d2c479851d014e277c40488bb09b63762053c51d075a08b40d3834b11e60d4405387a9108a136c6e58dd8814f069c1a583ad0282029c0db856f11560f6c0ea80cf03ae2e745cd40a7834e0d2c1a883ad045a029c07487b91112210c44689f10fdd03a61a583510dd20d2c28e844f01d21f84385884481d303a44e487f0889f0d443dd8d5f0f41069e1d68141064218241ab8691034e113c444882f11161edc43e85cb09b62772227c44f111a21fc2f783b1139e23e62388876889f14741bf8833105617bc2278477104d1a4630483ad11f22224417888b0f6e1fb439786910e0d23e647c87b912e2223247cc51d06fe20cc38587de8c130eb40a0822d069e11dc304882106fe210a304c34f11e627641908609111220bc47f888a8c13134c304888d11f221b2304c4d30c120dfc4198e2d104d0eb611687f9075a0d441a589cc9157079c058826c875b08b4428822d10a622ac116882306420d3c6a08834828318dc1d68141045a1fdc3fc834b0fea0dfc31a8806875b050440289e3028218d411687f9100e20241d68e2e93c718d40a0822d13bf27641a887a293b71e3c1bf878293b31fe4403837f0fe9050631a814088f71e443dd847b0fe1275e0fa884493a7347c3c841418c6e05024e6c7ab10a621544e4883491ff0eb45fd84a1135523ce3cd83b1108922ae3d588550ee2208a150c88d108620c415087b88ebf307c3dd414191e60d2c116875f069e0d2c0a083c111fd05061a58321028226b414989cd111a0ec445549cd8a3a0dfc4b98832935b1e441d889ac82830d3c1a587ab0f06214c42a814110451bf614981f50df923ce11688f30f1a21043b181f505260f6c37ecba30dfa044c5d78bd7050e2c2a479c3db045a23cc4e683510526180e3018776939b27443cd89cc93a30a4c3c049cd86420a4c4d6c78f0f2226a43bf48f3845a23cc4cec843106a25f6659884491e71e6c455c3df16a91e6e1d483b710a91d8e42083a910a11d7e444885106fe20ba374c88b111221044e487b68447088c4be8a9704522cd2371c7f5100a1ffc4cf87fc8d3f0b944a746839626084c58b422d8c6a08b223dc06708f518a6404877b0fb6366c403447b8526031c54e847b1601180e3c7878113921e422cbc8311a3e20ca254c8f3101108b631b822c81b322ac06c447b9ab629421c7c1ff03fa157c18ac017057508b618a838f119a1edc4458889100a27243cd8840828313546f286dd19421a0c36c8c810c0e0c841498067028205a416984a9045a18a41448546871f0c54466835d064209141e786e3135a0d2c23d875f100e1ee43b188431b8e134c1db83310d2a1a5c1c787070e421a7c5fc86031a8a15c42cb860d0c16))))) (q (q (q (ReplayFast.packedGroup 6 0x544663814901db0e0407687e2813f0ef468d82ab117e32341a58035039a237c23f815b05da04d40f684710602027c60a430193d22b620f6c3bd0696150469b40bf806a02fc0f6880f06fe202a0f6c0bf03da00d43ee8d5f103d0a0e5a98229154107b601a88cd1016207c3b887a4817f02fc0d1c3890702208a05fc1a3017e00d463c83bd0b7607ac0f6800b0aaa08041ef8986817f068c63c83df017d08be1c487f4817f068c667884f077a00d405f8ad9049636243e2803b130e0ff205fc035017e2b620d1c389045e20ca061cad90186092a0c6c63d0495056e612876e825b31d41c9408d901e02343ee40a782623062046c70b103d00d60c686350c6e22240c68637014e222c303808d006a1acc3f6812d10a223240c68637014e222c04680350d661fb4303812d10a20ecc6a3871f181206ec23b8cc910d611c405986f510e904b60c68637111617bc046815b006a1acc3f6875d04ce1edc1dd814512922ffc36484eb0259029e0c686370c6a03a40c681a3099e18dc04680a7006a1d8c420888b036e34bc39086bd181a259c19988048347063431b86350f95063601a808d0c6a06340db864d099e06040d1888d10a6069e2698d470e4a022423880d710ed068e0c684cf011a06dc01a864d030214740d386070345069e0c6808d006a133c0db864d0a3a069c1418301108a21bc19a85af0b322022180c3010f750a0e23b808c834f0634267808d014e06dc01a864d030230344b38471051202ca0cdc7af111e1ec20c6c19b011a18d40d388530fde063401a83a9111a17bc4c183b30e4a0a0c04487b9037633245fa80b2834f02340cd83af0376069a1d7c0a71aee0ea60468635033611dc10dc8070fde210c5e1886c8337066c10d832986520fac37f4329875e0b3210dc21b011a00d40dd8477199222d423880b3072a0a26264851d0b920a2430386a2851321bc44788788337147401a8637011a086c133819b01661f545fa86db181215bc096421b85120ea410d42b587760edc3f0421b806a029c3f8884504361eea144c035011a06ec45a83950dfe023423b88090fe221145e1886e845f357c3ef41a7899e18d44c441a389a6372c6de4169829a360a01ac637006a18d44448805105e0cfc445815b13560ec41dd8851099e1fb20adc08d09ae11dc4354035811a029c15a877302d20ad431a803513120a240ad81a70ff105a615a8635006a133c0b481a30fb60eec40441698c6a133c4c4815b98e21b64640815b10661f7c4b787a682b731c436e8ca10d7a1b6c60484d30a3a029c117833f0b960ed43dd8c6912f622cc30085ff016605a408e886f0bda018c11484df042a1204189815a856b18d401a832905420ad414443298c6a00d4267832913110606479879b106900d629983cb011a06ec05383e1072a11dc31a842f016613840c0853f08ce05342b78d73190a00d20c0c7ef0fbe06043f84533811a06ec05383e1077a0e5423b86350a66251c6a28725011215ac4188e11104d15ae4a3856b100e0dfc3fc456b89a60cfc32d81890b3221b2299c289111910be04681bb014e0f841ca847108ee18d4371842f1062209c4848828885f10bc264865b0b9e21b44478876885f21bc4cf88788797066431a87c1127210bc3fa87f7079620221f5c3bb07621f8a1d7c7f1075e2152161c3eb0585133e04680a70e710a0e0a2828317fd0e661cc87a0894314ac705447b8fbe133c3d043b58f76133c419438b866a2112166c8550f7619cc3f8421b876a134c10d866d0dba328c69442c38fbe20bc1c58832803b2c9416682cf05862c62008c01d002202ec502444f89c230f46d489af1c15110e6d48c1104d9023631a808c882b0d24634853286670ccc22f8d1f1219103649180b285430a8442943f58b46090a1f5c82107721f7a1f4c3e907d60374498845887b714845fa86db18121c5c2458d3b11a501ce0e080728753134c37f83bb132d0ca64ca82b58dfe0ad41db8820856b31c408886dd0f521af4397428990aa0dfc4194181865226a20b1c2f5022e0bba076c0ed10aa0eec22741578d6e1dda046c08d100e18dc046815710120604402816303661e8c26a8de50dba1af428e89730e5e1fe436887f482c7023440288091abe1f6a0abc637011a20243fb83b7034503f607e867c82930f340d98776811b18dc04640d98c96058a046c1490302029c06c81c102ae0a2404682b50f72019c14983f506922aec43f8461010d02360e083c10f6e019c149834915762f2c1d88851199e1b44028808d105e240c01b8b2105a62e1215ac157030203640a481c10a3a0ad414486930a3a0c044b980d1109a1184424430192e61eaa15ac1c10512333c36880c5060213546f286e50cae019c14980f485131e3c3c687770a3a31c44b986dd0f061af4368872f0efd055e06c80a70f761e44446888b09aa0a4c6f286dd0d7a32841a4853318d2187c5e740d9829203640c081b302ae1fb439987ef0a3a31c426989730db61b743f18c090d7a04b411787de82af06040d9815702a20a244448c1b0b721b6443b8e0f08d621b2144c289077617bc6d1844e8513029c1de8d5f07760a4c0638bcb16160cfc30b882e845f0cfc53941ad946a28cc030415b946228bc03041578ef21e3c6af878c81b3222c0c081b30fe21e440638293111a14743b48149014e03b463884d310aa) (q (ReplayFast.packedGroup 6 0x20744b58812808f206c3be80d5102a18c437286af1016204407e8047102204d41c2881c826b0f0c0c9853f08fe14b409a40fd9016204419d880d0f92341206ac80b0efa206c0ab88110392011c334877d02ae204419d873d0e7e05844068ccf0d86031406a88170f9203f41eb819b874a207a0b0c4d308fe044440e88c305521b7435e84f90b8e110425041578366019c3d2880d1bd2318440941358c2a3662095c81908f204ac3be404f9552013c39085c719420c9c53f412b826a1f740ab8e27036a38842098525029a258466d84dd08de0abc099812a82af207c3d28cdb0c6e20441a3891682931cc447341359c4e0486090881e82570e14405412199b62aa41d387270d5e312c3f940fd8d521ab436080890f2903e62108427098d02de2968a64815b075c6d6408d86e20c0c2c3404786ee203a015c5f70abe15740a884e1194e11fc04683f30056011c18e831b01f2092c1b28240808f17dc2c9885d07b100ae04683f30bee0544270847f069e00ac2c9830b060a1414283836f03be27840d682dd156a29a2015c08d07e6011c13b802b0fe5011e04683f30bee011c0a884e10a5a11fc61084c7081e02b456c87f30416020c238858e815b011c046847f09c2054461085f7098e103c0568623008e023423f84e102a217dc263840f0ac615842968bf10b1a008c0958447092902b61f985550a5a125c705812b02ea30cc10587f30ac6158456c80ad018502362fb85630ac2157c2aa815109c2329c296847f011a301c24b8e0b0c4e04ac51485051c6e30842c9840f18660c6c05b8a4504d90236653808d024203f418284bb0bee165207ec5f701fa12ec2ca40fd806a15740f280fc8243023429f80350bee15842af8555008e0544653812106320f240f086c30a79048604685050ac215742aa8047194e048418880fd0a8627fa090c5f702a20c740468035194e1e5c0f0408d808e11fc27081510bee131c20785630ac21574046826d04ca025401186c317710236653852d089d011e270852d182236a4136852d008e0544270808d069e36a46088669194e18cc090825b02921fec1c18134829304d41c18270824320443f9881b102a207c0908812826b1fd441788331052209441381218a3635e2039c86307761f92033c073006a027c033834b0c6a2074418837d10a5019e31a806681db35a4123841a80cf027c03980670166146442989731119019e04f807310a603b40908067013e01cc429888d115e25e2033c09f00e6214c07681210f72201c3c78067006a207414b83491576356c675857a824301cc3b2876109c225b43e8860881db214c01a881d06fa20c2053c2fb03d600f405340bf87be0296052825104ba2d6a052cb2d04ae2cda04fc63500e6027c42780a51311029e126810b0f8a092412a849a814b099c04fc0350a82027c3e180a512260ef41a582ab063e346c45f8c3511be329c0a880b30b26132428c8bf50db6302444e8432814b027c01a87c30a82244c01a809f0f8601cc1de8c8d069630d438982ab09821a3c22c81cd016622343c7887f0a321a4a04fc63500e620c43c7888d006a207440381dd052e027c3dc8067067a029462082fb07be2aea052c073111a027c63c8988813f00d4039881d0f1e201c14b883103ba0d3c04f8035067e17bc6658c410e1202ca04fc035103a20c440381dd11620cfc598408d89c2029a039c073014a027c05f834b115e023401a83cf04ce03c205fc035014a202c05f837f101d02fe0528035013e202c05980bf0f4a04842e840a580e6027c05980a517ea1b6c38b838110aa1d44238884a814b0294039809f016603b42e480350696027c05984c90a3a2fd436d8c09055610cc039861d0e0204747038559071a16d4238847707b6066c12f82570b1103b605985c901da02cc5fa86db07121c5c3a880ef88e220a2076c7bb19761c02052c073013e0d3c05280bf03760f841ca80b301b213241c088490ff216641d640bf84ce01ce05f809f006a01cc1e7868101e103661c08854817f036404f80b317ea1b7465086bd017e01cc34083810f561fe42e4841481b302fc1c08782817f01cc340809f0166132428e80350f86333c0628bf50db61b743728c090e2e1af432b8157076a181c2e487010c420e2412f82570f4e03bc0b08d9080e700d403987dd0efa207c04f840c80e7150406c81c1017e370c1a5807281b3054404f80b30b92027c05980bf0c3a1504380811d01b203b41e640d9869617d205fc09f016602fc5fa86d90db6302423d815718360ed205fc34f013e02cc30e8bf50db6302438b85e70b921c04245811d07da172428e80bf0c0e188412e825f04ae093c4758b8d124a2eda05fc791101220cc19f829717a1027e05f834b013e03644578135011b00d428e808c826b027c01a87f3017e03641a588af12da0ef41558d1b026a0bb408e87dd046e1e9206cc09f017e147401a80d90f86207c4b9880e81b3027c05f851d006a1504046834b006a0ef40e68d36813f02fc1a5809f115e036404f80bf006a1f0c0ac83c1069604d4281852b035e03141c087830ff22554425413582b61bdc4f740d9813e02fc49e80350f860d2c63886dd0d7a32841c087830ff21eac06c8414813f02fc09a809f12da0ca209ac0bf013e0d2c09a80738a82070403983e1072a0b3209ac0bf013e0d2c30e854102ba) (ReplayFast.packedGroup 6 0x4c09c41cd802614f20e5c0130bad06ee0098644835b004c49a419f802635720cbc013032d066e0098d0a82cb004c2b640238026008a06cc637105e036401a8389008d036631b8888819f03640388035008e019c0678165077e068c1504165836e01c4033855a819f004c03380d9036e134c0ca80d102ca11741f083210336210c3a1883d019e16cc1fb890a833703640db819501a2059403381d509a617bc0cd8547032a0edc068419d9a621a6c30c419b806a011c4038911076e0a345d1416582ca019c2f78395077e251c31587210d2e066c42189110c31066e1df894702ca019c01a804703360e0441a419b872a17bc31587210d2e00d4023833107021fe20b2c0710f7201c403389bc81b301c40ca80d101b2019c1cc40d9832a034406c816504ea019c3f04165832a354406840d980e2019c4d240d1911a18dc44580710f7603440b28067006a011c3f88845066a066c1df80d88337004c0db80671b961d9c28e80cf07ee13b20b2c0670a3a134c4228833170e1c44044854481a314746ee86dd194206640388067108a0594647811d0166377c43780d11345065643c8877032a18dc43a4195832a019c41d89c90ffd065603887b082d3347c43640db8a422292038c47101b60d3c1a886370c6a01c44af40db83760f8406d8635016611dc31b8071072a201c144880481b718d403880db06a200d4023822f100d036e00986370c6a01c40dd873708ee201c40281690ffa019c3ed84d10fee20241dc8dd2814f091c49f406d97be01b45e74097812e094412e8bde812f2e6412b8b8881272f7c12f8aee80f3093c5d84071814e0d3c0a886370c6a06ec01a819d08e2066c1f0807912da065429881ef01b61554516812b00e203041008093012e072c4bf8515031612dc0fd419d84ce029e0dd8035014e22d403c8351032a07bc2ab819d047a24540958105042906760dd80a7116a0d440ca803500f207bc48a821500fa23342ac8581184a38ac31b8105016618d40958365056604743e584bf0435029e0ce80a701e106760538035003d029e0dd8035008e029c01a804715b200d433c81050415066e0dd80351162066a0c6c035031a011a0cdc3e1032b00d40cd8195077a12f40784195833600d40788095047e15740ca419b806a2b64023419583fe08820afca370cce266204fc8a9013e0b1a09ac0350979037606e874881e30994125804681bb00d402381d703a6092a05dc01303ae33c200fc1eb007a04aa00cc3c51452170c31340138ade004c00c80dd0ace007c121815f07d1004e009801f0f9a02ec09540dd81ba03c431c40dd8f9a037401a8dfd0eba00641f38e3f026903763b280670e8a1f343a7851d09a600d402380dd08c2119c64c874d0e561b6c6f4843f05b61cb200cc01901e3118c06e40218d961bd200cc75d004200643a587651ca61da2010c0210eb901b62fd8be48043008403380b30ed225a43a240218eca006631980f10026008400f80190ed21d4c399875d0c6a248c395806d0202154a078c63501e218cc3ae40f18026008400f80190ed21d4c28c84d30e9603745fa870d0dba1b943a386bd0d5e03c43a088db0e8a0cbc1d084f507ae1cb422482950e55058621d887282af2afc20c8bda826b159c00f823f024104ae1268269008d04861358ad7008d03c62f78cb880cb132428c84f51931011e023881103360192023c065008e03c43ee81b7103e262c40f83b700c903c640f83bb00cb019431b881b0c6a03c440e40659022019440d8cdb0256207c09a8d1e81e31bfc40f4065903e204402380f102421f740ab87a50dfe01920abc4d505521b64372869519021abc0b08157101a1bb46a3880e82c318b431786070c1e17cc40e880f11b620320abc147065a115c6794121808e065426c40f19022202c078880d02421f7426984a305521b640ce8974824317bc509804700ca1e9426a82a906ee1b644078c81199e394446840f19016011c2f9833906461e9407887dd1a720192078c80b0be62fcc19287f280cb06c433140478242206c03280f1101a019c0e28047103220440b0881d06f6203c0ab881e82c3207c3be8121103603c4406806710220a5403281c5008e20645fa86e50d5e14644b983a5101e0f5c03788db101503c603281211036134c3be80f10fba071464880e10db237943e740f18242206c032804710322fd437286af0efa03c407ec32f19a90196090881b09a603f4226877d02c2205428d80d70db21b7464086bd1942067c4088067101a207c68084f1101e1f744668c870f4a050c6f48c1f17f223a4204857100ca0edc6f3873a833f048440d877d02c2205426980d70db2207c691880f033e306c3ee419f8242206c3be8c790c8220320b0c45b01f90486713881f15c604843ee8cdb0256055e1c2880b074a1bb43448d1e824304843be4135868a1fca078c811036603c207ec0fd103d03c602380f081fb205c3be80cb0b6603f440d8453116d04461b6819e81fb336c3038e210efa16cc06585ef08a903561d2869309d2139c13c84a51a9d011e40d877d008e035440881c9194e207407e837b0dda203a07ec81b008e1df406a81c9194e207428e8811101a19243f940d58366019c0ab87a5101a205446e87f2808f206c269877d1016035440a86310dba1af465080470366019c3d2880d02ca04446f484f9023a))) (q (ReplayFast.packedGroup 6 0x2b640fd404980ba01a423c8633009e17bc024878f074a023a027c05d009e012407b83a51a62036c39086bd021e345c41f8803065e18cc22f847302d1043e024804f00ba0e9406d839e81ef0d2c02e804f00920f3c69887270d5e036c3f58dc50c9d036e3038d310e3e1c8c32a87210d7a30242f782c109c6057429b847d099a0dbc2e48d1f01b60eb421c86f518460474190834507aa169c08783f10876048c33086a70b36162c25581431b16060c0de806301ee1dea02ec04f0c66047c0b3805d18da0e1441181310fbe0e9c25885968263138c0da814d1a2a0e540fc405d8272039408f804f09c618cc237853b08fe14940c3800908c611cc0c58131033a05241368895027a16f42f285bf03120f940a684c70846104402e80e6833b09c4061418b8a4a13ec31f8a1d18622b640234189870a1f7a0c3c11f070a013c0da8139023e1f7c1d38aa90e4e1abc62587f482cf0dec08f414988de11cc61883188273047c1c284790efd047e319811f08f21e3a08fc633074a17bc024808f8e3a061a027c633009e023c2f784790f1e0d1c0c4404f811e013c31983cf068e0e1423c8338811f013c31983330f71013e23c83a5011e013c3bb8d310e4e1abc62587a280d31374292846f08f211cc31d80f104da13bc56c404f811e11e4027834706f6245c3c1404f823e013c23c8069074a023c319813905560c042f081e90b0a0bbc1fc8321122e0a92027c11f011e18cc0274069811e047c26e852500d20db2027c04f066101a608f8479011e1374292835d029201a43c0408f823e18cc3dc8633100e0f3c31984790f1e023c1d2834709b617bc67b8bab0d56171c650867f14fd047e319811f02ce1ee42f78347100e131419882ff03ca214c6e0878f031313dc0c3c46310fd059e1d2863306920e943198167068a238a0b3c3a502ce0d0c68f4167874a18cc4428d310e4e1abc66c8348823f0e9431983cf023e22143da883f0bde1ef4698860709b6051c0ce872103121af465086971a420bf42e3829f112604740b382191005047e1d28633079e061c3dc8dc710861ef40a3811f10a6235c56387210b8e328434b867703160bf208fc6330f72210c6e3835d023e24ec3c7411f823e119443f418b853e0474449411f81ca14dc36f8147099a11f435e8ca10d2e12ac69089450cee317c30c84070b9a047c0254187874a1ef468f40498c6611bc0248873030e1ec41a383a5047d061e43b83851052138c0c381b50fd20e9c11f83450ffd061e1b7811d0012062c3f4883b029a0e840fc404988e61374292863308de21dc43285ef0092002423184790fd221c43c48407055e1ec40c3837b107631e442542af80121fa443284d7029a2584157813310520cec4d5839507363194425404988de219426b863310ee13742928375059606d43f48aa9070a1c8441486bd026636fc02485c714de20ea1bac46f0f620d1c02787e90372245c3c4436f914e0f446db436d86f620d43d5814910a90d960138351848e093c51e4111877616cc088862e86731dfc4128831122e20ca12ec25d13aa095c4f3425d84a2097451e40fb8a16142407d8338869f0fbc33d4021804234c20b4c16910d10d263d1834706910d2e1d183a50fe10d26254880283f3347c0fc88a680d31ef448b87bb00d22112152c7870ef61e443c784d70b32181c0c4423f91de21e20b4c16910dd08ce119825704ba2aaa119cabf04a22aba0e7c099048208fa003c6870e0608cc15280070aa2073a19ec24b0a290ce653d8a790a290cce1c287a686630d1c3f787f10fb633846338e3c865b038436c866f0d8a035c24e8cfa810b104c042432982e20722193c305071d07560ea8bd5048e2ef20eac25703a9049e444812710bd067e2ae8431033d0c9601a863886470c8c423838110c10c8e1c3837910a509162f784d30d4102e612280b8863f09142ba401f848a007a18ec2451be50c6e122865282b709140ad40478886011a009c013008d04b6122812c8187091406140118022011a18cc6d3008d0c4612286f6806b00d40234301848a1bb217dc76d008d0b761228cea85b7091448c42d1848a19d2166c2450b690b1e122838c831f063c02342a1848a316a146c24506e90a2612283f284f309146ab427585a2011a138c2450dc104be097804684db176402341cd839a011a135c523008d09a612282fa84cf09146d04265848a12f2130c2451c65096e1228c74849b09146c941bb8376011a125c2451b2d09061228db2835b06b4023423f848a238211ec24511b108ee1228c5c8473091461242378daa011a11ac2450a9508be1228c3683cf079c02341f3848a07ca10dc261008d082e11c8046815f02bc02341ef848a07ba0ffc2450475030612280c083f709b402341e983d2011a055c0ab008d02c6058804683db08d402340b5816a011a0f5c437015907961a28642832b00d40238499032902e649980b9032e02541b841e18e3a129413c41918322008a0efc25715f50776568825715a907561278bae81a307540688bde83ab091c12b8bc0832b02cc074c0e904aa095c57c8aff09122b32074c95704be23aa06cc06d049e2edc5d685fb176503461278bb2819f00d40528046815b0654067863700e21edc06880ad0fda20140a285ef1a3211b443540ad81b218dc03881b70c9a03a2009c0130159063e009818e8273) (q (ReplayFast.packedGroup 6 0x67e31b88510c6a2154033883509a6214c0c08dd2833b06743fd40018af210ec2d68c2d000106760fa8836831701243c841878bb6175401581648033301c00c401d803a0bb400f415f805617a209cc6230c3503ee1a981630b4a007a05ec01f1c260072040c48910e500c63c78e530f2100be177801e805b38041594027874a367a003c02708fe001c524846908da109401684b9005e0bac6078031006a07244dc891b1382263c11587928063001c23f8a49088e0242017c007005a1214346800704b600d423f8a4908d211b421284b9181e07244c7818b137100b623f84831c09009e00380450b06061c23f8a490a16335c2378638800f104c286850b08d60204160802f05ca0bac16f8031006a04e405e802d01f628dc5158d5310ee10ec4a6821b004e0dcc1b18901118a0e4419580070d3903ee209846b010200bc17282eb05be00c409c80bd005a143427e815f033a089c07d419d82be04e405e8081006200d401782df05d611ac286850b08fe067c465819d0436009c1b982b1117a0d8c529419f882611ac040802f05ca0bac16f8031027202f41ea802c82bf104c2358081005e0b9417582df006204e405e802d006a067c10d8027100e089c0af8a4a833f0f5448388cf044e29d421d895a805b00d45178a5714c6291c30f815f004e086c4a8843b120e235414d802c82bf00d4286850b04620d8c1b986cf120104e62858081005e0bac27e8626817b02040188035005e0bac172847f150a28f452e83d50562089c53c403180620246048895d04ae2532048c25504be28f2018c46b096a12b41b280bd020a10aa017c02f006228f41b2825f038e2532018c02f010204e417382e1058211ac20980350062009c0e38a2f133228dc5158a3d129a00a421d81db0ffe216435a83430cba3562018c081027200bc17382e105821434285823106e628bc4cc8a37145600c41b18035108e1fe41a1832b1ab2001c32c402f810204e417382e10a1a142c0d1802f004e0dcc0af835103a602440cf82731301067e0cf827312ed067e01a84b5096e12e42568363033e09cc493419f87aa089c45e415f825600be040802f02720b9c0e3895112ba095c01a83d512b6089c3fd4139896a12b4215815f0272071c0138a4303a602440cf415f8352057c285847f09fa189c0d08a3c835304e40e38027048e06a20e3c46b11c906a6239850b09fa189c19241a18c3e221209cc08108d6142c27e862708fe04e44398885033a25740178a3c833b067421d861f14ed067630f8962827302040d08139033a02020d0c963033b00bc0af4139928212244ac4081834609a4241847f010216042f44081838e067401a81a3010201f40544081806a068c04081091ac502060e381a1010206744a189c5137e04e44e5861f0ae5068e25684b50855020651f84b5095a34f4082846b017a009c0e9809114b6067452d819f003e0b5c040419d8a1613f4313847f133228f46a9815f0339068628584fd0c4e143423f89a1150229d407d82d704c5067e139898c833b290c16b88f0831f031c3e3418b859e047a0c4c843066a1ee20b1c14302c6045c16a801e830f07bc01a4169860a037a0b3c2f3058a007a0adc01f184e00720a4c1331c71050e17a8569003d04f616f8a28827326fc4c78489139503ce490807e803f047c31b80f3023e00d400f80f081e7047c01a82db0292050c08f803501e6039431a882f0272013c6f68669018504e609e811f016636d426481388293050c07980e50382047c01a8149012a24b42ab824d0149052608f803501e60a3c01a8ad104be2d6a0a1c13d105e208408f8635106620c426981430a3a1e9c65488cd1045050e09e882109aa047c31a8cf9106104f608f8637023e019c41740ef877603ba079c0f3023f031c41240f38efe047c07941398fbe20cc2478820823f06dc31b882f00e2019c161883281e71dfc31b863500e203cc417883300ce0d5c3b582c281e700d40d1883081df306c36c854909d613a437d40d7885a0e8c066832d034210742538450818f20cc09c883301ae1f7c07780c70efe0334233882a81df035c3ef83a714161b642a484eb09d22f145fb40d781e6208409e882f106617cc1d080d701de1e9c26a8d671062185427a866b193229bc28d814881df035c0798821106617cc09e882f028611244158d8701dd035e08f80d70f4d047e41980f31042208c6808725011204f4417814309aa326428d80ee81af20cc0798821104634040a1811f0a261c9404487210d7a04f441780f310420f3c2698a6f0c72035c0a4c5c719ae20a20a1c77f01e6208409e882f0c8220ca079c83301e604e6024882e81e703cc41580d50efe04e44118ccf018a05dc07741398c1e0e6c079882b02721e9c26a8130827303cc41581430272171432881cb10460e5c41685190dad03ce4198049105e0e94233877f08c2209c09c8e0f052a1b6464080f3018a333c46b882281e7209c70786e50cae03cc050845b10522f54027843b18622f4a09cc139104e0524230882a829320cc1e188230c1e04e4413813d105e16cc24f846b1051050e06a877e827b01244194139906601244178e0f10660f0c6418822826322b470a41238aae067a046c615011901ce1a58072823f01c40d4410f977203c207bc15b0259036e188831a811f00d40c7405d90e621ec6bf8868809f) (ReplayFast.packedGroup 6 0x7743c585190e1a1e420eec1ad194e1ddc3c8860f073627e4627878c83b70b242bb861f066e16aa0e5c0370a9e0bdc2aa800503e1000e00181ca82e7000c0b941d98006094a0d4c0030351063e001818e81f7000c07d41d5800623da0e8c0030651073e0018322824f000c09340a9800602a20e4c003118100160018004838b000c1a941c3800607120e0c003038506fe0018354836f000c42341b38006217a0d7c003106d06b60018784833b000c1ad419980060f220cac0030fc9062600183588187000c3d64031800600c43c2403f807e08e4027403f88e208e401f80c2800f11fc003865e82e301041a780ac82d7000c4314149842a027a098c4d10262322c1544143832605aa096c221013d047e00181d08223166404f40f78006216a077c003013e067411640db83ce013a06cc2610149033e0d6804e815b21bc0678049015a033e0018856815b000c06780ad109221b408f884911ae1c94044886b01b603643d740db91ae1c940448c4f10d503666538bf510d1033e056886b0a3a1c3442440b3874a0a546ce40ad815a066405940ad8fce21ac056886f0f0e0e94320829518aa1bfc1eb883910da0cec46d80c6816702b4435886f0fce03bc3c340ad90de21ac05680b310d61f9c1d380cd894602e666c809e816711240698ccf10de17bc26987af10720e9467c866b10da348403285c7054621a2056c86b10ce21bc2388e4d10c9029e06681108147000c0e4409f813e201440480a70fb6028c077877a8147028c05387db013e201405987ff01ae02b2059c0a3014e1f6c40480b30db2282c06680ac8167027c402846d1c1e1ff2053c0a31012027c40280a70fee19043bd84710ffe38a4056c4671001029e001809f100a028c05387a310120e942f7834718aa0f5c05484710ffe146c4e786d7100206fc3fc40a78006028c40483a5013e20140568c55014e1fe432888db015225d43fa40a78146202404f880512e60ddc28c80a6815b028c40483a5013e1f6440240a79006329c06340a380061fea04fc00303ea1fea039cb5f0d0a2c52019c033006e013a038c00310c101be001863880cf264416989a680970c1418a82048083000c42c403b88de012443c4035800601ca016c00310be0e94233887d0bde394439386af19b22012001c1f90005007657f825715e5000e025806f03b218dc06c803b0082000c1b58035013e00740f782cd046a085200ec01d0c6e036401d804b00de027c0ec804100ce000c1b58cc30c6a01c401a85570ab20b444968215005a243c26f80f68097010402588e50c6a10dc056801c809700d40ec81428083033c00e8107009d00ee0ee801d806a01040ec804b003a013c01d80c2808318dc06c80350c6a07e402085810d3207bc00680a303260902051c035008216040f7800b0c6e03640fc86350d32330c166823d014e07640678239038205241d582f91122081410a40418c6e029c0fc81d901b2074c01a80410146140466180b90005028e31b80a703f2036406780350472028c06d8e2b19260dac6f081c10966073c0d740a7806a0c7403340a3816607e40ec8637006a08e402081ef014e04b405180e8825b033c0d980d9006a0b7c0b8836b124a04b41688c34825b00d42bd827d11220a5c0ed8092814f00d402081ef0ab2155c31a80a7000604ac016892c814f00d4051c925014d010601e804100060bc2037c1fb0069000e31a806705b20364095836906ce00d42bd809103f2033c155806f000604b40c48195036e092c28a852b0146075401a81e3076e1e0441d828f0b51028e05183351be90656037818900ce0b6406c80350af607e4155819483b708ac10c4195806a078c15a81fa8313019c01a82e1031104b6037806705c200d40968189847238aa096c06705b2036401a857b05560622037c03500ce0b7c11c823080cf18d400f806703b600d2033c01f00ce02cc01a81d900de15ea033c12d006a07642bd863504b6093411f8067045e065400f84e10475093601a82a10ab22fbc033823f83b6007a096c03503b215ec0fc863501b2330c146812d13de007c11dc389031108c601a80b3183a03a209ac231026a2afa118c24f04ae2ada10cc18d157d07ee0ea825f04aa2f520eacaeb04ae2bda06cc63501b2019c0fd40d9806a03640fc818103a9036601a8265006a07642bd8635019e036410c888d03660f8c3f742198c6a03640c441fb81b222220fcc3dd019d057e2aa855f02bd017e20784c700be16520fac0491011062e31b818b0f0907ae2708db8806300c43c641e585b20c9a06fc03701be15540f741e391161eec033838a823f0ddc08f41dd836e033a017c2d5005d076e1c4888883b30f7c067417382e607220e5c8590c0a19ea0e3c55f0ab2066c66b41a9911a012443041a39686095c59c419f84aa2a420c6c25704be2a320a1c0f102560b1c2c080a6826b091c55c40d9826a00d2053c0d904ae029a09ac381033d033e31a80cf006a04d40a1809504ce07ac472414381da00d209ac0350247048c5ad825515a9048e12f81dc817f0b7c3e9404b809e033c01a8261009617040ec803501e209dc12e809502460da41b3892d086202fa091c13501e102fe2ab8515024614ac2f1404b806a02fc078818d06ce0da40278095006a097413b8143007609e411d807103c614ac19e4025804a012a0d0c26f1699)))) (q (q (ReplayFast.packedGroup 6 0x3460838026819f11e401340cd81fe009a05ec109004d02ee0828026816f06e401340b181a6009a056c0b1004d02ae0d88026814f16cc0984053876e014a052c15f0bc902862df8138813b0034135409b801a073a041c4130105025e2098402812711840564091884a02b2043c429015901de03b80ac80f701ec056407d8be20c5a03cc2ad0556003413581cc80eb143c288809d06e101b60aa8340805700ac00686150de202dc13a816480bf02b423a802680b311cc05640538b663872021c6070c6601c201fc61d00dd00e62338026806705ac07b802f8bde029a008c045002229242c18b9f02a630f2008c91d03a6160c0228b9f002200bc313819b0b220522017ca49008a160c5cf8c31005e001c008894f03a600343138c070a0a18440cd813d0816231c08a8033043618cc23b802717da028c04f81f5028603ac1148225161900ce20588c7007215340738059006500e626f847700be028c019c12b0176039a017ca49194e01142c18b9f089d00b65a882c916bd004601c8011005a160c5248b9f194e113a016c039005a109465e402d805a13f42858626805b0044016802f02de05b417a402f802200e40168ca707fe027c20285590aaa001407c85f90a9e0d3410480cc805b17140088039005a00bc03e80771b9e008c09084850066189c5cf8559053a03ec0b18175029500ce68485010a0a18541fa402f802214d4296858f005e125a016c00d005a02ac027402d964e00e400d8011005a04fc0ba852d005f0064017402d801a00e400d8011092e10142ac801f0ad20b1415e82bb060618540dd40118072003470b8011005a10142ac857f006604ec078823702cd00ce01f892b009d00b60088e17005a00cc081803f813e067467e40339c2e013a016c09f0a5a11fc0088e17001a356c04381eb1a4a0fec249801700a601540bc8121008617540ce810d02b6004c61080bc8023385c01c8011080214d405b8615007210042ab890f003b090c0784011800a385c01c84270842004427e852d173e177400e818900660bcc6ff80d900fd004670b80390022101401681890072385c21384210022101401685dd0c4e142c002803305e603646ff8d2480670c24183402d8bba007638a82ee8023109c0028e1708fe124c63785df0c2a184400885c5092228ec0cd8c21062604b2008cc6f0356124c23f8427000a385c006801100ea03c40eb80ce802300e4006801101e606242fb819a801b0074027800d059a00740278581012600760068033005a37b448f846b164d003601f800d003a04d40168ded01a208e4235807901590076006802d1249003600e8091009e04ac125831f0c4e18cc2c0806d001a026c0f980050a2901b6027801d02560c7c313823d049600b449681ff0aca062c1448e0502fa07640e1819312fd01760df8ac0805b11dc050804f08e2025c0568c31005a01740364093812604aa02ec41902120172050c107012f03b4091847111ca0292049c01d063e189a036c09304aa077a02ec219031a067a016c02d04aa097c5ed401d803a0284027801d014214a4312852d0a5e292402e825504be01b40ab80ad08ee37ec074817316b50176524805d08ee097c056825502222f7a02ec0a11bf603a40e88122803b0074297805d1bd90076296852f009e292400e802d95da095c57c401d8a5a007423b802d0a5e05c200ec027005a14a40c5815d0a5a14bc0278a490c4a007404b828f15e1025e027825715da2bbc2fd8ae9012e252c00f402d8a5214b4297802d004e37b414c83830c4a007c0278af103162bcc524815d15da2bbc2fd8ae9012f0b641728ae7024a2b2a016c02d00bb14bc02e88e5007d017608380ec805b14a428b852d03ba00b464c86d90d8214b4297851708ee119c05680d5012e221c02e85b310f5035643c8da710e1025e246888f023a171c04b402d8a5200b444540978a5a14bc0278a4901d101c64468071012e01244444097835221fc0d388430be601c406a8e4d1aaa009c04b88768353119c0d441a7834e01c40f087350fdd07860f0887f08c601ba0f0c88d03f6009c0d38c7910a601c44a3839b01aa0784444846f10ed07ee038888d08e2012443b8e4d111106f60de8026834f069c0fd8027037a01ba0fdc07103f622340728049038507ee0d381b5111222340d881a9804e01c429c80b2834f069c0d488890f7201c4421888d03f313541ce8c55115a01320d3c1a9034e07040518ccf01a621fc444888d00e2393447c41a78352028c444807110a622341cd81a683eb2c045a3828716b907be27280ac81b30414027403f809e03c401f8233012a07d416e409788da02b201fc0d9007e07bc0c88419012d036606c804e83eb040c05241ef925e095c4978251172d01e620c8079048e095c5df41dd89a6133444141bf97c210645ee415782ae2f7a0d6c42b015902f60df80bc832311ac056418b8146048a0a9c2e70d3d050e54f8a9b1c622a9c552810b8b3e076a073c10b01ce009a066c2f506120bca03cc07917b5031e23b80ac8153054c0c840258b9a0092018cc73189d009e0c58031018e06b43c8878d019a1e040548026819b06b43c68791074a077430a8143019a1de20f3c8ed013d031e0d680c706761e442f7878d09a6077430a83a50cd6332c6c8878b03c7171c66641dd835a077406383770f0507763c181ad0f1a) (q (ReplayFast.packedGroup 6 0x5e23180328023300c6738284800f0014003400b813e0014008800b00d22922008c005002201bc2c18045000a241402f401380660652003c01100dd001623780190036024400b8583008a025c5f385c708de006c06a809f0b0601142cc84d70026001400380831242014402b85ed0bfa1c3c38886bb0112338c70782b910f9006e23780450b06004c06a801b012e064200dc133003605f40c1814d018d005e00b85270a5614bc1f6807101b2049c1bd88f50cf5005e00e8129002e008c05781ed0255008e2c180450026074c011814f008e00f404b801b198d011e0bf8a450309005e23780d5002e001400380c703261114655401d81aa027c237800b8146002a00dcd11148a325a00bc615005900062ce8000801f027c00785c7003e0cfc237819101aa116c2cc85ff0e521c44174887c802707bc2708096801f064404f801f001e166406a845b00260a6c0b580f70bde338c60b841e80272f8c1648bc8801f064400d800f0232309c1b380f10a26005c60e812b088e004a00dc00f0036185430980a08037006c2238c3d009d006e00b800f0b8e007c06a845b0036027c2cc872914720a6c07b401b81aa007c007846f0026307402781f70fae14fc063806680271704297800d0b8a176c24a8047078a045c1718137014a061c0098cbe802f003c2e0846f002e17a4270801981aa028c00a4017801e188c25784ad0b0203c400b811906ce309a00bc1f7009d003e29785c5038e1be466b8019057a184c0078191002e07c40874017801e006c00b801f001a00742c1809f1aca02d4041806b0b322b1416b8a94803b335c30986f9003900f603d803c809702b406d403d80ee008a01bc4ff1ad500b6237806e805302cc43c4015813e002e0058015005a372401480150446002c0168dc900fe2c7400a800b005a372405d808a805b084c1038b3480530054111807f00aa02ec58e80e9005a00a404c811318f20964066402d8176005407480291baa00d2014c0d906be018200ac02d0052005403f803d006e086c58e808a806f00f403f802d00520054005812b00aa00dc0e980e30616012c01181ed04160364030835f0349012e02a8037086a074c02581970a9e01b42aa8a4480970c34185812b01b201841af8b7116da0b2430f801f00e20b94042403d805a00a400a800b00fe00f409580e70132044c61f805b0aba31e456e403d807a086c688814304522dd45bc8b6500c62d32016c00b052e03b40918095007a03540604029801600b401482570346084c5ba402d80fe002c00a802d086a012c040807316c902061098b3b00e70b2400f402980fe002c00a802d086a012c17281e90d0600a41098b3b1686187c2be8b3f0b320242031c363021500a65a08b650052086c0d0402996ea187c2bb803715a600a42be86f316e6121c04b8090802b002c03f81e5005a10d400a804b968a084c5bc401580fe0b640058015064e171c16c8c3d005a00dc0258b7515a62dcc30f843b00e235940318b1707a60202031c1171561012e1098acf167e2d0c30f8573090e122405f8682802b01fc16c800b007a07c42aa8015009600b601682291309012e2ac8555009500b65a0821115450056005807f002a05a434182d7003d00560ba8c50801701fc5ac800b04922ce41068b2d002a2d1c076843516be2d6c2cf802d16a2375c0ed402d802a10d45af8b5b0c3e2d1c01682d9086a01c4684808d038900b616c80d902820d841818b54802b10d45af80370bd62d6c0918ad10c3e01c4031801505b20afc61e83d300e62d5c6b28160802b03645af8b5b0c3e01c468481d3136226cc5a8802d06be2d54043862707ea168400a8199011e0564054408796be187c038852f0a5a29245ab843b10e601cc172801e80c710d45af8b5b0c3e01c40318321180e1be428b85290a5a29245ab843b10ea21cc0398489017e0b940ba85b7005a063a005c07f01762d44005830b061a2d541af80d917fa00d202dc05b1c36096401c400b81762d4403f80e303fa044c11180e700162d7404385eb1a222d6c6eb8b5f0b3a076a05dc07f060a07940718222810f080c06f8239078e06b40f7818880ff03ac0438b5916a608ac54e807f017503ae075895316ce084c59e40eb96b2085c5a9407f852633f401b805500fe020c0f789b101c605440e540bb810e2d645a9822b153a03ac05d812281d7021c5ac8b5304562a7467e80bb15a22d6c5ae859d01aa385c0008b56810f021c113828301d62da40668281160503ae67e8087044e0a0c01b8213167a01544dc89bb00fe020c0f780eb010e089c1098b3d0a9e0a0a043ccfd16ce08941078aa316820154100803716ee021c0668b06810f01544e089c300fe020c04380eb8b260544071408b854e0dac06c406180c2022c56e406181b22d440758b6500c2027c5b18227163a2d82075c09f16a22a7c073821d126e2cba030c09f06be2d44113806116c10216684811a80c30d740c0835f16a226dc4da830f061a027c0308229043e2a7c597805502f600dc042808681d32dac599821f16a900c647e88b905020a2c01840d981d2214406c809e81d3215402481b681c31c14070809f0d5223b2072c6e50d5e079a06cc1b7052221540e48c5519ed020e072808280ff039403f40c781ca070a051c0e50145009e0638026816b02d401340d588e2009a069c101004d) (ReplayFast.packedGroup 5 0xd2c0ac8055000e03140518cfb110200ac4438c2f0125004e2a0803e802330e46be4001802a009c0088e0f0db2320401c8001002e05ac0d7805301ed000600080170072034c0228012802f004400b80ab006a006c00e8c550192338404f401d801e004400d8017015600d437f8071000200f43358023003e0cec58d801d048a078c4394023802e0544008801b015600d437f8071001a00040278023069a012c03980571a12027c2e383450489007600b80ab006a006c00886ff00e2000401e833b19da09142e38039199a1fac06b887a8037003c00b80ab0022134c43c87f10a36039464c4017801e005c43c80170022009408f80271c1e1b64360801b00621eea00dc0170072220200bc011004a047c01385ef003a0adc2e38017074a004400086ff00e201a4296803910f61ecc032883c802f383c36c86c11afe006c27a8016804b003c0138001002215040e084d3008a03140588025005a21c41d280a6805b146c6bc809e804b003c4408dab10f1007600787b103f220ea00dce4d0f75005e2d988448023005c0088049037a1eec05b87f1028a118c07088808023006c3f6801d1082005c008809e803b01bc00d81c1000200741a68023009e054400682ad013a04bc02d80d102550076007801b03821fb43ac8875002e000400f833b07460e14038888b0bde00bc43e802b1106077428f89290b9e1c1c00e87191755006e00b80ab0f6e0d1c26d8001111614dc2f7806f074a006c4208147005a007c028888308fa09ec35e8ca10d2e12ac5fc871b0cee10246798417004900b61d283470eaa0134390807d0d7a191a00dc00f000200f405587b7006614fc43a8045008e006c058801f00ea19942258882802f00b40ca8017036500060338039017a009c0678001003e01740078377008203dc47e81b280bb007c1bb80f70b6605aa016c0b703650006007802d004e018c025890501a2034c04f800f000201745f48beb15fa0a4403c400180f62f7c577800117b101ee007828105222c3c5648b1100f310ec020402d813e1664013401d8e0e1c4464080891afa3264445400f81aa027c00e829308b611bc0c8806b005a003c653859900f20d1466e407983aa06cc33d80f71a5a05aa03ac07501b101de35880d880e701e406c402b80560362036ccef01b101a660380d880cf0d7404d406386ba0bea030c35d072d017e1ae81c880b7073406c40578b0e036202acd4901b1014662c80d8809f04a406c404791b60362022cccf01b100f630a80d88067064c06c40238556036200dc3c301b1006607781ae801700341c38070800f31e406c4005987a0014524800b000e14940a9854d0ba5))) (q (q (ReplayFast.packedGroup 4 0xe9443a80010016024c43e85b30e3a1294008400b80120004002888b074a0a542f784d70016220c00688d71a6201c4028852d003e01a419d8c0a801b1c9c35780050012222c1d280b88017002c00780050012222c43a83a5004201c400683ef0a3e1d6c3ab88d71c7635f4279860d0c1616c40098c2f17761b34373843c802700342e685cf0dd61a941c8400b801e0014004887500021c8435c84cb013d0026319804900e2002c3f8854d0011002e000846300922204065803b052a01646bd86c70cae1afc3dd81b5002900160028345013d00160028711011218c400d4005802600042a08017003a006c31886e50d5e002c00280230166171c0008c770fe2001c0518025110e38ac705801f0a5a172c03840258b92173c0388047003d008e000801b0c621b94357805f1961005e0098017003b006c31886e50d5e007400080fd1089007605980008037003c0148000802f0004059800f0b8e00042a088790c620a5437286af18ee0f5c3f880610a7e00cc00380a3002e007c2e585cf00e2221c01b803d0895005e1a6806c8027003c26980010a82364430088790bda12946e586310dca1abc009801f052a31dc1eb87f100c2001c03b834d0145004e000801300e20a54007800110f218c437286af0db6302436c86c10ece15041eb8377072a) (ReplayFast.packedGroup 2 0x24c0d98de9035d000e0498005000200640078005000205ac23181b3008216e40ca80930016383c37286570db232040228003018a01c413f80f500d6027a005c00f000a010423181b30a3625cc0b54003801e001423181b31c1e1b6c60480dd0056011c001801e8013010c2f78d4e800b003c00280091116)) (q (ReplayFast.packedGroup 1 0x5ac00081d502ee00240d94003801e00140b584630bde002c00080030146024c02081b31c1e1b6464085b90986001c0ca400b88c6000400180050186) (ReplayFast.packedGroup 0 0xf000a010400180f7085a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22131 : (runProg 6 (evenMask 217) (s22131,get4 s22131 0) p22131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h60 h64 h78 h84 h87 h88 h104 h120 h124 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u104 Z2874 104) 120) 128)
  have u118 := (R u128 (R u120 (R u104 Z2880 104) 120) 128)
  have u116 := (R u128 (R u120 (R u104 Z2883 104) 120) 128)
  have good : Claims4 f s22131 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z6386 u118 118),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,Z1780,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z189,(R (R (R Z5177 u14 14) u78 78) u127 127),Z189,Z189⟩,⟨(R u23 Z1158 23),(R Z6682 u116 116),(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u109 (R u107 Z2139 107) 109),Z3498⟩,⟨⟨(R u104 Z388 104),Z5715,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1385,(R (R Z7056 u16 16) u88 88),Z1385,Z1385⟩,(R u109 Z2316 109),Z3830⟩,⟨⟨Z614,(R Z6150 u116 116),Z614,Z614⟩,⟨(R u30 Z1528 30),(R Z7411 u88 88),(R u30 Z1528 30),(R u30 Z1528 30)⟩,(R u113 Z2557 113),(R (R Z4756 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5115 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,(R Z6436 u118 118),Z1004,Z1004⟩,Z1867,(R Z3179 u64 64)⟩,⟨⟨Z247,Z5256,Z247,Z247⟩,⟨Z1255,(R Z6769 u16 16),Z1255,Z1255⟩,(R u43 Z2214 43),Z3602⟩,⟨⟨Z475,Z5974,Z475,Z475⟩,⟨Z1413,(R Z7228 u88 88),Z1413,Z1413⟩,(R u45 Z2335 45),Z3883⟩,⟨⟨(R Z749 u16 16),(R Z6214 u116 116),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1579,(R Z7502 u88 88),Z1579,Z1579⟩,(R u113 Z2725 113),(R (R Z4904 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5133 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1093,(R (R Z6484 u88 88) u119 119),Z1093,Z1093⟩,(R u104 Z1970 104),Z3323⟩,⟨⟨(R Z298 u78 78),(R Z5367 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1307,(R (R Z6826 u88 88) u119 119),Z1307,Z1307⟩,(R u107 Z2238 107),Z3680⟩,⟨⟨(R Z511 u78 78),Z6034,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1429 60),(R (R Z7315 u16 16) u116 116),(R u60 Z1429 60),(R u60 Z1429 60)⟩,Z2435,(R (R Z4140 u14 14) u78 78)⟩,⟨⟨(R Z825 u78 78),(R (R Z6274 u16 16) u116 116),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1604,(R (R Z7623 u116 116) u118 118),Z1604,Z1604⟩,(R u113 Z2928 113),(R Z4950 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5155 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1127,(R Z6560 u119 119),Z1127,Z1127⟩,(R u120 (R u104 Z2081 104) 120),Z3420⟩,⟨⟨(R Z351 u87 87),(R Z5410 u84 84),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1342,(R Z6954 u116 116),Z1342,Z1342⟩,(R u107 Z2272 107),Z3762⟩,⟨⟨Z579,(R Z6092 u119 119),Z579,Z579⟩,⟨(R u30 Z1468 30),(R Z7343 u16 16),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u113 Z2513 113),(R (R Z4182 u14 14) u78 78)⟩,⟨⟨Z905,Z6320,Z905,Z905⟩,⟨(R (R Z1672 u88 88) u94 94),(R (R (R Z7679 u88 88) u116 116) u119 119),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,Z2992,(R (R Z5061 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z5087 u14 14) u78 78) u84 84) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z991,(R Z6402 u88 88),Z991,Z991⟩,Z1807,(R u45 Z3115 45)⟩,⟨⟨(R Z193 u84 84),(R (R Z5185 u14 14) u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u23 Z1166 23),(R Z6715 u16 16),(R u23 Z1166 23),(R u23 Z1166 23)⟩,Z2175,Z3546⟩,⟨⟨(R u104 Z397 104),Z5772,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1390,(R Z7108 u88 88),Z1390,Z1390⟩,(R u109 Z2322 109),Z3859⟩,⟨⟨(R u45 Z631 45),(R Z6158 u119 119),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u30 Z1537 30),(R (R Z7429 u88 88) u116 116),(R u30 Z1537 30),(R u30 Z1537 30)⟩,(R u49 Z2576 49),(R (R Z4760 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5119 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1008,Z6444,Z1008,Z1008⟩,(R u104 Z1881 104),(R Z3232 u64 64)⟩,⟨⟨(R Z273 u14 14),Z5270,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1279,Z6779,Z1279,Z1279⟩,(R u43 Z2224 43),Z3614⟩,⟨⟨Z488,(R Z5984 u88 88),Z488,Z488⟩,⟨(R u60 Z1417 60),Z7255,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2358 109),(R (R Z3979 u14 14) u78 78)⟩,⟨⟨Z773,(R Z6238 u16 16),Z773,Z773⟩,⟨(R u23 Z1583 23),(R Z7526 u116 116),(R u23 Z1583 23),(R u23 Z1583 23)⟩,Z2754,(R (R Z4909 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5139 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1098,Z6496,Z1098,Z1098⟩,(R u104 Z1984 104),Z3357⟩,⟨⟨Z309,(R Z5373 u84 84),Z309,Z309⟩,⟨(R u30 Z1314 30),(R Z6896 u116 116),(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u43 Z2243 43),Z3707⟩,⟨⟨(R u43 Z531 43),Z6048,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u60 Z1433 60),(R Z7321 u16 16),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z4150 u14 14) u78 78)⟩,⟨⟨(R Z829 u78 78),(R (R Z6284 u16 16) u119 119),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z7638 u88 88) u116 116),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R u60 Z2958 60),Z4992⟩⟩,⟨⟨⟨Z159,(R (R Z5159 u14 14) u78 78),Z159,Z159⟩,⟨(R (R (R Z1145 u88 88) u94 94) u118 118),(R Z6612 u116 116),(R (R (R Z1145 u88 88) u94 94) u118 118),(R (R (R Z1145 u88 88) u94 94) u118 118)⟩,(R u104 Z2086 104),Z3437⟩,⟨⟨Z356,Z5497,Z356,Z356⟩,⟨Z1349,(R Z6972 u88 88),Z1349,Z1349⟩,(R u45 Z2300 45),Z3769⟩,⟨⟨(R Z590 u16 16),(R Z6108 u16 16),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1510,(R (R Z7359 u16 16) u119 119),Z1510,Z1510⟩,(R u113 Z2518 113),(R (R (R Z4188 u14 14) u78 78) u127 127)⟩,⟨⟨Z927,(R Z6336 u118 118),Z927,Z927⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7824 u116 116) u119 119),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2996 u124 124),(R (R Z5065 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5092 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z995,Z6410,Z995,Z995⟩,Z1833,(R u109 Z3137 109)⟩,⟨⟨(R u65 Z221 65),(R Z5197 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1206 23),(R Z6727 u118 118),(R u23 Z1206 23),(R u23 Z1206 23)⟩,Z2201,Z3560⟩,⟨⟨(R u1 Z414 1),(R Z5862 u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,(R (R Z7163 u116 116) u118 118),Z1397,Z1397⟩,(R u109 Z2326 109),Z3863⟩,⟨⟨(R u109 Z659 109),(R Z6172 u16 16),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 (R Z1544 u14 14) 30),Z7442,(R u30 (R Z1544 u14 14) 30),(R u30 (R Z1544 u14 14) 30)⟩,(R u113 Z2616 113),(R (R (R Z4767 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5125 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1042,(R Z6456 u88 88),Z1042,Z1042⟩,(R u109 Z1924 109),Z3237⟩,⟨⟨Z285,(R Z5353 u84 84),Z285,Z285⟩,⟨Z1287,(R Z6794 u88 88),Z1287,Z1287⟩,(R u107 Z2229 107),Z3620⟩,⟨⟨Z500,Z6000,Z500,Z500⟩,⟨Z1421,(R Z7297 u16 16),Z1421,Z1421⟩,(R Z2381 u78 78),(R Z4120 u127 127)⟩,⟨⟨Z808,(R (R Z6246 u16 16) u88 88),Z808,Z808⟩,⟨(R u23 Z1587 23),(R Z7571 u88 88),(R u23 Z1587 23),(R u23 Z1587 23)⟩,(R u23 Z2805 23),(R (R Z4913 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5143 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u30 Z1106 30),(R Z6524 u119 119),(R u30 Z1106 30),(R u30 Z1106 30)⟩,(R Z2018 u40 40),Z3378⟩,⟨⟨Z331,(R (R Z5381 u84 84) u127 127),Z331,Z331⟩,⟨(R u30 Z1320 30),(R (R Z6920 u16 16) u88 88),(R u30 Z1320 30),(R u30 Z1320 30)⟩,(R u43 Z2247 43),Z3719⟩,⟨⟨(R u107 Z548 107),Z6062,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1451,(R (R Z7332 u16 16) u88 88),Z1451,Z1451⟩,(R u49 Z2499 49),(R (R Z4164 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6298,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u30 Z1626 30),(R Z7650 u88 88),(R u30 Z1626 30),(R u30 Z1626 30)⟩,Z2965,Z5015⟩⟩,⟨⟨⟨Z164,(R (R Z5165 u14 14) u78 78),Z164,Z164⟩,⟨(R u23 Z1150 23),Z6622,(R u23 Z1150 23),(R u23 Z1150 23)⟩,(R u120 (R u104 Z2091 104) 120),Z3465⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z5641,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1356 u94 94),(R (R Z6978 u88 88) u118 118),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u45 Z2308 45),Z3800⟩,⟨⟨Z602,Z6118,Z602,Z602⟩,⟨(R Z1516 u94 94),(R Z7375 u16 16),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u49 Z2524 49),(R Z4692 u127 127)⟩,⟨⟨(R Z933 u84 84),(R Z6356 u88 88),(R Z933 u84 84),(R Z933 u84 84)⟩,Z1749,(R u60 (R u43 Z3009 43) 60),(R (R (R Z5072 u14 14) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5096 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,Z6422,Z999,Z999⟩,Z1853,(R u109 Z3151 109)⟩,⟨⟨(R u65 Z232 65),(R Z5206 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1215,(R Z6765 u16 16),Z1215,Z1215⟩,Z2205,Z3578⟩,⟨⟨(R u65 Z449 65),Z5962,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1409,Z7191,Z1409,Z1409⟩,(R u45 Z2330 45),Z3875⟩,⟨⟨Z724,(R Z6186 u88 88),Z724,Z724⟩,⟨Z1575,(R (R Z7479 u116 116) u118 118),Z1575,Z1575⟩,(R u60 Z2648 60),(R Z4797 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5129 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1078,(R (R Z6474 u88 88) u116 116),Z1078,Z1078⟩,Z1949,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R Z294 u78 78),(R Z5361 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1302,(R Z6814 u118 118),Z1302,Z1302⟩,(R u107 Z2234 107),Z3654⟩,⟨⟨(R Z507 u78 78),(R Z6018 u119 119),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1425,(R (R Z7308 u16 16) u88 88),Z1425,Z1425⟩,(R u45 (R u43 Z2395 43) 45),(R (R (R Z4127 u14 14) u78 78) u84 84)⟩,⟨⟨Z812,(R Z6254 u16 16),Z812,Z812⟩,⟨Z1591,Z7580,Z1591,Z1591⟩,(R u49 Z2908 49),(R (R Z4919 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5149 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1111,(R Z6550 u116 116),Z1111,Z1111⟩,(R Z2048 u119 119),Z3412⟩,⟨⟨(R Z347 u87 87),(R Z5401 u84 84),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1335,(R Z6934 u88 88),Z1335,Z1335⟩,(R u43 Z2251 43),Z3758⟩,⟨⟨(R u107 Z557 107),Z6074,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R (R Z7338 u16 16) u88 88) u116 116),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u113 Z2508 113),(R (R Z4170 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6306,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1657,(R (R Z7668 u88 88) u116 116),Z1657,Z1657⟩,Z2982,Z5049⟩⟩,⟨⟨⟨Z178,(R (R (R Z5171 u14 14) u78 78) u127 127),Z178,Z178⟩,⟨(R u23 Z1154 23),(R (R Z6674 u116 116) u118 118),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u120 (R u104 Z2095 104) 120),Z3491⟩,⟨⟨Z380,(R Z5671 u127 127),Z380,Z380⟩,⟨Z1361,(R Z7018 u118 118),Z1361,Z1361⟩,(R u45 Z2312 45),Z3814⟩,⟨⟨Z608,Z6130,Z608,Z608⟩,⟨(R u30 Z1521 30),(R (R Z7390 u16 16) u116 116),(R u30 Z1521 30),(R u30 Z1521 30)⟩,(R u49 Z2528 49),(R (R Z4751 u14 14) u78 78)⟩,⟨⟨Z960,Z6372,Z960,Z960⟩,Z1771,(R (R Z3047 u124 124) u127 127),(R (R (R Z5077 u14 14) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z986 u84 84),(R Z6390 u119 119),(R Z986 u84 84),(R Z986 u84 84)⟩,Z1781,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z190 u84 84),(R (R Z5178 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u23 Z1159 23),(R (R Z6690 u118 118) u119 119),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u109 (R u107 Z2140 107) 109),Z3510⟩,⟨⟨Z390,(R Z5716 u127 127),Z390,Z390⟩,⟨Z1387,(R Z7058 u16 16),Z1387,Z1387⟩,(R u109 Z2317 109),Z3848⟩,⟨⟨Z615,(R Z6152 u116 116),Z615,Z615⟩,⟨(R u30 Z1530 30),(R Z7419 u118 118),(R u30 Z1530 30),(R u30 Z1530 30)⟩,(R u113 Z2558 113),(R (R Z4757 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5116 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,(R Z6438 u119 119),Z1005,Z1005⟩,(R u104 Z1870 104),(R u128 Z3185 128)⟩,⟨⟨Z263,(R Z5257 u127 127),Z263,Z263⟩,⟨Z1275,(R (R Z6774 u16 16) u116 116),Z1275,Z1275⟩,(R u43 Z2221 43),Z3603⟩,⟨⟨(R Z480 u14 14),Z5976,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1414,(R (R Z7234 u88 88) u118 118),Z1414,Z1414⟩,(R u45 Z2337 45),Z3884⟩,⟨⟨Z750,(R Z6222 u119 119),Z750,Z750⟩,⟨(R u23 Z1580 23),(R Z7504 u88 88),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2726 113),(R (R (R Z4905 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5136 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1094 u87 87),(R Z6486 u88 88),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u104 Z1973 104),Z3324⟩,⟨⟨(R Z299 u78 78),(R Z5368 u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u30 Z1308 30),(R Z6843 u116 116),(R u30 Z1308 30),(R u30 Z1308 30)⟩,(R u107 Z2239 107),Z3683⟩,⟨⟨Z512,(R Z6038 u16 16),Z512,Z512⟩,⟨Z1430,(R (R Z7316 u16 16) u118 118),Z1430,Z1430⟩,(R (R Z2456 u40 40) u64 64),(R (R Z4142 u14 14) u78 78)⟩,⟨⟨(R Z826 u78 78),(R (R Z6276 u16 16) u116 116),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1610,(R Z7628 u118 118),Z1610,Z1610⟩,(R u113 Z2937 113),Z4960⟩⟩,⟨⟨⟨Z141,(R (R (R Z5156 u14 14) u78 78) u127 127),Z141,Z141⟩,⟨(R (R Z1142 u88 88) u94 94),Z6562,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R u120 (R u104 Z2083 104) 120),Z3432⟩,⟨⟨(R Z352 u87 87),(R (R Z5411 u84 84) u127 127),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1343,(R Z6959 u88 88),Z1343,Z1343⟩,(R u107 Z2275 107),Z3763⟩,⟨⟨(R Z586 u16 16),Z6094,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 Z1471 30),(R Z7345 u16 16),(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u113 Z2514 113),(R (R Z4183 u14 14) u78 78)⟩,⟨⟨Z906,(R Z6330 u116 116),Z906,Z906⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7680 u88 88) u116 116),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2993 u124 124),(R (R Z5062 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5089 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,(R Z6404 u88 88),Z992,Z992⟩,(R u107 Z1818 107),(R u45 Z3117 45)⟩,⟨⟨Z194,(R (R (R Z5186 u14 14) u78 78) u127 127),Z194,Z194⟩,⟨(R u23 Z1168 23),Z6717,(R u23 Z1168 23),(R u23 Z1168 23)⟩,Z2176,Z3547⟩,⟨⟨(R Z400 u88 88),(R Z5788 u127 127),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1391,(R Z7110 u88 88),Z1391,Z1391⟩,(R u109 Z2323 109),Z3860⟩,⟨⟨(R u45 Z633 45),(R Z6160 u119 119),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u30 (R Z1540 u14 14) 30),(R (R Z7430 u88 88) u118 118),(R u30 (R Z1540 u14 14) 30),(R u30 (R Z1540 u14 14) 30)⟩,(R u49 Z2578 49),(R (R Z4762 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5120 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1009,(R Z6450 u88 88),Z1009,Z1009⟩,(R Z1887 u116 116),(R Z3234 u64 64)⟩,⟨⟨Z276,(R Z5276 u127 127),Z276,Z276⟩,⟨Z1281,(R Z6781 u88 88),Z1281,Z1281⟩,(R u43 Z2225 43),Z3616⟩,⟨⟨Z489,Z5986,Z489,Z489⟩,⟨Z1418,(R Z7293 u16 16),Z1418,Z1418⟩,(R u109 Z2360 109),(R (R Z3980 u14 14) u78 78)⟩,⟨⟨Z774,(R Z6240 u16 16),Z774,Z774⟩,⟨Z1584,(R Z7567 u88 88),Z1584,Z1584⟩,(R Z2756 u56 56),(R (R Z4910 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5140 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 Z1100 30),(R Z6514 u116 116),(R u30 Z1100 30),(R u30 Z1100 30)⟩,(R Z1994 u118 118),Z3372⟩,⟨⟨(R u23 Z310 23),(R Z5374 u84 84),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1317,(R Z6905 u88 88),Z1317,Z1317⟩,(R u43 Z2244 43),Z3708⟩,⟨⟨(R u107 Z542 107),Z6050,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1440,(R Z7324 u16 16),Z1440,Z1440⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z4152 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6286 u16 16),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z7644 u88 88),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,(R u60 Z2959 60),Z4996⟩⟩,⟨⟨⟨Z160,(R (R Z5160 u14 14) u78 78),Z160,Z160⟩,⟨(R (R Z1146 u94 94) u118 118),(R Z6616 u118 118),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,(R u120 (R u104 Z2087 104) 120),Z3460⟩,⟨⟨Z359,Z5609,Z359,Z359⟩,⟨Z1353,(R Z6974 u88 88),Z1353,Z1353⟩,(R u45 Z2301 45),Z3774⟩,⟨⟨(R Z591 u16 16),Z6112,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1513 u94 94),(R (R Z7372 u16 16) u116 116),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u113 Z2519 113),(R Z4307 u84 84)⟩,⟨⟨(R Z930 u84 84),(R Z6340 u119 119),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z7843 u116 116) u118 118) u119 119),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2998 u124 124),(R (R Z5067 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5093 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z996,Z6412,Z996,Z996⟩,Z1837,(R u109 Z3139 109)⟩,⟨⟨(R u65 Z225 65),(R Z5198 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1207 23),(R Z6732 u16 16),(R u23 Z1207 23),(R u23 Z1207 23)⟩,Z2202,Z3561⟩,⟨⟨(R u1 Z420 1),Z5956,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1400,(R Z7174 u16 16),Z1400,Z1400⟩,(R u109 Z2327 109),Z3866⟩,⟨⟨(R u109 Z660 109),Z6174,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 (R Z1545 u14 14) 30),(R Z7448 u116 116),(R u30 (R Z1545 u14 14) 30),(R u30 (R Z1545 u14 14) 30)⟩,(R u113 Z2617 113),(R Z4768 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5126 u14 14) u78 78) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1067,(R Z6462 u88 88),Z1067,Z1067⟩,(R u109 Z1930 109),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z286,(R Z5356 u84 84),Z286,Z286⟩,⟨Z1292,Z6796,Z1292,Z1292⟩,(R u107 Z2230 107),Z3635⟩,⟨⟨Z501,(R Z6010 u116 116),Z501,Z501⟩,⟨(R u60 Z1422 60),(R Z7299 u16 16),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u45 (R u43 Z2383 43) 45),(R (R Z4124 u14 14) u78 78)⟩,⟨⟨Z809,(R (R Z6248 u16 16) u88 88),Z809,Z809⟩,⟨Z1588,(R (R Z7573 u88 88) u116 116),Z1588,Z1588⟩,(R u23 Z2807 23),(R (R Z4914 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5146 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1107,Z6526,Z1107,Z1107⟩,(R Z2020 u40 40),Z3392⟩,⟨⟨Z335,(R Z5388 u84 84),Z335,Z335⟩,⟨(R u30 Z1324 30),(R (R Z6927 u16 16) u116 116),(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u60 (R u43 Z2248 43) 60),Z3722⟩,⟨⟨(R u107 Z551 107),Z6064,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z7333 u16 16) u88 88),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u49 Z2505 49),(R (R Z4166 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6300,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u30 Z1627 30),(R Z7660 u88 88),(R u30 Z1627 30),(R u30 Z1627 30)⟩,Z2971,Z5027⟩⟩,⟨⟨⟨Z172,(R (R Z5166 u14 14) u78 78),Z172,Z172⟩,⟨(R u23 Z1151 23),Z6624,(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u120 (R u104 Z2092 104) 120),Z3467⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5661,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1358 u94 94),(R Z6980 u88 88),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u45 Z2309 45),Z3810⟩,⟨⟨Z603,Z6120,Z603,Z603⟩,⟨(R Z1517 u94 94),(R (R Z7378 u16 16) u116 116),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2525 49),(R Z4708 u127 127)⟩,⟨⟨Z934,Z6358,Z934,Z934⟩,Z1754,(R u43 Z3018 43),(R (R (R Z5073 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5097 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1000,(R Z6430 u116 116),Z1000,Z1000⟩,(R Z1858 u40 40),(R Z3153 u127 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z5207 u84 84) u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1218,(R Z6766 u16 16),Z1218,Z1218⟩,Z2206,Z3579⟩,⟨⟨Z455,(R Z5966 u16 16),Z455,Z455⟩,⟨Z1410,Z7192,Z1410,Z1410⟩,(R u45 Z2331 45),Z3880⟩,⟨⟨(R Z746 u16 16),(R Z6188 u88 88),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1576,Z7490,Z1576,Z1576⟩,(R Z2651 u56 56),(R (R Z4798 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5130 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1089 u87 87),(R (R Z6476 u88 88) u116 116),(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z1962,Z3317⟩,⟨⟨(R Z295 u78 78),(R (R Z5362 u84 84) u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1304,(R Z6819 u88 88),Z1304,Z1304⟩,(R u107 Z2235 107),Z3656⟩,⟨⟨(R Z508 u78 78),(R Z6020 u119 119),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1426 60),(R Z7309 u16 16),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 (R u107 Z2409 107) 109),(R (R (R Z4128 u14 14) u78 78) u84 84)⟩,⟨⟨Z820,(R Z6256 u16 16),Z820,Z820⟩,⟨(R u23 Z1592 23),(R Z7593 u118 118),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u49 Z2911 49),(R (R (R Z4920 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5150 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1112 30),(R Z6552 u116 116),(R u30 Z1112 30),(R u30 Z1112 30)⟩,(R u120 (R u104 Z2078 104) 120),Z3415⟩,⟨⟨Z348,(R (R Z5402 u84 84) u127 127),Z348,Z348⟩,⟨Z1336,(R Z6941 u116 116),Z1336,Z1336⟩,(R u60 (R u43 Z2252 43) 60),Z3759⟩,⟨⟨(R u107 Z558 107),(R Z6082 u116 116),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R (R Z7339 u16 16) u88 88) u118 118),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u113 Z2509 113),(R (R Z4171 u14 14) u78 78)⟩,⟨⟨Z883,Z6310,Z883,Z883⟩,⟨(R u128 Z1658 128),(R (R Z7669 u88 88) u118 118),(R u128 Z1658 128),(R u128 Z1658 128)⟩,Z2989,(R (R (R Z5057 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z182,(R (R Z5172 u14 14) u78 78),Z182,Z182⟩,⟨(R u23 Z1155 23),(R (R Z6676 u116 116) u118 118),(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u104 Z2097 104),Z3493⟩,⟨⟨Z381,Z5678,Z381,Z381⟩,⟨Z1362,(R (R Z7027 u116 116) u118 118),Z1362,Z1362⟩,(R u109 Z2313 109),Z3816⟩,⟨⟨Z611,Z6132,Z611,Z611⟩,⟨(R u30 Z1523 30),(R Z7399 u88 88),(R u30 Z1523 30),(R u30 Z1523 30)⟩,(R u49 Z2529 49),(R (R (R Z4752 u14 14) u78 78) u84 84)⟩,⟨⟨Z982,Z6374,Z982,Z982⟩,Z1772,(R u60 Z3067 60),(R (R (R Z5078 u14 14) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z988 u87 87),(R Z6392 u119 119),(R Z988 u87 87),(R Z988 u87 87)⟩,Z1782,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R Z191 u84 84),(R (R Z5181 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u23 Z1162 23),(R Z6694 u118 118),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u109 (R u107 Z2141 107) 109),Z3512⟩,⟨⟨(R u104 Z392 104),Z5741,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1388,(R Z7060 u16 16),Z1388,Z1388⟩,(R u109 Z2320 109),Z3854⟩,⟨⟨Z616,(R Z6154 u118 118),Z616,Z616⟩,⟨(R u30 Z1532 30),(R Z7424 u88 88),(R u30 Z1532 30),(R u30 Z1532 30)⟩,(R (R Z2574 u116 116) u118 118),(R (R Z4758 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5117 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1006,(R Z6440 u119 119),Z1006,Z1006⟩,(R u104 Z1876 104),(R u128 Z3196 128)⟩,⟨⟨(R Z268 u14 14),Z5258,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1276,(R (R Z6775 u16 16) u118 118),Z1276,Z1276⟩,(R u43 Z2222 43),Z3604⟩,⟨⟨Z483,Z5978,Z483,Z483⟩,⟨Z1415,Z7238,Z1415,Z1415⟩,(R u109 Z2356 109),Z3885⟩,⟨⟨Z758,Z6226,Z758,Z758⟩,⟨(R u23 Z1581 23),(R (R Z7507 u88 88) u116 116),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R (R Z2731 u118 118) u119 119),(R (R Z4906 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5137 u14 14) u78 78) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,(R Z6488 u88 88),Z1095,Z1095⟩,(R u104 Z1980 104),Z3326⟩,⟨⟨Z300,(R Z5371 u84 84),Z300,Z300⟩,⟨(R u30 Z1312 30),(R Z6876 u116 116),(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u107 Z2240 107),Z3684⟩,⟨⟨(R u43 Z519 43),(R Z6040 u16 16),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 Z1431 60),(R Z7318 u16 16),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R (R Z2457 u16 16) u40 40),(R (R Z4144 u14 14) u78 78)⟩,⟨⟨(R Z827 u78 78),(R (R Z6278 u16 16) u118 118),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1619 u87 87),(R Z7633 u88 88),(R Z1619 u87 87),(R Z1619 u87 87)⟩,Z2942,Z4961⟩⟩,⟨⟨⟨Z146,(R (R Z5157 u14 14) u78 78),Z146,Z146⟩,⟨(R (R (R Z1143 u88 88) u94 94) u118 118),Z6604,(R (R (R Z1143 u88 88) u94 94) u118 118),(R (R (R Z1143 u88 88) u94 94) u118 118)⟩,(R u104 Z2084 104),Z3433⟩,⟨⟨Z353,(R (R Z5417 u84 84) u127 127),Z353,Z353⟩,⟨Z1347,(R Z6967 u118 118),Z1347,Z1347⟩,(R u107 Z2277 107),Z3764⟩,⟨⟨(R Z588 u16 16),Z6096,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1503,(R (R Z7348 u16 16) u116 116),Z1503,Z1503⟩,(R u113 Z2515 113),(R (R Z4184 u14 14) u78 78)⟩,⟨⟨Z908,(R Z6332 u116 116),Z908,Z908⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z7683 u88 88) u118 118),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R Z2994 u124 124),(R (R Z5063 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5090 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,Z6406,Z993,Z993⟩,(R u107 Z1819 107),(R u45 Z3119 45)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5192 u14 14) u78 78) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1202 23),(R Z6719 u88 88),(R u23 Z1202 23),(R u23 Z1202 23)⟩,Z2177,Z3553⟩,⟨⟨Z406,Z5802,Z406,Z406⟩,⟨Z1394,(R Z7132 u116 116),Z1394,Z1394⟩,(R u109 Z2324 109),Z3861⟩,⟨⟨(R u45 Z634 45),Z6162,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1541 30),(R Z7432 u88 88),(R u30 Z1541 30),(R u30 Z1541 30)⟩,(R u49 Z2579 49),(R (R Z4763 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5121 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1010,(R Z6452 u88 88),Z1010,Z1010⟩,(R u45 Z1892 45),(R Z3235 u64 64)⟩,⟨⟨Z277,(R Z5342 u84 84),Z277,Z277⟩,⟨Z1284,(R Z6788 u116 116),Z1284,Z1284⟩,(R u107 Z2226 107),Z3618⟩,⟨⟨Z495,Z5990,Z495,Z495⟩,⟨Z1419,(R (R Z7295 u16 16) u88 88),Z1419,Z1419⟩,(R u109 Z2361 109),(R (R Z4052 u14 14) u78 78)⟩,⟨⟨Z775,(R Z6242 u16 16),Z775,Z775⟩,⟨Z1585,(R Z7568 u88 88),Z1585,Z1585⟩,(R Z2757 u56 56),(R (R Z4911 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5141 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u30 Z1103 30),(R Z6516 u116 116),(R u30 Z1103 30),(R u30 Z1103 30)⟩,Z1996,Z3375⟩,⟨⟨(R u23 Z320 23),(R Z5376 u84 84),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u30 Z1318 30),(R Z6913 u118 118),(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u60 (R u43 Z2245 43) 60),Z3712⟩,⟨⟨(R u107 Z545 107),(R Z6054 u88 88),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1442,(R (R Z7327 u16 16) u116 116),Z1442,Z1442⟩,(R u128 (R u104 Z2481 104) 128),(R (R Z4156 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6294,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z7647 u88 88) u116 116),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,(R u60 Z2960 60),(R Z5001 u127 127)⟩⟩,⟨⟨⟨Z161,(R (R Z5163 u14 14) u78 78),Z161,Z161⟩,⟨(R (R (R Z1147 u88 88) u94 94) u118 118),(R Z6618 u119 119),(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R (R Z1147 u88 88) u94 94) u118 118)⟩,(R u104 Z2088 104),Z3463⟩,⟨⟨Z365,Z5610,Z365,Z365⟩,⟨(R Z1354 u94 94),(R Z6975 u88 88),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u45 Z2306 45),Z3794⟩,⟨⟨Z593,Z6114,Z593,Z593⟩,⟨(R Z1514 u94 94),(R (R Z7373 u16 16) u118 118),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u113 Z2521 113),(R Z4512 u127 127)⟩,⟨⟨(R Z931 u84 84),Z6350,(R Z931 u84 84),(R Z931 u84 84)⟩,Z1731,Z2999,(R (R Z5068 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5094 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z997,Z6418,Z997,Z997⟩,Z1840,(R u109 Z3141 109)⟩,⟨⟨(R u65 Z226 65),(R Z5201 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1209 23),(R Z6759 u116 116),(R u23 Z1209 23),(R u23 Z1209 23)⟩,Z2203,Z3572⟩,⟨⟨(R u65 Z434 65),Z5958,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R (R Z7176 u16 16) u88 88),Z1407,Z1407⟩,(R u109 Z2328 109),Z3868⟩,⟨⟨(R u109 Z663 109),Z6178,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1572,Z7451,Z1572,Z1572⟩,(R (R Z2626 u116 116) u119 119),(R Z4787 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5127 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R Z6464 u88 88),Z1076,Z1076⟩,Z1939,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z289,(R Z5357 u84 84),Z289,Z289⟩,⟨Z1293,(R Z6801 u116 116),Z1293,Z1293⟩,(R u107 Z2232 107),Z3637⟩,⟨⟨Z505,(R Z6012 u116 116),Z505,Z505⟩,⟨(R u60 Z1423 60),(R (R Z7302 u16 16) u116 116),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u45 (R u43 Z2393 43) 45),(R (R (R Z4125 u14 14) u78 78) u84 84)⟩,⟨⟨Z810,(R Z6250 u16 16),Z810,Z810⟩,⟨(R u23 Z1589 23),(R (R Z7574 u88 88) u118 118),(R u23 Z1589 23),(R u23 Z1589 23)⟩,Z2893,(R (R Z4915 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5147 u14 14) u78 78) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u30 Z1109 30),Z6540,(R u30 Z1109 30),(R u30 Z1109 30)⟩,(R Z2021 u40 40),Z3395⟩,⟨⟨Z341,(R Z5395 u84 84),Z341,Z341⟩,⟨(R u30 Z1325 30),(R (R Z6928 u16 16) u118 118),(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u43 Z2249 43),Z3735⟩,⟨⟨(R u107 Z554 107),Z6070,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1462 u124 124),(R (R Z7335 u16 16) u88 88),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2506 113),(R (R Z4168 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6302 u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u30 Z1636 30),(R (R Z7663 u88 88) u118 118),(R u30 Z1636 30),(R u30 Z1636 30)⟩,Z2978,Z5042⟩⟩,⟨⟨⟨Z174,(R (R Z5167 u14 14) u78 78),Z174,Z174⟩,⟨(R u23 Z1152 23),(R Z6634 u116 116),(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u104 Z2093 104),Z3488⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z5662 u127 127),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1359 u94 94),(R Z6997 u118 118),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u45 Z2310 45),Z3811⟩,⟨⟨Z605,(R Z6124 u88 88),Z605,Z605⟩,⟨Z1518,(R (R (R Z7388 u16 16) u116 116) u118 118),Z1518,Z1518⟩,(R u49 Z2526 49),(R Z4732 u127 127)⟩,⟨⟨(R u23 Z941 23),Z6360,(R u23 Z941 23),(R u23 Z941 23)⟩,Z1756,(R u107 Z3041 107),(R (R (R Z5075 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5100 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1001,(R Z6432 u116 116),Z1001,Z1001⟩,(R Z1862 u40 40),Z3158⟩,⟨⟨(R u65 Z239 65),Z5247,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1227 u56 56),(R (R Z6767 u16 16) u88 88),(R Z1227 u56 56),(R Z1227 u56 56)⟩,(R u43 Z2212 43),Z3598⟩,⟨⟨Z459,Z5970,Z459,Z459⟩,⟨Z1411,Z7200,Z1411,Z1411⟩,(R u45 Z2332 45),Z3881⟩,⟨⟨(R Z747 u16 16),Z6190,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u23 Z1577 23),Z7493,(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u49 Z2682 49),Z4847⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5131 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1090 u87 87),(R (R Z6478 u88 88) u118 118),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R Z1964 u40 40),Z3318⟩,⟨⟨Z296,(R Z5363 u84 84),Z296,Z296⟩,⟨Z1305,(R (R Z6824 u88 88) u116 116),Z1305,Z1305⟩,(R u107 Z2236 107),Z3672⟩,⟨⟨Z509,Z6022,Z509,Z509⟩,⟨Z1427,(R Z7310 u16 16),Z1427,Z1427⟩,(R u109 (R u107 Z2419 107) 109),(R (R Z4130 u14 14) u78 78)⟩,⟨⟨Z821,(R Z6264 u16 16),Z821,Z821⟩,⟨Z1599,(R Z7608 u118 118),Z1599,Z1599⟩,(R u113 Z2921 113),(R Z4940 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5151 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 Z1113 30),(R Z6554 u118 118),(R u30 Z1113 30),(R u30 Z1113 30)⟩,(R u104 Z2079 104),Z3417⟩,⟨⟨(R Z349 u87 87),(R Z5406 u84 84),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1337,(R Z6942 u118 118),Z1337,Z1337⟩,(R u107 Z2269 107),Z3760⟩,⟨⟨Z565,(R Z6086 u118 118),Z565,Z565⟩,⟨Z1466,(R (R (R Z7340 u16 16) u88 88) u119 119),Z1466,Z1466⟩,(R u113 Z2511 113),(R (R Z4172 u14 14) u78 78)⟩,⟨⟨Z894,Z6312,Z894,Z894⟩,⟨(R u128 Z1661 128),(R (R Z7670 u88 88) u119 119),(R u128 Z1661 128),(R u128 Z1661 128)⟩,Z2990,(R (R Z5058 u14 14) u78 78)⟩⟩,⟨⟨⟨Z185,(R (R Z5173 u14 14) u78 78),Z185,Z185⟩,⟨(R u23 Z1156 23),(R (R Z6678 u116 116) u119 119),(R u23 Z1156 23),(R u23 Z1156 23)⟩,(R u45 (R u43 Z2103 43) 45),Z3495⟩,⟨⟨Z384,Z5691,Z384,Z384⟩,⟨Z1383,(R (R Z7028 u116 116) u119 119),Z1383,Z1383⟩,(R u109 Z2314 109),Z3817⟩,⟨⟨Z612,Z6138,Z612,Z612⟩,⟨(R u30 Z1524 30),Z7401,(R u30 Z1524 30),(R u30 Z1524 30)⟩,(R u49 Z2530 49),(R (R Z4753 u14 14) u78 78)⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z6382 u116 116),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,Z1775,(R (R u60 Z3073 60) u64 64),(R (R (R Z5079 u14 14) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5086 u14 14) u78 78) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z990,Z6394,Z990,Z990⟩,(R u43 Z1789 43),(R u45 Z3108 45)⟩,⟨⟨(R Z192 u84 84),(R (R (R Z5182 u14 14) u78 78) u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u23 Z1164 23),(R Z6702 u119 119),(R u23 Z1164 23),(R u23 Z1164 23)⟩,Z2155,Z3517⟩,⟨⟨(R u104 Z394 104),Z5766,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1389,(R (R Z7063 u16 16) u116 116),Z1389,Z1389⟩,(R u109 Z2321 109),Z3858⟩,⟨⟨Z617,(R Z6156 u118 118),Z617,Z617⟩,⟨(R u30 Z1534 30),(R Z7427 u88 88),(R u30 Z1534 30),(R u30 Z1534 30)⟩,Z2575,(R (R Z4759 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5118 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1007,Z6442,Z1007,Z1007⟩,Z1878,(R (R Z3209 u94 94) u118 118)⟩,⟨⟨(R Z271 u14 14),(R Z5267 u127 127),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1278,(R Z6777 u16 16),Z1278,Z1278⟩,(R u43 Z2223 43),Z3613⟩,⟨⟨(R Z484 u14 14),Z5980,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1416,Z7246,Z1416,Z1416⟩,(R u109 Z2357 109),Z3886⟩,⟨⟨Z772,(R Z6236 u16 16),Z772,Z772⟩,⟨Z1582,Z7514,Z1582,Z1582⟩,Z2751,(R (R Z4908 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z5138 u14 14) u78 78),Z87,Z87⟩,⟨(R u30 Z1097 30),Z6494,(R u30 Z1097 30),(R u30 Z1097 30)⟩,(R u104 Z1982 104),Z3328⟩,⟨⟨(R u23 Z308 23),(R (R Z5372 u84 84) u127 127),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u30 Z1313 30),(R Z6885 u16 16),(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u107 Z2241 107),Z3688⟩,⟨⟨(R u43 Z522 43),Z6044,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u60 Z1432 60),(R (R Z7320 u16 16) u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R (R Z2458 u16 16) u64 64),(R (R Z4148 u14 14) u78 78)⟩,⟨⟨Z828,(R (R Z6280 u16 16) u118 118),Z828,Z828⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z7635 u88 88),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,Z2946,Z4981⟩⟩,⟨⟨⟨Z158,(R (R Z5158 u14 14) u78 78),Z158,Z158⟩,⟨(R (R Z1144 u88 88) u118 118),(R Z6610 u116 116),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,(R u120 (R u104 Z2085 104) 120),Z3434⟩,⟨⟨Z354,Z5494,Z354,Z354⟩,⟨Z1348,(R Z6971 u88 88),Z1348,Z1348⟩,(R u45 Z2299 45),Z3765⟩,⟨⟨Z589,Z6102,Z589,Z589⟩,⟨Z1509,(R (R Z7357 u16 16) u116 116),Z1509,Z1509⟩,(R u113 Z2516 113),(R (R (R Z4186 u14 14) u78 78) u127 127)⟩,⟨⟨Z926,(R Z6334 u118 118),Z926,Z926⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7695,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2995 u124 124),(R (R Z5064 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5091 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z994,Z6408,Z994,Z994⟩,(R u107 Z1830 107),(R u45 Z3121 45)⟩,⟨⟨(R u1 Z200 1),(R Z5196 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1204 23),(R Z6726 u116 116),(R u23 Z1204 23),(R u23 Z1204 23)⟩,Z2178,Z3557⟩,⟨⟨(R u1 Z411 1),Z5855,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1395,(R Z7153 u116 116),Z1395,Z1395⟩,(R u109 Z2325 109),Z3862⟩,⟨⟨(R u109 Z657 109),(R Z6170 u16 16),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 (R Z1543 u14 14) 30),Z7434,(R u30 (R Z1543 u14 14) 30),(R u30 (R Z1543 u14 14) 30)⟩,(R u49 Z2588 49),(R (R Z4766 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5122 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1014,(R Z6454 u88 88),Z1014,Z1014⟩,(R u109 Z1918 109),(R Z3236 u64 64)⟩,⟨⟨Z283,(R Z5343 u84 84),Z283,Z283⟩,⟨Z1286,(R Z6789 u118 118),Z1286,Z1286⟩,(R u107 Z2227 107),Z3619⟩,⟨⟨Z499,Z5992,Z499,Z499⟩,⟨(R u60 Z1420 60),(R Z7296 u16 16),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2363 109),Z4088⟩,⟨⟨Z776,(R Z6244 u16 16),Z776,Z776⟩,⟨(R u23 Z1586 23),(R Z7570 u88 88),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R Z2760 u56 56),(R (R Z4912 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5142 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u30 Z1104 30),(R Z6522 u119 119),(R u30 Z1104 30),(R u30 Z1104 30)⟩,(R Z2017 u40 40),Z3376⟩,⟨⟨Z328,(R Z5380 u84 84),Z328,Z328⟩,⟨(R u30 Z1319 30),(R Z6918 u16 16),(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u43 Z2246 43),Z3716⟩,⟨⟨(R u107 Z547 107),(R Z6056 u88 88),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1445,(R (R Z7328 u16 16) u118 118),Z1445,Z1445⟩,(R u49 Z2496 49),(R (R Z4160 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6296,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1625,(R (R Z7648 u88 88) u118 118),Z1625,Z1625⟩,(R u60 Z2962 60),Z5006⟩⟩,⟨⟨⟨Z162,(R (R (R Z5164 u14 14) u78 78) u127 127),Z162,Z162⟩,⟨(R u23 Z1149 23),(R Z6620 u119 119),(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u120 (R u104 Z2089 104) 120),Z3464⟩,⟨⟨(R Z374 u16 16),Z5611,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1355 u94 94),(R (R Z6977 u88 88) u116 116),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u45 Z2307 45),Z3799⟩,⟨⟨Z599,Z6116,Z599,Z599⟩,⟨(R Z1515 u94 94),(R (R Z7374 u16 16) u119 119),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u49 Z2523 49),Z4628⟩,⟨⟨(R Z932 u84 84),Z6352,(R Z932 u84 84),(R Z932 u84 84)⟩,Z1742,(R u60 (R u43 Z3005 43) 60),(R (R Z5071 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5095 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,Z6420,Z998,Z998⟩,Z1847,(R u109 Z3150 109)⟩,⟨⟨(R u65 Z227 65),(R Z5203 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1213,(R Z6764 u16 16),Z1213,Z1213⟩,Z2204,Z3575⟩,⟨⟨(R u65 Z440 65),Z5960,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,(R (R Z7183 u16 16) u116 116),Z1408,Z1408⟩,Z2329,Z3874⟩,⟨⟨(R u109 Z664 109),Z6182,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u23 Z1574 23),(R Z7470 u118 118),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u60 Z2637 60),(R Z4788 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5128 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R Z6466 u88 88),Z1077,Z1077⟩,Z1943,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z292,(R Z5358 u84 84),Z292,Z292⟩,⟨Z1301,(R Z6806 u88 88),Z1301,Z1301⟩,(R u107 Z2233 107),Z3649⟩,⟨⟨(R Z506 u78 78),(R Z6014 u118 118),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1424,(R (R Z7303 u16 16) u118 118),Z1424,Z1424⟩,(R u45 (R u43 Z2394 43) 45),(R (R (R Z4126 u14 14) u78 78) u84 84)⟩,⟨⟨Z811,(R Z6252 u16 16),Z811,Z811⟩,⟨(R u23 Z1590 23),(R Z7576 u88 88),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u49 Z2902 49),(R (R Z4916 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5148 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u30 Z1110 30),Z6542,(R u30 Z1110 30),(R u30 Z1110 30)⟩,Z2022,Z3399⟩,⟨⟨Z344,(R Z5398 u84 84),Z344,Z344⟩,⟨(R u30 Z1326 30),Z6933,(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u60 (R u43 Z2250 43) 60),Z3756⟩,⟨⟨(R u107 Z556 107),Z6072,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z7336 u16 16) u88 88),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u113 Z2507 113),(R (R Z4169 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6304 u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7664 u88 88) u119 119),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2979,(R Z5046 u127 127)⟩⟩,⟨⟨⟨Z176,(R (R Z5170 u14 14) u78 78),Z176,Z176⟩,⟨(R u23 Z1153 23),Z6646,(R u23 Z1153 23),(R u23 Z1153 23)⟩,(R u120 (R u104 Z2094 104) 120),Z3489⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z5666,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1360,(R Z7012 u118 118),Z1360,Z1360⟩,(R u45 Z2311 45),Z3813⟩,⟨⟨Z606,Z6126,Z606,Z606⟩,⟨(R u30 Z1520 30),(R (R (R Z7389 u16 16) u116 116) u119 119),(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u49 Z2527 49),(R (R Z4733 u14 14) u78 78)⟩,⟨⟨(R u23 Z954 23),Z6364,(R u23 Z954 23),(R u23 Z954 23)⟩,Z1768,(R u107 Z3045 107),(R (R (R Z5076 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5101 u14 14) u78 78) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1002,(R Z6434 u118 118),Z1002,Z1002⟩,(R Z1863 u40 40),(R u30 Z3176 30)⟩,⟨⟨Z244,Z5253,Z244,Z244⟩,⟨Z1254,(R Z6768 u16 16),Z1254,Z1254⟩,(R u43 Z2213 43),Z3601⟩,⟨⟨Z474,Z5972,Z474,Z474⟩,⟨Z1412,(R Z7227 u88 88),Z1412,Z1412⟩,(R u45 Z2334 45),Z3882⟩,⟨⟨(R Z748 u16 16),Z6204,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1578,(R Z7501 u88 88),Z1578,Z1578⟩,(R u49 Z2688 49),(R Z4903 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5132 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1091 u87 87),(R (R Z6480 u88 88) u118 118),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R Z1967 u40 40),Z3322⟩,⟨⟨(R Z297 u78 78),(R Z5366 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1306,(R (R Z6825 u88 88) u118 118),Z1306,Z1306⟩,(R u107 Z2237 107),Z3675⟩,⟨⟨(R Z510 u78 78),Z6032,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1428 60),(R Z7313 u16 16),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u109 (R u107 Z2421 107) 109),(R (R Z4132 u14 14) u78 78)⟩,⟨⟨Z822,(R Z6266 u16 16),Z822,Z822⟩,⟨Z1601,(R Z7614 u118 118),Z1601,Z1601⟩,(R u113 Z2924 113),(R Z4942 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5152 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u30 Z1115 30),(R Z6558 u119 119),(R u30 Z1115 30),(R u30 Z1115 30)⟩,(R u104 Z2080 104),Z3418⟩,⟨⟨(R Z350 u87 87),(R (R Z5407 u84 84) u127 127),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1341,(R Z6947 u88 88),Z1341,Z1341⟩,(R u107 Z2270 107),Z3761⟩,⟨⟨Z568,(R Z6088 u118 118),Z568,Z568⟩,⟨(R u30 Z1467 30),(R (R Z7341 u16 16) u88 88),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u113 Z2512 113),(R (R Z4181 u14 14) u78 78)⟩,⟨⟨Z904,Z6318,Z904,Z904⟩,⟨(R u128 Z1670 128),(R (R (R Z7678 u88 88) u116 116) u118 118),(R u128 Z1670 128),(R u128 Z1670 128)⟩,Z2991,(R (R Z5060 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5176 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u23 Z1157 23),(R (R Z6680 u116 116) u119 119),(R u23 Z1157 23),(R u23 Z1157 23)⟩,(R u109 (R u107 Z2129 107) 109),Z3496⟩,⟨⟨(R u104 Z386 104),(R Z5707 u127 127),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1384,(R Z7032 u118 118),Z1384,Z1384⟩,(R u109 Z2315 109),Z3823⟩,⟨⟨Z613,Z6140,Z613,Z613⟩,⟨(R u30 Z1526 30),(R Z7406 u116 116),(R u30 Z1526 30),(R u30 Z1526 30)⟩,(R u113 Z2556 113),(R (R Z4755 u14 14) u78 78)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z6384 u116 116),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,Z1779,(R (R u60 Z3074 60) u64 64),(R (R (R Z5080 u14 14) u78 78) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22131 ok22131)
