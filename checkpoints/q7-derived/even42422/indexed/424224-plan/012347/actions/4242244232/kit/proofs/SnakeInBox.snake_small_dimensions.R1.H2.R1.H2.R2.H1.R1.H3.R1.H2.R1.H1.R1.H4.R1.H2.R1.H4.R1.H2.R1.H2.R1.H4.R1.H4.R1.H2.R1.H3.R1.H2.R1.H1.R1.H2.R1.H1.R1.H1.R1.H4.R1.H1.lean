import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s32090 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 199029) (lf 3589) (lf 3589)) (node (lf 13215790084240) (lf 6767926803721240) (lf 13215790084240) (lf 13215790084240)) (node (lf 28642216581) (lf 25817546806) (lf 28642216581) (lf 28642216581)) (node (lf 64872167) (lf 19095624716) (lf 64872167) (lf 64872167))) (node (node (lf 4758336132710927364) (lf 13765814292510) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 8199099917) (lf 34124356636) (lf 8199099917) (lf 8199099917)) (node (lf 16247378252940) (lf 14519709476872) (lf 16247378252940) (lf 16247378252940)) (node (lf 64349875) (lf 6625951021549582) (lf 64349875) (lf 64349875))) (node (node (lf 10877042234502) (lf 58769443) (lf 10877042234502) (lf 10877042234502)) (node (lf 47539859) (lf 26885001246) (lf 47539859) (lf 47539859)) (node (lf 102039) (lf 15972888006676) (lf 102039) (lf 102039)) (node (lf 33354305) (lf 16789606033444) (lf 33354305) (lf 33354305))) (node (node (lf 48053911) (lf 8949356815739920) (lf 48053911) (lf 48053911)) (node (lf 17205148865690) (lf 8739491290320940) (lf 17205148865690) (lf 17205148865690)) (node (lf 65119) (lf 62504558) (lf 65119) (lf 65119)) (node (lf 212277) (lf 31182082086) (lf 212277) (lf 212277)))) (node (node (node (lf 99979) (lf 26210229264) (lf 99979) (lf 99979)) (node (lf 13569905189) (lf 27420301336) (lf 13569905189) (lf 13569905189)) (node (lf 102985) (lf 26893914176) (lf 102985) (lf 102985)) (node (lf 17073763371208) (lf 21511577612) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 11279883) (lf 99880) (lf 11279883) (lf 11279883)) (node (lf 25412586125) (lf 17069305270300) (lf 25412586125) (lf 25412586125)) (node (lf 8389164117101710) (lf 16797518587912) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17075377129652) (lf 8598062579612686) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 21242377) (lf 11839088900112) (lf 21242377) (lf 21242377)) (node (lf 10844766129644564) (lf 34124356648) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 65385173) (lf 58542116) (lf 65385173) (lf 65385173)) (node (lf 203021) (lf 60899432) (lf 203021) (lf 203021))) (node (node (lf 7610840062175368) (lf 30102568976) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 97855) (lf 13768073439278) (lf 97855) (lf 97855)) (node (lf 58981) (lf 16383606840388) (lf 58981) (lf 58981)) (node (lf 209223) (lf 32793749546) (lf 209223) (lf 209223)))) (node (node (node (lf 39129733) (lf 13426107645976) (lf 39129733) (lf 39129733)) (node (lf 5299825134215644166) (lf 13765120637980) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 14870436743304) (lf 34141699136) (lf 14870436743304) (lf 14870436743304)) (node (lf 25028547102764) (lf 8315212942824460) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 4829408839209325572) (lf 51210292) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 16539151) (lf 12528165343262) (lf 16539151) (lf 16539151)) (node (lf 108179) (lf 29967294476) (lf 108179) (lf 108179)) (node (lf 64868023) (lf 8596276678510612) (lf 64868023) (lf 64868023))) (node (node (lf 7400970914441363) (lf 8947707548285968) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16792832788628) (lf 15418957791272) (lf 16792832788628) (lf 16792832788628)) (node (lf 38427) (lf 28363497510) (lf 38427) (lf 38427)) (node (lf 220445) (lf 8385310030842916) (lf 220445) (lf 220445))) (node (node (lf 9998687764228108) (lf 6766277536267288) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 34276212383) (lf 53516334) (lf 34276212383) (lf 34276212383)) (node (lf 120515) (lf 6624438387743752) (lf 120515) (lf 120515)) (node (lf 212309) (lf 32795846706) (lf 212309) (lf 212309)))) (node (node (node (lf 37556871) (lf 26222821404) (lf 37556871) (lf 37556871)) (node (lf 87595) (lf 23097530396) (lf 87595) (lf 87595)) (node (lf 14651005453) (lf 30118821966) (lf 14651005453) (lf 14651005453)) (node (lf 66969319) (lf 13075512065036) (lf 66969319) (lf 66969319))) (node (node (lf 14041895736452) (lf 17480969944128) (lf 14041895736452) (lf 14041895736452)) (node (lf 17062441) (lf 7190002638284830) (lf 17062441) (lf 17062441)) (node (lf 42567) (lf 29967818766) (lf 42567) (lf 42567)) (node (lf 66975467) (lf 31714236436) (lf 66975467) (lf 66975467))) (node (node (lf 7471476828873860) (lf 8948669620967440) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 50166427) (lf 15420836846632) (lf 50166427) (lf 50166427)) (node (lf 128667) (lf 14525089216562) (lf 128667) (lf 128667)) (node (lf 197931) (lf 31986867236) (lf 197931) (lf 197931))) (node (node (lf 25677344399) (lf 8737564460603416) (lf 25677344399) (lf 25677344399)) (node (lf 50691232) (lf 7472854959427636) (lf 50691232) (lf 50691232)) (node (lf 61196997) (lf 5992768952880136) (lf 61196997) (lf 61196997)) (node (lf 218465) (lf 60870736) (lf 218465) (lf 218465))))) (node (node (node (node (lf 4650039322884967428) (lf 199555) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 7894515137982608) (lf 7050088977301528) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 8036082504795268) (lf 8739904949361718) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 60657319) (lf 5991532539160588) (lf 60657319) (lf 60657319))) (node (node (lf 27015844487) (lf 14178131155998) (lf 27015844487) (lf 27015844487)) (node (lf 11815437) (lf 17478939338780) (lf 11815437) (lf 11815437)) (node (lf 14919441935) (lf 15346759126024) (lf 14919441935) (lf 14919441935)) (node (lf 125557) (lf 6696457205206030) (lf 125557) (lf 125557))) (node (node (lf 14177456430726) (lf 17484863044704) (lf 14177456430726) (lf 14177456430726)) (node (lf 8527149196461202) (lf 8739901728136222) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 25473621) (lf 16795911120916) (lf 25473621) (lf 25473621)) (node (lf 199555) (lf 16377557605414) (lf 199555) (lf 199555))) (node (node (lf 19244814706696) (lf 7894512839983120) (lf 19244814706696) (lf 19244814706696)) (node (lf 8740170269) (lf 27425544236) (lf 8740170269) (lf 8740170269)) (node (lf 130783) (lf 15349993995324) (lf 130783) (lf 130783)) (node (lf 210231) (lf 6697972254930982) (lf 210231) (lf 210231)))) (node (node (node (lf 68101) (lf 14044983498768) (lf 68101) (lf 68101)) (node (lf 5263726381305709572) (lf 7895888303269912) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 14114132549) (lf 8739768852584512) (lf 14114132549) (lf 14114132549)) (node (lf 29152843) (lf 6625950753114124) (lf 29152843) (lf 29152843))) (node (node (lf 53287563) (lf 45172268) (lf 53287563) (lf 53287563)) (node (lf 12942525941900) (lf 17069842143260) (lf 12942525941900) (lf 12942525941900)) (node (lf 13040393801) (lf 29972568076) (lf 13040393801) (lf 13040393801)) (node (lf 126583) (lf 42018836) (lf 126583) (lf 126583))) (node (node (lf 21647138441) (lf 14175560022032) (lf 21647138441) (lf 21647138441)) (node (lf 24340417173) (lf 47212584) (lf 24340417173) (lf 24340417173)) (node (lf 59093657) (lf 15972892200996) (lf 59093657) (lf 59093657)) (node (lf 206095) (lf 15968193531964) (lf 206095) (lf 206095))) (node (node (lf 14864921995400) (lf 20411594776) (lf 14864921995400) (lf 14864921995400)) (node (lf 8740691487) (lf 13218583964718) (lf 8740691487) (lf 8740691487)) (node (lf 58947) (lf 16248993536104) (lf 58947) (lf 58947)) (node (lf 216393) (lf 8175716430542890) (lf 216393) (lf 216393)))) (node (node (node (lf 43326085) (lf 14044985595928) (lf 43326085) (lf 43326085)) (node (lf 30917873314) (lf 41434140) (lf 30917873314) (lf 30917873314)) (node (lf 104011) (lf 28506630216) (lf 104011) (lf 104011)) (node (lf 62248653) (lf 25269663756) (lf 62248653) (lf 62248653))) (node (node (lf 4830535840238408708) (lf 14044993460278) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 6319525391) (lf 15414394376222) (lf 6319525391) (lf 6319525391)) (node (lf 6128138514200037396) (lf 16385202773004) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 31779433) (lf 22855832596) (lf 31779433) (lf 31779433))) (node (node (lf 11422413333) (lf 13213483683856) (lf 11422413333) (lf 11422413333)) (node (lf 10915271640894486) (lf 14045636759592) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 113363) (lf 16247770634278) (lf 113363) (lf 113363)) (node (lf 217375) (lf 11704343745572) (lf 217375) (lf 217375))) (node (node (lf 9998691925764108) (lf 8736602387921944) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 34275683999) (lf 55617582) (lf 34275683999) (lf 34275683999)) (node (lf 8530729332999330) (lf 19899885576) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 221525) (lf 8389847395389490) (lf 221525) (lf 221525)))) (node (node (node (lf 39657095) (lf 28505319452) (lf 39657095) (lf 39657095)) (node (lf 10492233063875594) (lf 14179318126620) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 5984586550283113484) (lf 30120394836) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62773993) (lf 8601223407130636) (lf 62773993) (lf 62773993))) (node (node (lf 6316368399) (lf 14595423774792) (lf 6316368399) (lf 6316368399)) (node (lf 10700453347086352) (lf 6767927609027614) (lf 10700453347086352) (lf 10700453347086352)) (node (lf 111315) (lf 16385203297294) (lf 111315) (lf 111315)) (node (lf 130687) (lf 8386819711858708) (lf 130687) (lf 130687))) (node (node (lf 8139287) (lf 15412515331088) (lf 8139287) (lf 8139287)) (node (lf 65895091) (lf 55617576) (lf 65895091) (lf 65895091)) (node (lf 25475661) (lf 55408700) (lf 25475661) (lf 25475661)) (node (lf 207147) (lf 8175715625236516) (lf 207147) (lf 207147))) (node (node (lf 7824008820894862) (lf 13214557428760) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 101059) (lf 7473267276291124) (lf 101059) (lf 101059)) (node (lf 62245541) (lf 6626362533106696) (lf 62245541) (lf 62245541)) (node (lf 202083) (lf 13494271379516) (lf 202083) (lf 202083))))) (node (node (node (node (lf 83589) (lf 211867) (lf 83589) (lf 83589)) (node (lf 22051) (lf 8738938850148376) (lf 22051) (lf 22051)) (node (lf 20746823) (lf 33333768246) (lf 20746823) (lf 20746823)) (node (lf 12674634408839208) (lf 8313701114325004) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 10464723799172) (lf 51199006) (lf 10464723799172) (lf 10464723799172)) (node (lf 28596749) (lf 47737884) (lf 28596749) (lf 28596749)) (node (lf 6020685853485730830) (lf 14525078206472) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 33484564181) (lf 25270188046) (lf 33484564181) (lf 33484564181))) (node (node (lf 4464141) (lf 66684542) (lf 4464141) (lf 4464141)) (node (lf 15719492147) (lf 33327476766) (lf 15719492147) (lf 15719492147)) (node (lf 25473609) (lf 114336) (lf 25473609) (lf 25473609)) (node (lf 206083) (lf 16240655521834) (lf 206083) (lf 206083))) (node (node (lf 19253271211016) (lf 7472850127589392) (lf 19253271211016) (lf 19253271211016)) (node (lf 21723960600620) (lf 27693980716) (lf 21723960600620) (lf 21723960600620)) (node (lf 30257033889) (lf 15971287879740) (lf 30257033889) (lf 30257033889)) (node (lf 205117) (lf 8386822127777830) (lf 205117) (lf 205117)))) (node (node (node (lf 18092549) (lf 26212317208) (lf 18092549) (lf 18092549)) (node (lf 15692245060258) (lf 8741137873420312) (lf 15692245060258) (lf 15692245060258)) (node (lf 5912387943877872708) (lf 8739906291539008) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62248619) (lf 8596275604768780) (lf 62248619) (lf 62248619))) (node (node (lf 44906123) (lf 26222821422) (lf 44906123) (lf 44906123)) (node (lf 16243074877580) (lf 17070915889180) (lf 16243074877580) (lf 16243074877580)) (node (lf 10891858449) (lf 15347297047564) (lf 10891858449) (lf 10891858449)) (node (lf 65400563) (lf 5992633124538388) (lf 65400563) (lf 65400563))) (node (node (lf 21512920200) (lf 17474107488272) (lf 21512920200) (lf 21512920200)) (node (lf 32932981413) (lf 14180660309032) (lf 32932981413) (lf 32932981413)) (node (lf 8741146621743256) (lf 16385209064484) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 213273) (lf 16243339876414) (lf 213273) (lf 213273))) (node (node (lf 7616011) (lf 13214557419544) (lf 7616011) (lf 7616011)) (node (lf 17062194735) (lf 14594320924718) (lf 17062194735) (lf 17062194735)) (node (lf 124645) (lf 16799286225004) (lf 124645) (lf 124645)) (node (lf 216397) (lf 8176266186360874) (lf 216397) (lf 216397)))) (node (node (node (lf 51726981) (lf 51195928) (lf 51726981) (lf 51726981)) (node (lf 5513169417) (lf 25786601500) (lf 5513169417) (lf 5513169417)) (node (lf 53843595) (lf 34143796296) (lf 53843595) (lf 53843595)) (node (lf 62245549) (lf 31712139276) (lf 62245549) (lf 62245549))) (node (node (lf 23257750149) (lf 51211318) (lf 23257750149) (lf 23257750149)) (node (lf 14914706983) (lf 8737565265909790) (lf 14914706983) (lf 14914706983)) (node (lf 32939281045) (lf 29972569102) (lf 32939281045) (lf 32939281045)) (node (lf 17144231350488) (lf 8596688995374100) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 28635900563) (lf 15412515328016) (lf 28635900563) (lf 28635900563)) (node (lf 13081309170838) (lf 52465704) (lf 13081309170838) (lf 13081309170838)) (node (lf 114379) (lf 58545194) (lf 114379) (lf 114379)) (node (lf 199973) (lf 23933772836) (lf 199973) (lf 199973))) (node (node (lf 10069198377858062) (lf 13214557425688) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 17071677) (lf 66649134) (lf 17071677) (lf 17071677)) (node (lf 27576869) (lf 8313700577454088) (lf 27576869) (lf 27576869)) (node (lf 210267) (lf 31187849276) (lf 210267) (lf 210267)))) (node (node (node (lf 52252295) (lf 34142485532) (lf 52252295) (lf 52252295)) (node (lf 61691531) (lf 17477865592860) (lf 61691531) (lf 61691531)) (node (lf 31863445133) (lf 8953903038656608) (lf 31863445133) (lf 31863445133)) (node (lf 122092) (lf 11428945218574) (lf 122092) (lf 122092))) (node (node (lf 4866635141830415366) (lf 14595960645708) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 20899322941456) (lf 7050089782607902) (lf 20899322941456) (lf 20899322941456)) (node (lf 111255) (lf 15347299144724) (lf 111255) (lf 111255)) (node (lf 6885977045520137278) (lf 16787446997012) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 14429703) (lf 7893688206256144) (lf 14429703) (lf 14429703)) (node (lf 50161307) (lf 65073192) (lf 50161307) (lf 50161307)) (node (lf 24418845) (lf 55412804) (lf 24418845) (lf 24418845)) (node (lf 203057) (lf 8389845516341284) (lf 203057) (lf 203057))) (node (node (lf 30241275545) (lf 6767789364766744) (lf 30241275545) (lf 30241275545)) (node (lf 11428729413) (lf 30112006196) (lf 11428729413) (lf 11428729413)) (node (lf 118375) (lf 35692552) (lf 118375) (lf 118375)) (node (lf 201065) (lf 8389848737566780) (lf 201065) (lf 201065))))) (node (node (node (node (lf 83591) (lf 203137) (lf 83591) (lf 83591)) (node (lf 87715) (lf 8739488605966360) (lf 87715) (lf 87715)) (node (lf 52792967) (lf 7261750335934528) (lf 52792967) (lf 52792967)) (node (lf 61198025) (lf 42014732) (lf 61198025) (lf 61198025))) (node (node (lf 13764334260870) (lf 26894700584) (lf 13764334260870) (lf 13764334260870)) (node (lf 31855040165) (lf 14594320924700) (lf 31855040165) (lf 31855040165)) (node (lf 16385086166214) (lf 16246152157192) (lf 16385086166214) (lf 16385086166214)) (node (lf 33484556981) (lf 12938341545998) (lf 33484556981) (lf 33484556981))) (node (node (lf 21242383) (lf 8736188997316624) (lf 21242383) (lf 21242383)) (node (lf 8201194005) (lf 25786604584) (lf 8201194005) (lf 8201194005)) (node (lf 23368217) (lf 32002359406) (lf 23368217) (lf 23368217)) (node (lf 201993) (lf 49365052) (lf 201993) (lf 201993))) (node (node (lf 21649239689) (lf 27418204176) (lf 21649239689) (lf 21649239689)) (node (lf 50690733) (lf 8951422158153772) (lf 50690733) (lf 50690733)) (node (lf 30257297568) (lf 16385215355964) (lf 30257297568) (lf 30257297568)) (node (lf 198981) (lf 8175029235770410) (lf 198981) (lf 198981)))) (node (node (node (lf 9710085) (lf 26212326424) (lf 9710085) (lf 9710085)) (node (lf 85543) (lf 34131213336) (lf 85543) (lf 85543)) (node (lf 31325523593) (lf 28504533056) (lf 31325523593) (lf 31325523593)) (node (lf 65918635) (lf 22853735436) (lf 65918635) (lf 65918635))) (node (node (lf 6047408653) (lf 30115938350) (lf 6047408653) (lf 6047408653)) (node (lf 29122091) (lf 65073180) (lf 29122091) (lf 29122091)) (node (lf 43603) (lf 15349712975884) (lf 43603) (lf 43603)) (node (lf 66973427) (lf 6696320571557908) (lf 66973427) (lf 66973427))) (node (node (lf 13383187) (lf 6766276462525456) (lf 13383187) (lf 13383187)) (node (lf 16792832795812) (lf 13769684058152) (lf 16792832795812) (lf 16792832795812)) (node (lf 48667) (lf 58543142) (lf 48667) (lf 48667)) (node (lf 220441) (lf 22323153956) (lf 220441) (lf 220441))) (node (node (lf 79507) (lf 6062590089247768) (lf 79507) (lf 79507)) (node (lf 50691743) (lf 15420031537198) (lf 50691743) (lf 50691743)) (node (lf 124647) (lf 6624300948789256) (lf 124647) (lf 124647)) (node (lf 216399) (lf 25548061746) (lf 216399) (lf 216399)))) (node (node (node (lf 10228231) (lf 26217568284) (lf 10228231) (lf 10228231)) (node (lf 10766857) (lf 28476198940) (lf 10766857) (lf 10766857)) (node (lf 105037) (lf 30118297676) (lf 105037) (lf 105037)) (node (lf 17074804303) (lf 8175712404011020) (lf 17074804303) (lf 17074804303))) (node (node (lf 11839114384516) (lf 14594341644352) (lf 11839114384516) (lf 11839114384516)) (node (lf 12343825) (lf 14589757512734) (lf 12343825) (lf 12343825)) (node (lf 8599858840176788) (lf 55385102) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33484820696) (lf 25271760916) (lf 33484820696) (lf 33484820696))) (node (node (lf 28635900549) (lf 7048713514014736) (lf 28635900549) (lf 28635900549)) (node (lf 16930540702870) (lf 15420568410152) (lf 16930540702870) (lf 16930540702870)) (node (lf 128723) (lf 16385210637354) (lf 128723) (lf 128723)) (node (lf 208165) (lf 25544391716) (lf 208165) (lf 208165))) (node (node (lf 25677872795) (lf 7189452077160472) (lf 25677872795) (lf 25677872795)) (node (lf 25953925280) (lf 7261198969503796) (lf 25953925280) (lf 25953925280)) (node (lf 30722597) (lf 5851894024521736) (lf 30722597) (lf 30722597)) (node (lf 211297) (lf 26356516926) (lf 211297) (lf 211297)))) (node (node (node (lf 9804456457) (lf 12391424747550) (lf 9804456457) (lf 9804456457)) (node (lf 16013867) (lf 27669322780) (lf 16013867) (lf 16013867)) (node (lf 31867640461) (lf 9639002118152) (lf 31867640461) (lf 31867640461)) (node (lf 30729779) (lf 16376747580430) (lf 30729779) (lf 30729779))) (node (node (lf 27821153927) (lf 54101582) (lf 27821153927) (lf 27821153927)) (node (lf 10774259140945442) (lf 8738939655454750) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 114375) (lf 14525349788692) (lf 114375) (lf 114375)) (node (lf 17557083503806) (lf 12941315307556) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 48050839) (lf 7049400708787216) (lf 48050839) (lf 48050839)) (node (lf 13081980261530) (lf 45112364) (lf 13081980261530) (lf 13081980261530)) (node (lf 30122813644) (lf 60931688) (lf 30122813644) (lf 30122813644)) (node (lf 199987) (lf 25276479526) (lf 199987) (lf 199987))) (node (node (lf 25946305169) (lf 7893689279997976) (lf 25946305169) (lf 25946305169)) (node (lf 5840189336935760900) (lf 7190830493237302) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62771943) (lf 8175711867140104) (lf 62771943) (lf 62771943)) (lf 207213))))) (node (node (node (node (node (lf 5637) (lf 203659) (lf 5637) (lf 5637)) (node (lf 15414813339792) (lf 7049401782529048) (lf 15414813339792) (lf 15414813339792)) (node (lf 30791797381) (lf 26891292726) (lf 30791797381) (lf 30791797381)) (node (lf 62770887) (lf 6624438924614668) (lf 62770887) (lf 62770887))) (node (node (lf 4758337232222555140) (lf 13770109259806) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14645746219) (lf 12531118139420) (lf 14645746219) (lf 14645746219)) (node (lf 8318657665534092) (lf 15344343197704) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 64874163) (lf 8385169639098382) (lf 64874163) (lf 64874163))) (node (node (lf 7258857692533894) (lf 58803808) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 63793843) (lf 8950595645378590) (lf 63793843) (lf 63793843)) (node (lf 126615) (lf 16246155302932) (lf 126615) (lf 126615)) (node (lf 33342017) (lf 11704633152550) (lf 33342017) (lf 33342017))) (node (node (lf 48049799) (lf 7050087903559696) (lf 48049799) (lf 48049799)) (node (lf 17205417301146) (lf 26888671276) (lf 17205417301146) (lf 17205417301146)) (node (lf 48671) (lf 64071284) (lf 48671) (lf 48671)) (node (lf 214325) (lf 31718955046) (lf 214325) (lf 214325)))) (node (node (node (lf 83603) (lf 13424763366416) (lf 83603) (lf 83603)) (node (lf 5262036981152760836) (lf 7473263518194712) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 10890808901) (lf 7262025213843520) (lf 10890808901) (lf 10890808901)) (node (lf 120427) (lf 16239308101644) (lf 120427) (lf 120427))) (node (node (lf 37558923) (lf 34142485544) (lf 37558923) (lf 37558923)) (node (lf 31859235493) (lf 52465692) (lf 31859235493) (lf 31859235493)) (node (lf 10892384841) (lf 15343538936844) (lf 10892384841) (lf 10892384841)) (node (lf 17075377121460) (lf 16374323257358) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 9575649051678728) (lf 19339425808) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 10844766129637396) (lf 13768073439272) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 56994457) (lf 14525085546532) (lf 56994457) (lf 56994457)) (node (lf 206093) (lf 64045172) (lf 206093) (lf 206093))) (node (node (lf 14864921996436) (lf 8952243033784336) (lf 14864921996436) (lf 14864921996436)) (node (lf 8740695599) (lf 17066620905518) (lf 8740695599) (lf 8740695599)) (node (lf 54887) (lf 16797534316612) (lf 54887) (lf 54887)) (node (lf 211273) (lf 6697972791801898) (lf 211273) (lf 211273)))) (node (node (node (lf 43324037) (lf 13765812719640) (lf 43324037) (lf 43324037)) (node (lf 5299825683971458054) (lf 14039999593500) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 15969948371080) (lf 27432884296) (lf 15969948371080) (lf 15969948371080)) (node (lf 12814616116631596) (lf 8596687921632268) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 4830534739116168196) (lf 17480966798388) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 29130287) (lf 13215362732062) (lf 29130287) (lf 29130287)) (node (lf 109141) (lf 15972885909516) (lf 109141) (lf 109141)) (node (lf 8953906156129462) (lf 22318959636) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 76309) (lf 19339431952) (lf 76309) (lf 76309)) (node (lf 93751) (lf 17068231524392) (lf 93751) (lf 93751)) (node (lf 63003) (lf 15971282112550) (lf 63003) (lf 63003)) (node (lf 210207) (lf 22860026916) (lf 210207) (lf 210207))) (node (node (lf 9998691925767188) (lf 7047752515075096) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 50163359) (lf 14596199980078) (lf 50163359) (lf 50163359)) (node (lf 120483) (lf 11015016163336) (lf 120483) (lf 120483)) (node (lf 214357) (lf 8597929972496434) (lf 214357) (lf 214357)))) (node (node (node (lf 39654023) (lf 26894700572) (lf 39654023) (lf 39654023)) (node (lf 10488109895271434) (lf 12530044393500) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 14649952781) (lf 33340059726) (lf 14649952781) (lf 14649952781)) (node (lf 62770895) (lf 13487828928524) (lf 62770895) (lf 62770895))) (node (node (lf 14041896524420) (lf 14045667956808) (lf 14041896524420) (lf 14041896524420)) (node (lf 11817489) (lf 8738115021727774) (lf 11817489) (lf 11817489)) (node (lf 36375) (lf 15972886433806) (lf 36375) (lf 36375)) (node (lf 130811) (lf 31982672916) (lf 130811) (lf 130811))) (node (node (lf 14592727393412) (lf 12388846820368) (lf 14592727393412) (lf 14592727393412)) (node (lf 65896125) (lf 17070110579752) (lf 65896125) (lf 65896125)) (node (lf 8811378329097370) (lf 15350796683314) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 199979) (lf 32792176676) (lf 199979) (lf 199979))) (node (node (lf 7821947101064334) (lf 23125317656) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 50690208) (lf 26890768436) (lf 50690208) (lf 50690208)) (node (lf 61196965) (lf 22315813896) (lf 61196965) (lf 61196965)) (node (lf 220075) (lf 32810002536) (lf 220075) (lf 220075))))) (node (node (node (node (lf 69253) (lf 201607) (lf 69253) (lf 69253)) (node (lf 15418974875792) (lf 7190826466705432) (lf 15418974875792) (lf 15418974875792)) (node (lf 8036632260609156) (lf 27696602166) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 8671741968485542) (lf 19900934156) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27017941639) (lf 14594742986782) (lf 27017941639) (lf 27017941639)) (node (lf 28596773) (lf 13218583964700) (lf 28596773) (lf 28596773)) (node (lf 6020685853485732934) (lf 15347295998984) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 16271067733) (lf 8385307078052878) (lf 16271067733) (lf 16271067733))) (node (node (lf 14177456166022) (lf 65095288) (lf 14177456166022) (lf 14177456166022)) (node (lf 92725) (lf 27690310686) (lf 92725) (lf 92725)) (node (lf 23374409) (lf 16797521733652) (lf 23374409) (lf 23374409)) (node (lf 201987) (lf 44646442) (lf 201987) (lf 201987))) (node (node (lf 9857674860046344) (lf 8738937776406544) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8740166173) (lf 8950872402335788) (lf 8740166173) (lf 8740166173)) (node (lf 114335) (lf 14526165583932) (lf 114335) (lf 114335)) (node (lf 214327) (lf 6909078489036838) (lf 214327) (lf 214327)))) (node (node (node (lf 3412485) (lf 42803216) (lf 3412485) (lf 3412485)) (node (lf 24338844293) (lf 8740313239693336) (lf 24338844293) (lf 24338844293)) (node (lf 10890807817) (lf 27430787136) (lf 10890807817) (lf 10890807817)) (node (lf 29152811) (lf 6907425731921932) (lf 29152811) (lf 29152811))) (node (node (lf 40705675) (lf 51206188) (lf 40705675) (lf 40705675)) (node (lf 16243074880676) (lf 53516316) (lf 16243074880676) (lf 16243074880676)) (node (lf 10892382737) (lf 14521858017292) (lf 10892382737) (lf 10892382737)) (node (lf 33354359) (lf 13078214245396) (lf 33354359) (lf 33354359))) (node (node (lf 21647137417) (lf 15412515321872) (lf 21647137417) (lf 21647137417)) (node (lf 32930883237) (lf 13218583964712) (lf 32930883237) (lf 32930883237)) (node (lf 65385161) (lf 16246159497252) (lf 65385161) (lf 65385161)) (node (lf 211217) (lf 16243071440956) (lf 211217) (lf 211217))) (node (node (lf 79387) (lf 11840162641944) (lf 79387) (lf 79387)) (node (lf 17062723119) (lf 15417615608878) (lf 17062723119) (lf 17062723119)) (node (lf 6381115388755739682) (lf 16798749354088) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 211277) (lf 8316453919946794) (lf 211277) (lf 211277)))) (node (node (node (lf 51714693) (lf 14178129583128) (lf 51714693) (lf 51714693)) (node (lf 30913938566) (lf 17475986537500) (lf 30913938566) (lf 30913938566)) (node (lf 20748875) (lf 30117249096) (lf 20748875) (lf 20748875)) (node (lf 62248621) (lf 26343409676) (lf 62248621) (lf 62248621))) (node (node (lf 4830535840239196676) (lf 14594749278262) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 14910510631) (lf 41439262) (lf 14910510631) (lf 14910510631)) (node (lf 6128983214411523092) (lf 16795909023756) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 13237654830239832) (lf 6626364143719444) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 11422415381) (lf 14038120550416) (lf 11422415381) (lf 11422415381)) (node (lf 10915272581729302) (lf 14183076237352) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 113355) (lf 16383598976038) (lf 113355) (lf 113355)) (node (lf 218399) (lf 8174478674646052) (lf 218399) (lf 218399))) (node (node (lf 81439) (lf 21246262296) (lf 81439) (lf 81439)) (node (lf 17480567057566) (lf 17483234322478) (lf 17480567057566) (lf 17480567057566)) (node (lf 117349) (lf 6624850704607240) (lf 117349) (lf 117349)) (node (lf 210263) (lf 8600953629495346) (lf 210263) (lf 210263)))) (node (node (node (lf 43851399) (lf 30115938332) (lf 43851399) (lf 43851399)) (node (lf 10492233332311050) (lf 14591636559900) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 5984586549879670796) (lf 33341632596) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 62511336) (lf 19901458446) (lf 62511336) (lf 62511336))) (node (node (lf 10611335695) (lf 52528712) (lf 10611335695) (lf 10611335695)) (node (lf 20899322943528) (lf 7049402587835422) (lf 20899322943528) (lf 20899322943528)) (node (lf 114393) (lf 28361959444) (lf 114393) (lf 114393)) (node (lf 33355375) (lf 8597925945964564) (lf 33355375) (lf 33355375))) (node (node (lf 14430743) (lf 37772304) (lf 14430743) (lf 14430743)) (node (lf 49632923) (lf 17483234322472) (lf 49632923) (lf 49632923)) (node (lf 25475613) (lf 58554428) (lf 25475613) (lf 25475613)) (node (lf 208171) (lf 8316453114640420) (lf 208171) (lf 208171))) (node (node (lf 7824008685366414) (lf 14588952206360) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 102083) (lf 27696077876) (lf 102083) (lf 102083)) (node (lf 64342725) (lf 6696731277808648) (lf 64342725) (lf 64342725)) (node (lf 207203) (lf 8176268602279996) (lf 207203) (lf 207203))))) (node (node (node (node (lf 99973) (lf 215423) (lf 99973) (lf 99973)) (node (lf 26147) (lf 25809682456) (lf 26147) (lf 26147)) (node (lf 5876288089845695494) (lf 8953897401511990) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 12674634408824872) (lf 8595176093132812) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 7047339141565572) (lf 17480961031198) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14645746189) (lf 13769684058140) (lf 14645746189) (lf 14645746189)) (node (lf 6020685853350202382) (lf 15349711927304) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 33484564149) (lf 25538624526) (lf 33484564149) (lf 33484564149))) (node (node (lf 10876100109) (lf 5569595485728784) (lf 10876100109) (lf 10876100109)) (node (lf 7126927893) (lf 34132786206) (lf 7126927893) (lf 7126927893)) (node (lf 31769177) (lf 28369305660) (lf 31769177) (lf 31769177)) (node (lf 208131) (lf 16378094476330) (lf 208131) (lf 208131))) (node (node (lf 19253271209992) (lf 26881331216) (lf 19253271209992) (lf 19253271209992)) (node (lf 21723555584028) (lf 7895890987624492) (lf 21723555584028) (lf 21723555584028)) (node (lf 30257297624) (lf 16246165788732) (lf 30257297624) (lf 30257297624)) (node (lf 208189) (lf 15965226049574) (lf 208189) (lf 208189)))) (node (node (node (lf 5511685) (lf 11222520970264) (lf 5511685) (lf 5511685)) (node (lf 15691169481860) (lf 30104666136) (lf 15691169481860) (lf 15691169481860)) (node (lf 5911824443228325896) (lf 27699223616) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 65920747) (lf 22316862476) (lf 65920747) (lf 65920747))) (node (node (lf 53302923) (lf 26894700590) (lf 53302923) (lf 53302923)) (node (lf 12342823) (lf 55617564) (lf 12342823) (lf 12342823)) (node (lf 13040392721) (lf 55384076) (lf 13040392721) (lf 13040392721)) (node (lf 66974455) (lf 6274108103346196) (lf 66974455) (lf 66974455))) (node (node (lf 21512919176) (lf 10877015178256) (lf 21512919176) (lf 21512919176)) (node (lf 32932981397) (lf 15417615608872) (lf 32932981397) (lf 32932981397)) (node (lf 47691) (lf 15347303863334) (lf 47691) (lf 47691)) (node (lf 214297) (lf 16380778830910) (lf 214297) (lf 214297))) (node (node (lf 41760403) (lf 13764315330584) (lf 41760403) (lf 41760403)) (node (lf 17062194719) (lf 15418957791278) (lf 17062194719) (lf 17062194719)) (node (lf 117443) (lf 5005819820644360) (lf 117443) (lf 117443)) (node (lf 210255) (lf 15965762920490) (lf 210255) (lf 210255)))) (node (node (node (lf 6907426824589445) (lf 17480959458328) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 10767881) (lf 26862440476) (lf 10767881) (lf 10767881)) (node (lf 61710027) (lf 8739907902151756) (lf 61710027) (lf 61710027)) (node (lf 62233261) (lf 32785885196) (lf 62233261) (lf 62233261))) (node (node (lf 27552717445) (lf 17480967322678) (lf 27552717445) (lf 27552717445)) (node (lf 14910508559) (lf 23126890526) (lf 14910508559) (lf 14910508559)) (node (lf 8600134121530564) (lf 14521858541582) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33484826856) (lf 23929578516) (lf 33484826856) (lf 33484826856))) (node (node (lf 24333593221) (lf 37769232) (lf 24333593221) (lf 24333593221)) (node (lf 16930540709030) (lf 17481623703592) (lf 16930540709030) (lf 16930540709030)) (node (lf 128735) (lf 15349720840234) (lf 128735) (lf 128735)) (node (lf 202021) (lf 6626916047021092) (lf 202021) (lf 202021))) (node (node (lf 10069198377856014) (lf 14588952203288) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 33343) (lf 24474840116) (lf 33343) (lf 33343)) (node (lf 28625477) (lf 11703821554696) (lf 28625477) (lf 28625477)) (node (lf 212315) (lf 31724722236) (lf 212315) (lf 212315)))) (node (node (node (lf 70153) (lf 21918928926) (lf 70153) (lf 70153)) (node (lf 16103487915146) (lf 24172846108) (lf 16103487915146) (lf 16103487915146)) (node (lf 31867640517) (lf 34150087776) (lf 31867640517) (lf 31867640517)) (node (lf 122088) (lf 42015758) (lf 122088) (lf 122088))) (node (node (lf 21378702987) (lf 53577292) (lf 21378702987) (lf 21378702987)) (node (lf 20899322417168) (lf 7190827272011806) (lf 20899322417168) (lf 20899322417168)) (node (lf 108231) (lf 55388180) (lf 108231) (lf 108231)) (node (lf 34290392767) (lf 11704364717092) (lf 34290392767) (lf 34290392767))) (node (node (lf 40185491) (lf 8738113142679568) (lf 40185491) (lf 40185491)) (node (lf 65896115) (lf 66649128) (lf 65896115) (lf 65896115)) (node (lf 59095765) (lf 108112) (lf 59095765) (lf 59095765)) (node (lf 204081) (lf 22860551206) (lf 204081) (lf 204081))) (node (node (lf 25946308241) (lf 7049264343574552) (lf 25946308241) (lf 25946308241)) (node (lf 11428727301) (lf 33333243956) (lf 11428727301) (lf 11428727301)) (node (lf 27577895) (lf 31174217736) (lf 27577895) (lf 27577895)) (node (lf 209257) (lf 8601229849581628) (lf 209257) (lf 209257))))) (node (node (node (node (lf 99975) (lf 13420736819216) (lf 99975) (lf 99975)) (node (lf 91811) (lf 26883428376) (lf 91811) (lf 91811)) (node (lf 60661447) (lf 7472856570040384) (lf 60661447) (lf 60661447)) (node (lf 65393381) (lf 12940773193740) (lf 65393381) (lf 65393381))) (node (node (lf 13764334260868) (lf 28496930856) (lf 13764334260868) (lf 13764334260868)) (node (lf 25412589197) (lf 15418957791260) (lf 25412589197) (lf 25412589197)) (node (lf 15283559959694) (lf 16247762769928) (lf 15283559959694) (lf 15283559959694)) (node (lf 33484548789) (lf 8175712672446478) (lf 33484548789) (lf 33484548789))) (node (node (lf 4463113) (lf 20438855696) (lf 4463113) (lf 4463113)) (node (lf 15719492133) (lf 27669322792) (lf 15719492133) (lf 15719492133)) (node (lf 31765017) (lf 14522132745252) (lf 31765017) (lf 31765017)) (node (lf 208137) (lf 49889342) (lf 208137) (lf 208137))) (node (node (lf 21649238665) (lf 8739899849088016) (lf 21649238665) (lf 21649238665)) (node (lf 49638061) (lf 30109909036) (lf 49638061) (lf 49638061)) (node (lf 30257295520) (lf 16795921606716) (lf 30257295520) (lf 30257295520)) (node (lf 200005) (lf 25277528106) (lf 200005) (lf 200005)))) (node (node (node (lf 18098693) (lf 12528862129176) (lf 18098693) (lf 18098693)) (node (lf 7394316839) (lf 21218475036) (lf 7394316839) (lf 7394316839)) (node (lf 31325522569) (lf 30115151936) (lf 31325522569) (lf 31325522569)) (node (lf 61707947) (lf 6626363069977612) (lf 61707947) (lf 61707947))) (node (node (lf 10342375949) (lf 83502) (lf 10342375949) (lf 10342375949)) (node (lf 16539175) (lf 66649116) (lf 16539175) (lf 16539175)) (node (lf 109267) (lf 14526153000972) (lf 109267) (lf 109267)) (node (lf 64874167) (lf 6907426805663764) (lf 64874167) (lf 64874167))) (node (node (lf 39660179) (lf 7892176377756688) (lf 39660179) (lf 39660179)) (node (lf 16792832795796) (lf 14044563013672) (lf 16792832795796) (lf 16792832795796)) (node (lf 42571) (lf 14525086070822) (lf 42571) (lf 42571)) (node (lf 211229) (lf 6626091413294116) (lf 211229) (lf 211229))) (node (node (lf 79499) (lf 10878090492952) (lf 79499) (lf 79499)) (node (lf 66945727) (lf 52465710) (lf 66945727) (lf 66945727)) (node (lf 118467) (lf 6905775927597064) (lf 118467) (lf 118467)) (node (lf 221519) (lf 46702642) (lf 221519) (lf 221519)))) (node (node (node (lf 10231303) (lf 51141660) (lf 10231303) (lf 10231303)) (node (lf 27546149) (lf 33317474332) (lf 27546149) (lf 27546149)) (node (lf 10354461197) (lf 33339535436) (lf 10354461197) (lf 10354461197)) (node (lf 17074789935) (lf 8316449893414924) (lf 17074789935) (lf 17074789935))) (node (node (lf 14038137640068) (lf 15419385626688) (lf 14038137640068) (lf 14038137640068)) (node (lf 17063465) (lf 17063668112414) (lf 17063465) (lf 17063465)) (node (lf 8600133718083732) (lf 58530830) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 33484296408) (lf 25540197396) (lf 33484296408) (lf 33484296408))) (node (node (lf 12389946041476) (lf 7259819748120592) (lf 12389946041476) (lf 12389946041476)) (node (lf 8668436843023510) (lf 17069842143272) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 108187) (lf 16797527500842) (lf 108187) (lf 108187)) (node (lf 197927) (lf 43032612) (lf 197927) (lf 197927))) (node (node (lf 21650812559) (lf 7259820821862424) (lf 21650812559) (lf 21650812559)) (node (lf 50691260) (lf 7472305203609652) (lf 50691260) (lf 50691260)) (node (lf 26511909) (lf 5992631513925640) (lf 26511909) (lf 26511909)) (node (lf 213345) (lf 49848382) (lf 213345) (lf 213345)))) (node (node (node (lf 9808650761) (lf 12528863702046) (lf 9808650761) (lf 9808650761)) (node (lf 11818509) (lf 28476202012) (lf 11818509) (lf 11818509)) (node (lf 16247378252996) (lf 15343269451784) (lf 16247378252996) (lf 16247378252996)) (node (lf 32302643) (lf 5851894829828110) (lf 32302643) (lf 32302643))) (node (node (lf 27824824975) (lf 55658068) (lf 27824824975) (lf 27824824975)) (node (lf 5516420680164066322) (lf 25811255326) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 126687) (lf 14526155098132) (lf 126687) (lf 126687)) (node (lf 17556546632894) (lf 13078754262052) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 41758355) (lf 7893825645210640) (lf 41758355) (lf 41758355)) (node (lf 17205419926698) (lf 24204306476) (lf 17205419926698) (lf 17205419926698)) (node (lf 114271) (lf 61974124) (lf 114271) (lf 114271)) (node (lf 202035) (lf 25544916006) (lf 202035) (lf 202035))) (node (node (lf 30241272465) (lf 8738114216421400) (lf 30241272465) (lf 30241272465)) (node (lf 28642218693) (lf 7261199237939254) (lf 28642218693) (lf 28642218693)) (node (lf 64869095) (lf 8386818101245960) (lf 64869095) (lf 64869095)) (lf 209261))))) (node (node (node (node (node (lf 9733) (lf 214393) (lf 9733) (lf 9733)) (node (lf 15418974878872) (lf 7471614250740760) (lf 15418974878872) (lf 15418974878872)) (node (lf 8036632798268098) (lf 8739767510407222) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62770855) (lf 9776977157132) (lf 62770855) (lf 62770855))) (node (node (lf 4758337233296296964) (lf 14040692201502) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14641550861) (lf 13218315528220) (lf 14641550861) (lf 14641550861)) (node (lf 16247378249868) (lf 29972566024) (lf 16247378249868) (lf 16247378249868)) (node (lf 65922739) (lf 22317386766) (lf 65922739) (lf 65922739))) (node (node (lf 14175577117830) (lf 58769475) (lf 14175577117830) (lf 14175577117830)) (node (lf 63794867) (lf 8739764289181726) (lf 63794867) (lf 63794867)) (node (lf 8670640303869078) (lf 16247765915668) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 31769153) (lf 43597862) (lf 31769153) (lf 31769153))) (node (node (lf 6414433838244998) (lf 7190825392963600) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 96829) (lf 7473128763594796) (lf 96829) (lf 96829)) (node (lf 115423) (lf 64077428) (lf 115423) (lf 115423)) (node (lf 219445) (lf 31987391526) (lf 219445) (lf 219445)))) (node (node (node (lf 99987) (lf 13426105548816) (lf 99987) (lf 99987)) (node (lf 5263726381306497570) (lf 8739900922829848) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 9816541705) (lf 7473131447949376) (lf 9816541705) (lf 9816541705)) (node (lf 29153899) (lf 5992632050796556) (lf 29153899) (lf 29153899))) (node (node (lf 40704651) (lf 14591657289772) (lf 40704651) (lf 40704651)) (node (lf 31855037069) (lf 14183613110300) (lf 31855037069) (lf 31855037069)) (node (lf 13040393805) (lf 14519710525452) (lf 13040393805) (lf 13040393805)) (node (lf 16868812368052) (lf 11291507836948) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 19499129481) (lf 13213483677712) (lf 19499129481) (lf 19499129481)) (node (lf 25414690469) (lf 14180391872552) (lf 25414690469) (lf 25414690469)) (node (lf 59093705) (lf 15349719267364) (lf 59093705) (lf 59093705)) (node (lf 208141) (lf 13081975487548) (lf 208141) (lf 208141))) (node (node (lf 14863981684872) (lf 33323806736) (lf 14863981684872) (lf 14863981684872)) (node (lf 8740695583) (lf 47212590) (lf 8740695583) (lf 8740695583)) (node (lf 58987) (lf 31999188048) (lf 58987) (lf 58987)) (node (lf 213321) (lf 6909079025907754) (lf 213321) (lf 213321)))) (node (node (node (lf 51712645) (lf 13770107686936) (lf 51712645) (lf 51712645)) (node (lf 31052353159) (lf 14177439071260) (lf 31052353159) (lf 31052353159)) (node (lf 15971962424456) (lf 8739907365280840) (lf 15971962424456) (lf 15971962424456)) (node (lf 25028547090476) (lf 23927481356) (lf 25028547090476) (lf 25028547090476))) (node (node (lf 4830535838627795972) (lf 13426115510326) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 29122063) (lf 14039999598622) (lf 29122063) (lf 29122063)) (node (lf 15725791765) (lf 16246153205772) (lf 15725791765) (lf 15725791765)) (node (lf 127609) (lf 6626089265810452) (lf 127609) (lf 127609))) (node (node (lf 7121154581) (lf 12388846817296) (lf 7121154581) (lf 7121154581)) (node (lf 8470160935) (lf 50364456) (lf 8470160935) (lf 8470160935)) (node (lf 6237280849675981850) (lf 15972892725286) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 213279) (lf 6626366291203108) (lf 213279) (lf 213279))) (node (node (lf 9998691925767180) (lf 7188490004479000) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 66944695) (lf 15420836846638) (lf 66944695) (lf 66944695)) (node (lf 124611) (lf 5780425768183816) (lf 124611) (lf 124611)) (node (lf 217429) (lf 8176267260102706) (lf 217429) (lf 217429)))) (node (node (node (lf 43848327) (lf 27431573532) (lf 43848327) (lf 43848327)) (node (lf 10492233332577826) (lf 13766999693340) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 5984586550283113540) (lf 34145369166) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 66969295) (lf 8316999649232908) (lf 66969295) (lf 66969295))) (node (node (lf 73231) (lf 14183106911304) (lf 73231) (lf 73231)) (node (lf 17062417) (lf 24200636446) (lf 17062417) (lf 17062417)) (node (lf 60951) (lf 16247764342798) (lf 60951) (lf 60951)) (node (lf 128755) (lf 32787982356) (lf 128755) (lf 128755))) (node (node (lf 14592728181380) (lf 12526286298128) (lf 14592728181380) (lf 14592728181380)) (node (lf 49637035) (lf 54041640) (lf 49637035) (lf 49637035)) (node (lf 113245) (lf 28366643250) (lf 113245) (lf 113245)) (node (lf 203051) (lf 6909078220601380) (lf 203051) (lf 203051))) (node (node (lf 7824008820896918) (lf 8948670694709272) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 35395) (lf 8950598598168628) (lf 35395) (lf 35395)) (node (lf 64346853) (lf 6626087655197704) (lf 64346853) (lf 64346853)) (node (lf 221537) (lf 32811051116) (lf 221537) (lf 221537))))) (node (node (node (node (lf 71301) (lf 213919) (lf 71301) (lf 71301)) (node (lf 18979) (lf 7261195211407384) (lf 18979) (lf 18979)) (node (lf 8036632797480068) (lf 28501911606) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 119401) (lf 6624851241478156) (lf 119401) (lf 119401))) (node (node (lf 20573393541) (lf 15415081746462) (lf 20573393541) (lf 20573393541)) (node (lf 16013837) (lf 14043220831260) (lf 16013837) (lf 16013837)) (node (lf 6020121941324106766) (lf 55382024) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 16271059509) (lf 22854259726) (lf 16271059509) (lf 16271059509))) (node (node (lf 74257) (lf 65111672) (lf 74257) (lf 74257)) (node (lf 8201201189) (lf 28495620126) (lf 8201201189) (lf 8201201189)) (node (lf 31765077) (lf 29974151206) (lf 31765077) (lf 31765077)) (node (lf 203659) (lf 12942120613930) (lf 203659) (lf 203659))) (node (node (lf 19253271211028) (lf 25807585296) (lf 19253271211028) (lf 19253271211028)) (node (lf 8201198109) (lf 7473266202549292) (lf 8201198109) (lf 8201198109)) (node (lf 115297) (lf 15350799304764) (lf 115297) (lf 115297)) (node (lf 219447) (lf 12941562771494) (lf 219447) (lf 219447)))) (node (node (node (lf 5509637) (lf 51191824) (lf 5509637) (lf 5509637)) (node (lf 30783396517) (lf 28494047256) (lf 30783396517) (lf 30783396517)) (node (lf 14112033289) (lf 7473268886903872) (lf 14112033289) (lf 14112033289)) (node (lf 62773995) (lf 8174063136557068) (lf 62773995) (lf 62773995))) (node (node (lf 44899979) (lf 26219669550) (lf 44899979) (lf 44899979)) (node (lf 16241060825228) (lf 17070110579740) (lf 16241060825228) (lf 16241060825228)) (node (lf 13040393745) (lf 15346491738124) (lf 13040393745) (lf 13040393745)) (node (lf 31780407) (lf 13490531108884) (lf 31780407) (lf 31780407))) (node (node (lf 19498866824) (lf 17061789054992) (lf 19498866824) (lf 19498866824)) (node (lf 32930883221) (lf 13768341875752) (lf 32930883221) (lf 32930883221)) (node (lf 56988313) (lf 16247770109988) (lf 56988313) (lf 56988313)) (node (lf 220433) (lf 16380510395452) (lf 220433) (lf 220433))) (node (node (lf 8141339) (lf 20413167640) (lf 8141339) (lf 8141339)) (node (lf 17062723103) (lf 47737902) (lf 17062723103) (lf 17062723103)) (node (lf 118501) (lf 16386969361516) (lf 118501) (lf 118501)) (node (lf 212301) (lf 8386822664648746) (lf 212301) (lf 212301)))) (node (node (node (lf 43330181) (lf 14594741413912) (lf 43330181) (lf 43330181)) (node (lf 15829951136902) (lf 12079132) (lf 15829951136902) (lf 15829951136902)) (node (lf 54368971) (lf 33338486856) (lf 54368971) (lf 54368971)) (node (lf 31871310509) (lf 36741132) (lf 31871310509) (lf 31871310509))) (node (node (lf 23257750155) (lf 15419383005238) (lf 23257750155) (lf 23257750155)) (node (lf 14914706987) (lf 17475986542622) (lf 14914706987) (lf 14914706987)) (node (lf 32940337813) (lf 16797519636492) (lf 32940337813) (lf 32940337813)) (node (lf 33485089513) (lf 6696732888421396) (lf 33485089513) (lf 33485089513))) (node (node (lf 24333593235) (lf 14175560028176) (lf 24333593235) (lf 24333593235)) (node (lf 25683650215) (lf 14595394670632) (lf 25683650215) (lf 25683650215)) (node (lf 128733) (lf 16385209588774) (lf 128733) (lf 128733)) (node (lf 220447) (lf 8315216164049956) (lf 220447) (lf 220447))) (node (node (lf 10069194215795726) (lf 8947708622027800) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 98881) (lf 58769454) (lf 98881) (lf 98881)) (node (lf 30724709) (lf 6695219449309192) (lf 30724709) (lf 30724709)) (node (lf 214359) (lf 26355992636) (lf 214359) (lf 214359)))) (node (node (node (lf 52240007) (lf 83484) (lf 52240007) (lf 52240007)) (node (lf 45438603) (lf 17065547159580) (lf 45438603) (lf 45438603)) (node (lf 31863445189) (lf 34146942036) (lf 31863445189) (lf 31863445189)) (node (lf 62511336) (lf 6624851509913614) (lf 62511336) (lf 62511336))) (node (node (lf 10615529999) (lf 17481641819208) (lf 10615529999) (lf 10615529999)) (node (lf 20896906498064) (lf 7190140077239326) (lf 20896906498064) (lf 20896906498064)) (node (lf 111303) (lf 14521860114452) (lf 111303) (lf 111303)) (node (lf 33353279) (lf 13488902670356) (lf 33353279) (lf 33353279))) (node (node (lf 8138247) (lf 17474107497488) (lf 8138247) (lf 8138247)) (node (lf 65895083) (lf 58769448) (lf 65895083) (lf 65895083)) (node (lf 24422989) (lf 55409726) (lf 24422989) (lf 24422989)) (node (lf 198961) (lf 8386821859342372) (lf 198961) (lf 198961))) (node (node (lf 21650813585) (lf 39869464) (lf 21650813585) (lf 21650813585)) (node (lf 104131) (lf 28501387316) (lf 104131) (lf 104131)) (node (lf 64342693) (lf 25268615176) (lf 64342693) (lf 64342693)) (node (lf 209251) (lf 8317006091683900) (lf 209251) (lf 209251))))) (node (node (node (node (lf 71303) (lf 217471) (lf 71303) (lf 71303)) (node (lf 84643) (lf 7472851201331224) (lf 84643) (lf 84643)) (node (lf 54366919) (lf 34139077686) (lf 54366919) (lf 54366919)) (node (lf 12674634408300584) (lf 11291505739788) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 13763258682500) (lf 51141672) (lf 13763258682500) (lf 13763258682500)) (node (lf 25412589221) (lf 14044563013660) (lf 25412589221) (lf 25412589221)) (node (lf 32132404879) (lf 14526151952392) (lf 32132404879) (lf 32132404879)) (node (lf 32947153589) (lf 37265422) (lf 32947153589) (lf 32947153589))) (node (node (lf 4464137) (lf 6765864145661968) (lf 4464137) (lf 4464137)) (node (lf 15717393957) (lf 45111336) (lf 15717393957) (lf 15717393957)) (node (lf 25473561) (lf 29979918396) (lf 25473561) (lf 25473561)) (node (lf 209815) (lf 46743602) (lf 209815) (lf 209815))) (node (node (lf 21649239701) (lf 8950593766330384) (lf 21649239701) (lf 21649239701)) (node (lf 11122667827517468) (lf 8740315924047916) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 15491736383648) (lf 16247776401468) (lf 15491736383648) (lf 15491736383648)) (node (lf 209815) (lf 16377544482854) (lf 209815) (lf 209815)))) (node (node (node (lf 9705989) (lf 13421544225816) (lf 9705989) (lf 9705989)) (node (lf 15692243223684) (lf 33325903896) (lf 15692243223684) (lf 15692243223684)) (node (lf 5912387943877872648) (lf 7895893671979072) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62772939) (lf 6626088192068620) (lf 62772939) (lf 62772939))) (node (node (lf 7118946179815563) (lf 27431573550) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 16539179) (lf 17483234322460) (lf 16539179) (lf 16539179)) (node (lf 13040390673) (lf 58529804) (lf 13040390673) (lf 13040390673)) (node (lf 65400551) (lf 22050523156) (lf 65400551) (lf 65400551))) (node (node (lf 75283) (lf 10877016751120) (lf 75283) (lf 75283)) (node (lf 32930876053) (lf 47737896) (lf 32930876053) (lf 32930876053)) (node (lf 63069) (lf 15348377609254) (lf 63069) (lf 63069)) (node (lf 217369) (lf 26348658756) (lf 217369) (lf 217369))) (node (node (lf 41760395) (lf 14588952197144) (lf 41760395) (lf 41760395)) (node (lf 17062190623) (lf 17068231524398) (lf 17062190623) (lf 17062190623)) (node (lf 117411) (lf 11013942417416) (lf 117411) (lf 117411)) (node (lf 213327) (lf 8600952555753514) (lf 213327) (lf 213327)))) (node (node (node (lf 69127) (lf 26213891100) (lf 69127) (lf 69127)) (node (lf 27546151) (lf 27400359964) (lf 27546151) (lf 27546151)) (node (lf 54367883) (lf 27702369356) (lf 54367883) (lf 54367883)) (node (lf 16317982808236) (lf 6909074999375884) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 27560059533) (lf 13770118172736) (lf 27560059533) (lf 27560059533)) (node (lf 12343849) (lf 8948671500015646) (lf 12343849) (lf 12343849)) (node (lf 7755433910044820) (lf 15346760698894) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33484826840) (lf 6626913899537428) (lf 33484826840) (lf 33484826840))) (node (node (lf 28628560517) (lf 17474107494416) (lf 28628560517) (lf 28628560517)) (node (lf 16930540709014) (lf 14183613110312) (lf 16930540709014) (lf 16930540709014)) (node (lf 114331) (lf 15350794586154) (lf 114331) (lf 114331)) (node (lf 204069) (lf 8597240898675748) (lf 204069) (lf 204069))) (node (node (lf 5155429569463331854) (lf 39866392) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 33341) (lf 7050092735397940) (lf 33341) (lf 33341)) (node (lf 28625445) (lf 42012680) (lf 28625445) (lf 28625445)) (node (lf 215387) (lf 31993158716) (lf 215387) (lf 215387)))) (node (node (node (lf 5509485063) (lf 26213896222) (lf 5509485063) (lf 5509485063)) (node (lf 88621) (lf 25786604572) (lf 88621) (lf 88621)) (node (lf 29715958413) (lf 34156379256) (lf 29715958413) (lf 29715958413)) (node (lf 121064) (lf 13078212672526) (lf 121064) (lf 121064))) (node (node (lf 27821153931) (lf 17482178690124) (lf 27821153931) (lf 27821153931)) (node (lf 91699) (lf 7261196016713758) (lf 91699) (lf 91699)) (node (lf 126675) (lf 58533908) (lf 126675) (lf 126675)) (node (lf 17557085609182) (lf 12254120535076) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 41759383) (lf 24196966416) (lf 41759383) (lf 41759383)) (node (lf 50157211) (lf 14179318127660) (lf 50157211) (lf 50157211)) (node (lf 59095757) (lf 114256) (lf 59095757) (lf 59095757)) (node (lf 207153) (lf 6626366559638566) (lf 207153) (lf 207153))) (node (node (lf 30241275537) (lf 7190001832978456) (lf 30241275537) (lf 30241275537)) (node (lf 5840188786643076100) (lf 34138553396) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 29150759) (lf 6909074462504968) (lf 29150759) (lf 29150759)) (lf 199021)))) (node (node (node (node (lf 75403) (lf 26210220048) (lf 75403) (lf 75403)) (node (lf 84517) (lf 8950594840072216) (lf 84517) (lf 84517)) (node (lf 54365831) (lf 7895069038252096) (lf 54365831) (lf 54365831)) (node (lf 61197001) (lf 13078212148236) (lf 61197001) (lf 61197001))) (node (node (lf 3938827) (lf 30115938344) (lf 3938827) (lf 3938827)) (node (lf 31859235499) (lf 50364444) (lf 31859235499) (lf 31859235499)) (node (lf 16385086166158) (lf 16383591111688) (lf 16385086166158) (lf 16385086166158)) (node (lf 32943483573) (lf 8386818906552334) (lf 32943483573) (lf 32943483573))) (node (node (lf 10876099081) (lf 10877012555792) (lf 10876099081) (lf 10876099081)) (node (lf 15719492117) (lf 30089960488) (lf 15719492117) (lf 15719492117)) (node (lf 59093717) (lf 15347303339044) (lf 59093717) (lf 59093717)) (node (lf 198925) (lf 51462212) (lf 198925) (lf 198925))) (node (node (lf 29167530633) (lf 27686640656) (lf 29167530633) (lf 29167530633)) (node (lf 25953659565) (lf 33331146796) (lf 25953659565) (lf 25953659565)) (node (lf 52837) (lf 16246167885892) (lf 52837) (lf 52837)) (node (lf 202053) (lf 26351274026) (lf 202053) (lf 202053)))) (node (node (node (lf 18106885) (lf 13424765463576) (lf 18106885) (lf 18106885)) (node (lf 7394315783) (lf 12528165338140) (lf 7394315783) (lf 7394315783)) (node (lf 31329718921) (lf 33336389696) (lf 31329718921) (lf 31329718921)) (node (lf 8812479994762410) (lf 6907838048785420) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 10346570253) (lf 99886) (lf 10346570253) (lf 10346570253)) (node (lf 12340751) (lf 21218480158) (lf 12340751) (lf 12340751)) (node (lf 108227) (lf 15350786721804) (lf 108227) (lf 108227)) (node (lf 66973415) (lf 8314801699702804) (lf 66973415) (lf 66973415))) (node (node (lf 40708755) (lf 8736601314180112) (lf 40708755) (lf 40708755)) (node (lf 16791892478100) (lf 14182002491432) (lf 16791892478100) (lf 16791892478100)) (node (lf 42523) (lf 15349719791654) (lf 42523) (lf 42523)) (node (lf 212253) (lf 6907566392101924) (lf 212253) (lf 212253))) (node (node (lf 8194894349) (lf 6344065068055576) (lf 8194894349) (lf 8194894349)) (node (lf 25954184863) (lf 15420568410158) (lf 25954184863) (lf 25954184863)) (node (lf 118435) (lf 9639001331720) (lf 118435) (lf 118435)) (node (lf 201041) (lf 31185227826) (lf 201041) (lf 201041)))) (node (node (node (lf 18619911) (lf 24470383644) (lf 18619911) (lf 18619911)) (node (lf 14103628297) (lf 20508) (lf 14103628297) (lf 14103628297)) (node (lf 14651005509) (lf 34144844876) (lf 14651005509) (lf 14651005509)) (node (lf 66969323) (lf 8386818638116876) (lf 66969323) (lf 66969323))) (node (node (lf 7189451020506244) (lf 50415168) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 12341777) (lf 41442334) (lf 12341777) (lf 12341777)) (node (lf 45639) (lf 14525079779342) (lf 45639) (lf 45639)) (node (lf 33355371) (lf 26345506836) (lf 33355371) (lf 33355371))) (node (node (lf 14588969297028) (lf 8737563386861584) (lf 14588969297028) (lf 14588969297028)) (node (lf 50166451) (lf 53516328) (lf 50166451) (lf 50166451)) (node (lf 128715) (lf 55403570) (lf 128715) (lf 128715)) (node (lf 200999) (lf 31181557796) (lf 200999) (lf 200999))) (node (node (lf 25677872791) (lf 7470927055968280) (lf 25677872791) (lf 25677872791)) (node (lf 25953925280) (lf 8738942608244788) (lf 25953925280) (lf 25953925280)) (node (lf 62247653) (lf 22047377416) (lf 62247653) (lf 62247653)) (node (lf 215393) (lf 51421252) (lf 215393) (lf 215393)))) (node (node (node (lf 9808654857) (lf 13424767036446) (lf 9808654857) (lf 9808654857)) (node (lf 28596779) (lf 33317477404) (lf 28596779) (lf 28596779)) (node (lf 15145852569740) (lf 14518904167432) (lf 15145852569740) (lf 15145852569740)) (node (lf 64875251) (lf 5992632319232014) (lf 64875251) (lf 64875251))) (node (node (lf 27824823947) (lf 55674452) (lf 27824823947) (lf 27824823947)) (node (lf 10774258872239122) (lf 8950045889560606) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 114327) (lf 15350788818964) (lf 114327) (lf 114327)) (node (lf 8989227831901374) (lf 15964972306468) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 48049811) (lf 8738250581634064) (lf 48049811) (lf 48049811)) (node (lf 17205419926682) (lf 24472742956) (lf 17205419926682) (lf 17205419926682)) (node (lf 49759) (lf 61980268) (lf 49759) (lf 49759)) (node (lf 205107) (lf 26350225446) (lf 205107) (lf 205107))) (node (node (lf 30249665177) (lf 24199063576) (lf 30249665177) (lf 30249665177)) (node (lf 30789702341) (lf 7472305472045110) (lf 30789702341) (lf 30789702341)) (node (lf 61198023) (lf 13487292057608) (lf 61198023) (lf 61198023)) (lf 205711))))) (node (node (node (node (node (lf 5639) (lf 215971) (lf 5639) (lf 5639)) (node (lf 15418974878864) (lf 24467500056) (lf 15418974878864) (lf 15418974878864)) (node (lf 7473132551373956) (lf 27428165686) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64868007) (lf 5780426305054732) (lf 64868007) (lf 64868007))) (node (node (lf 20573393543) (lf 14044987168798) (lf 20573393543) (lf 20573393543)) (node (lf 16013861) (lf 47212572) (lf 16013861) (lf 16013861)) (node (lf 10892381711) (lf 15346490689544) (lf 10892381711) (lf 10892381711)) (node (lf 8813030826419378) (lf 6626088460504078) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14177456430730) (lf 58820192) (lf 14177456430730) (lf 14177456430730)) (node (lf 63792787) (lf 27421874206) (lf 63792787) (lf 63792787)) (node (lf 111193) (lf 16383594257428) (lf 111193) (lf 111193)) (node (lf 51571114048) (lf 12941583743014) (lf 51571114048) (lf 51571114048))) (node (node (lf 78361) (lf 7261194137665552) (lf 78361) (lf 78361)) (node (lf 8740170285) (lf 8739766168229932) (lf 8740170285) (lf 8740170285)) (node (lf 114383) (lf 14525360274492) (lf 114383) (lf 114383)) (node (lf 220469) (lf 32792700966) (lf 220469) (lf 220469)))) (node (node (node (lf 6836920372497540) (lf 13770105589776) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 5263725831013024772) (lf 27688737816) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 10890808841) (lf 7895343916161088) (lf 10890808841) (lf 10890808841)) (node (lf 28628523) (lf 22048425996) (lf 28628523) (lf 28628523))) (node (node (lf 44898955) (lf 14594746656812) (lf 44898955) (lf 44898955)) (node (lf 31859235469) (lf 15420568410140) (lf 31859235469) (lf 31859235469)) (node (lf 10892384785) (lf 15344344246284) (lf 10892384785) (lf 10892384785)) (node (lf 17075373451444) (lf 12253580518420) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 21647138445) (lf 13763241588752) (lf 21647138445) (lf 21647138445)) (node (lf 32932981427) (lf 17066620905512) (lf 32932981427) (lf 32932981427)) (node (lf 65389273) (lf 15971281588260) (lf 65389273) (lf 65389273)) (node (lf 200975) (lf 25274916924) (lf 200975) (lf 200975))) (node (node (lf 14864921996424) (lf 34129116176) (lf 14864921996424) (lf 14864921996424)) (node (lf 17062723127) (lf 17478939338798) (lf 17062723127) (lf 17062723127)) (node (lf 54851) (lf 32002333776) (lf 54851) (lf 54851)) (node (lf 214345) (lf 12942099642410) (lf 214345) (lf 214345)))) (node (node (node (lf 39131781) (lf 14040690628632) (lf 39131781) (lf 39131781)) (node (lf 24471487622) (lf 14589757504540) (lf 24471487622) (lf 24471487622)) (node (lf 15971962423432) (lf 27701320776) (lf 15971962423432) (lf 15971962423432)) (node (lf 25028545517612) (lf 8175025209238540) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 4830535840239196682) (lf 13770115551286) (lf 4830535840239196682) (lf 4830535840239196682)) (node (lf 8468059687) (lf 14177439076382) (lf 8468059687) (lf 8468059687)) (node (lf 6128983214411523140) (lf 16383592160268) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 31780469) (lf 6907564244618260) (lf 31780469) (lf 31780469))) (node (node (lf 11416121877) (lf 12526286295056) (lf 11416121877) (lf 11416121877)) (node (lf 10915272581735446) (lf 17480549957672) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 114397) (lf 16246160021542) (lf 114397) (lf 114397)) (node (lf 215327) (lf 6907841270010916) (lf 215327) (lf 215327))) (node (node (lf 5119330265992800268) (lf 7258858749180952) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 66944671) (lf 54041646) (lf 66944671) (lf 66944671)) (node (lf 124579) (lf 5991532002289672) (lf 124579) (lf 124579)) (node (lf 218453) (lf 15966836662322) (lf 218453) (lf 218453)))) (node (node (node (lf 52236935) (lf 28496930844) (lf 52236935) (lf 52236935)) (node (lf 5372023466279846922) (lf 14041878648860) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 5984022775292528652) (lf 8741145926484052) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 17486886587598) (lf 8387368393934860) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 10607664647) (lf 14595415386184) (lf 10607664647) (lf 10607664647)) (node (lf 17060369) (lf 8949221255833630) (lf 17060369) (lf 17060369)) (node (lf 6165082517612825622) (lf 16383592684558) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 128747) (lf 8316450967156756) (lf 128747) (lf 128747))) (node (node (lf 77335) (lf 13213483686928) (lf 77335) (lf 77335)) (node (lf 49637019) (lf 17482429013032) (lf 49637019) (lf 49637019)) (node (lf 25475669) (lf 16385212734514) (lf 25475669) (lf 25475669)) (node (lf 204075) (lf 12941294336036) (lf 204075) (lf 204075))) (node (node (lf 7824008820896910) (lf 12389920562200) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 36419) (lf 27427641396) (lf 36419) (lf 36419)) (node (lf 62245573) (lf 6696456399899656) (lf 62245573) (lf 62245573)) (node (lf 197987) (lf 8386962519522364) (lf 197987) (lf 197987))))) (node (node (node (node (lf 75397) (lf 210303) (lf 75397) (lf 75397)) (node (lf 20003) (lf 7472301445513240) (lf 20003) (lf 20003)) (node (lf 101959) (lf 30112530486) (lf 101959) (lf 101959)) (node (lf 16267907625) (lf 6906326220285964) (lf 16267907625) (lf 16267907625))) (node (node (lf 27017945737) (lf 42810398) (lf 27017945737) (lf 27017945737)) (node (lf 28604973) (lf 14592978742300) (lf 28604973) (lf 28604973)) (node (lf 6020685853485732878) (lf 58527752) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 13096848487663668) (lf 6626363338413070) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 2285640201) (lf 66668158) (lf 2285640201) (lf 2285640201)) (node (lf 8201201173) (lf 30106239006) (lf 8201201173) (lf 8201201173)) (node (lf 23374361) (lf 29975199786) (lf 23374361) (lf 23374361)) (node (lf 205711) (lf 13079559568426) (lf 205711) (lf 205711))) (node (node (lf 9857674860046344) (lf 8950044010512400) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 11122667827517468) (lf 8739903607184428) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 12391577405141072) (lf 28369264700) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 203069) (lf 8175715893671974) (lf 203069) (lf 203069)))) (node (node (node (lf 9703941) (lf 17480957361168) (lf 9703941) (lf 9703941)) (node (lf 12392634598532) (lf 8951419473799192) (lf 12392634598532) (lf 12392634598532)) (node (lf 14114132489) (lf 7895481355115584) (lf 14114132489) (lf 14114132489)) (node (lf 65919723) (lf 8314800625960972) (lf 65919723) (lf 65919723))) (node (node (lf 53288587) (lf 26220194862) (lf 53288587) (lf 53288587)) (node (lf 16243074880652) (lf 54041628) (lf 16243074880652) (lf 16243074880652)) (node (lf 13040392777) (lf 15346760174604) (lf 13040392777) (lf 13040392777)) (node (lf 33353271) (lf 16789066016788) (lf 33353271) (lf 33353271))) (node (node (lf 21512920204) (lf 37763088) (lf 21512920204) (lf 21512920204)) (node (lf 25414683285) (lf 14043220831272) (lf 25414683285) (lf 25414683285)) (node (lf 65385113) (lf 16383598451748) (lf 65385113) (lf 65385113)) (node (lf 211225) (lf 25543352382) (lf 211225) (lf 211225))) (node (node (lf 7616019) (lf 12527360030744) (lf 7616019) (lf 7616019)) (node (lf 8470158879) (lf 14182002491438) (lf 8470158879) (lf 8470158879)) (node (lf 120549) (lf 16799283079276) (lf 120549) (lf 120549)) (node (lf 215373) (lf 8597928898754602) (lf 215373) (lf 215373)))) (node (node (node (lf 51718789) (lf 42807320) (lf 51718789) (lf 51718789)) (node (lf 10767909) (lf 24172843036) (lf 10767909) (lf 10767909)) (node (lf 61709003) (lf 8953899817431112) (lf 61709003) (lf 61709003)) (node (lf 62245581) (lf 31175266316) (lf 62245581) (lf 62245581))) (node (node (lf 27552717451) (lf 47793718) (lf 27552717451) (lf 27552717451)) (node (lf 14910510607) (lf 7259821627168798) (lf 14910510607) (lf 14910510607)) (node (lf 32941386389) (lf 14519711049742) (lf 32941386389) (lf 32941386389)) (node (lf 33484559065) (lf 8315214016566292) (lf 33484559065) (lf 33484559065))) (node (node (lf 28628560531) (lf 14587878461456) (lf 28628560531) (lf 28628560531)) (node (lf 25683644055) (lf 15420031537192) (lf 25683644055) (lf 25683644055)) (node (lf 113307) (lf 55399466) (lf 113307) (lf 113307)) (node (lf 198949) (lf 8596691142857764) (lf 198949) (lf 198949))) (node (node (lf 10069198377858070) (lf 12527360036888) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 17071677) (lf 65073198) (lf 17071677) (lf 17071677)) (node (lf 27576901) (lf 6906325683415048) (lf 27576901) (lf 27576901)) (node (lf 221527) (lf 49324092) (lf 221527) (lf 221527)))) (node (node (node (lf 43855495) (lf 99868) (lf 43855495) (lf 43855495)) (node (lf 61692587) (lf 45111324) (lf 61692587) (lf 61692587)) (node (lf 27567950477) (lf 33344778336) (lf 27567950477) (lf 27567950477)) (node (lf 62511336) (lf 8595176361568270) (lf 62511336) (lf 62511336))) (node (node (lf 10615537167) (lf 14183643782220) (lf 10615537167) (lf 10615537167)) (node (lf 20899322943504) (lf 24469072926) (lf 20899322943504) (lf 20899322943504)) (node (lf 126681) (lf 14522128550932) (lf 126681) (lf 126681)) (node (lf 33349183) (lf 8598475701782548) (lf 33349183) (lf 33349183))) (node (node (lf 14433815) (lf 6767788291024912) (lf 14433815) (lf 14433815)) (node (lf 50161323) (lf 17484844941352) (lf 50161323) (lf 50161323)) (node (lf 24422941) (lf 58555454) (lf 24422941) (lf 24422941)) (node (lf 201009) (lf 8597928093448228) (lf 201009) (lf 201009))) (node (node (lf 25946308249) (lf 6415945641256984) (lf 25946308249) (lf 25946308249)) (node (lf 100933) (lf 8951423231895604) (lf 100933) (lf 100933)) (node (lf 60132005) (lf 25537051656) (lf 60132005) (lf 60132005)) (node (lf 199017) (lf 15968178839612) (lf 199017) (lf 199017))))) (node (node (node (node (lf 75399) (lf 219519) (lf 75399) (lf 75399)) (node (lf 85667) (lf 7895063669542936) (lf 85667) (lf 85667)) (node (lf 60658375) (lf 7191381591232576) (lf 60658375) (lf 60658375)) (node (lf 65393383) (lf 11703822603276) (lf 65393383) (lf 65393383))) (node (node (lf 13764332424324) (lf 26222821416) (lf 13764332424324) (lf 13764332424324)) (node (lf 23264578189) (lf 14182002491420) (lf 23264578189) (lf 23264578189)) (node (lf 32132402831) (lf 15972884860936) (lf 32132402831) (lf 32132402831)) (node (lf 33484557013) (lf 6909075267811342) (lf 33484557013) (lf 33484557013))) (node (node (lf 10876100105) (lf 7469551592681488) (lf 10876100105) (lf 10876100105)) (node (lf 15717393941) (lf 24441805864) (lf 15717393941) (lf 15717393941)) (node (lf 31765065) (lf 29980442686) (lf 31765065) (lf 31765065)) (node (lf 222127) (lf 16791485081650) (lf 222127) (lf 222127))) (node (node (lf 20574972553) (lf 8739762410133520) (lf 20574972553) (lf 20574972553)) (node (lf 50690741) (lf 28499290156) (lf 50690741) (lf 50690741)) (node (lf 15491736383648) (lf 16383604743228) (lf 15491736383648) (lf 15491736383648)) (node (lf 222127) (lf 23935345706) (lf 222127) (lf 222127)))) (node (node (node (lf 18094597) (lf 26212323352) (lf 18094597) (lf 18094597)) (node (lf 8034429470852228) (lf 8953893374980120) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 5912387943877871624) (lf 8740318608402496) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62772907) (lf 6907563170876428) (lf 62772907) (lf 62772907))) (node (node (lf 72205) (lf 28496930862) (lf 72205) (lf 72205)) (node (lf 12342799) (lf 58769436) (lf 12342799) (lf 12342799)) (node (lf 11827525788405776) (lf 14525079255052) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 65400503) (lf 6625951826855956) (lf 65400503) (lf 65400503))) (node (node (lf 13380115) (lf 6414432739015696) (lf 13380115) (lf 13380115)) (node (lf 12943601780884) (lf 17479207775272) (lf 12943601780884) (lf 12943601780884)) (node (lf 47643) (lf 55397414) (lf 47643) (lf 47643)) (node (lf 218393) (lf 5992772710976548) (lf 218393) (lf 218393))) (node (node (lf 81563) (lf 39860248) (lf 81563) (lf 81563)) (node (lf 50691767) (lf 50364462) (lf 50691767) (lf 50691767)) (node (lf 120551) (lf 18826139656) (lf 120551) (lf 120551)) (node (lf 215375) (lf 25279625266) (lf 215375) (lf 215375)))) (node (node (node (lf 3936775) (lf 23128201244) (lf 3936775) (lf 3936775)) (node (lf 14103629321) (lf 27669319708) (lf 14103629321) (lf 14103629321)) (node (lf 8247326714725514) (lf 28507678796) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 122479) (lf 12938073110540) (lf 122479) (lf 122479))) (node (node (lf 27560057477) (lf 14044996081728) (lf 27560057477) (lf 27560057477)) (node (lf 17063469) (lf 13215362735134) (lf 17063469) (lf 17063469)) (node (lf 8600134121530516) (lf 15347297571854) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 17144231350488) (lf 8597238751192084) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 28635902613) (lf 11839089432592) (lf 28635902613) (lf 28635902613)) (node (lf 16929599868054) (lf 14595931543592) (lf 16929599868054) (lf 16929599868054)) (node (lf 108235) (lf 15972893773866) (lf 108235) (lf 108235)) (node (lf 207141) (lf 25275955236) (lf 207141) (lf 207141))) (node (node (lf 21650814607) (lf 17475181236248) (lf 21650814607) (lf 21650814607)) (node (lf 25954187937) (lf 7190830224801844) (lf 25954187937) (lf 25954187937)) (node (lf 30722629) (lf 21510529032) (lf 30722629) (lf 30722629)) (node (lf 207763) (lf 32798468156) (lf 207763) (lf 207763)))) (node (node (node (lf 5509489161) (lf 26213899294) (lf 5509489161) (lf 5509489161)) (node (lf 11818533) (lf 27400363036) (lf 11818533) (lf 11818533)) (node (lf 31863442061) (lf 29979878972) (lf 31863442061) (lf 31863442061)) (node (lf 124531) (lf 21512101902) (lf 124531) (lf 124531))) (node (node (lf 21378702983) (lf 14596220692558) (lf 21378702983) (lf 21378702983)) (node (lf 10770135703634962) (lf 7472302250819614) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 108183) (lf 14525081352212) (lf 108183) (lf 108183)) (node (lf 17557085600958) (lf 43073572) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 40185479) (lf 6767925729979408) (lf 40185479) (lf 40185479)) (node (lf 65896107) (lf 15416273427500) (lf 65896107) (lf 65896107)) (node (lf 58043085) (lf 60925544) (lf 58043085) (lf 58043085)) (node (lf 197939) (lf 23934297126) (lf 197939) (lf 197939))) (node (node (lf 30249665183) (lf 7260370577680408) (lf 30249665183) (lf 30249665183)) (node (lf 5840189336398889988) (lf 7050093003833398) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 27037223) (lf 12937536239624) (lf 27037223) (lf 27037223)) (lf 203117)))) (node (node (node (node (lf 83595) (lf 26210226192) (lf 83595) (lf 83595)) (node (lf 7125357093) (lf 8739763483875352) (lf 7125357093) (lf 7125357093)) (node (lf 8106588688450694) (lf 8739493974675520) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 65393353) (lf 13490529011724) (lf 65393353) (lf 65393353))) (node (node (lf 11278859) (lf 83496) (lf 11278859) (lf 11278859)) (node (lf 31855040141) (lf 17480549957660) (lf 31855040141) (lf 31855040141)) (node (lf 16385086164110) (lf 16385201724424) (lf 16385086164110) (lf 16385086164110)) (node (lf 17075377129684) (lf 13075780500494) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 21242381) (lf 19337852944) (lf 21242381) (lf 21242381)) (node (lf 15717386773) (lf 23592) (lf 15717386773) (lf 15717386773)) (node (lf 56994505) (lf 55396388) (lf 56994505) (lf 56994505)) (node (lf 199949) (lf 82000) (lf 199949) (lf 199949))) (node (node (lf 11015690987656) (lf 28491950096) (lf 11015690987656) (lf 11015690987656)) (node (lf 25819441324) (lf 34136456236) (lf 25819441324) (lf 25819441324)) (node (lf 54885) (lf 16247778498628) (lf 54885) (lf 54885)) (node (lf 209221) (lf 31720003626) (lf 209221) (lf 209221)))) (node (node (node (lf 37032581) (lf 13216056901656) (lf 37032581) (lf 37032581)) (node (lf 13838868007) (lf 13215362726940) (lf 13838868007) (lf 13838868007)) (node (lf 15971962424516) (lf 8953898743689280) (lf 15971962424516) (lf 15971962424516)) (node (lf 121453) (lf 8174475453420556) (lf 121453) (lf 121453))) (node (node (lf 10346576397) (lf 34142485550) (lf 10346576397) (lf 10346576397)) (node (lf 29122087) (lf 12390725865502) (lf 29122087) (lf 29122087)) (node (lf 124627) (lf 28356681740) (lf 124627) (lf 124627)) (node (lf 66973367) (lf 8385170444404756) (lf 66973367) (lf 66973367))) (node (node (lf 47000211) (lf 21244165136) (lf 47000211) (lf 47000211)) (node (lf 8597930391455892) (lf 14594320924712) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 63051) (lf 15349988228134) (lf 63051) (lf 63051)) (node (lf 215325) (lf 8174203796737060) (lf 215325) (lf 215325))) (node (node (lf 9996488740972556) (lf 6414433812757528) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 34276212407) (lf 17069842143278) (lf 34276212407) (lf 34276212407)) (node (lf 124651) (lf 11014210853896) (lf 124651) (lf 124651)) (node (lf 211285) (lf 31722100786) (lf 211285) (lf 211285)))) (node (node (node (lf 18632199) (lf 26220194844) (lf 18632199) (lf 18632199)) (node (lf 27546121) (lf 34124353564) (lf 27546121) (lf 27546121)) (node (lf 10891856397) (lf 28508203086) (lf 10891856397) (lf 10891856397)) (node (lf 62772943) (lf 8597924872222732) (lf 62772943) (lf 62772943))) (node (node (lf 14041896524426) (lf 51216448) (lf 14041896524426) (lf 14041896524426)) (node (lf 17063441) (lf 6767790170073118) (lf 17063441) (lf 17063441)) (node (lf 45591) (lf 15349713500174) (lf 45591) (lf 45591)) (node (lf 66975475) (lf 38838292) (lf 66975475) (lf 66975475))) (node (node (lf 14592728181394) (lf 23123220496) (lf 14592728181394) (lf 14592728181394)) (node (lf 50166443) (lf 17482160576552) (lf 50166443) (lf 50166443)) (node (lf 104091) (lf 58549298) (lf 104091) (lf 104091)) (node (lf 202023) (lf 31718430756) (lf 202023) (lf 202023))) (node (node (lf 25677872783) (lf 7893139524179992) (lf 25677872783) (lf 25677872783)) (node (lf 25953925280) (lf 25817022516) (lf 25953925280) (lf 25953925280)) (node (lf 64344805) (lf 6625950216243208) (lf 64344805) (lf 64344805)) (node (lf 217441) (lf 31189946436) (lf 217441) (lf 217441)))) (node (node (node (lf 4757210232804084740) (lf 13216058474526) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 8199099941) (lf 23580) (lf 8199099941) (lf 8199099941)) (node (lf 16245364197516) (lf 15343537888264) (lf 16245364197516) (lf 16245364197516)) (node (lf 65923827) (lf 22048950286) (lf 65923827) (lf 65923827))) (node (node (lf 27824823943) (lf 17483252431956) (lf 27824823943) (lf 27824823943)) (node (lf 48065203) (lf 8739489411272734) (lf 48065203) (lf 48065203)) (node (lf 126663) (lf 28358778900) (lf 126663) (lf 126663)) (node (lf 33354337) (lf 16239850215460) (lf 33354337) (lf 33354337))) (node (node (lf 41758343) (lf 24465402896) (lf 41758343) (lf 41758343)) (node (lf 17205419922586) (lf 25814925356) (lf 17205419922586) (lf 17205419922586)) (node (lf 48719) (lf 62498414) (lf 48719) (lf 48719)) (node (lf 207155) (lf 43556902) (lf 207155) (lf 207155))) (node (node (lf 30249665169) (lf 8949220450527256) (lf 30249665169) (lf 30249665169)) (node (lf 30791801541) (lf 7894517940256822) (lf 30791801541) (lf 30791801541)) (node (lf 61197991) (lf 11014211902476) (lf 61197991) (lf 61197991)) (lf 218023))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac82a201362a32c583020db83d58a7c1760e0629b2268ac585bc2962b78d1a86b46a71db8b0a85b46a31a88a061a962972b7828e0b4a1c18a4ca9a2a786f9876cb16876628f2c28b2d87eca9e2a3a1f9813c11e813628b2c28b318a1c11a043804d8a0c9721f8898d3c4d0223c44b2f2948b2d3e5d0223e589cd89fcd7235e8b9189ecb0a2928b2540ad02a3dccffe3dc627703c832189cc17603c9b6d89bc28e0c6626b1e08b16371a24e37b5ffb2c5878e7fe626725f8ac5898cd6e36a625f2718315896c0f20c562572f18461892cb168926253288896a2c7624f27d8a06892c7727fe615725da1553a6cf2e3a662473a3868e3c5d00e3c562433eea23f4038e6588ecd6a3588b9163cc17628c80f220898f20c889ce39790223e56237332893187fcb121e083ca2b08ded3a1e1fe3a162333708dbe2e4622f02382b600e81c188ac97e36f8d0d82cc97682c49af25d8aee26b622725d89ad269c7f6269622325d89a53f0cfc63f0621f0e1a21b39e8e61801c35a0b4a18e0e74137801831904cc1320058135867cc3686762173498d322e462130a3a1af25ca1ad883c5fe1bc620b17f86f9881ccba3308b91880ca5e0d161ff4088fb187ec3020f2619b297a1990dac36a07983c5870ca1e25ca1c13e0c97228782d20a4831a3978e62408901a3a18f820e78a6e26561f735ba1f3295a1ef30f8db1407d02240761eb30f8ce9879cd6e0c0a1e317f86a9877c7721ee61db1e183027fe61d730f8ce5874c78a85b61cf20a8889872cf823d2d01a3d261a7297a1a53e1d00e3e161c719386a9870c9960c6a1bf3e0901a39861bb3718d6686dcb121dd8ded86ccf824068e8986bc99686acf864038e7e0e161a70f782ea0d161a32fc8de9867cd662c48c2e2e48dc232e8de9866c2f20d14e973f18e9539ed01a39e61970bc8d7e1aa61930d69ffe863c386862ce864088e75822cb0a8226187359a18334da17f2908da985eca2a2c761770da83c9113c07a11361732bb87f626a601b22aa019824c14e8244c133048c0e282616f371a16b35f8ded859c08e0704e6f3f18e6d858c14e06c615f3bb8e9d3b1cec64058ede177615b2f589a235361532958da9837e0de3a861272ffa125071cbca32a41bf06f801a0714ebb2978349242cc0a31b890a1264eb72318c852cecc561678142133459302d85921068eb61208b3a2d1844a854a1593adc41a3ad8eba40490163a78ec61128b3e856607308080d22824ffb27689de81c4f233fe8f21856c14216484cd855cae626b47f31f288c61fc615382b8e9d853c016080614b23888f22b1614709fa14302382b584fcbf62e4613b20c804d84dc41a2ec8636112613304e8222060612f28f8a09814cc962e44db7027a051369cda62778db584ac3760dc804d849c0d61264e3f4058e3d848c586175611f31b8cdd846c3721be61172d28c810f0c3c2080611331884e5843d0063fb610b83385e1206c7d223b8819841c7ca2eb898a1fc48e710a809a197846d236c8e62368ac53bbd0123bb4e730c88e2f38b8e71840cef64018ec91cac37a1ca60ff1f4881983ec0e228260f72f18ce983ccbc62f48ce983bcc6232a60eb10a8092150845d3fdcc4e108813e2318ff5839c0d612560e338fa0df4058edd3fde08e1334e2b38a8ff5836d0123ad4ebf10a80a22f78469386ce1a3af4fdb2d58e2a3f660d71f580da24b8c0620f4ec331384c9384cec23848eda17560d3175a0cf3ad90123b660cb3408d41831d0163b160c3005801a1258b6e1394efb09b85ed387ce1e3be60bf82b8e3982ec7d20288bde20460b71f480a22f7881582cca4226c60af4048ec13bcceba4058ef182aceb63848fde308490b00a84e523fc90a2a588fd829c8a22404e473eb8e45828ce42827d0063ce609b10a80a22f784653a9d0063a960972ea80721144fd33868fd22d5609331b84e5823cc863b090123fa608b2b98a3a2ca608710880b616484816f5d0223a142132738e8e4038f99083c20e00a82116f3c0b22f984816f0dbce6f085766f55bcf159856a6f360830598ac581fcd022ef8d3d81ecc0a81dcc5a33360732c28dea2ae89313d4cffe3d4606f2c28a4a2ca606b2c28a4e2cb60232c2a021819c1b62ba840d807cb0e807606331c84e5817c702816cdce3728b91815e0020f5888f0da804d221c88e2768885814c7d22688bd62064c6731a8c662b153774dd81da4e3604f296834d812cfb630ad01a3e04c2730a8b3a30960472b78992810c38280fcf8680ed00e39f60372b583822c7a03339e901a3ed602f22588cd80aca4a2c2a01a2a58b25809cb0e20aa0232268935807c82a24f601b20a8b0a24d60173718df1804cb0a2ba8b25803c89a23d600b0c8a0073a19022397502f297834d3dece963f1902d0d4cc762b1433f0d489e20cf46f73cd90163de46f31bd8ac21bc60030bd83660f55fff2c1835a7fd5ffb0db83c97fdc74a054c2de0e7414b05281522b15ff309f86117fbc41a1135feb02381b5) (ReplayFast.packedGroup 6 0x88fa4018e7ca060f2625f8e7899521bc86e21a898a897644b1f7828626a64472718321910c0c2049643f0b4a43b075901990dc78e90a6433049a42f00b82b590acdc637b642737b8dea1d08cae0e9891e908cf723a4641f0a4a1c18b1cd128b1641b02381b1905e1be0c464132e4a40f2298cbe24c640b0db83d5901c03a0ad61cb872898d900ce8e3db90198ffe27e37a63fb1f788fd24acc6624a88ad8fdc82a24d63f30b583218fbc82224663eb022880d8f9cbca36b63e32278ac58f7ca0224d63db05181c10bec3060be63d72938b258f4c2d20d68399232c7e226488ca8f3cf623e263332b687e28cc89918f2c2f601363c70db83c58f0cbd620462df30a8f4e88f89960c58d12271a2dd353c89a24c4d473538b6235163bf2938b35837dfee83785e58eec89624663b72a089198ecc2f60a063af87288658eacc0a12663a72b8828e89b87e28d04f9f3888f9d8e8cd7e37b639f86f83158e6c14e07063972b98a3a2c963930288bde11b491722589158e3cad68df638b17f86a18e1c9fe36c636702788118d3cd36369634386f89918b7e37221a62bf27f8dad894cc7e33662132f08809830ce16390609735b8dad815c82a21f6047020808a26a60370c1a0070338a096f3c7fe888502302689b10bec2fa013501b2bfa365405ca468d05013297a335403cade8b7500b2c1a005401cade8844fff2c5a0553fdc9728114fe72bea035307ca163074fd7357a2bd3e0cb063e04fcf1428ff53ebc63a8d34fab2bea251113cbb611347f32e987f1242c4322424efb1098ef912bc4ae6f34ec31088ec13e9c4328304f2f106a0950e8cb060e845f710985f517cc42617c45fb10985f917bc42617b44831078481133c42213344c710884c5134c42213444cb10884c9135c42213547eb1f287e91fbc7ca1fb444b1068449114c41a114491b2bf8919265c972265498f25c898d0eacb060ea439b2c183990e9cb060e94de32c08de1249cafe24949232bf8921245cafe245491f2bf891d111c41a1114f0f3cb8f0d385d0063854e334018e313cdd0163cd4ea34058ea13d8cffe3d84e274038e253e6d00e4024f074038f053d0d01a3d04f5b4068f593c0d01a3c04f2b4088f99209cf2a2094fa33ca8fe53cfcf2a3cf4e533eb8e512d5d0123f38b553e7cfd62d54a8b3ea8a893e6cfa22a24f433e98a89273cf9e2734e273e689cd209cf4220940133898011385ce16004448710784858e0c2de0e7cb060e7637f28a8b1f2be8b1d269ca3e2bb89a57fdcb067fd61a32c4a1a18c2ca5e8c261772c5a1758dec3fe8a2610701da105849c42e8494b3b1088b39839c42e839609310ca091818c43281860172c4a01511bc42a11b446b10a8469202c7d220248171f48815343c97e34342832608281118c42a118446710a8465117c42a117449b10b84992cacb0a2ca449710b8495124c42e124448f10b848d26dc97626d49ab25d89a926cc97626c48af1f688ad203c7d220348131f4881124dcb0e24d4b372c28b3520fc7d620f44e710c84e524ecb0e24e49332c3893124fcb0e24f49432c3894137ecb1237e4deb2c48de937ccb1237c461310d86117fcc4367fc502f0bc902d0f4cb160f443c72c583c50f2cb160f243cf2c583cd37bcb1237b4df72c48df58a8c7868a8622b35ca2298ddca4a80460032c5a001307c96230763733068da58dbe21636943d72c583d58dac7428c763670e68a82246636300b82c18d7c2d685eca2a2be8322890a1798d6c89a240635730f8da1868cd7a86863532b9a2798d3c63e7ab634b359a34736a8db2348a19d8d0c3460d3829e8a1436b2c583698cfc872282610f3598db13cee10e3ce4f4b208a02e2198f4a3d6633b0bc83498cdcd6636a8db2349a19d8cce1ca218632f07981ee013632b0ba9ff98c9e21e0c463232268aea23d631f2c182d20e7631b254a2e9895c42a895631728c80fa8024f4f4038f4d3a0cf2e3a04ef74018ef58c4ce7e8c3e23e0c4630b35b8db18c1c1767104b332c283ea2cc4c1f30780f61f8886d85acb161e4a1698c0cf663d162ff069804d264c97226462fb05d83898bdc28a2b78d1a8704b272c28b258bccade8bbc28e87062eb20888698a7cae28a761af2b7a1ad8b9ca5e36a62e336c8bfa28262df0a5a1ad8b6cd6636a62d70a583858b0c6728b086758b4ce8e3c58695388c0123eb8e21865c78a86562cf2ee8b918b2c2d20c641532c1876605461d32c4a1d18b1c9720a189958b0c09a11962372c1875e054611320aa2353f1ca5a047826609881460708096023888228083413e3cfc63e34e5b3cb8e593d9d0223d9432710ca1110c4c32626f83118afc76280e4b2f2c283e22cb62bb368a22a8674a6b2a18a6a0e162b725c8a1a0a58d1a2b78995269c976269617325da1718acc9e22818da98abcd6a30b8da18aaca0a3688c3e20f619717fa19589bca1e89b62a70ba8b160f683c60d38346079829a8a1603b11d8695399c28e0e142b32b88176399a03a0e042a3)) (q (ReplayFast.packedGroup 6 0x3cacf2a3a266873168bd29a1846d7c1de727c1a5de71966af052a4199aace6239e837d80ccb1e80c83899a9e2b60a58f0f3e48f0e19166a311d9e099a7c03a0b1669b2b5828a8c9669705282fe06c66937e09da618f9ea185bca1a85b668f2f484619a2c08e0b16687008802689f64a32b8817e0e34393302a4a10dfc37e29b83919a0c91e299ca662c7667f37c8df635ea23129dca7638941fb07f81fa013667b025a67705181b599cc14e06d666f02680a226a4dfb1268d7a3028df91a4c41e109869199ace923dc8e8e2c181d62088e26999ca76246646f91b8e89998ce8a05d8ae291b431b28d8319997cd02996cbca35066570db8405994ca9a2a786fd993c8aa013664b2af83d585cca3e85c632f28f8889223c4e631b8c6233843cf15e9e110bfc08e02589a90bdc2f68cb82f60f483ce0bf888d977c0929775d431d79d41919c14608261df919a26d85ec96a85e61b73328ce53cdcdc686d4e4f3e88eb1243c3e687740bb0b58d5a2b3897228a8afa0a3a4620d6a6223978e6288f875e6f58f9639e8c2a3ee839a0e08992952890e02e813a01b822621188be07887ea3cd8e4d07cc83a07c8935991cbbe33a42f70d982f60f266431d087bd98fc6221a363b30d9a3b198eca122b58e8a6f58e7a30a8fb20e0899222f8b1d98dc57e378663301f81b598bc94a98ac896247662705d87e270763cb0bfa3c9988c28e287835a04d661f32d9cf1986c2d60b49479985e39e2ca89de278a1fd8e7ca9e2a687828e7a6131e08ded983cf4e3648861982caea8a262ef2b782d68bb66070d6a31d980ca3603ca3f195dc1de914e5760ea41370b781368e04f0b208a451190c9963c2864197fcd5a3559829745c582161857674565f797d84ee144850e71d65f797d9c4a1469e8997ec4ee145850e7d565f713d84f271465f313b85127216363005a36197bc09a2f6846d514ca2651465eb0b481368c765e7027a0fd85ec0f285e645303ca451514ca1a28d9451978cada2654bf72fe8bf628258cf2b3899550bca122878a1650b54575158a2a63365df2f4854a11b65db07d83c5975c2d60c665d3606961a1d998d9973c7e226465cb34692e9971d34e37f9341970c01a13965bf14f83253e3c4de2e44f0b3e38f0996ecd1a51660c78318edd96ddbfe08d9b7d1a9c6a65cb65b330fa1f236989fe34c888a96be56621f655b0a283191a9c6a64f153bf1db872e17fa2913cace7a0e246a75bf93be0fb83fe53796fe1a995a60b4835a287828e2b792be956a31e3a28e8e39ea23e0e0831605d80f23ca655b1da96f11a9e55a1a9973d956d5a65be82d29188e5e6f592be94b96f1954ce8695242cb03b83110afc2ca00782bd8b7c96605d8fe54efd4de5bfa5524f193be5cda5ae5bea55a5cd828e2b78d6e87c97068b792be0f995a696d835a0b487420e7a5b23a362df03c8faa25aa2dd96dc28e2b795a60d682d21ed870a0e18e7e96cd62a88f80fa0c565af5cd8b02357a55a0b5828e2b7a26e25c8e5e398a23e3e58c2a3ee881e2648b1e1f788465c1a5ab2958c3e21f65a71dba59d966c7721ed65534f1a552874973d954d4de0a393be2b789725bfa59a5cd973a5cf96fa2be8d5a9188b120b58e5e398a23e6f58f9630a8fba2648b1e211970696995a60f9a5524af65a70d6a2365bc659b96696fd968e19e369659f1cb87b5966e1ba5cf636b8da87b5965c60a17f8d49964c01a049658f293a261232ca16232658b0e7a1b22654f2b5c4a3765c148b722d8f29961c15a01365831db87b595fcc6e139657b1c287b595de42224865732a58b258b7cfb68b78fb995bc2920c6656b3c48e5d959c08a83f655f9579735958cbda34f655f5cfa55b37f9739955c1de0e66553259895a5c49722226a111953cd6687c654b2b38b1d951ccca24c65436f58fb23ea653f1f89fd194ecbf288c653728183d594ccbf22ef8b9194bc75e07483a594ae23237a652727889de1dba1e1870c2d20a4831a8708e5e29b9bd60546523024846d947cbca946cc5a2e4651737186f991dc1d691d891d944c1d6091650f07583995c9c77e88c8ded4efd3be4ee8a2a5c953bf2878a124ef650b03ba35d941cf3e3ac65032f3881193fc7e20a58ff593eca5280464e337a8dee32b8742938892193dc35a05464f30d6839d93bc83e28264eb075a3ed939cada80ba3ce26364e33dd8e9a0e864df39d9bd63d9a47b91e8399936cb7235064d72f58809934ccfe35064cf0bb8129932c14606c64c70bc834d930c82a24c64bf0d6838592ecd6234364b7025880d92cca060d164af2af8901245c82224564ab07c804d929c8162f38901928c0d6126643b208a439927c24e24d649b3a18b1d925cd6637a64931828d0d2f7cbde83f648f281834d922cf723ef64870ba834d91fe47e2656483264a47f30a8fb62c7647b271891991dca820e664732928b3591bce7a0e0646b2baa069919e2428e364630b5a26d917c7920f2645b1f788cd915c09620464530b481d60c5a44f) (ReplayFast.packedGroup 6 0x320c56e15e9a65164dab215b99d1112c4ea112993e32085826749b4e08c92a1160cb0e2c596bd112cb0e2c58cd21129aae64b85825af99c5160ccd22c38b12164a07a6a2444b2c38b122e8844a3a88ede16099162e598fe164a07a6444b972c38b16176821a08345832c38b165af8ba21128ea23b7997a1764073002966213a861601c853e66498f633499862e8844a3a7a0da1608b96597995d2e5cb0e2c58be612080aa02d99460568215160cb0e2c48b1681e995e15e9946056958d01cc00a59885d213a8616158814e01c8e9e3aa8eb23a88eee3c88e2a3b78b965a59b020538b0e2c5965e160991215e98fe083824e64245835978616641993666a9a921608baa69f86de69a994e84585f1653cb122c586861e5879a1c8593715e99b5641cb0e2c5958d5a5cb0e2c59b32649965e69e857a66f958f030821501cc44a01c8baa6ca4c830959a312e5c4ea17599422c5879a27d8b1227e9ade1e586de6c0965e1ab400b13a9662563861664d800a14f99063208b966534073106844e111844a84d80722e88baa5a5597b6ba823266d594f13a9662563861664d800a14f990632085d62c28b161e6840e68859431e79ad5320c61615f858a65099ca2ea8c4a1128eb238a8c81650cb0e2c5820e9cf824a6445907641857e16299b62c38b16083824e9cf9a19641c61613a9936204cb962c38b1617585da08a87aa08399bd002d66256385d213a85560028e9e82b88115b3cc56133481313a88126a88c56132400b185844600284492e5c21a17648132c38b1615c857e1629a6666b80530358146085400b2ec8ba22ed8b422cf8b961858052001800a01780725b385721338eca3bd881267e9b4619685fa6b1481323b88126418db66d5a6f265059076418876680593710684ea3b88eda3a9a0ae1138446112800601780722e58b3e2e88bb22ea969614f96ce15c84cd5b3daaa6789ab623b96ab268a5e55a5d6aa6d4558f59884ea65c86165b396961118ea23b787aa56356972ec999a2e899862ed997a017807263d9696653558f2c38b1656356cf65c86162c38b161128ea23b787aa563c5d6179858a086958d5b1c0b616996914a6cb122c5929a1e556bf092820d5adc0ca01356ab64d9a0a6d89b3e5a5c9a29be56932fa8481598c5d2690565f2c38b1231ba75927ccb0e2c48c6e2fc8ccd174c5d214b9a222c389f22c48b0a2c589d659796de5b09592137963a32d81de6649946333820e2fc825266198f62229982217969d597c5d214b85321378b0e2a88b122a3965e5b39982240894a5af565f10a8dfe450a7525b8558f0839945562c35a2b583814a8cca64a845d317499693a1c34a1024e133eca085174c54268885d2384a7163a1965e4a6caaa2a99b593a1ce865628b0e27c89d60b7876637f83a63a49bd63dc8fb25a496624a696c65aa825609399c2257958e5a5569306a92a5598d6624a592a22b488962c789ba246566327c89d6095824e670895225296925ad958f30f88893a1cb0e2c496ce4aa81aa0938e865af558b2c38b16563926606a824e3a19589597cb0e4a3966206a824e5978e8725299c1384c5d23a18e119d4c9f6275a54b9528db19c5cb0a5b6654b36a8c2e8856087284a5493a1cb0a5b685422aa8aa63a187421bf5b5b17f87013a1cb0e2aa8aa62a389d61c085fe194865688996ca59a96d225682de284a54a3a183a5174daa268885d2095a756311cc46384cb165654c472c381d65b245d36a8814215b854a68884ea2c38b129d4879a384821a9c585d23118b463138c563b89b5a386a0866a4a75b3028ccd384da226a8a7521e6814215b854a13aa75608a99363138e12133675715b92859d4c5422c28b161028aaa2a989fa275834a19487019d3d68259e894a59d52a32c38b0a4a8929a25292959c5e716174674b302a0e59d1c06a111673f2c38b169cf67432c38b1615a85826ac99d29cfc15a03582159cedaf212d9a419cdca5e36c67337b184b67f1672f2958a5e04b672b19c89a219b672705684e5061c06e1faa0a2061672303880d624d671b04fa7199c7c06a7fb671b3158572176a71783184cd833c0b62f9857a176a0ce120671304f85661335da79c49da618c9ea19c4c61e1869d699c3c82225489199c2ca520fe83451a7ca0637a8dee302869e1265f77340861176fddbe7ad86267dd667701f824a99d67077af86267df6703331883624c66ff2bb889a32787fe23d66fb21d8bc20228815944c94e94463e72eea3e5055c27a055804d37ec0d637e66f726e89c62c78e860e766f30228bc221d88119bbc52e02481c19bac5329a366e711d87627bd44a37ae9be61289f019b8c02200f81b16ecc4b612a84be6ec66df053a14f85381b59b6e6da7d484ee7b466db13c850e7a566d79b59ed21449cb19b5c51a1439c599b4c01a00e82b99b3c3ae05582019b2c04200981c19b1c33604866c3021a6bf2f4846591fca1291f66bb0f783c9954ca1295466b72f684619a9cd1a9a966b3024845d))) (q (q (ReplayFast.packedGroup 6 0x35b82f22825a0b0a4828a4345a03954839d67ec2960d6a58967ac7120a58ade86459e3753862a75259d3297a2d9672d1ea47687e247f59c781686f9670c1ea22a893566fccae3068cd95bacae626a500728790054abd2ae5ba81d24ad52af07781d64ab59b7056a57d654c00a33d962a6459942664994f6539aa61439a39653c4f26535943650850e1479a59206c0962f388193a1c00a12296fe3a199166549a4a13c851e68e99926965953002848a5bf8e86645850e13b99426649aa53f3c96260e4e87002848a5bf8fce119809202680863a19a2a14699513f3c9f62758bda3f359af005801a085517745d917a2e459ab61f8cb6618599b07696152bdcaf65b95993053a5bd661c43610c8701660cd0e2e4597b31e8b9112bc41e12b596b85785f9657c5fe1e5594f13b9a49651c02207059436ca8516692593f024a6bd64dcbc6024846564bc5226be59272ff8491647ccf217e591764599721439959645c5121469a492d1d736381973d122da221228b129c58e065b9448b122879a2c28b162d1840a33d800a27e89d619799120d24b471e689f62758db22d159132f1990d3a1cb0a27e8b162758e85643c086119590713da71963bd92612c9a49598d66264b84b2694566312d990d566da4212c991d4a8d22237f920d4a6da721279a413f3cdaa2d14cef2e98fcd17ccbfe032849909acc4e133400b1cd8cee09a800a6b7857669c8586642a741002c00a33b85f24a6966117cc26a2c58b121e5800a6b58cee4a885f227d89d636a959917cc7c600285ba10a8aaa2a9866a19599ea1c084de17ca752566d8ee11d9a7117cd05a43783f217c4cef4a8842a2aa8aa633b86561c084de641917a9d4426b96082694a6c58a15b9b025979aa133bc9f62758daa64145f32c28b160de9a2217c84052e5d57255d8dfe55b45f369c996a129825664745ef971934909ac26a122c7aa6b5426b64586864a8845a115842a13a86166b5959a4a686de13684de59787223c78ef609a848a2e58cee17c99126b3426b1258b76013826a17b9abd645c9f627e86b21ab86de4a6590f12f990d2d1cb122c299162d198ea38198dd645cb122c2988261d8dfe61e59132c38b125db988232d9865642cc0a12459072c48b0a63fd7a25e698f737f979d63bcb122c296bf608981e37f98295a5c7665d65693035848d5a3c606343568709487c5598d9b62c38b16083a0e62ff96620949a21598d686598992d5a1c4be6bc567b5d781d64b3566f3128c85598c4be647559b2aa8aa6882558f692849e69e53af02081294a8ccf6002512b2ff8b9533de73a690849e12c9a7222d991d320c0ca1254c47032848d22dc0ca204cbfe125400b31188b63c88ee600288121e684ea1794c471cd9ad52bdd6e237f96d922dc00a1e684ea1858721204cb0e2c5821a311820e66d45d308885e5160c582566875e59b45831da876256044870de94b902cc7361ed400b1218736002816e02c85521b7968a6508581121c4865a244cb34d9871121c7362aa8aa613284861be45831cd8581132dabe27d89fa1aa87364a6868668880b200284ea1858af627d89fa19b86721ab82869cf84ca08687aa69298ee66f806a9d1813a3a78eae3bb8e4617c85ee062818233d827222c8ae20e18db639d88b66c644cb2c28b1610344872c48b161e540b3132842a1cd800a05b8aaa2a985d21c086521809a222aa8aa22c289fa2c589d6102840e0c3834a086825205a848602c45d3132845610a873613685d2204865218086de320912a450804d44acb0a27e8b16275840a103810e0d24c8368a879e68b48132aa8aa627d8b1227e8b161be86ae1e545d32a985d21cd853213784ca116842a27d965e2048d0e2e58bfe3364b9712580362e448131b7994216045d310a87360028aaa2a989f62c489fa2c5865619a87021be84da1e586ae9cf965e6c08aaa27e82822c28b1627585d268a99be102840e162834a44aa285174d9b667a858a0de9499132c7362c38aaa2a989f62c489fa2c595865a3967a13286561c086fa58c87960778cb61aba73e59799d1132cb0a5a089d62c4968e27d8dfe36a9685121cb0a112ce065b640b32c489fa27592aa4eb91468a1834901cc0b25a440533028495002c736598807218584ea01784463a88ede3aa8f222c38b16204800a08685be08a820e1c899bd002c4ea0028072185966201784463a7a0da3a88ede174a0ae01488122c38b122c5844a31b965e3338be2179879a13285821e5868669c80b21214b472c48b0a380859338298e5160c7aa6c444cb2c48b161d58752566444b0029b01014c41a13a8556154844a16080521328cd216485da08a99c612b99a9164c4ea2e544cb6a680b21208b4613240532c38b1601485da08a824267045832c38b126ac8cd26ab84ae81e9a65112cb0e2c58592051821608380d60939a1a1599a1d01cc00a59885d21858b0e2c580721558552112859205185820859916035856664445932c38b12164a07a32099ae15999a9) (ReplayFast.packedGroup 6 0xa39c98225f86112d5cb5634768cb077a8c9a38e48a24668df03b8321a36ca4226b68d730f88858d7c0fa8d768d300d80421f5820224d68cf30d8da58edcf666f581d60e983a2271a3b530ccc3a30c664f024a64da32c7520e94c3330c8b91a31c9525c868ab332a8a9a30cca62406563958866da2fc95a60c652f10da52da2ecace26368b7172a8b31739629a2bccae33968ab22689399ebc9762c3889a9c0a7ad8a6cb0e8a6480320089a9a29cb0e226a7028038c9e324a265a28c1de4ce689f37f947191dc1d691d89c6248689b226a4c1a25c0e68ce4a673a49bd63dc8fb22998919a24cb0e9c0a26529bcdea37b8cae1d0a6820e88a6e2a08b1e922891d9ebe6fe9eb688f226a7022c3882a903a26632787fa80362672e4a05a899688b29b8b1da21cd7e1df8df591ec896075a479a20c0f209166833a49bd63dc8fb29a0687f30e887d113c89a113687b2549dbda1dc75e0d6a3813decf7a0ea68731c2882588ae22a881648f277a48da1bc28e26562f70b4a2f5a1ac16e09968671d9a621a18e22626d8a3e82e685f6b18deda16c89a07c60ff2f3a0fda15c27e02682c5a14c9da24d684f1e5a2918bec09a117429b0a6a2f9891c5ea891684b10d842e1ad68470d6828a97a40731298071a10c43610c86f1a0fc7169fd4fbf3d48fbda0ecca615868372c3889a9bfa7028168ac607ca129a0cc8222518865a0bcdea6c0a20580ec2de1d7a039a0acbce2f2a2218b4c2de1d7a23611da2d1a09c08e0ae68233dd8e9a0e6681f05b80e6099645b225a459a06c8463e5681731f852268c681320088f9802c2d28028399a03c7f623e680b030804da01c2d20b7940da00c1761f88ff59ffd56655187e255567fb4cf93261f893318bec3728be64a792988f92d5cb5640067f72b8817e0e267f35e381d64b567ef2e884512d0c5fa2d084519fac1720e267e703582019e1c7e29e189159f8c2fe06d67df3fe8cca2a58a9a24c89fe37a491725189159f6c55a3af88fd9f5c7f622167d33af85599f3e12a2b1679b1f7a799937c1d6225a4de0e267cb8358a099f1c1763fd61af2868d1a0d682961c4a1ad9f0c94a8ee67879e18a1a2b6898d6adc2ee6ad578b33297899eee7ba5f8664f14ba64d9efcbce20267bb34698d19edcc7622b67b3253a02d9ebe05a2b167ab039a79d9e9c94e24664eb258889693a67a327a8de9855ca3a855679f292882a220613b1f5a1399e6c2865ba679728e82fe8f065af20a8a4a96ba4b19e4cbce2ee887d3feccca3fe8b259e3cd7e37a678b58e85ae58a595f1c0995e1bf41370b481368e0861e89167873dc8f899e0cb6a2e38d419dfc0fa0c8677b024a5ed936cb5a93667777eb86327b15da77699eae7db862676c67732d98b8a350676f00581b94e9c0c2080522f4e980f648b4bdf0288bdd9dac09a11a6767026a6b99d8c146080675f82e9a89361cd06361675b12384920378c118f0ca3a855a3c25ba675712580de1aa5ab720c9ab59d4c42a10c85519d0c9de27886ad9cfc2de1a3673b2f484699c6c9de27886a99c5cb5e2df8d419c4c0c204863a31dfa3a19c3cb5e2df8d3d9c1e706770670b35f8df59bbc9d62b166c72f28bce26d662b32d81da98a66bb2f4846d993c14e06e64ab07aa4a9985cebe22165ef2f68469979dbd66d565e31a38d1217a867586dccca86d63ff306a25186dc44e86d8aba2298c3a8ff65cf1dda015971cd4677265bf96e93f996ac77e1ed658b1dd87b9956c7761ed65530e681ca250653f2f68d4194bc42a19b64bf005801a08064b3292a1cd920c896075839a91fe422246645f5ef8d1a61c63f31f5897a282633306681a201362fb180a2093c3cf0e978620b0b98281872c9de92c615f10d842e1ab613722288822f0a0fd43ec0c2434c07e04a50cf43390d201350bb42f90ba0134863872886143dd0f643e804d84bd11e448804d845cd7e35c86112cacb2a27689e224d8abe0f161132b6a5cd44ac42e44a60cf12aa0cd753cae28be5d4b0b5a559057ca960575c1f285a331365ca363655bb313da7116d8c0829b15b5b2b3a47d515d4525155b570b7a52d6d4ca368fc48272b5a4bd1f3c7ce2095aa32c49aa16d3c2ea9ae469f037869d6d1c14e9bb5b3f293a2d96ccc302917444f2c4a111106c41a11347f301b87f16caca122b3a4816b3c2ea6b356eb28e96e96c6c3ee9855b1319aa5ed6c0c60688a5af30bca7096bac93e24e883a9935adf0fea0896b3c3de8925ac735e8d7288ca20637c5ab725da12d24acac6057c15e24a4d973568d956acc3da0ba834e0daa2856abc8969c35aab46f8e0a4865aa325e87d62978d662825a9b7e99c922319f996a4d18234691f96a2ca3a2b9a22169fc73a1f15a7b6ec84a169cc6ea2b15a6b13b85167cf5a673a0838d696c29277259fb2b799f9694c17670751df74b856e7d251cb477894a25791c9477d1de25491c5692c94694f5a3372884fa71c5a2f1f687d69515a2b1f487d696a5a1f29089a9686ca5e25e87d6)) (q (ReplayFast.packedGroup 6 0x2908a0a1ac8db22fea0e5aa7c0f225582458f2e3ca282686ba1aa02daa6c8222558921aa5cab292562bb359a2b9aa4c28e2646a8f3df8f662456a8b359a429944cadea1b63130a2a3120df4e5705da9ae395a511a36cd36a366a8701f8126aa0c02a06d6a7f2ba88f90e0cade0a38381a9ec3ee2cd6a7732d8de1a9ccae205da7b1a9bcd6690d6a6b0b3aa676f5a4f1a98c36e0ba83da0f26a5f0ba83da8f162a7297a2a5a96c3f6a72647b253a479a95c1d2a94c76a0e864df0d68176253a4dda93e9ae39d6a4b1cba589a91c29297a6a4331a88ada8fcbc23686a3b0b9a2018dac35a8da488b2958889a8ddeb21279ef59dacbda9da46a310d842e1a86a330db8dc61e386fda70cbea3158596a7060ab82a8481a8be9de3356a2b257a08529dce923dc8e8e2c188220778a762496a2735b8a5e8c28daa2efa909342e8e67fc8d0a2b16a230a380fa9056a1f1db87b1087c21e0c56a1b1d0a429a85c03200f8209a84ce365726a0f10d84321c14e375888d1a58641033cf8e3604060070bba005972d34a972933d917e45e61e68970a1a895a82ccca92561e71e1a1e5a81cd6e8606a0305d8f49922c9162888ad29225ed797e9ed613e9e89a48ca1e0d6829697a6777862a2d53ebe9223eba77518dc6367a869ff1889f817dbdeae18a9f6da7ec82225581d6914661730fa61669e62d72b7a2d5a7dc3da8ca66570f8a9c98e2c7122b5a191878c82228d89ce38b8a59671cd6e1aa47bb1dba1e20bca38a35b85fe949872e89887ba36c8d329958bfe67169f3866902e02082c595dcd6e1db82f21aa8a5e898a30a2efa5956d3cb5a2ff8d4a36b43d3208a575055c7820f782ea6d381560f469ef0b18349922e48a2c7502b2c18f6e3dd8e263a69029a7ae3e22e469e7157865e15661e335ba1e1a78c0e212569df8678dbe92569db3888ed1a75ca4e3598da18f0cc9e2e460472b9a0468f069d32ee8da55b1c5d63b88e1a5b166c73598df565acb3e2d2996a1144a3f9b189b688988ee28fa45565ecbfe839532325e897e2ab8ab265e522f48b929f4a780fa03b932148bd22e50a48172f08815a73c8ba21587e9a72ca522cd5e031a18ef93bdc62618b9e012d0ceca3a98ef62d05f8731384d17aacca623f5ea76aa920d775c87684e5daf5e7979a382976d0f3ddae0f39cf176bc58a15f9ce14c4c5ce5ae4fcf3f3931176ad83a255985d75bc02a0068129759c53264446331279e0d186dd6618c9daa18d861a76b5d677599d6e7b7862e7a95d6f187863a7aa5d677599d6e1889d8176ac63276a862a775463318f86321899f85a27e89e51a69c700a801a0484e537b2849e7c545f733c85f5078c1e23948ed1a70c48200384cd99ee67a99d8881a6fcac20f56277332a27e94a613b2f08c41296ca3289d4117296a13a013811622069bb2b489668df69b7030a465a6cc3fa8a36417905a111a6bcf666f5835a91e647f07787520e8a6f691f64cf0d1a4ce0cf41bb010802606e465b1969ff1a6acbbe3668d41a69c02e00e8209699da663e469a30fc87c1a67c3f29e2699b2b898b1598e75a1248bfe598678b1cc87c55bbe78a16d85c25bb61ff1e3836e90aa01628199b60f5415787f89de0d3834603080820556997021a9932f18469a63c98225d82c5a62cdfe5fa69531de87c19dac66a9da5f2b8ad82963e48e820df458715d85867ca569ba54969994dc92a94d486b26f89c621a69872589be1a60c3ea91c5f837e09fae1869ec5a5fc77a1ee697b3188c5e1bf697724c893a20e8201a5cc02a125696f3529a1e350696b019837a060696712da71da58c13a062695f02d857a120695b7ae84aa79c695775a862e7b16953145850e1449cb55a6e9521479699a54dc5e1469ed5a53cc1293b694b3578695a51c28a402427b09e82b5a50c97625f8d49a4fc3e20baa3c5a4ecd5a80e4b2b07d8b2a0fa8a962a7893628083c540aca7a0ea49cb0e983a227189ca2a08a86249902a3786937256a3b69a0a9333eca889a4bcdc637a692b00780161848b72126692714ca6b9a48ddb2772863675a691f0a5871a70662a78a983666ac4c7731d84e5a46c28e97a656395886759d5c6a22dc8d769d569170a39009954c2ce280a551857c2f235ba15da44d87238198d9a22c3a60e889bea2264773d99bd691d66833a4a6823dc89ba2485bcf34b8a426f34b2b0fa8b29057cabe05758cf28498cda2eca12a2e649335da491844ca1684450fb09290f98aae2ae8aa486f28c886d9a5c9769a565b3295a5b199ac95699a643b255a4398e9ca1e8e961c3287a1c193fca1693f572735f9725897ca1e8974f4b2518f49299ca2225a81d6299690f195a90b3408d498e1c9da8e14e13256a3b63846823075a8222476907371a495299c822299690330d8dad8edc95a8ed4a6f0778a6da3fcc3e36968fb6108e0662868f761e8e0663a501b25681d62888faa2088fb22998f6640668f3157a73a154569b1489c514a7d29e03c9699a3bcbca35268eb08d9c09) (ReplayFast.packedGroup 6 0x45297360559b3e2938d6636c8bbe2c290b242ba01230faada867a33653394ca534962a9ad897e251a0f95cdd14a53851570ef820d452d14a0558a4e8049711452d14a5cf515321f888a2f5a565453c9fe358a411452c156ab681562938d6636c9b3e5c897367bb970625191528618d26453914a86751530558a4e3598db258a9b3e2ef8b0aa50a6b6455915283ee346359a2327ad869f1a79f0f83ea94d7bbc1562938d6687b57375c881566cf8a4e3598db23068d122b8886230f9705218ca161f889462088861401c35a40156fb0ba95a9562c35a209a18a0e7461f0d68176357a4f60b787663a28e8e39e8f165629d4e187868d0d4c3521c148ab22a8939055c1565cd4fd77c39e7218a9eed2d1de721899eed196cd0219645f30bc8c820d341570558b465bf8fd6957a24e17c4a670758a668eda93117cca5e8d1970658aa2c24af83f25be87c617ca2f2ab19eb58d1cd6a30b8db18bcc3f21248c8240b56fb58a97060fc87c225789525c4972222681f25bca702125a6a21db96f917cc7c64549156297a2e6369a2628ab89fe358a1ca9238c362e488e617ca40ea319eb77bf849e7ad62c358a85ba5bc624f4549156055a55e891e1f230f8d6a35896f636961c735a8d625bdccea9478ce53f5c1565cd93c62d196fe9578fd65cf96f687196fa89195a6893ab51897c772ad1624f0b596fe1a983e634d94de4af8da62b58c3e85e9705891e1c65be8d5e0b591525bf87661cb87c61a98d3636994de30da4f6891a2c1871d6fe35ba1f686097065cb8ace871a24e569a346897624f03e9629871cd6e86086a65bf877a0c0a97e871a24d897c2d28978d12949a261886e21a0c54fd7055973e05597364f1a55e2d1962a8bc8c3e5c180fa5bf8fd65378ad60a28312398a23e1db8e7a3ee8faa4afab461eda8725694fd75cd96f24f1962a5be82d63f58f1a39bab0a53762f38bc93c5ad8c2d63f562f33698616537828aad88a4236c8d6e8bc96f9ad8c6a6ad26b5f1db87c18bcd1524558d120b5a2f25cb8a423488d2e36c8d6a33aa51a3394f033c08e61ad6dbc61279bb9893d6fe35b877a85fa24dad4c72e1f16b4f1de87b5ad2c2be7546b470f987c190cc08290c6af30519fe9a45c3f21f152430fc92416b1c2be76d41575cd9ac605596fe8e7d62a16d96f18d1c28e53741571e6898605586a68d1a26a56963478d192be874a39e5be63471e6898605586a64f18ace8d187c61d087821c295a6a4594dd055e1d25be91524558156569a39e4afaadf1dda9a18e7c21a9738cae33296f24ab97221d7a9358d1c79a1f0a9a21a9624f1a987c16b1e1d28d196fe5cd94de5cb915245596faad195a61e0815689393c6861973a3cd89de6b18d3a8e79e420f992beabc96298e7cbc2888962a8e7aaf20f992bd8d1d72e4549156ab78d66290a345893d6f65be94de2b59152455878205593c628aab0a88f8fba371a436893a1fe0db8d720f987064af9ff2ad26b475be94dead1ab4e5bdab52ad5c7761f06b535bf873e1c49e31ad3d4de0b7972e861aade5ce96fe1f0874293c96f23a38f16a4e9629ad2cfaa2c79706259a1725c46b475cb96faad18a4645491568d2ab465379736ab7973a5bf8a260fc92be9738cca5bc9722256ab41ad1c3965cd94de2b593c6102a55a5bc870a1cb875ea5196f5ad0cad60d6a49a88d660f9838f6dacfe21a89b6b3b32e8c795c9c77e9c28cc25c96b3726aab3334d82b5acbc036012830a8fc6b2b2908db1ac9c4b67c0439b0e68fb226f8b1d94ecd669b1a53a37b6b23359a9de9cd6b1f1f88f49aa5cb12642aa969d6409f027880dac6c3f68ef6b170a4a415ac4e47289eab0f2b986a5a46c35a287a919ac2ca2a7526b070b5a8dd9ebcaee9eb6b033c68e6e89b4df7124990a3038df5abfcbbe34faafb2dc8c41abdc9669426af32b582d628aa8de88f8fbaa6e97128e38faa256970611397218c9c0ee8c96aef5cf8e025ce6aeb2b7a915a7ec35aa7e64df2b8a4ddab9c35a97a6ae332daa8dab7d7363829739ab6cffa332a9cf2a6a495a5de242975638b2b48b1d0f4c35a0f45e170a2a389244c6c21b1a149135e976083422f13e9e15078cbc29154103050859e24481e2135406302b80622e98856a73822e0406ad7291a221ab4e1ca9cd6acf13aa09970bc02a06c591f05281b1142c26e64745071429c3670b85067116acb2f9a0a9aadcda235b8d6218466bf2df8d49795e71632a525b496817205e9551142c50a7888502795450b149850a7865e437918d927905ba7aae9de69af8086aad84f66e98236497932f05f9331496d32e05f9259ab1c6629ad6ab7aae9c31779dde670b84ee70a5de714484f677966bf13aa6beaad6ac313a8bd232a6abf2df8ca9aaec4ea06f6ab713aaaba06faab5aaec52213d9e21aaddc4613e9c2daace09a26c6aaf0faa1d9aaac2ae85564c3292a57293065070feaa491fbcbb61fba50610653af87c93adaa3ea8e8445b336cc8ac285a6aa71d2a621aa8c976)))) (q (q (q (ReplayFast.packedGroup 6 0x7b191e587bc2ea6a860fb47c8952432da2a4754f5339ea83d39ac026012804200d90ba433903a43290c60b58a1e29680f21f88e6a3d4a831814c7d2009804a2908aeeacda221802dec64145eef252a3893fec30e7bb9d2a4378ffa47e5eef381920d7b1ca4e8045e3b3449b3d74ac7d2009804a5baab326a25c3f0d6a21e8b25b6b35b97316bcca4234d89b163de1d290dab2d42bcd3642b477f0fe80260129af21df82c542bca4642b573b9a49dca1899ec55cccb0a293a3f15cbc3e6a54572b0d6a63a93d572335b8b160c0a3f15c7c35a998a4f15c6ca228c65717318a7255c4c73a0554593164a8f6638459316498815c1d6fa36497037ae851272756fb7b1851272956f3328a05156ac09a197845d569cbdaa43559f1ed87c609494e30ef93a5537c2226da54db71384ee71c54d7051a76e919491b20887e2225a8328c089194f2cf6223353c70a38ff53f6c28a7544beb63d97a1107c41e2fa8fd94dccca633853576ef84a679d52c33dc89154afc0f2ac54b57944aa922eb8b5542bc2ae26c4e570aba8d9375c94e395477f1cbaa1d055d0ae362877eabb96fe37594da0554dd742b8d8a1df815637592be0c3aaee7bb52bf37590ae362877e055aaee4f183fa5bf4dd75378dd653588b2055a08a21093c65ca93568b0821a05d81be70f4dd74b093ca05594de42b8d8a1dfaaee5bf8dd65c88aea82293724af8b2a1f087c61d0870a569aaea5cb537308681be4dc53cb5c481554dcc9628c152c38a28155375c82242b8a2e1df81565c08dd64b0895603c88663d19bd63d9a43e8e796fe4dca60a5bc81da248891a32d88965c553735ce81554b0c77e42b8d8aabb90ae28b97021df937253881564b0a3965cc8ade375aa923e28f623d4830e1a9959e251a832039a8694dccdd642b815638096fe53792be0ffa08a567972e2518ae222588220a3aa8e70788ca32ba3fd375cdd64f1935742b81564d58e025cd96fd4d5c77e055aa5a4b04dd7535970242b8a2e1df815637582864d58a524dc94e22b88176a9c8f4a3d580e63d9834a93a96f94dcd70242b8a2e0558e025bfa9b20fe8aca0cf94de039aa014d5d4d6225970220890ae28b93562b88176a9c8f4a3d58f6608aa7a5375d0ae1df8156375970682295aa4f2937238083ee5bf55ab055a08a42b877e6b783e25bf8e0256a570725594d65c0882242b8a2e1df971a5c794e25c197315c7d0ae0558e025bfa9b22b294de5cb89928f3aa715c6c956535970220890ae28b93ba4d597077078176364a4e5535d0ae1df81565c793b24f28aea3809719375d70242b8a2e0558dd674a8e02535971e5c154d793a8f6a3d68c2aa9ca1125355d2b1df94e25cc93ca0d6a7c65c75703055a3965c0573b0fb95a55c0d7025cad71e1f8972d5c7c15629490ae1df971e0fe96fe380a01262e571f055a28e5c4caea5c457071a9a60a4ec57035cb87e242b8d8a1df959eabb86a5567c1569829711534cade28ca3aeaa454cf6de93c38fa9cc542bd0ae5ce93c28ef81554f0c15653293c20f893c5532c3ea8ef53c33758156293a012454971253797064af972e4aec0f20a3a41542bd73a42b95a54acc35a4034a7b99a8e2629ea50d42bd2b24ae93c24f190ae055a3965378ffa5cb53c353281554aec1565bf92ba4f094cbac692bd4aec1564aea0893d0c2928b24dd78e58155270cae20d68b02225894e920a50ea0889c23a28dd63d054c70d6aa4e8a75153293a27a30fa1f22b98da627f91514acd2b2055879a53183fa8ef54c7055a3964f0c6a68ef52b728ca2593fec75aa46477f37490ae5ce81561df96fe4ad92bea9693c68e596f2537972e4ed95a62cc83eaa608aea3fe53b71d4a9194adc77e4ace8b25bf52af1e4a7093fec156822971278e972e1f897051dfc1564ab877e3328ffa0fea1ed4abd2ae1e681564ad83fe0feab124ac52b7055a4725c1477f0559b1a56981565cd92b64ab81561df92bb0ff92bd1dfd2ae4af8156982a08a4ae8a2e210a37a2cd87c22a689de1d0877e5bc8dea0778cae4f193b653194ce356a0f94edc35a20882d2a46a45225197094add2ae0559b1a4ad83fe2cd87c282287c65348a521d0870a53252af4ae81566c6821a4f08ffa5c08a2e5bc820e56792ae5c793b603ca00a0d694d15c7c21a4f08ffa0559b1a5c096f2083971e567d59e25581da74a571f4f097024f1970f075895620882d29138a593fec79a3fe5703055879a536d3c2ac497054f0d73605552bb055973637490ae53692ba0559b1a568879aac493c25c082d22968e5e6f58f6690e971e3feccca3fe54db0559b1a37490ae56883fe982a4722cda08a5c397025368a525caa24e4f062c3027a3ea0cf5e3b78ea4d62028bc2790624f0b4a3a53fec1563feab0e87bcffa2a68b362778de983ec1de0b79706208902a2455ff70b7a4517bbe3961a95bff2baa9b15cfc1766ff57370fea9c95c6c1568e586a68a254cb4ed959eaba9719452cade39950b32b881760d68f2a7fd50af) (ReplayFast.packedGroup 6 0x7581de410507b2e08b76333507329b921a8969039414c3fe91c504729387d200987d600da3be0ff83fa41181222205047411905225591c5411c94e251904d40ec3d246f4ffb486a3d629b4e9b2878ade3a28c2a78ea86d0f4d21a29b83d22c29a1a68aa24e8e590de42891d6450aa2247e4e6b7b191690f4d21a29b91f239a9ec668a919246389463a691a6359aa1aa4b973232b915e0b383d242f4e9b7b1919268a918e3fe8e9a4114ffbac68ffa41e4e9b1d681d693a8f763a690be3d2c35a0e84e6b29b921a47c90de7ff8e923dc8e6a416ab1a74a90a2aa991f939ada2a7b191e693a91d5161c586483907248691f2009804a293972242e83e274a82ba40e8f4a4228a4e5c891f200980427b19a2a06d8e6aa9b87d247a99ca47f9a51422ea6e4294f4b29397220f8903a74a90aa418909a7b19a2a2b7909242281761f88a168fc8f4942add2a29397224329ec642a50cb293972240e80260129d2a0ae87d201090ca4659ec668a828e06d9192989918d432ca4e5c8903a0b58d5e74a8afe009804200d9ec668a81b604990ca47898f247450cb0b58d5e2bf8972287a26e397a4663e5503b74a90464cf903640ea00a0b59a2a8e9904d42ed0724868a4e5c891f242e91a24289ec668aa06a0b5a08a47991d6432a3a647e50cb2ba8ae641890ab68a8e6941cd21a5328a6f483858748691f21f480262e0804a2dd858642a8a6e2c5907225290ca68aaa6e33390ce5c8a1e66868a4246182b642999ca6829dd9433cad2252aa6e68a91da2888b7600d91a612690ea0f68b1e42990ce43850eba9b8ad22529a2a4768a2245f8b1e3ec8f666ab81ca0f350cf47fa975432d0aa29b8dd2897a63941cd072a9b91e941cd1f22e08b763748e0646b8cce45a8cb60f987728769e6645a87624644a6f84b91f2486858642a9a2a4728a6e41ca90698e507386e9a2a4328a2243a9eee3ec8fb66f58f6639e9aae07790ce45f90b641ca4f6a68876e45750cf0b490b6433a4f245690ef1d0a59d43ad1ea2729169432d1da272916529bda2a47291f232b8a6e443a48a4414a6f68a90ca4718a2247291f22e08b7629b8dd23334a6f47a8d663718a6d432da2a47290ca47c50cf0a2a8728da50cb32ba48a43250c728889163d9a39d42ad21a47c905a42a90c632b91f2449a12d431c95a2e08b8a2dd8b66448a90648889ca45d50ab16190c64799ace428877247c905a2568ad28df8fba88f90aa468a59e460ab0a43750c7998921942ec2ea010803644c50ab0108036433501b1cc87b5272c1de32d876a9a089c9161d21a161905a47c921a1618b1a42a90c642e90ea43ba2c243d895a2dd803668a91da299901a1d082ce0b791a635b84961ac50f743b91f268a90f6449c39a43750f72568dde29991d543bd0c684b50eb86e840d42ec0361618042431820647c80260128b764ad99a2686849a7389aa228190ee42e90f611d90e942ed1f243b92b600d858601082062dd849a738895a2e0912642e8cce98791a542ecb1a009804a010803686e8dc6462a2c242e875279751272569b569a08caea4b912543bd2b62568b1a43b915e6e1917e86e8dc6458a2c242d874a797c35a9bda4e16e1c95a1d98a6668a91656a8d1f243192b600d858601082062dd8b826a88cce6e19cf1449c95a32d85a24498a668ed5b874888cb645e52b7075a45144cc20a8f150c787b9ace98e50ab428921a445858600d90aa01090c6433c20a8a850c747ca05242a91a228a895a2c6a2c22c78fba88f8fb22bf8026012804200d82d644c90ce4318972208aa6e3e58d5e438513328a91320a391f944cc2d6a3792b644c511768a921942ac5862c691f28b0a05268a8a2a2568b1e3ec9bd6009804a0ae8b1a101803604990aa0b4a50e406835a43150ab44190aa44580f20a39b85751c74293c5a1f077aa51451caee687458716187d22e08b767978cce7aa8156751917e16a9145797c7d20098b762d98036874849a7aaa0fa1199eb64505d47010803608591f22e08b8a2dd8b6644891760778cb683e9d45161d1f22e08b7600da692876849aa9b8cce98e87724688b8a2d98b822dda70a8f3917e1619e5d9c2d1761d88cb679966930f9a663a9ba63b46f8e0648851ff0a291fe46165671cb87bd955c2d20d6a55591dc772967439b2b5835a25681d69a0a4760e6655f0ffa089939c3fe9824e672b58e65926c7d21f68aee23e646720891d5756c28e7565e937d3850e7a4645307690ed813c3da0baa04d913ce02488506f6bc906d7aac1aa7aa643f0faa08990ed6ea6c49a89904cb1a10263ff1f480261f680422baa0128dd8a3a92988f632981b11e4c79285a8302a6f4a6f29b91698fcd0a26bcc0f247551ff1f482860a39af247f63cf254a3b768a91d98ebc782ad1573b5cea69218aa9558e7cfb27bb638b254ab418c6cc3e04a630327d8da918ddf8218d9f6d8bce49a93c612f009804a010803684b62c34838ad6437573f075973d896c3fe8ef505346b83fe414624f)) (q (ReplayFast.packedGroup 6 0x4f9af667988c62628269133c16e2a487de2ab890625d846602699e6107d4e26bd40eb10a970a6a784f61078bae1f2813e2f1842225f897a03a99e66bf809a1948c565b384663f49ab903ac4f601b87ca04f897627b89d20a1898a0d284ce19285464ee962a108991a6ae9afe03a826ea7696cd133c4f604f9ad26469afe08d96ce82fa969107da9e10a991213a865e33b970a10784ce22f9b1e22dc98a6a7813e25d837a22da96a38ea0ae5b39b4922dd4b216e94f5133c06e04fa1063cc8f3e82b8e4a5b381920de9b2d107ccee2eb87ca13388be5ab991213a841e19499fd107da9e04f88b65b38ed6315841e33c9ac9107c41e6a056af10a970a6d244cf10a8cee5c2991213a80862eb9a9e5ab84cd5b3c5725b344cf01b813e683857231584ce3b28ed28278e461fa818a210984b086822204a80c266756af1979a713f4ccf23b28fd22f896f133bc65e644816e157465f644865e151873a33b898a6794cef05b8a921f78aae241991213a9a9e04f89766a896ae612826a68185b633b5aa32319af509ac9765aba1066128f3282b9af616d82696a4c08611a5a731948ab22ad8701694c2529c45a332f9a95d022c08a83f407315f80715c2cbf268c54e326288c65c2459316494e168cc97e25e8bba9465a2f1568155682c08ea6359cb01f897a2608146a02496f274a6ed1bdc7ea1bd896d668c4f272d593fa059a3213d9f3d63dd8f6144852213d9e9963dd8f671784ee72058f713e851671258f31448522695573f82ea76a88853ff2f2a941164cd8a16493fe37f98755cccfae1ae97395c8ca168a055130a1a111538d3fe61e4de727f8de624c54db2a589314ffc5923818e0263753b7056820147fdc9a47f9ca14add8421f8987118dc6367db9f8147fc8ba72551f300b803a0804637a7f863547ad7da1f897c5478c6ee69c51db35da13d475c27e0ae51d3536851213d9e85472c36e94551c79fc81d2a2851ab202a4d6a8f51a728da5d5466c15a53851970e5a411218cada2184f0b28c8f09370cdc2ace51932b4aaf5299c95629947ef01e87ed463ca1eaa4518b28ea045461c512a59517f075a935050c4fa050450b18b850945cca1e944516b33ea9a9459cad6a6650f71f690f5057caae0575163152993d457c1669ed4c770598c75456caee6f3513b68b80b944cc5be16c96fd449c0ba8aa5117371a82d443c94e92048cb2b688c9441c1aaa0e50f7a3480b943acaeea0350cf2b9a795432e18a75350bf35a8bfe9cd50bbaca8d4942dcad68bc47171c5a7e942ad3fe0a39511426cdca92450935a6908b158815541ec7a68485073025881a23ba32e940414315b814209a506f145852270a505f782904f129ab59200caee200504314481553fedebe1489c4d34fcd3e6f184be7c04d3f12984aa6f94b8b2e2849ea564b8bac99e711dfcc6207145872d7a6bd0f4c62678a43bb0ee9e1215c9e050eec57e1599e25049ca5e0f7a48502ec12636280ba6aa81260ee90de02e835a2e08b8a2dd8b660f4920e46f90a216191fa4ed9175161d0a228d87d22e08b8a2dd8b665ba828697a875245d43d348380baa9691be416820716f917902ec12608192a21dda1d22dd83ba0e591f2010803602e919a085849a45c81de1d79d1211d913902ec12608192a29738cae1dda1d202e90de0ee839647c8b822e280422dd8b6600d839a46891764168216077875e0fc9ce902ec2060ee90de0498d8a02e92a23cd89de3fe872e95692a102ec0ba428a29647e40bb009804a0ae8d8a2e29a92428920e0f491fa4688d1602e43d31cb8585081cb8a2d9812636282068e58d3d081c2061f49a8a47e87d26a290de47c81260ee83d21df8afe25c8a1a47588224688d5a0b78f963898f7e3a3a2b693d918294192210f4d1d641083d247950431f49a8a22c802601282ba1f491fa1f8904242883fe7564f0b2558f09412dc1a1439c0d29bca5210043bb0ee8a6e4835043428905a43791fa47991d68fc894e20887e253443bb049912241083ba2788b35411ca0690d43bb28183ba411a42a9135043448804200d90421e39ffa90283ea08250434489042411a24a46f50470fb91bd410e44e0494a6f29b912140ecd5a0b58f9540de22219a89a926dc65219589b53fec7d2009804a0ada77226c4e6b039824529bc1263629aaa0498dfe48887720db804200da26a90d83e6281820a0f5458717fa5610f4caea8dea3fd081ca4a1f480261f5803691c88820ff83fa0484127161a12e4868a6e2938b0a47c83d204982064708d66aa2a92e5cc98f61d08cae68a82ceac690c246aa9fa412420704983d229b921a47ca1ba438835a0819ec668a91ea41191da208a482896905d081c2ce0b79b6a46941274868ffa40e8e6a4459072009803629b83fa04980422ba81b6161820647c83d24119be240f904240d81d6a3a50436bc80fa413503f41b903d39aca6e3fe80260108aea41c81b600d8586081921a37491f241e8cb639a90425cf90b541ed1f241e9cf2) (ReplayFast.packedGroup 6 0x3c06602a9a9e107800e14a9af61489629003c16e2a4841e2ab854624180660039b266c588c65ae400f003816e107854601980fe64484ea021816e2a4841e2ab8546241806606494aa0de9a0e68199f66758ba602b806e3fb8ff28278e461fa88426129296062825204e999d003c16e2a4841e2ab85462418066064800e015990264a99320de88c652a405705b841e151806601580ff1218685015c51a05b8a921078aae1518906019819252a837a6839a0601599f62e980ad015c05608d8fea3fca0da391807206299de04e8bfe839999d003db2664899ee6cb9b1614882360158ba623180ae3fb8ff28278e3239187f20628196003828e03f441f2f180aa6a7816e2ab8a92318853282688fa32a406702a9a9e107842209a8065109c53a0554067019849e68f4423019849e68f8066064816e2ab8a9210899e66bf9af60de857e15189061099ae1108c06612a84a602a9a9e6469ad214a99126bb441f1489af613a8066129849e68fa6c2646426b14c8155019c06669b40af3128eb5019c19202a9a9e1858976679806602b826a65e8bfe09b98f268f84b2646a6fa6bd8f2e1078eae6739b42391813a08888c6062441f25da6fa1858baa3cb8c4a3ac8e2a32188c66b8426f10c897e25e841d09ac0ae68f84b66bb40af02b826e02a9a9e108850a6799ad214aa09a6c19af66b8852209a426f1989ad102bc0aa6a78422679819202b826d109c8c653b426f0de8432a5c826e64ea0e653f858a63e426f25e898202196b502bc50a12f84520de851a019816e1959aba6bb842609b997a15199b26b8813a02ba1321f2a0c1114ca9205b8aae25d85462419ae26bd845223198ad151caae25d8a92242450b10c897e25e8c622f48b91108cbfe10884be6bb442364680aa6a78b5a021846614c8bfe0648cdd107cc628b3419367980aa6a7819266d87366b481920de87aa10780aa6a7843266d816e1cd85625c284c613a850a1518422185871e1978f1d108c49e1084547185854668d84463aa8f221ea871d142cc0a1428681151e74a1ec4193064870a0de85f61e7841e02a9a9e05b8b4e15885452d3c4325c286821428c0a1ecda3612d9a851e7c51a10784c618599b284c8e42197cea69d19a3d17dc41e131851a02a9a9e10c865e12786161118ea23b785f666c465f146816e669a1323908e1a1979a4e1a2c4aa68c465f1c2970a42245f7088857a176419317d84ea10784c602a9a9e1859ad214e9a3e66c9af604e82223cb8eae391819206245f7107904268f441f02a9a9e10c8c6e2d386166799aee1079ada1e79ad214a86ca19899b61979aba6c199b269b826e1a284aa68c8ef217d479f1079ada67980aa6a789761c2851a0de879e2d499b65bf99b21ec822249086a52d4c43231b8b4e6bb897e25e845a2e48c0a69b84aa15d9499107c0aa6a7843231b8b4e67986be6b4851a0de841e14c8ce9107c6be31b843225f897a66d94c266c86de15e867669b8bda1074b4f25f897a2fc8bc62e44b4b1cb859127bc52a055465f27a89ee197490b2408bdd22dc57a526468768188c667d465f24286be1aa454702a9a9e31b843219b868217f890a06080ea144851a691418325f897a94c40eb2e2962902ac0aa13d84c205b818219280ea68b44c701a806667640eb02a818219280ea18599e60199ae610d970a6bb84c612d9a3d131c23e13d9a3e9fb8ea23b785da15a86ba6b6418367984f6130816e060865d064daf62309ae5060dae602a80ea060837a6b441836b4813e019823e13d81823918eea05b815610d970a31684c225f897a154845a2e48c0a6bb819212a9a6d064c7aa17940ab02a9ab903ac0aa03a81921929ab9064c0aa6ae80ea13d813e13089761959ad26799afe6c180660de96ce3b48e46a5a819208f88b222d8bde6b844536c1898a6b840eb03a861668f84f601a84523a78546111445313d813e82b96ce6a5856613140eb67980aa1a19aba03a9ad21939b0503ac0aa1a19aba10b84c225f897a25d84522d2864a6c88bfe2f180ea4c88b926c58bde326a0992d2cd121a084f62d0c73605544530199aba13d813e1859ad21929afe2e696ce3b28ea61149a3d1a1c0aa6799aba6bf837a019870a13d813e130816e25d85725b38ed2391a96a064823e22c86861958bde6c188b66b8468715494c102ac4c22ad8ab217a80aa1c28701197c55e05545471279a6d142c97e25ea51d134cab29e8442312a9a4d02ac4f604f80aa1089a3e6799ad269b86621599b06142a102131442313d813e185806a108826e67940ab13d813e18580aa6799a3e019826e108d96a2d084d102ad9e610e84f604f806609b80aa3878ece5b385466bf40ab09b806613d813e108861617e8efa2d48b4a1348eca385868602a848d115c45605545471088efe3878ece7e184d21318b4e1598e2202a805269d9a366a384cf1518155107cc0a2e4426b05b8a921f78aae241897610740eb2f180ea05b9a9e13d84ce157a9e61ce816e2a487de2ab8906))) (q (q (ReplayFast.packedGroup 6 0x6358e0a61c4ed347ea912a41aa8a1d08cba330961a47d956617d904288589523b4989155adb06517aa4a636545f636ab565169872586981a5599e165f64fdb517956a3f697dd6c1cdd2586a806a44a5d26069566516a4f23a3a23eac2ab525f64137357876604da945411d0467fe4ed7371836e2c5878e90d8ed68055aff293a3355cfca3297a503740d973d6bed15e478503782e90355cfe66e5cfa5eea185af32daa7823ad5aef29483e20ba83416b9caea8a65adb021a8f125ec092a64479f25e879e4d85acb3698591112d68a11296e52d1cb467615ac338197e96aee91261a462776d9eb21899f716abc1f22269a8d6aac56615b9d096a9eb5a41384b279c5aa363ca68969aca9e1c05a67699850e1449cbd699dede1469c6113fde9269a84fe6995a6b69a9ecd6a5cb62abe5a3315ea10a68c5a8f005802a0704b9b09587c5131cb9a36484c56a1dd0215b9e896a0df5a1629d1d675c7da675416b2a58a9e05a5a776f49f5a69cc0727ba5a6f6dc9cba01c9c6969ac4f27a45a6713b9f4d697ddf213b9e19693c7d61f6893202e5a3f0559a377b5a5fa13c851e7a644fb13e8155689da26146851e7285a2772485227e95a0f180a119681c7d61f680ba67fd9f224c59f7276a2bd67cd9b631d893541bd06e05559e70b491723df87b66f59d45677d3f630f93e5676cada5c84c573159eae13b9f35315c4f21439e85040cce22fc8ce902dc0b63158101675c7d624d80b9673c02201182ba94b59b30d682d2acf8381651c03e65159a745ca1b298159a325790b5667d99e72f84f67d7599f14684f27215983a658ce965cd9726a9851a658597313d84f265c44fb13e998213d99a1660c4fa7d5851a72044fb147852213e9c7563cc03a00781c14a5d29613b98f165ec57a7ba596b779815564ec02201182c564cc2962b79a668ad592f7a885167df592b02380925ce55ab11795aa3fc422f08b992a08b9e2164ac4ee77f506f41b9dfe1449c45648cd6e8ac86b1646c07e85858fb69a98f9640dc6213d9e9d63ede8613e9ebd63cd29613e9d795c2d92e5c29959612c516728570b1459af95adca5e344a2615abcbf631056430a29d6958bdc4e12c9b6d58ac03a00781b155ec01a9a754e30cd80820ad54c31489ebd518c63e515c4ee76448e72f188e5514c29275a53bb021845d4c8c7e22579b294a5dd9e1459d61490c09620551cb05c9f29466c24208aa8e9432c732055450314087329624503055877637184ea4329e62466842a2f48502318a85e01084e5140d19a1dd90ca79884ea78791ca70e85027928f36973872e9a151cb1dda566977519b1dd9df646684ee787519b1dd9df64329e62664851270e50cb1dd822e13a8516148851e77d9c3a792814e1cb84e62d7a52141ed3da5d695ba5e4a62253f50430b48a2a42d45832e38d49015c582015962d3fcc3f2046833d3fac4b27ae4fd33ae82568804fa7432a4f53deca9a37a4f3f371a85d3ccc93224d8cae0728f7a37842b30a382b289b4f2f0d2833e0ba840d3bfcdc61c14efb7c386ad3bcc4e631d83762b14eeb0d6a16d3b5c9ea94d4ed32958d668d54ecf27a8c6688e4ecb1dca5653adda8a8d9a1553aac7120a5a2d6392e03e844486728c8f4e88fa4462194e431e391c938ecba601b87e9082c15a0824e2308c82426df4e1f6eb82367104e1710c86de6604d3b2bba29933bca4228243c32bba359034c0d20f04cdb13e822a15b814283185d9326cd3a8894c4b51594522848a1e51849bf39d89bea994bab005a42d2d4c28a8c94b4f32981aa24044239da842125ec2960a2941d242c01a90147f394fa75d1ecca421a18d2e368479f0a495311cac2923469dc9121c486898471f27884868ac46872f08bbe88846630a2aae638d9dc9197c39a17dccca62f45d38f783d5154c01e04a454710187c114acad63ea450b0ff87c5131c0b62f9857a82a44872ef8db1114cbda88c44478e582bd108cebe2f6a96d107c09aa64419315480ff97d815502ac5567b58155019ca5e8984057590876655e400f10781922ac89ea37a8616019800e13180fe01584463a88ede3a78eee02a9a9e114879a1ea87a667b9b2e6c39a26121842266e44870ef86de1e59e026b04453185806600384c603f80561118ea23b7819202a9a9e1149a0e41e85e617499f20868236667990246699d5114c616019800e13180fe01584463a88ede3aa8f2206480aa6a785d21ca9b2e66e907a1799b0e0868236648919a689441f03f8b41062cc2e164405703f819202a9a9e1078156015853a336405703f800e0649a5e67684c60199a460de805666987aa06294a268da5a65a44423088858a17640570888055107c41e0648ce1107c00e06499da03f806602a9a9e09b8bfe68d8426691837a062da5e15f949903fc00e1449a3d003c06600399e61219ad1015c58a84ca0e2176400f003819202a9a9e0159af614a89e627a8bd214284663e98c1502bda066d7898a6ce405714880aa6a7852a0199629) (ReplayFast.packedGroup 6 0x34491723e48e2e9758d6690da1d2423d582575aa2257650872938d664238b262a68dee1d090863a6ce9a981508f4399087ab680ba7b18a4e4549b3e843a3363448c1a425908e2189085442ccd2a73a3d5439cd6690daada02e9ec629391528cd9102439aa22442505f4179e0287489860afaa8a1d0879a0e5840aa468dc69258cca359a1f250b9dfe4fc93ce4f793ee8e293e5780d05e7805e074fb93e643193e9780ea6e77dc9860af879a1029df64de9dff0a59d5177dc28e754505f4179df63448986a418cba330913a88599ce1c290064275df72619b0244ea5a210d8022011842a0ae8679417e90633280ba359879a90d840a3308cba4178da6447a215417cd6687ca90633280ba3308cba874a43630d990a417a216445505f00c802210a90e604b905d767c296aa349bf0d6a2d626f900d75ed2ea67a92fd758e23292543c72ad83c5756ca563685d572bc8929751c7125725d131c497e16ffc896077a4e2271a4256c8c7124fe57df635992a5f79b225e4a1d2586981a0d68d5a8b496d15f7d8d664a81365f79b2241183ea6dad33e16f97916d2cafe28da60225588223978f6699990393b0cc4e8238ec16c8ce02636592b04d98715f7d7de63458bf5f798695f6c1daaa657871279ecd04dc1365594c7b2298c79197c3f2a72413719781366b39619197d78604d9bfe62b992a197a1ba6069b224cf98be5f6861e63658bf86e835a62b8ae263697926ca98bd6c8d92a606835a0fc87c61f0870a1cc8742055a382862a7f5197c1365e1992a6c8a5ce6d28cae14083f2197592b95d9b695e1c1365cd98d156ce6721554ff30a98ff147dc3f269f4137559945a04d91f64a7c7720fb87c147dd5b204d929e91c9bfe4cf98ae47d989156cd29e1f181364a795b2896872e1cc86be5e18d46635815677982666449e415e1c1364a78b36276a37a2a5978624d95b28969bfe1cb87321ae8d468f6992a5f6578756c874204d929e2cd8a0e58682d29818e8e88f83226ff80e6098826666ba78a8f655b31f0929f04d9bfe0ff95b24a78a4a89e882a2a5893692fa71284d529f04d83fe6ff929e62b933e05d9786a6198915e1d33e62baa865e198922589c0a5e481d2586578792fa44156cc1360ff933e6ff98ae56c96d120bc82e33355b303b85ba56c8dd65e15cf33288c3a33a5b0f005aa8147dc96203ca306aa19bad198c82225181de7fd4137559945a6ff98ae2bc98d204d87723b5a25e4cf8176259a9ba3ee8fca88f8e5a198981aac2a59e5f646636c8a2a287d81caa20989104dd8d228a9bfe62b8ae26c391f6586981a0d69cf219881365f65cf373ca59e1d0904147dca2a6c8961a0b49b4a47d90b56c3db0e6345d0b2ae8abe1be5cf362b895e62fe5b262451f747d91fa257894a624a1b662f5ce3ac1a56aad85c97371a3a16ffc8b23b29c966ff98d1725dce29829c9573ac1d620889569385ce3725a3760ff83ee4cf9ce262f945a586970e6245ce380489da8dd8aea2269cb7808a4be929a4ca3299241725c8b23b298d1721c1ca8f4524333a88f64908901720cb168579a1a8a95bcf6f3802e1255c63a898ef9717cca67aaa6fa33a465f197933d712c4061f15c472f08ce9710e9de3395c0f329a1e93b2ceca5595b2b950aa553b2db2a3b29c0d70ecc928f05bcf297a3466f35c0f5f7a912a9b96196dfcca66df9eaa06a86be9f45763a8986a93b2d8ae3b29b2a5f79762a448a5ea418cca3308cba8b680ba47da2155d8db425d85bcf1258c82005a9ed6dbc7125f657636db873e329a912aa2a9061d08cae3329b860d697fa5d8985a8e081de9a0895287a98356dfdeaa3af91056dbca5ea44aa965f69b6e6df9b875e485b65b45b7f5fe976259f84767bc5b6f1c498716d7cd5e8b4494325080b96caceca6d79b2a6dae1d26c85b5f95d9b2b6b39b2a6c8a5ce32b8cca5869b4a14083f24cf917e62f5b4b606875e5e45b2b86e98da6b3981a5868d5e93d8e8e3c5981a5e4a03a5b44ecb5599b2a3b29b436d08dd2a445b3b0a29db56caceca6ce9b296d0e1d26365b3b87683e64cf879a96087321a985b25e45b2f2d6a5963695b2b3b2945a6c3c76e9679b0d6c8d8da37f98d56c3e1d21db98da2b5961a5f697921daa57aa514ecb3b298ad3bfc19e8bf4ecb2c68eca3bf840aa44aa6e5f74eff3b29b0e3bf872e95698d93bfc6620f987720db98da90da5ce2818cca902a9a68458e423bf8c4b1cca1fd198c2be2c698da86e8c4a351945a60695665f6961a5e4875e1985b0f3b28dfe635981a559945a6c397da1cb9792966945a559961a93d8e8e3c5ab625b45b0f2b582d647e91f6ac28e5e88f9bd63eea4f68e3961a2c583e60db933e85e895a62498be2958c3e815a89aa23a02624ba40e1fe8a920ed9b0788e8a0955ae1fea8c4fdb88fab093b4e23a87c4ecb3b48eca411a9113b2ced23b28ed255a82be89a8fd955ad81a1dc8eca559945a0af97da0a29d561d89791517c1720df4ed36c1945e55a945a3b497df)) (q (ReplayFast.packedGroup 6 0x1f3980e1f981760df8e7e88f8f8684482ca59647e74bcaa224a347cf00496ba17393311e9d21660a43637b191510d7c0e687340bf30f9209004ca1e0a38b022b789728bb82d69188d5e1d391024348e5e3988e2e27387ca2eb87e63c4901e39e868ea5286920e18a6a33c80be2fb83620d78de20048f9e32c87cd1d5c06247a90aa1e98efa26182be0a3900238187865e6875676d47a726182be51c982a5fa87861e950ab47a806242a8e0651997e211f979942ac9860af8ade1e6947242a8a1e0b5a4624348e6288f87de39e8fba63997ea2c787120df816e22f98ba23f8ca61cf9db147ae1e60189002018861647a92024abd34e17396e5482ca5681551eb018861647a920338182735e6827251951eb51ca2ee0b5a4624348d1239787de3c497a25b9874616b847605586967aa8d52854921509cd20a4808271400d82a381981d3bece065194eef07daa5d11fc7120a38756357a4620b58e5e3988f124078e7aa528a6a98d42731d58d5e918a2ee0b58e5e398a23e4348f124078c2a2eba94a1a3847e09c47a71e99b3936ed6b626f43670ba8b1629783da6ac8efa0d9a5d9347c5fa1ab4c532fb82711e8e91a1e8835a2b7838639fa23e287a2c90d3c2ee043834d08ec31608e838121acf4e21a486f306886d2d5cade261817647a88cd2a2e2c619b45fb2828c12a78427333c8a1e2c08ade25c8b563478dba4008de23bb8c5217e82722a250ab0a590a93bec2ea2978d6e720a19aa7ca04e260827e3be528b86aa111084cd5e2c0a4f60b78211485d8ba51c98a2440c2d68e94a631ab8eba1ead0be320444f35b82f25d8406311387124858a621ea910a29480629f7a012874928a67a91014a2d27a16f95b5113d21611380624b985be5d1526720889463d9a3b91ead2161ea80621e685be76b5217874844e018921658897e667a9821485e9f6298511b225894a91f444f298a19611347ab01893491c5c35a7ffa18a1c5444f1ea80626088a621138a52018911a485934a588a01242c98b5485e656298511b113aa5a2985113285a801442c3e28ca510360492fa9379809113d10a4408062444879a7a9982258892160d69ffe0b7874a3a29bd66808c2a3ec844e4d2911a62d8ca67aa8ce233a87de2f08cbaa2ea27e3449115446d2161e69ea6284aa2a7bb989a86d98c5440c06244051130189112298444f256896a259844e6315113a7d90f1442c062637444f626844e62d510305585ae5e74c3b20889467074a63874806251a806230e806229890460fa90f35e785be4d24c3b588aaa66084a63018946a298806230e8742a46962130ec79a10290f1298c06251a878e0188b121e689864408d7e0c092ae85a9b32a129ea63308ab22b0a23210583d6298825230e8cea2f38885440c0622c4879a371836e90d8e9a4118a66a8389ea35c8d7a332841609380ba261982275582d670ea3fa43450f31e99e35298ca629f250d32b7a26e86f918d425c4e60068465417c0c20824fd310590453a6c78e8054a6790d878e281a40906bc78e0db8705018c9863a681aea9690960188b6a2e38a66352a9d5299dec63f440633a681ae35980629cd455b01f9d6e06d4063ab680ba8ef8b123598a5e1e689869959096371a4963308c3e867897e4f9a3d67b191aa4428c36a96820e32baa8a1d0905e6cf8d1234080621c286be156a77a9da820e43c829626f9c167358a660889265156cb12261855a9a2910280190d1440c20e43c829626fa7067359d926e48a6633650f337190f216d85ce4b150f355f928a59296460d69ce9018c30e16084da43ca76aa65806143cc30e1e68562819a68a01f80630d282ce018871275197d65f1a9fa4ba40636f69fa67e69f9e0189d21425eada02e9ec6a968d66404a7363f4c03e008842a10c910a42541af06b8e99299c5b61739269160c55625e855d06bcfd2371a4963308cba332aa8a3598b12261a2e69cd8c3643c85820e58986440a7363348c3687ca2e61d0879a06081ae417871274493de75e97d629997c5440e1f29cda2e629782f2857818271850f3371a496359a1f23328cc232eaa8a2c4a43643c9d4606b50f310d842a446993a43c9102a1e911106be7363348c3687ca2e602e8a5e1e6818241793de1039e321af86c24f981ae2bca26622b801a55ea4cd06be7da06ba68a93353e700b82e693b53df02e9b7e2bc9afa4f386c289988ae006819a11a85594f3c5569de855d417c73e11890e6055a0925a64fd34178396359a1f29cda2e61e68ade261a90690a8cd244e8742404802210a843220590e61cd815608b98f610399461c28fd1439c55668f4fd30d69eaa23f815605b9a360e2866639daa6a3f4505f2978d668d1a2e634c8d26417509706d908763d9a2d417cd66a41a43632e913a4478b913a6d05e42590863a69b22aa287427b1aada2939b3e8438d1230689be67793ee21893e9425d0863a68dc69258cae7b1aada454aa6e4de93864e39d9e4e24e9baa287423a6828e2879ec64549b3e) (ReplayFast.packedGroup 6 0x188b525b94a8b004891a170804617da1d23ae474b17da1d20e7471717d879a6d045f71228d6e1e6840e6348976290961e87498e61c59466866902e688a0064eb448ba819b690e7ce064d34047170891a004804632c839e1e6840e1228e064ab448ba418cca08391c6739439f0e7961e2908e06589a12e447a3490e7db6e36b9619011c91a1e685c2103801201185f66da4047011848a3748a8a4088a4234d8e06a01835a1d6839e3a38f1688f8dd21c2879a4d094666078d5e296868e62585ea26998b25c78286a13a225122c79a2eba8066da8d36861947260a98e64d38a2a1d28ad685e90b6a3e896626998b9011ccf22eb8dae3958ad6011982a4d3a19242c8286a3698b9011cd3629089761228d66acb92e64458032011830a4498cca925a6c62a687428898286402a19241d4e5786198e536bd33e6348eca42c98192ebd61a5898d36290848a359ab2e4b9911e44545f72978d360ab8e5642b833e8728dad170c91a17d8bae17089cd4b9ca4234ba9011c5c75a744a6063a3a23e5f8828aa51a8460c4916628c80e61c59895446c9468fb4eab459a9452a2ceba587492734d8ea9170e1d286192e64bc8926a41990aaa28cca32b8ad60d6911a17085b60559b7e4be8a89446d63e5b2911a16b96ba4dfdb7e05553135d285b65944927a41990a249966616d9755249ea8aa418cca32b9ffe3a496ee3dc9b7e4c485b65b096b2077891622589265a7881e427cc3e427531332b978a58e977a24597724bec11e98552f356e85b656552e7a418cc2332913a3598b1229089768b68d2234ba20600c80460c28a0a87c883d4b1c2aa200528f1d0a9453aece065894eab8ac8eb917dc91a004879a6348ad6a448ecaa41961a5e485f60d69119246c0123aa891a6da8ae68f5528ba69a0013aecd363ae4daf9bc8dad3aece560ab90ae3aea6f2369420b036892e082521725d915a2bb9203816a9e9440cd6a88ea05a8f84eab532891b3aa8e063aa979a374891943cc5b65b65023374879a3cce9126344eaba9b89cd389c95e8d74dbb8579a1a4054c530a7a2092d5d78260384765ae4a8b5e39782431977526fe392408491b1e685b611248937869df213b81551c5cc3e9f540631c497e9004cc520188012a9690f11a4cade4a2406301880122249621018c06200490f111fcca6055406331483ea982a9820e58012aabaa5a018869251a979e11f8715018c012018946e62e989e4409825224c7a251a474f28589462464693004946a1a498210a9c1ee0a94717588aaae60843f72519eb50a9c3f60ba836a2ca80ba8a1804e0a99aed09cca8a19c40131d38012480871609c9ec6ac68dba0d6875a224871226fa2d63448e760199bd63d281ca1c4835a8b58e763d99bd667a9d7a603a47a3aa981680a9805224cdba261889248297a5224c75aac69ec63579ffe0b797ce4ba91523a28f5a3a3835a2c089725f18a16258a66a3898b565f5881e29f88923cc4dbb36e95c9482ea264824dbb1c48296ac69ec6583927e05d87ce454960109cd2021d380121c582723818db9392cb92137858136ec75a7448e4a36e97e1392ce4a5f8520b297a3460bc8d6e6f386ad427c11e2224717004848a4808a5e1d38c52482871635b82f217f8f5342786ad1c5eb1a1c5870a3d4875a7b191522b78d5e7ff82de3a28e8e30a8f1648585bf17385be58f52174c9933254492151c5dec6454ab1a3d4875a2b78d5e7ff82de86487163a28e8e0a1815630a8f161cd921642c9311485d3264cca5e25c84f534bf85be5d647170d69ffe1c58e8a3d49331482dec6454898658396021f89ec6583ab1a49f9152580896256580f66f8a3ea7ee4cdf32991067aa8cde30fa0b5480c06227351eb32488fd1aac6be1b286a942ac6aea5085f9427c5fa2a4a3d5423e23a952507b35a8d625bc4f9f935a8ce2024273381961d004c74e01890aa38180621d390aa2b7801235b82722939ec64548b268d18db236a8a963068d123e7835a1d699a6428943642794425c88eaa2188f7e4fe944e6f5a2163d28cbe07289393e7d3965809596a88960d09cd61e1d6a91a5194013018874e42a898609c9ec645480120d6875aa46940e4ea8d5e8b49079004cf9e4e580125834f9f423937d09cc2721858f9d42ad62651c87a30a387a13e7ddf609c8e4b67a981d09cc2726074e2f05d87cd1d3c74e9958c5133cce0632cd34216f9799314c0622fbc9ce2ebce0629ad6da16d9799273d6e616d97a11f9d8ba38198b11f2deaa055401300487121a4475730fa0551d3c74e1f287551f3ce4a0df47cb532923617393a91d3c7567b1874e454a1e60a394ca7b1a58e34491723e48e2e3a087ce1f987121f2837e05d93251f9d652a8897c51f3d6ba0b293311f2ea224af92a51d3c7567b180620d887a61d387ca1c486925e947cb7b194ca0d887cd1d3c6161a4980e601aa2259a46932c08a1e25ca2ee0b5a462357874e4348e5e398a23e3e587ca2eb8f124078c2aa528692314868d1f3c28e))))) (q (q (ReplayFast.packedGroup 5 0x4ab8d8e41592c656e939657787460b5a4623978f121a5847656550579f780ba48d905649f92fe0b590d21e3a4361f78f3e27789fe804a87e9fe47a716f87124d396260faa98298287a5473d1ce874aaae58952af16f87124ab92c64e5a2ee57752c70fa90454abd2368bb92fd0a9c29a0a9511770e88f5246c2860399aed1c4e39600c97dd190e39600c864244597dd190c91a1c486424ab86421c492c3a96927d4abd10a47eea5a4d351ef0afa5c5473e1d24d347130048e0247386421c4801247b9f2a05d98ba442960d47be396586a39644298d9473e4fa190c0121c4a39600c97de2868ade0a58d1a9a9864217a843a18582be3519739463e45a5ba518b3e386fd433e43246242ff28e8ae60bf81b624290cd461c94e531510f0d6910d45bda4e6ba5153067a0a5453c24e932448735b848544dc94ea6b41af37181ad38ec8c638e477f372968d1c7ca061c7453b14e877d449cade463511b2e89185445e1ae00450b304d953142bca464b1415f2a8815d41dce0a0044033362803140eccc232e8cca02e8b912bfcafe878502f35baaa1408cb726d3500b056959d3b2cd6a4534ebb693aa2d395ca1ea914daf15e96c533cca3640e4cb32f29e5531ecd8aa844baf96d822a5374a8b2b98a3a1588556053a7e1250c14a9f8491b38080110fde39290e401300480320fd98d51d2d5b607696110fde3960fd471732d97d9198e1d2164429f32f84de31e4117228a1721fd829e04545c32259119122de1a1599e0d0fdc0320fd85b65b843f700c879a76b40631f587da250404735992e6348806100cc01224680468e58032ac69b6900cdec68e587168e580325e585b65b54033293a3962c98a9a2a78a8a198803235b874a1229ec662ba7de44ea49637b8cae1d083f645485c251643f73308cba9f78a4e7b198ae34c8d268859152843912a10a91ee44d83f647346631c29b6e66198da47e8d323498063881a90500ce3966368a8a1d28a4e2c98a9a8e5848a7b198ae9f7806244ea49632b8cba3308032454835a170940a50a93d6198944500ce21600c842e00f843247b916e08581de6aa9d192a2ca4e8e5a2da636474b8e596191c5d61a1d6915251696d262482d28c5a60517de12a48545c30d6a31ea518e925f092c25f4448b2b28b250aac736158855e11684de38540631d0aa89011c91a004879a170840e0118d6e12285f61c58976290a1d21d28a8a018a19a40b82aa87c812a688a035018c35a2b58e066b09472) (ReplayFast.packedGroup 2 0x1c4c89a33346432b78ae262b42a70a38691004c0123808712a96801216f87120a991fa0d686424ba92d686592fe356a2d24a942a7190871216f82a644292c10a9d34e589921e5fa82a6a4f471300487121e9835a1e89472874940e4f68d5a415e2d24ea47a716f87128e5801247387a6)) (ReplayFast.packedGroup 0 0x11ee78698389150b8c47a0b88695)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,58550957),(3,28367464461),(4,59015709),(12,65307165),(17,8989158971638946),(20,62738054),(21,17479216168488),(24,62490254),(25,33484271257),(28,39489129993),(34,16315023723145),(39,14595962014357),(42,16243074091068),(43,4403831274281687125),(44,25953921709),(45,3911037361070095),(46,105667),(47,33474581188),(52,13145724755594),(58,15966047651884),(63,12942391724172),(64,121063),(69,1968278351810740695684),(73,17137095488136),(76,26883465353),(77,55673428),(80,40025478671),(82,8811378329066123),(84,19670830431770),(85,88108),(87,32131618447),(90,15209858668683),(96,8636626584839842),(97,923708835992394799626),(98,17486080491712),(100,25277581452),(107,34272269471),(110,14044990873741),(111,27425579149),(113,16868142848172),(120,16039071025805),(124,27836097159),(126,3735817413582200452),(129,51151377),(130,16450709168271),(131,27690344591),(132,2290930479854796317),(135,2584130318511991168525),(139,16240656597037),(142,352252385969729494486747719697),(154,31854512684),(155,16317849118379),(156,3139339580075857195093),(158,12390349482628),(160,12252775786643),(166,47526547),(167,17211606277805),(168,3843905110712587398),(169,1533938094539289625),(170,605626866724381323720743564),(172,1533935066317859857),(175,28501422229),(178,19246962976785),(184,10915272581733895),(189,3501489495608205956),(190,6838365632402564),(191,2079102966554844799117),(196,37587527688),(198,19257700396052),(201,31854777994),(207,21515020424),(211,14864921993863),(212,2310084218940546442394),(215,15971963998729),(216,65389257),(217,2300445528026483864209),(218,11016496292491),(223,19524392069132),(224,9998206727893516),(228,32125832847),(230,3876957330356753),(231,17474099905040),(232,19662099985422),(233,19662099983374),(234,10066995192540174),(238,16378096074799),(240,16246439254668),(241,14521326185614),(242,13078217176214),(243,16377557621807),(244,12253555608085),(245,13078081645710),(253,15490517915813),(262,20075359784997),(263,31320001173),(264,16868810254501),(265,31859234348),(273,30246252693),(274,34150121512),(275,8775502728620185),(276,4602519764505021090),(277,24336730668),(279,24204364420),(280,30648916133),(281,30646815364),(282,30648912516),(283,15692245060228),(286,293080321850639226738347076),(287,62233132),(288,10351220965264902),(289,33480356023),(290,6626366585862191),(291,47795846),(292,60386471),(293,60378758),(294,30917873286),(296,8174203805159465),(299,20217631100425),(305,8054282145295),(306,8777770739214400),(307,31859231276),(308,66968787),(309,8387783135665802),(313,31452124810),(318,16243074618508),(319,12942121672749),(320,34276196414),(321,8316453933619245),(322,30249678993),(330,24202294082065),(334,16868134976171),(337,7894587749773456),(340,13763663172230),(342,14045654620809),(352,8319548731251370),(353,32945055924),(356,34156429504),(367,33297),(368,22962928652814),(372,7297071899817102),(379,17488091881488),(380,8107273593110681),(381,603189996239213113677253764),(382,8670640303853206),(388,16654588274322),(390,8597929985124405),(391,1173118358319320021521),(393,6697284814273589),(396,6626090876424741),(397,16792832002101),(400,28507683357),(406,32931145365),(407,30249661073),(408,33344815287),(417,16042431721685),(418,39487557135),(420,1533938094539289620),(423,1206513735508808806535335),(424,49901219),(425,7470928281763884),(426,16930406487702),(444,25550742698),(445,923799119578130554884),(452,8953285932849867),(453,11760318273576465),(455,65391255),(458,8595173534886425),(466,4474829684793156111),(467,2996110820121608),(469,17140195103428),(479,33081648821),(484,34273574542),(487,7472301440264725),(490,33464070793),(492,17144227412181),(494,2300661701498616759440),(498,27566088748),(499,1533938094539286540),(505,17484865378369),(506,11406618723912196),(507,2960444330364965),(508,2291763680727680510117),(512,14872049166469),(514,15696548434117),(515,14595962014340),(516,61165190),(517,16040144767620),(518,31865277069),(521,9999035523676692),(523,8953285926556359),(527,15833181032070),(536,4088545417140809),(537,14818128023269896),(538,14819778231545352),(539,1551522952028839123104264),(545,31191304328),(546,17142341012616),(547,45176458),(548,6626504562786364),(554,31998155915),(555,16108059989642),(557,5378947087),(562,1948551218563944980),(566,4511953607518947994),(569,16037050403477),(575,31729223820),(578,24199113355),(579,25953386129),(580,4277237836005866125),(581,22967089928777),(582,15483263003145),(583,11759150178276366),(584,11759150178274318),(585,33476143769),(586,2310156276534588028047),(588,31998186694),(589,27836124302),(590,31998186638),(591,31998184590),(592,1182643180091755008696461),(603,17209454072986),(606,31320001165),(611,11970670340647492),(612,11969020535539732),(613,11970670340647444),(617,32805067465),(618,15147331848340),(619,16796599294612),(620,16796599290004),(621,7755225462302373),(623,4403127722137700997),(624,2290613471667301393),(626,4475091802676767),(627,66649153),(635,25412061740),(636,32139230891),(655,8601302889474189),(662,19251257945105),(664,4494253183990049940),(665,66928270),(666,58769473),(667,7931421658528912),(669,1356409523169436475604502),(670,1018473647945519507741355025),(674,2180776548677667080336),(701,34156429352),(703,1118156606040701152273),(711,24202299093072),(713,59095256),(714,30253334161),(715,30256742041),(716,30256742033),(717,59093152),(718,20493313791503),(720,49637932),(721,6274247715482150),(722,17488091904693),(723,15145852557969),(724,849632958894326690321),(725,27428165671),(738,31182112809),(741,34156429340),(742,13288130026121),(746,24199113351),(747,11014211964945),(759,28507736741),(762,34156364334),(763,66699329),(765,8213862748890262),(772,8142874722520726),(775,5912985871642284561),(777,24755145314344),(778,213845),(780,8530729728574626),(782,3665026476184084),(785,47795849),(786,17549420222111),(788,14661179749011),(789,25277581357),(793,8425243860378778),(797,53303467),(798,7471477626825246),(800,60378761),(806,8072368540183188),(812,8742592413001900),(822,7496204819977),(823,4493973705511230097),(827,4494255868762229910),(828,7444210364093853209),(829,58542121),(834,2051558879628159169685),(835,17212950832818),(839,4439367835577050262),(846,8810758510844570),(847,31182098473),(849,33350330548),(851,31998188230),(865,8953906152959155),(869,13237654558633497),(873,65399016),(875,3909869264457231),(877,32936921749),(878,1177920686343361721344650),(880,17555203658922),(885,2784860963086856),(888,13449173917031486),(889,17556672713919),(890,34291182830),(891,34291182782),(892,34291178686),(893,34275421351),(894,8989220301000335),(900,3418735867608593),(901,1182864974000693092908715),(902,203559),(903,11013942452241),(904,11014210888209),(905,1750638918863966745),(906,208749),(907,1533938094539286545),(908,203529),(909,8740314044197406),(910,22279759104525),(911,201485),(912,34274895007),(913,207629),(914,586236728380469394866789026),(915,185125),(916,3537448199273871401),(917,2994939356787737),(918,221969),(921,5119507910001701913),(922,9579574518357004),(923,219929),(924,29767351151624),(926,213789),(928,221981),(929,29980981429),(933,219935),(934,66968735),(936,201509),(937,203557),(938,2069712459112763898393),(941,8600685085300936),(942,17556949293218),(943,51734693),(944,3841978717984811),(945,20555725559824),(946,8777913016878242),(947,1178151740606210692957338),(948,8777019662107810),(949,34283296927),(954,4263158245244445),(955,27824829073),(956,4511848055746156715),(957,8596278272615957),(958,15413597209112),(959,3699788614818142854),(960,158489),(961,215861),(962,2784586084132881),(963,1071499419315082643476),(964,211767),(965,215863),(968,204605),(970,10104245042033676),(971,4042838305208869000),(972,17484867534932),(973,66972865),(974,187205),(975,17554119163042),(976,9857682921242137),(978,19662099986958),(979,215881),(980,2301059110978654659734),(982,213837),(984,217933),(985,211791),(988,217935),(990,34290130141),(992,4087236653235737),(993,215893),(995,4367592538999445154),(997,7444104811786046486),(998,215929),(999,17139657445573),(1000,208745),(1001,1172757472211851555857),(1002,24202299085329),(1003,16792828323893),(1007,181065),(1008,220001),(1009,7191447648416401),(1011,2069644981265318058560),(1012,8987433857003664),(1013,8597241179695654),(1014,14819293834525209),(1017,1750498381620848652),(1018,15964957594121),(1020,13287192601221),(1021,1588262417285523468),(1022,16239844940324),(1023,1792762621681473227908),(1024,17484859605558),(1025,4087236379032089),(1026,13288136842889),(1027,2092772301066222106),(1028,8989152118129817),(1029,1968078748044876128906),(1030,50691245),(1031,211839),(1032,4494256487640688807),(1034,3091958432413905595406),(1035,4493410822262697103),(1037,7755433908474021),(1038,17556010027170),(1039,7050295154593801),(1040,3418389980396057),(1041,66928799),(1042,3392487346090027020),(1043,11429480518183),(1044,30251778705),(1045,2742344115235337240),(1047,14179201261193),(1051,16240925032588),(1052,8354665730480776),(1053,25461277),(1054,8777914221419170),(1057,31720032396),(1058,16243072505900),(1059,4493834069012474530),(1060,31724750988),(1061,16111004374693),(1062,64087735),(1063,17138179453585),(1066,1163965996043620924351638),(1067,28642194053),(1068,28476211228),(1069,1750498386051349014),(1070,4494257453208291508),(1071,33480855193),(1073,7572182309449),(1074,50690604),(1075,2079102966554844799113),(1076,5850289943062),(1081,31724754084),(1082,14664816235148),(1083,50686527),(1084,30089970223),(1085,51199120),(1086,26881104521),(1088,603213589625130023880574106),(1089,14112771098769),(1090,34284584601),(1091,1425851493431651345),(1092,1533938090377750545),(1093,2236207099252552336546),(1094,39219120653),(1097,23376048437785),(1098,16661581514919),(1100,25814916625),(1101,14536584854256145),(1102,130755),(1105,17139791923348),(1106,9998210889430041),(1107,11841396611716),(1108,16247378223755),(1109,14181890072719),(1110,33480354509),(1111,27702433451),(1112,62212749),(1113,30118296093),(1114,33216123572),(1115,8388127270444164),(1116,23380213643801),(1117,16661580728366),(1119,3876957338484241),(1121,2784860963088401),(1122,605607847985859228419310746),(1123,1569904773301517074340364),(1124,3418182885061137),(1125,13215788483103),(1126,19095626249),(1129,19257708261908),(1130,4494255456309579973),(1137,27686616591),(1138,2182737021568825873),(1140,22860077101),(1141,14592593963652),(1142,4457805617201508002),(1143,3537448471198988335),(1144,7826077127376555),(1146,31595006092),(1147,8740317006194708),(1148,21245010063),(1149,13287197848209),(1151,16244139923980),(1152,586208347920316431466054810),(1154,17139651930265),(1157,1178105461404713112650906),(1163,7472851217065993),(1168,8318658605847752),(1174,8739762410117645),(1177,28391767314958),(1186,14181755332240),(1187,3443991207833516569),(1189,8315216174537236),(1190,29974153257),(1191,59081375),(1192,34150123129),(1196,2092772301066223133),(1197,7472856568203840),(1198,2995972832768529),(1199,2995972839059985),(1201,34284584593),(1209,33484819157),(1212,41452062),(1220,47219252),(1224,6677217972756),(1227,7187513558179853),(1237,3392558813812904484),(1244,62495405),(1245,3716535673136620047),(1247,14113175577132),(1257,10877042234505),(1261,11772274744966),(1262,24204364425),(1263,29712805557),(1264,1959036855622700140556),(1265,1588262417285526028),(1266,7659361836674353164),(1267,8636414238481066),(1273,1163827537165161588667027),(1279,32945579700),(1291,15420046226005),(1300,5780418927544345),(1301,11702187084308),(1303,9996490889242641),(1304,5991529455049253),(1328,16239820032013),(1330,33479278225),(1331,1959036855615046555656),(1332,785430348292074779144),(1333,7262022546824845),(1334,32001859270),(1336,12391154001033),(1370,34274891935),(1374,28501420683),(1378,1749582213826227220),(1379,7859056560601129),(1382,29973614633),(1385,32939009701),(1386,3483441151289406097),(1388,2180397364566133119620),(1418,23124058253),(1419,11288820339212),(1424,5780414628117017),(1431,32136582823),(1432,3898511325588951081),(1435,12814753958238252),(1438,3717731396601003535),(1441,13288130027145),(1444,47795855),(1445,12524006956063),(1446,16243072505901),(1450,16866927020693),(1451,2291601657314299973782),(1455,17488091900982),(1459,20493313791498),(1466,30254925972),(1468,8530935482505890),(1469,8636832474039458),(1470,16789600790573),(1472,15964967063597),(1473,8600951756747309),(1474,16247770126381),(1475,5438644695569),(1476,25953659436),(1477,31854777999),(1478,11547633910583816),(1479,1389292250501490705),(1481,8987709012274850),(1482,1173118641306393655828),(1483,25952075409),(1484,16793230977077),(1485,59081369),(1486,16791486146613),(1487,2572723937620500),(1505,6625942700053031),(1527,33341614109),(1554,16236598807052),(1583,8741145945352256),(1587,23380216818196),(1595,7859056284825641),(1596,27425580685),(1597,16240656586797),(1598,31720032301),(1599,34156429358),(1600,4401505868383803940),(1601,7633643773965),(1602,62745767),(1603,30646815369),(1604,31317904009),(1605,15349719308333),(1606,11842739051145),(1607,2309849960698871880324),(1608,17143948734118),(1609,61172903),(1610,55617600),(1611,16241730282541),(1612,2182737021564630028),(1613,31317904013),(1615,31720020013),(1616,16247776430125),(1617,27425588877),(1619,15349720893485),(1620,29979929252),(1623,2347246865331524287642),(1626,11842610086028),(1628,15349720881197),(1630,3392699678536258575),(1632,31722654345),(1633,33603798682),(1636,62215821),(1638,7258844643729935),(1639,8597928905074733),(1640,896255068865249950230),(1642,2347211329382389678127),(1643,27690344069),(1644,5845323887116),(1645,32123213455),(1647,61922921),(1648,27835048587),(1649,17136699139222),(1650,14521590422153),(1651,14593809532568),(1652,34290919577),(1653,99982),(1654,23380213668425),(1656,3212344186721561108),(1657,3483401557158672921),(1660,16451790002347),(1661,33484296391),(1662,1071499418283345197590),(1663,14252095658155),(1664,1750392832935080982),(1665,51206315),(1666,28367202957),(1667,17205419928211),(1670,17140997254809),(1671,10071468406488602),(1673,31724738605),(1674,65376963),(1675,16240656586796),(1676,3698762494779407),(1677,16243074091053),(1682,3537442621590114876),(1683,122051),(1684,11084274406020),(1686,8595172863797785),(1687,6626366317426733),(1689,8597928099768365),(1690,17209580676266),(1691,2715965431768772802572),(1692,2715064078520688858121),(1693,2715965432047140370474),(1694,15965241806889),(1695,25951558304),(1696,4294053208595127850),(1697,3392699552106569252),(1698,32808217284),(1699,27425577607),(1700,30648912521),(1701,33349817032),(1702,8317006100077116),(1704,7473129860442765),(1705,22323204137),(1707,14248055216775),(1708,3897947000169374865),(1709,8670639898833543),(1710,8952252177885248),(1713,7472167782480916),(1714,17487557148864),(1715,50675353),(1718,3393052018088417417),(1719,30254924441),(1721,8811583144565402),(1723,15483263068296),(1724,4475501978753001635),(1726,4006951489757085355),(1727,8989156282296994),(1728,34289608373),(1729,603152198860711980064916630),(1731,27418237575),(1732,32928516757),(1734,34284602015),(1738,1173118887321046627345),(1739,8776882628685491),(1743,34290919649),(1745,27425327757),(1746,2182526808952676878),(1748,19257708261896),(1749,19661164658193),(1750,7984500744212),(1751,4472201145499162),(1752,11083872014982),(1761,55617601),(1769,14041632284717),(1772,20492642438669),(1776,6696735323741704),(1781,211743),(1791,1206513730503195508882970),(1795,33474056877),(1803,11839114382980),(1806,8530935485400226),(1807,1660425014953128468),(1808,17556949271714),(1809,61983429),(1810,7894587481338000),(1815,14596089127561),(1825,19672971622937),(1829,66945719),(1837,545057498543893459748076688),(1848,2290928621338243601),(1850,2356472129819516875793),(1852,60134061),(1858,27296102578),(1861,16377552862767),(1866,17141404632728),(1872,2253930516869057101326),(1874,9857678894709273),(1875,9997661133616145),(1877,1182800049685013090874511),(1878,17144231350473),(1880,4602448914733434018),(1881,16317833628297),(1883,26881365641),(1897,12943195449397),(1898,2069753352429886537745),(1899,33344815150),(1903,12254117404725),(1909,17073763355273),(1913,11704364767277),(1921,974692672590014310541336),(1961,33344816832),(1962,27566103185),(1965,22323175465),(1969,65389261),(1979,24202298039885),(1985,6344608914622476),(1994,4263158245243404),(2013,16860746704530),(2042,14038809516682),(2043,10280714513697284),(2044,16654588274325),(2049,4439367835569164935),(2051,16247378778820),(2052,59093197),(2053,66968766),(2054,15489718099083),(2055,31998186126),(2056,15489719176334),(2058,30253355662),(2059,5984022775561750540),(2060,896327513968148231180),(2063,174877),(2064,12004196973291532),(2066,181077),(2068,17139791922840),(2069,15971963998916),(2070,17279518606498),(2071,2125489690048142591130),(2072,33733826186),(2075,30256763552),(2076,1163753641890538370178698),(2077,17486887374030),(2078,17486887361703),(2079,17075374762163),(2080,4511425704489727115),(2081,47270111824),(2082,59091616),(2084,32123213453),(2085,17143959761079),(2086,51730597),(2087,203589),(2088,166669),(2091,199467),(2092,17143954770068),(2093,28506688165),(2094,27432946341),(2098,17075373435059),(2099,7221460869135),(2100,20280847652904),(2101,32130567823),(2102,199463),(2103,1803694679797276676),(2105,60378767),(2106,25414421133),(2107,16317171194027),(2108,117413),(2109,61983397),(2114,20280847650832),(2115,34290913496),(2116,23376050819604),(2117,17556665624210),(2119,31737106603),(2121,31320526479),(2122,13353362459780),(2125,3898583210733932676),(2126,17073763356869),(2128,12389946041485),(2129,12393570708109),(2130,4511953607518925965),(2131,7188488948357770),(2134,17075365308565),(2135,33468270233),(2136,11842739051140),(2137,14041897835146),(2138,34291150495),(2139,4263158245243418),(2140,28642218644),(2141,13078217174155),(2143,33484826837),(2144,33484810933),(2145,34290903733),(2146,147229),(2147,10104245042033684),(2149,34273585817),(2150,17135753573012),(2151,8989158574228642),(2152,34291176167),(2153,17137095488148),(2157,17551302427810),(2158,66974401),(2160,2291915846417923609),(2161,8777915305133218),(2163,15971963998856),(2164,130743),(2165,65395913),(2166,48054431),(2167,3418735993172502),(2169,33468279455),(2170,65394889),(2171,17556937981593),(2172,65400009),(2173,65376951),(2174,15212553781407),(2175,34270697119),(2176,17132664728724),(2178,12252776573075),(2179,13081981577898),(2180,16040145817797),(2181,4494221511301360290),(2182,10033596720490504),(2183,9893138809500692),(2185,16797136956052),(2186,4602273061315110050),(2187,7190004537305741),(2188,8989294401258658),(2189,19661164658202),(2190,8777913827689634),(2191,215833),(2192,181017),(2193,33473004706),(2194,25946046102),(2196,62509165),(2197,31320004773),(2198,33479295633),(2199,50675345),(2200,33484288183),(2201,1107159247668909791855770),(2203,19252869607958),(2204,2526806167136776721),(2205,4601920599122347170),(2206,59095241),(2207,8989020060222626),(2209,3500503712831706249),(2210,59095200),(2211,30256742553),(2212,29712021682),(2215,9997656972077073),(2216,48053902),(2217,4492423457056567953),(2219,33484295896),(2220,65398935),(2221,23380884744733),(2222,4602449325162325154),(2228,4155541796699674),(2229,9998210895723034),(2230,34290919640),(2231,1750498175462418449),(2232,4494256488447059094),(2233,33484826777),(2234,5912387943879447048),(2235,7982882241049),(2237,4263157299952153),(2238,24204364437),(2240,33484291800),(2242,33481125529),(2243,56512227336),(2244,2114708356470792),(2246,8776939651533956),(2247,19662099985433),(2248,16248049867460),(2252,3500891359399975558),(2253,8989155074337442),(2254,14868009003144),(2255,2273154701721233337481),(2256,9893142582298644),(2257,65392344),(2259,33481140917),(2260,59091657),(2261,17144231342281),(2264,14592728181383),(2265,15695473642133),(2267,4493834345769429666),(2268,65398889),(2269,59087561),(2270,30256759441),(2271,24202299088921),(2272,19662106279450),(2273,65392839),(2275,24202295917081),(2276,26488166565),(2277,115413),(2278,14041903602308),(2280,34291155639),(2281,2995972832768534),(2282,32125832838),(2283,34276195985),(2284,23932512403),(2287,65389216),(2290,595841864647958121852769412),(2292,19657938711054),(2293,65389276),(2294,14041896262276),(2297,17144229513944),(2298,14595962014345),(2301,27836125838),(2303,30252828304),(2304,7568867561991580686),(2306,25543126158),(2307,61710022),(2309,2995972831717384),(2310,11839786261130),(2311,4087720776577558),(2312,171807),(2314,66972862),(2317,66972831),(2318,15490522110117),(2319,30254907025),(2322,15147331783189),(2325,15695473642125),(2327,8740318624148032),(2328,19252876425753),(2330,33479301792),(2331,10104240880494604),(2332,59085472),(2333,50686623),(2339,33193800328),(2341,34291184366),(2342,28642215564),(2343,7297072974078605),(2344,5118802502559740948),(2345,3970640873626081412),(2346,3735817411837107844),(2347,16247378228876),(2348,15973171958408),(2349,14595962014349),(2350,17213353486002),(2351,21244223109),(2352,32002907849),(2353,14868010840712),(2354,11839114910340),(2355,3898157968156336260),(2356,17281938999476),(2357,16864779538629),(2358,33350340276),(2359,2784864855931409),(2361,30252827281),(2364,19662099986966),(2365,19670830431773),(2366,59087513),(2367,1533938093599765516),(2370,1750639122602799633),(2371,10068163423644689),(2377,29175934645),(2378,4602343361617167522),(2382,4602448570858699938),(2385,34279888070),(2386,4494256693794400930),(2387,66974409),(2388,5160506106352254490),(2389,10068165572442649),(2390,66945724),(2391,30254924433),(2394,159513),(2395,9857682921239062),(2396,59093195),(2397,17139654553241),(2398,50691133),(2399,32123213450),(2400,50690231),(2401,3500820990655270020),(2404,7047339142091398),(2406,50690207),(2407,50691253),(2409,50687669),(2410,34276210871),(2411,4187377981426866377),(2412,17139657446069),(2414,7469548514339352),(2415,7471476821518872),(2416,31452124805),(2418,8740317004098064),(2419,66968769),(2421,19253279076884),(2423,31856872077),(2425,28388538203665),(2427,32930613892),(2428,8596687921633829),(2429,12942121703469),(2431,34139075191),(2432,9859949053882897),(2433,19662099986969),(2434,59087520),(2436,17557085586079),(2438,12528158519831),(2440,2994939625224729),(2442,6021283025603812881),(2443,11759152459979278),(2444,14038137640073),(2446,34142519393),(2447,2861375151289443052054),(2448,25953386559),(2449,64346341),(2450,13975596903566),(2451,14041767813261),(2452,29712021674),(2453,59063961),(2454,17075377134260),(2455,17075375794355),(2459,15147331832453),(2461,27417975433),(2462,3898301529181986445),(2463,8988400770710690),(2465,4602378615635663013),(2466,14592727393421),(2467,31856875685),(2469,2309849961116699009165),(2470,1749511363776492040),(2472,11428922416681),(2474,19318233638924),(2475,2309849960698873192589),(2476,24204364429),(2477,32930617509),(2478,16310720350852),(2480,31854774921),(2482,27431622797),(2483,11084677324422),(2484,28494080651),(2485,8175715634696237),(2486,8175716446294061),(2487,7189384180866701),(2488,23128252557),(2489,6696455190109737),(2490,31856875173),(2492,31326309001),(2494,31328406153),(2495,30791802573),(2496,60661450),(2499,33350342356),(2500,10464725373572),(2501,33350342324),(2502,29175148210),(2503,10280714513697293),(2504,27836108423),(2505,31452124815),(2506,7507834272310436),(2507,17140310936708),(2508,16798733887529),(2509,33484820633),(2510,31856872068),(2511,10915272581735455),(2512,29173310630),(2514,62738063),(2515,4042487291338588200),(2516,25278367372),(2517,32664809138),(2518,15284770008231),(2520,10877042236038),(2521,16310720350869),(2522,64309909),(2525,10103764011989530),(2526,32930613901),(2527,9857681307480598),(2529,2183831177381321289),(2530,50682528),(2531,34291178679),(2532,16317308572358),(2534,30254860821),(2535,15489718126728),(2538,15489718126601),(2539,7508523752178842),(2540,5984022706571452940),(2542,7895892067936864),(2543,16315023724741),(2544,11758256690334734),(2547,1182643179879890703420548),(2551,66962127),(2552,3970782161124006538),(2553,11497396838026),(2557,9997661137811994),(2558,7473132537416208),(2559,14595961948700),(2561,24467488279),(2564,7755226675746949),(2566,1951427411780842859825686),(2567,21512854025),(2569,14588969297037),(2570,16317309628629),(2573,1040888994796137601376900),(2576,49903779),(2577,3100492473055769),(2580,29179614350),(2581,14592735267477),(2582,27836883591),(2585,4474263800920601),(2589,19661164658205),(2593,34288009911),(2594,6351137682297994766),(2596,2162384094298133578906),(2597,14868008937993),(2598,31998188233),(2599,17488072983064),(2601,3970464950958769306),(2602,34279889550),(2603,118895),(2605,45122065),(2606,23380216818244),(2607,1903624281370101055505),(2608,15145852557964),(2610,10068167992557078),(2613,33473005704),(2614,17139791915668),(2616,12425591528131598),(2617,28367743155),(2619,16868814727348),(2622,17481641017928),(2623,65398985),(2625,66974446),(2626,16866929109171),(2628,17483251630676),(2629,25953383057),(2630,5849485163033),(2631,1736665005568474495500),(2632,2994939356789273),(2633,16310720088708),(2634,12531150966405),(2635,66972910),(2638,10915477798539807),(2640,32943220404),(2641,1659510224232135193),(2648,4830535838628321796),(2651,4422057950488651924),(2654,16318107056282),(2656,30251761297),(2658,17478938051124),(2659,28367202948),(2660,31320001156),(2661,31320001161),(2663,25949450897),(2664,25953907345),(2668,30256759449),(2669,14175577119369),(2670,24202295128593),(2672,5378642594998538279),(2673,20438914697),(2674,59064473),(2676,33484298981),(2677,17556950864097),(2679,8989158037357730),(2684,4493056915609301650),(2685,34267280017),(2689,33476144821),(2690,34291184335),(2692,8740317007768094),(2693,27691655311),(2697,8775501788309145),(2698,24202297252425),(2700,34274890911),(2701,13079023746089),(2702,17132664727699),(2704,16451657373322),(2708,10071464107324430),(2709,10071464107324433),(2710,59060881),(2712,25543127697),(2715,66974367),(2716,11686650724760081),(2717,6885977045511994415),(2718,30255710879),(2719,15489449953420),(2721,7191376240384649),(2722,66974398),(2723,3876132708717076),(2727,4902700979855825932),(2730,16797807241881),(2731,30247042705),(2732,8599858830199444),(2733,4494186187607598738),(2734,27418237485),(2735,16730702321836),(2736,16317976496685),(2737,32932976805),(2738,2165429058339360262),(2739,51726893),(2740,17142330241684),(2741,16797136160921),(2743,34276192913),(2744,2290824721524350484),(2745,3100489519739412),(2746,2994940296313369),(2748,14038809517709),(2751,17075374762184),(2752,21383173386774),(2754,9858297369999897),(2758,33479275153),(2759,850138490570293909512),(2760,8989158027117721),(2768,1750498385116020253),(2770,14592730279956),(2771,25953398431),(2772,50686624),(2774,11429480518152),(2775,50687648),(2776,10915890115400217)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32090,get4 s32090 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32090 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6f65b4f7bc849e7ab4b576a68b55118c4621178b5e9705b432908a5682d5b3b1e793e16ccca9e92b43d70ba83d5222cc3e609482f295888a873882d6c8e1d26425b0336c8a5604c589f627a071214c8526c058c35ac9b2225a89566305b236c8983225698391e9dbd21e99bf5114c42a1145b236268e0a6255b0730d8a5e6c14b3b2ce9d016b0dac26fd5b172149fd66c0c85e6fa485321488566fc4e4f7019d0e74d8e4e7405afb7ab9fa212e9bd9305dcba71a859671d4453359a496369a3863058451393cbe62e88c22393a71d6bad1c656e5ac36f48b3a6e04cef5db979a38197a11e9c5966f245a325d8ced166c7a6783458f168859a7c8858e7d645a37d19fce1659f11166c5a21669ee9692c7e23cc503728e903561ad31a4d28e024d35827a3e9895549c4aaab254fb89f8f35430d0e238190c152bdbd21599bc952ac33a0cc8a09529c42a10c80a9202c97a52b456f10a908d142c56e202a1ba142515f00a801a04b456f33a94fa20294fe52e85aa055915e13e858269f824e7cd856e748515f1428c3e3388bf24578c6e61a8cce52983c382e83c282d54a723f9a9a555515f53e880a338909252e87b61db990a2e69355202d4fa142915e7b18a4ea96a3962c98cea2a58c3630f880a52a94a552be99609654ab53f94ba16d952654a936242c80fa1f89a4a6fa952e02181f204b54a7142915e7b194fa8e58cea30d8c3e2028a4e2c98a96040a3be33880aa424843231b82566098cca1a7935652994ae52a9a4a52c582752e8cce4d581f2125515f1428ce25d9915e33a976310a913a3328d662c48c3630fa19e3cf897e609950282d9761609c42a44e8cc28678cba13e98d66c089795d8d86a23f97572bc9af9540cd2285f515f53e976644e8ce214280aa424a0924418cea20cccca457aa8a1ba8dc610c8cc232e8b1230da19e609a2663488af1142c50a338883253e95020ff8cea91c97d9540c8329568b9553ed4ba22dd4fe16e925d090c2425d548336ae850a33885be53f821a33a81028e597da210a472292a3762f7976261a825609388825ff8832125450b142a55a22d54bf2bb8685142c8b62e5850a338909202a8b9652e814e31b8cea0408cce52f81b68dd8aea84ea00d52fc01601f84964d548b733890926aaa1d264285be78c9eae7bc824e12788b674845bf52f85be49754bf53a94a216e924952dd4b616d94fa380950152dd4b638094bd6aed53a55c8e0a55b5aab55c957638095396a0da8212784aa7b45a8379d84b67c74d3364d845e1198d323695a3f7d385667c659ef08c99eb743849e74059dfa2d91321719631669d31a44c976d65ee582642593b885877d5ded77a1f89ab9636dfd674ba0ce7c5439f4c6839e4d058d710aa2169de589f2c5a3c9624e63a483586b14ba091616cb9225fa005609ccca02e8cc232ea27e3858f3d5acd6b24c6469f33280ba3308cba2c4903a89fa23225f869d606e436083581372c84aa71a580b79484aa78357ff5ff9d1e1599d0d5ffc56e65e4243090823672b57db2fc8bc631057d35929bee08c9b815a3c5ba35342fb0be86ad1f9c7e66154d4f5a39689065cd4e276a011028c0920288905063c18e00181955f0d62237f96255e5dcba15f9c695e4e2329e3578b056a7e5031c0c604883321f1577ba3e98395dcc00e65b576754e956e38195755d8dc927e98b9e7e657576dc823e6f857475d19b720889b8113ec55e13e574708a823670150bb369a4963598dbe42e572304a8132297a0055bbca4e36c56d712f84a67c756d335c8de95a3d68e5b856c734186755b0db366c5898a67b45d76f49bf66f285661758ee23b68e1a82ba9c15adc07215fa0d15acd34a38293415a7dfa212f9bd95a3ce0a5b64cdb6f69d227e98cda7cd567b6a0857215b9d394d5d35612c849e6f2458b15f858a743564b090822a74c56473ce87e9576cb3e6ec44832fc8c81089c0761fa4187159848104ec13a08981852e7c06e14888c638ea0a2065418721488be2e78185575cbce915554b53b954a077948548fd23e4d480f252955b75ff976611d96810aae9063308cba371a2166c096f20aa559f613986a1f898394ddd22a50480f64e852274dd922553cd4f259e81d2077930d53cd27257a81da56b525353c9252077924553cc1d207594f14cbc1724cb55830048ae2615557f58aa82554cc01249c8176579551322784e5537c51277c54c7023808209954c314494c151bd3ba117809a0cf49bf9ad89be117545b33d85f9511cb62aaf542b96e9469502e4de61653f309fa6894fbd7ae1f897a94fac01205c817e4c2501706790160b982ee3bf53df863a3d14f5c76aa4845f742b85f5250c97625053af4c68e2e61052fb93798614b0d2c24a480fa4c152c303c80ee59c518b81691894abc73224351fb0a38e2d473c73296050f334698e941dc5127ab403335682d600c47a779685967864747320825900cc7461a3401341d801200c879a43c9dad1e8c0ba07d99d51a5c1be2bba695) (ReplayFast.packedGroup 6 0x77496b66e54e1b1ed8742529a1824ea94ba04d88c3aba959515fd1621e68156529857d12bc0aa163916209094a64a94453163833a10a84ae693a9de11444af16384ae021833a10a80aa62487a60308ce630f8c2e644a99604b96f241e8d268b945e30218bd210a84669cb907a36c44af0ce858e12b85d617847a75ff8ced178c44a52e801244b845112bc33a02a858e2f4842a30b9a4e75894a6112407317584ae01c45d723096d66f2433b0cea5ce1e944af17985d63b88e1a1789f227d69fe215984ad1e9c33a1e986325a19645592dc1a72a898a72f56475298af5178d90669c457f15f85e23b88e1a69b84f669d54a76da9ef1305c5ee05c8b951e9c7a612acaf612a9ef11e9c0aa16386321e9833a10a9a4e2bd85ee3058c960908086a65a712030800a04a87c621c8c326d8897e52a8cfa5b147a702a858e152809293286310cec592163833a5299dae1e982520ee47a702a858e1649dae35396463258ca61e996d602a9aba004985610a9ea62f4a27e37a8dbe353916230ca0ba7249b6a7c688be7c5564716380aa4588de605554a710a80aa2f49ea63cf8d4e45896b23058ca6325a27e37a8aba36f9aba004985605d981230c9cae20d98c1305c5c6055457f30584f615f407301c9c69379df3613d9c9120dc932379883694a457f7ba857e7d651af762857e77446335ff98fd166d83a251985d163c58e18c859a064458f064863246b80aa329963e5ff858e0ee92930ef9b0e9d851af18c963e05585b24a94fef2f2a9d118cc1924d58fee095863277c4fef064935601f8fee05190faa6da89a06d4fef38e97fe67b92d5166d63e5ff824e1664ec716d85ba4c64e3b5e19f19323c24e323400700196cd336db229734c8f03583be9d840c79d2825902ac0c6338997a02a450b6b4945902ac0aa33a448388ea73502acce21428012031a74a02a84820968cd902ac0c63389b2233880c632380aa5978c6e642881244a80de426897e35d85fa25ecd9e16440ab32380c6338a74a142801202a993625e992638e81aa1648c3ea81a4561f98cee5de91dd38ec0c63388c0a320a74a14280125f49319336d7464c64c8f30d8591322e30a6c04b9b8c290be1264b570059c2d0e7d6b2a77839d2cfcc8a2cf8c8d27cca22668468b05d9f2901cd7968429b7201c9cb90f0c14e223433b5ff9dad034c57a8348689031ccea0348ec60318ce20f08c3630b8c3e52989f2a45963e2d58086a65812e1ed803603097fe31b83392d5cb9a42449f30348ec60318ce20f08c3630b8c3e529813275b8a5e1f183de43d963e4e989f2a65908e31b97fd27cc13229794a642480aa01f8c6e27c812a88e985920cc08697b40d30348ce90f0c50a082c0125a240d37bc80c63b18ce2034820aa458c3e14287c61ed83e61d083c233295965b696a24ea96ca25490410f0c0c63b18ce2034820a1ed87c620c8c2e30f8cda13e8c6e1db8cce0f088fe2d54cdb64d824e14b8cd920cc0d20828c3630b80aa31b9092a4594a614287c61ed824e1b799d688e8b921bb950234393aa58f8136349857a0a382be736420b142801244b844a5d8909202aa0924418831034ce3a3fb87b61f194a6082993625e852e0028c3e4a9963e5f48566051a0d60ef91560349a9e903840643d9b05082c0aa31b90920538fee30d8c2e52987c61ed89f286e8772333840643d8eca297a2e64a981825f4820a92f989d3fbcc3630f94a614280125a0912e4a4967225a9e4e1129bee103a53a0ef96493b1c0c6353a55a2bd4e3b09092a5321c56658f44ab12a9fa1313cd9a367a33e5c84bf713a81b1230c4aa1299bf10cec6ee88ea21638540c70319ef1050d7ce0a29441031db6a03194a6142801212784aa7e89eae7e98bc6644a99605084fa2308c2e0ce900a6758ce231b8bf62e4433b30f8086a6599122f19ad6529850a004833a46f8fee6d0881682e8daa2bb9b323b38ce10ced4a614280123498d369be9c5e6a68339230dc9213e9fa66db900a74881027e7857a77588c223f9781050c4ea086852e0929f365ff9d223b181412fde23a64e433b1f991ae867422717b85ba63f40c77bc9b4e08980c66da84aa02187c66b49ad67e8a99630f81325c889260cd8d9a04da6fa76c9fae2629f99031c2266d39b6a2fd84aa7e884fa02180c62f19912a6584ea002850a00487b61f19c927e99ad24029d2215e82221dc85de1018ee20cea09e5ab884221d8e3a7e64bf70899b6a6d384aa7e8808603199362f1897a13a852e00287b61f19fa66b49f363138772101833a0cd8bf65ab9db277588427e69f9e2e988ba01d964632142276d3850a00482266da9b7e12a9fa20218c3e04a80c27249d2208893196dfc2266d39b6a52984aa7e8808664d897a30f852e43e813204a97fe29780368cd8ced089db6a0899b6f14280120408cea7758fef6a688fe61542276d39b6a0408ce233a9dd65f6993621084ea14b9f9e7cd9fa67e68c4e2e988ba78c8c8610583363fb9db282782256dac4a6)) (q (ReplayFast.packedGroup 6 0x2f48086119846a14c97fe8db9dad097c2aa5a182aa01780aa01c913a316825e0fc830a064843218c83264578f3627789fe9e4a27d18cc19210c913a3168ca253e430b02a8072017913a316842a2f494f90aac05e01c8cca02a8cd217582aa45899920c2824e18c963e68f8892329a74e216c01252e46330aa830a0938146017807202a99924588cd21758cca32b87be1e082160369072221889232996da5ae96ca43196a10c2c07202a88720aac0aa01c8cd2175805e44e8cc23328c5a09682660aa819210c99b60568ca232996f23cfaa4289f897e1dd8d4e20f83090aac42a2f4a27e3cf83be66b846611a8f360aa8d4d134c15a411821512add327f7a0ce7c6448315e8e4d114df1e15e9d350c2cb122bc91e2aa241677f79bee2169fd102cc30a134405f02a84523298ca20598072334848212a805ea4580b207293aa18c9a7e1ef96521d092ae5658eaa52e46330f994ba45995968f4835a3a28e7a0e1828a0a396528d3813502cc5d618c825269f405f12a80aa01c8452017a75232984820578ca20598cd231680b218c92a6090900a6b68191214c1768c446336a09a9217544ab02a807233484a9017c48202a845213a81661e68072334916214f9a8218c821a092963e52b88521599e760179f1d214de8a7d4805f2e8805e837463302a8452329848205987c64a487b502cc0b21f18da645583be349a70243d8b91120c0aa114848210a8072675863241e85325ff854a3298cd236c9b425e09f9e72488be7e6463302a8452120853218c448302a845213a81661e680723349a822bd8d8a2148e4e21d8482179963e3b8857a3a99e764469f1d21dda823938222134485301c80aa3349a82114853e1e9d7fe58f445302a87a69b08451120dc6a1209cb1131c5ee16c98fd114c0aa01c8156214a5f666d99d610c8cd26a087a60598c5a2bd8452a4594ba1318c9e88e84e687c915d131da820558caa5ae8bca05f84c5114c07202a8cd26a08af6055885297d99b610c87a631692a621d8c9e114832521dda820558caa5ae8bca05e84c5214c0aa01c8c5a33487a66a0885232781562bd88760959992697487701fa6e211481b1033c0ce21f485332a8bca3698af51e9c0aa01c8c5a1e98bd23348166458824210a85d69a384662bd92a61ed8ff2009a23a09682660ef8e191e9c0aa01c8cd217581561e9a5f609099b609692a51e9c07202a8cd217581561e988ee221885202a807221cccd2175963e66497fd214d9b69b684fe21496a11e9c0aa01c8c5a32a8cd21758fee2bd416702a807233487a6164989221c80c2178816521cccd217584491e9c0aa059887214c87a521cc0aa0598bd201c8c5a33b90965ff44c76a084c69b5483f2908d22368458f13b9f49134c58e701416701c80aa3349a821124073059a5ce01c80aa1348bd220f8165134c0aa01c81661348ca220fc83ea419ea520fcc6210ca27ea4b44d302a80720598c6210c8326010814e056883e1349c4235344d301084d22c49a824d58bba89f825e37a8dbe88c8c322fe94aa457483f0558166a418d4e17196b1163c23272b44c71319a65162c5322f48c62425457f00aa591131dc6a1319c05059c166339448368c9c05114c042120a9c5059c07205980aa75985323189a4e66482420e7857e17b439f2ee8c6210c8c2e88ea6ea64e8b910c2c23e0889d31059c39e20fa91601c843202a8c626938bba114839e05984ea14f8ca69bc883e1638c2e2e4a23a086879a01c900a1f187b6540830a0f9874204d858a4ea88c252e458f08680722bd858e162ce3a39488be01b879a4029faa16285de3b78e3ea5899e920fc45202a8166329a6f201c853e13a839e1e6900a0c2883e4a994ba05d96b920fce3a39488be08f93310c2dcba71a858e36b9c05059c0aa0e7807244b99920c9815a09783f20e7912e02a807266484520c9815a09783e6059803a006802a10c9a4e20f815612b9916318915e30f887221e887630c90ea2bd8e5204d82ba0c28a0a33e9a662629db10c2e5820c2512f02a81561148072318991a44b8c3e75b84e544bcaf617b8b9605c858d20fc0aa2eea0ee01c439f164845202a807210c844a38e839e20f853e329a6f21f98e5222f858d20fc0aa5638c6210c8bba693a23a30b826e30f999244b811a043832600e815a45b825e20f94a944bd15e0c9439f30f98260e78ca61f9896225793410e7da4e05585c60e7458f71a849e71444af691851265b44534d584ae02a8bba01c8c6210c8c2e693a23a2e4844a114853e09092a6a4582660f98e1a52e93aa54081360af963e0a391ad114c0724d580aa3188452664857f9c98259114c07202a84524a944af4d58af5114cc6266484e605697450ced13aa774073339858e02a80720cea996644842a30b8c9669396f2885907a1df407302a858e11491621e684ae086857e13a807216384520ce80aa12ba9164589a4e10a821a15f907a09983e6386a73a0268c2e5bc84ea1e694a654093aa52e81360a39d8a) (ReplayFast.packedGroup 6 0x2c1c7169089a1d29ec82228b8b060b78d5a29ea401065e4fa349819698283fe4db8d9f0049425349c1968048a4e98283fe389819698283fe367a01229383ea8e5870a35182be3498dae114848938ed7de5584e2755c801261e4d9f065a60a0ff83ea8048a4e1c2a3963498cda36b89de3674e1b5578e03004986536bd2f257d4d9f1c2873690a81561d0aaea54e8d5716b94fd349d7de5594cdb6aa80121204c8b51c8e0251a4c0f619970e57d4bfb61098a23809899065dec6065479305c90c90aac9860a49ac5065caea06582aa8a283ee80489da808a3962baa28a226a376490a4be329914e92942ab0aa946a1e482aa48d47938e587912e6cd464fea5be2b4c296772479306581360aa8ad21e4870a1cc815647293f91e4c72e06546a711495c90aae3962b482aa1a993368dd988a03c81961c281361a68b3a584469b0d682d21a646a78e582aa2b481961a987922cec3ee982479304d870a49e90061cba5c91a9cad206581360aa828e8dd870a98283ee1cb86a63e48e82452837e0d681721cc95a11a9c28e45caa123c298990aacad20aa933a2b482aa065a3968dda60a04d879a1c283ee2ce80f21e481721a9873a35182be1ca97d51e4c7920b496150aae39606582aa9828b6f04d870a0fb872e35182be972872a40195c90aac1961e6a3761c2a60a8048a3a04d828e2ce82aa03c87de2db8e7e0df816e05c88fe32986a52dbc28e8c34b3b04d872e35182be2bfc72a5f14ad355c81968048a3a04d88c31cb889335182be12242ab20880f225594d1065c196982a01210089de90d41970aa8196331a3fe2c28aea80489d28a28402276a02207fa6ce3199ae621d8dca46e889aa29a89270e9c450aac8766208876982840254e986a8e5816625ca376509987a61998420a38d562558afe0b598020aaa45e35182be778487b0b5879121dc01252d48731e587051e9d27e58696025839616286817a098426f509953a0a3826e4c64793287828e886837d1d1ca1e0a383151a6ca1e452828e886463357b801252345e349c801248e45df578801252045d74c18012493459b0af8729163c7de207884a220983d14ccef678b863e77a450b6ea823670c44d361c98421f8985512ae45e47b448b543872a4db4483509845257d446b0c3817270c957e75444530b4835a2b7828e887a26d0c2c28e9aaa26d0aad53a0a3870a1cdaaae5bf931a05c826f0df8e7e88f82ca5a242632b6ab1d090c23208f9b65059d7de42c406366a976900ac02a018a74a035881233940b32b48e2502ac07a1f940736c58165018c06200a8c4602a866200a80623208c0e0328812311807232240ab00a80623208c0a3118072a2180aa63f8af616e85ed02acc8230380ca2048b9a6c040635f480aa01c80b2018824200a8cda5ac424363f824217b425f2d6825d018c0b200a80aa01c97d2018842e4a992d659e8c6216298ee6be8bfe2ee8812649912a09b91da03785fa367909902cc07202a8cd25f480b1090d7466649679073cbd21528ca9038c54a06f40d33fb8ed102cd69e4a9407b692982501cc0723398072675802a10b80aa2ff8bba649979201c81ce02a999259e98fe02a8072073999259e8cee00a992635b8c3e02a8bfe320881203780e201c81ce664967a458821a1e6963e1ed8cf6142807a1a685a23678156206863619c84fe02c974221580d1082c20a52e407b13a853e1778eda82b9ac212c807901cd9d602a81ce458802a10b8c0a334990a32084966be80722bd8d4e5c98ca23279a8d01cc0aa334802a3028c82098990a8c280721e4a5aa102407302a81ce00a8c0a3208cd212580e241c91626be9992086a07a58f844a1e6807213a9aad073c1ce00a8242339425f2db8ca9090cbfe1d141cf00a8c0a1d1413b166895e2529831034dbd213b9bbd02cc58e7b2407b7b68b3a7a240736a191de01e8bb6837405f27689fe8f9402b02a80720178cca00a80b2034813a3288c9e535413b017807233280b203480aa334802aa85813a6a0999244e8f3e455848a58f40d301c80aa334813a6a0805e02c999200a8cca5ff928658e96362569d327f79ece13f9f1a0738ba20348e0a549413b017807202a80b200a913a3308b12316842a2f48092152903a88c8caa25f88f264740b300a805e01c8cca090813a064905e02a807204e8cd26a080b2097413b02a80720178cca00a842a44e8bd204e8c5a89f981904ec0aa2f48242021802a02c813a119424302a80723348242175825f00a92a504ec5325ff92d500ac07202a8cd20aa802a45899920929a821e9402b0aa805e01c8cca00a80c2094813a134819104ec25e02a82aa017807244e8cd200a80c217882526028d4d00ac25e0aa805e02a8072334830a0649a8204e832600a801a353a72e843413b02a8072097830a06484323349a820aa821a017913a3308cca31684ea3288ca65bc84aa58f8d4e89fa74e1148d8a20f8012393808a636848204e9c690c2c2aa01780aa01c913a3308cd2316842a))) (q (q (ReplayFast.packedGroup 6 0x583489311a8196621473b018809e1cea25a497473b018873a8ef42938e581360af8292230473b11a809e0659556551896222483fa1ce950e8e5877a04da7fe0af8292776473b0278196555821a1cea39606f815605e8ea9224c09e0fe936d21ee39604d48530d693dd1a2cf8a2a093c919ee3be018426f09b923e03d9365175c062293aa7a027459b00497b293795bd027c09e004988219e809e175870a0658012018859aa96a39611a868a61c477b884a7be33a468b1de88d60048dae2bf9841166c1961c2877a16688528e5920a1a24853261920a21e47ab502933d0e3cf8a3e48f623a088ce2a0838d19ee6561758062532809e065870a11a877a1ea81961de870a8e586791eac8d61ea467b00497b6507933e48b8851175c09e018867a175a656065870aac6877a21ec87a0d680124c68fa6600487b00495f5175c67a02780621758012065870a8e58362509801221e863260d97fa0b4a4f628c8e8e59fa23e9df487b0a388922c082d621ea3a61774b0300495d22bf97ed224c0125fc95e621ec766aba468b00486324cf98ae1a297f9175c67a065809e0048062532a39611a85d648a941605d9412505922a258941e1f881324e880f66dea4b66fe45d78e594ca00485d661c48631cd96fd175c1961c280124b0828e1dea41600485d65fb817621e47ab00493ad1dec012615467b0188a4e35b8daa193866619e82f28ce87aa1ab467b018809e19e819635b8a4e36a864e3448db2306aa060048b0a2c9a1f62a48a961de907e42093825079416504a54a0d699da2188f7e5069bd632fa552347477ba818a4e35b870a36a8d1200498721a4c01240195f519ec06235b8a4e36a864e35b83022938b0a3d4409f55d809e54e458f03eab6295a8321027c09ea968196018858e555867a1d6a3964db9522524950e559a1c21a48d12a3f95451d6c736355815519ec062293867a35b819616395568e5936e5599492543875a3e08692344a356551467b0188196163955635b8a4e36a8d12a81a1f64db9566287954652494ba67682d203e8e723e4458f01894ca02742632858261027d576497858e394806254e936e99594920d8954625881968e5a7fe1d6867a5439fb67ee86ba0278bde76f467b1cd81be055817a7309cc61ae809e9358bde19e469328c8779163d25e1639539166c4028ef458f3948062163950e8f58ae655992be11a9545163c736a2d446b0d8806109bc30e03b923d018c06209b859a197946a11a806209b865e95786920af83fe2cd89da8de8a9616381360659052166828e62688c28448f7e6f598c62ca893672196211a4c72e018458f065859a62d426f166826e4d24063166846a00480628e5986d018c46a004859a09b93160659852a9694221c28986287806260fa98216395f291792b25ee40630a380121a48b2a6188062aa346931a4835a57c458f2878972166846a004987e2c08196614826e4c5870aa608a4a57c835aaba82d21a6914a37687360398e763e5815616388912fec28a70f4aff0d68691235c986004828e6ce48c325187e2261aa8e7768cae884a7be335459b166aa5a2fe846a166a55e04d83fe41481961c28cda1cb8d460af88c24fea5be3bd94360a5816e1f882668fa9ddd230c46a2fe859a33690521cb8afe2fe846a166a55e04d828e8448f8a3d887e22868196190870a1cc929e055817e2308a820d688d631e95ca1458f0d2bfe55e0af8d462bf8135336e55e04d8196510872e4a797ce8bd960d2dbccae894459b09b859a8e5933d166c26e2fe89862db872e351a9ca4ba898616692352dbcbfa11a826e0fe8b6e48d4bfb11a801209b986aa96a396059819656098561c294263368bfa4ad8e2e5bf87365ef8ed30af8d461ca4e2f0a3a1123e28f62004817e2308a820d688ce57d89462ca9865336e98233648c31f888930a3912680fa4a111ac46a55c477b2b682921f8a3423d0446b6aa826e497a55e6aa813609b925e11aaa5a224446b1cb9aa909be39609b973609b846a55c81961c28ed204d864251a98b65f9828e28781760df8e2e39f989a88f8f86752917226498221f788c2a8483ee1dea1fa81b48c30a38e2e626a4de1a6a7aa631446b09b973611a88c205d97de1c28ed23b78ef75f79f2a4fe4edf05d870a0a3837e7ca8e7e88f82ca5944ed31cb826d230c26e04d88c209b4eab551a7fe03c8962533446b394819662b826e1c2846a0d6a16e1cb97cd11ac19639498ae09b821a510960e0a383ee1cc846a0554e53065955509bc26e21d987909bc87609b9881393c17639d8f560dfa79aa9c47cf62b97ae3ba95e509be39609b468b0d68fa509bc876065870a1a28e4e21d826e294821a065870a1cd96fe06f953a4fa985661c98424ad896299595f60d68fa61f398020a193c28ce468b54e985661c868a5ef4e4f21d826e065870a54e985699595f6937835a6199d4e80a8e76072976e6f5aa5109bc87606598561c2826e38fe396059426f54e8176086826d349cd6e0bc86ad) (ReplayFast.packedGroup 6 0xc2c06202782a637182fe8e881be9f780ba065870a362830a03a8d8a3719b1a9f781360af83ea0ff90522cd89de37a8cae1228d8a35182be31e83aa4e3a7864e143eb36282be0fa848b2e6a2f61a943eb0838d8a35182be31e83aa489937a0a59cdd0eac28e772430b362806202782a637182fe8e881be6c6a7de02e81960c2813603ae08a28e8ae68d49af21eb8f3e2d68b621a187f2124873203a430b0c28892510430b36295c217593890bfc09e01882a69f7870a0bfaa5a0c283aa12283ea8e587a50fac30e166aa5a9f780120fa8a82aa2874253c83f70d6a2d68628f490faea5a00485e256b85ba56143ab0a982fe0c28062a96809e9f781961c283ea0ea87a68d483f69f7801287494f212a930e4c192ee4b38a2e20885c20b78d5a1a644ab0d680129379d4e5fd975e9798e750fde3529f7801257a85e21778e4e3d994f217043ab8e583a90fac2a60bf830a018aa5a0c3809e065870a26183aa16682968ad8f923a08eea54c837d0eac0121f3430b44280610bfc2a60278012018870a1228ae20c282fe8e583aa38e941e18c97b64a3aa890eac09e0bfa3960c2848a0a980629f780121c283ea293aa8a1d0a1d28b68d121a49382166941a50093d20d682de077a7760ea43eb00495f2508a45e40142ff0c2848a027801201882a637181962c283ea50882fe38e8a3a2b9a35290f894260f9316433a2710faea6e018430b02780123628e3e02782a636282ff26188d600484a90a9c1be5c4809e004886206fc06216da1ba16d830a018a7de027870a21481be0a983ea8e5813611494690a9d7360d6817e6c6a39604d99321a98ef506fc06216d9b1a588809e214806216d830a065870a3cd877697389de27a81be5cd8cba05f8dc66c684ea9f780ba2c290664de8f3e7ca81362b9a55e0fda3520bfa82a23341bf21e830e05f9b1a13a89860a9828e351aa120af905206f9c25214c19621498b6027830a16d819628597365104a172248879233cef263d48938bd97cd214c06216d9b1a065960d175c30e2618ed116dc30a13a873d166e7de004859a4f8aa5a4b743eba9698c693793490c2c72e0c242a72b8a7de0a383ea0a9885262381de5dd43eb6c6a7de0a383ea8de83fe2a68b362778dea32b9616aa396010fac9860c38d8a0fa430b0c2809e16d80621c28a16175910a22488cd2a0c0124be9315175c09e004907e1759421285c30a02780128e58a1638e91b21754a17018830a16da7de02780121c2828e1ea88ce0d690069288d1239d9b3e6f598629559769233c09e00490fe17595f11eaea6e38947a71ea86310c2c30a02785b6018870a22487a51eac0121ea47a70c2806202780121e948939f780123869426937aa5a4c647a736b910a509430b36285b60278012018870a8e5816605fa1d200498020b583091dec35a9f79006344914a39d9b3e6f598a6955977d175c0629f780ba6bf45b71cb848b0278012065985505ec5d6610409f05e848a0278062065a25aa969052957813654382be351a7de4db872a55495420a49559122c17a027806287492c6a96a3961228a4eaa2a3d68b687422b28d121de87a652482de224a41e42c94f616d94b1224d3624d685b64d447a754294e616d949d1ded47a541935e3e0951d122d57235182be12295651ceea8a1eba3bd19ee1d254845bfa9b957105ec5be432925e018873a9f7867a05e80626c6820e06584ea06f877a4949c011ded48a51d81da700473b13a809e1cf469b1d7902919ec0629f78196371867a54a9b1a8e8948654694ee552820e1d78776749467b02784ea1e6873d175d31a303942511ec7e2285882211e43eb4e5927e580962203c87a5027c09e0fa45af05e925d027c09e0ff85ad172c5b652e45af1cd94fe54e85ae055446b557925e551970e4db409f018a7de0278e52065873606f8396083955e4978156471894e05e9c09027c09e0fae472018a7de8228e52065877a9ff955e551894679a409f02783ea524409f1cd872e49781561729539018c67a1ce846a175809e065870a0ff80622a0934e0fe98ba22481760d6869a2338879224c1760fe939a57380f28c4406302783fe0fe873a11a85d6018870a2248a822b88362581943a4ca97ca0d68b525a9446b018a3be1ce8b0202783fe0fe8a822bf8ae211a870a48d92eaa518cd71da92d52c0c09e0ff8b010a9c35a0a94b03175846a49f4aff11a806202781968969331233e4fe4fe44874998f5511ac0628ef84861ce88ce11a8062027870a0fe8b020d68fa62bf887a7538e7e3e189620868a4e6768d1289881324e780f66f84b0302783fa17593962bfc09e121873a233870a1a6d1fa21e4487018a3be233873a11a85d60278062293870a0fe87ae2a0869a4e1835a3e9940689884868e58d4a340a7551a6c062293809e233873a11a870a2bf835a3e99d4e39f8f8621e91721a68d1203ba2625964aff11a85d65804a831cb809d233c0628ef809e224887a02783fa1ce819651085d6065870a03c869a)) (q (ReplayFast.packedGroup 6 0x5f180f225a8faa3f28e5aad3879209147ff9d29dc5122c48a199c71a51745778e8a61237c8d72332928a18481ae3128e41137c0ea48d93da12ac77216c848b40681550d7c97634e41f712286b103ac1e6004835e37184de201a16a20b8a2aa9b878e90a8a663a6904612a8d7a35c81ca07d824e37e8cae02e80ea3cf8e021999d4a3978f6698b985670e87fe23f40eb0a280120af97de76d9d8615d975203a976920bc4de367480713781e600497bd137e3ae0d7445b28a80125ef9d4a600435f00481e689797be2c694261168cee6208a2a00498027528e5e3c4835d116e25e116a2a287681ca07d82522c680121648cee61984de6098c3e87a8ce6316882d137c01225488228e38fb23d9892232d9881136c71a00a445b8978d9d0c8e98a5f942a33578762a9d41ef9d6849225d8699079e4760c881e62c684164118b1a1648b1a00494264c681ee0a887e62c6980246484490a8cb1a00494264c681ee2b582a2a448d36269844a609896a94298010a8cca62c68ad60a382a287a98250a8c0f23eaa30e3ee41ef2b58b1aa81a1f63cc98260a3896a03c8faa6d68fba3448f4e88f886e36941e70c8883e1378b1a91d8b4a5f7913a054878e390aa3290d8a6641184da12a860228181ee09382523cf81e60a8845a20180a52d2cb1a2d289862bc8ed52d2d13a0548ca606a9eaa33a81029d4a13a1fe878e3cf483f137a4762c68591137ea6e13747cf00498711cbc01261044df2d2832291d8b162c6801298e91ba137a91234d8a42a81a2ae112855e1f9872e60980b2600472f30f883e5bc8ce9199c012600455f290897619993724568aee1cb8c6695244df00491ba98e81522c689860a384de1f993226098a5630f9cf233a8c9642344df3298cde06a9c5e157825a04084de07d8ccd0d7eb625a24323054956a91d8b1a164a4762d2a1e60db8b1628a8b1a004a63a33b91ba62098020b58b52a448d36290a2ae11287cead8858e1f98f1aa3e8fc239b8c3e7bb83220d798651f3cd3625d8aee45687ce1df92012d4cb1a00498020b59882112ab02ad84b4b004a4765094b43054890d2c0d04a143898a7154aff4b592a6ad892fd11ec94611e48a322895112a0c09234c4a6b2619429045c7da0454a632b9903528bc4ea677429f373829d285c15267349f70548cb127ac0621f149cf054a72920fcd6220f49433589501233c152883467f054867d19dc15219d4683054868119cc15219c466f054866d1cfc1521cf48c323b95d5224c1524ff48630549a09214c15283a484b05499511fcc1523a147cf27a91011e9cc6e385477b366a1c51d6c152657411742b811509cc15209c474b0bc8db90d9e15e0d9473b26093e51cdc15256a435337383511cbc9f63b346a735aa2e11a6cd6a408469397c990111cc472413448328c914a39d8e7e88f8f8612046332579305120c9720a391263e5884a0c5415301881521cb82a5065c062164415306581521cb830b2739881054ce0618c870a1cd872e055953a5db95f62b5835a054931a05c8f2aa9541531cb819601885921cb953a18c95f60d6976e46e91be0c28926120987260089722848152084ab423a2881e30a909e61088222118e1a1a1e8ba34485e118cc1960188b4a0c287361cb91be46ea2a6669430b3818309132cdfe608430b0c2872e5db942654e8a2a0658062164942660082d65a2ab621638f1a6108e6e30fa26e1328da50c2c30a37f872e389430b2d0870a879872e509976e54e95f60d6830a1da8631199cca606a9b31193d0d600491b5192c0625d94633862a31d12cdbde12c9eb1178e2e63698c363b244830bc8481177d49600495f9170cc0a33945b73388ce630b9c39166c9525c68fbe8df44830198d6e199864e298419706580121d641971cb8196120913a46e901112ac43610c81ad120c72e120448b25d8a4217e44830658d661c2953a861987290d84810fad03aa4141e73ff804e079841685d43ab1eb822d065c19661e430b0d68826399a7f60a19872a369855065cd8a0658b410bfe21e46942a729a987506fc06261d4197065872e00481bd065c72e01882a606584ea4c6913276b42a71cb95f60a9a196600953a0d6976e88d8e8e3c5a93a5a242a754e806261d95f60d68ad61c2942646582a64c6a1d25db980288d8e8a3a38e7a88f838aa079b510a9c2d254e806261d835a2b5870a05c838a39d8e7a6f58fb68f4a50ea6e81ca386a8aa615429325a896660b41bf0189ab9065c4ea4118a6687f824e06b864a47440eb346a2ed027ca9a73a406301897360bf406312280620a98dc60bfa3a206fa7de02e819603a830a122806202782a60bf9b1a9f781961c281360af83aa4148292114943e4fd944a50c82962304293414960a57196124e4829257f43ab02782a60af82fe04d830a12280626c6a7de1c283aa0fa845248ca4de51243eb57182960fa448b0bf873a01843eb0838d4649eaa121d29cdd0eac2fe0278136065830a01881be6c6870a583877a1cc93b1) (ReplayFast.packedGroup 6 0x42d8e8a207896a30a90f609c84529038685114d0f6891988d0f3d82a46791a2091975a1da9b2a2978e12601823a605431701280d656e85ba565423b87c875696c87fa3b2422f16e8af5087d63e5dd80f63ea896a3ee886a680406f0128136284822e0d6806e4fe82d2087a38e08ea3d2074974908ec28e3a28e8e39ea23e08e421f3eea23e3ed8e7a3ec9bd60d6828e0b4a3d2087838108bc0d6572806f01281522c680d60869c49012c316012806e04d8b1a972822e0d683ce0a598ce17b8f7e8749bd64bfa2364b543cf01b804a4ba43170c5a1ba012806e04d8a124ba82964d3845295d83ce4bf44534d39236335a9210c5c04a08bc0d649f404b04d8452012822e0d6831612083f2ad784de1dd85021ef870a85b98221d7979d137c35a28490f2091900e0b7870a99099f9120c136114804a08b83160d684de874877612098228bd940d137d8ea8bda89d0c5c2962848dd20c5a89e0fcab5e09183cf93d876635782de3a399fa1e095890c5cdd2a488b1a1da98fd08bc04a03597c2ab781361148296035804a38d806e47b404b04d84520a5a1ba15d822e012982a0b7831651ca916a68870a1d095890c5c2de0a58a122b599b270fa1de43488be1c687de1f298b9012c57604d845208ba1ba0a5806e2848ad61db804a51c87b61c29c3d08bc5760d68136114829601b8a121bd83160fca916297a9a20d3870a1cca3461d086be126900e055873656283f6344822e0b781ca3698cd20f397590c5c296284a8060c5871a05584de93d87663578e8e67e87833c5a63d0c5e806209958a39f8e7a1d9a23e3e18fb6467831682146f704d82961db804a35b82be1ed870a1cc900e0558d128ac8da61aaa256518929675c8cd23779d7d15de1ba0359626114813603585765778d5e03aa9161cc95ba05585aa56540eb28489720358afa4e582d6ac290d203a8e5e1f796023e58c3e295881e21f457704d84520a5806e035876e012a1f60af939658087b61cc815656580fa10f9b924ee9d6903aca1225c8afa03aa26d120c13695e8a128b5900e39f8fda29a445301b80d6572848287484520fc85025e9875e5d24453035806e5728136956870a11493f9120c48201b97e9120c06e04d84824fea9161cc974a05585aa5944483374832203595ca2be8482a1997a5120c2d20d6876e87d97c61ed870aaba8dda120406f2c6815215d806e95685ed01bc5760548136a458152956806d0c6d3da415940d01bc1522c6a89e63f80d65f099e60b48a1225c8afa1e0831a3638d163978f9666c90d28779bd6211806e22fa5561bd478303597c263a874b1daa9191a6c75e98846670549a0d15dc13686e8576199934d1a1e2161784667035927e28489722b58b1a19992fe0b7821293d876642d8e8a30a90f609c869a1a1a2464c9468725488461a193391a6c15271246671db86a241687b915dc15286e8136a45a59e1d0876e15d8666a469471199e1ba054a59e1db857604da9161d08a162848972a0190b693c8e8a3a38c2a88f8316084866696c82fa0a391265ca88466214667ad4a1ba054a59e1db857604d8a1225ca9162858742a0190b693c8e8a30a8e8e88f83160848b1a00a8ad619989962648d121f788463699eaa30f81565dd85aa5a846672078152a458a1604d82860a3837a428a24650d884e2548846513a8ba22689363448252093868282d9b750c5ca12468940e891828e4499806215831515dc0d65898152a458a1604d95de054a9164e582d644895ba284a246580858e565427310d842a09c44dfa01940e87799b243487de22f84dd0c6c28e0c64563a8aa04a67644df7aa980d0bed43627c9441079e76a20c833d03ae1de434a81a397404b29783f20d3a15ea7c8d6e866803a007804a09f82fa1a68495035c1e62c680d6137968e76b40d713781e60358b1a03aa9f65ac44dfa9b80e9122c29619940eb2c681e616481e600480ea2c68cee122931903ac0120798b1a0358a5e0ba83da0aa844a03a84cb600a6a233b448b16e84490a8c95a0768cb68218fb23d9901e2478a7e0a8445b24985910f1ea8e66f8c390dacaee1fd89a60458d22445436710d842a19c430356c85610aac2ea0f6836a2c5874a6868365079dace03540eb2c596920f1a759035c1e62c680ea0358fd1079cb1a03585920aa80d603a81e60c0848a0a28b1a004931a1168e6288f8e7a3ee866614aa9ba055982670387e5122c01203594250c0cb1a03a80d6105a1d90aac1e600497be035c0ea07980d6371878215d42471329829035c0d613782461dc82aa0a28a2a0c08e6239e84891e4d776703978112ad806703980d0c0c28a75282ca59a42ab03584de0918a2a03a92fe7528e5e3c48afe4d340d713782460a280ea07982aa03584aa2fa40d78a883021dc8b1635b86b2671902e035a0e62049b2d0aae2a20c087722c58b1a17b902e2c685ee35b86b204d82be4d387fe37782a9091c4de28a80ea07992ea0c882465e997ea5d29ce259442472b5a2a287d81ca)))) (q (q (q (ReplayFast.packedGroup 6 0x18a9ded050c17e05088250bedc361439c29091c3f2ad740b325d8aee069a7cd008d69a8589a35002c00a00887fa55b831602ca59e1d08b425878152a4594669818e8e88f82d2483920689198965b6810728ca77d02cd1ce1fe800a00898de6078d5a5e6956e0c58152185821a13a879a14a961e0d6802a1c88f223b9a2d2179400b0c580222d083160548022041a59ea458742091806e1db8d36860800a0d98da63548c3630f82e20be831a56595de02c960d0c6d0420b489f225491e63b298a90bed8065dd96025a8835a8b442e34e5a8060be4247008810643790da89195460c58152a45936e28a94920b4a59e956876e55d952253f858e52e41070c5815218587fa008821a13a879a9568b965f091ce00a824647d806e0d685e21c8a89e2fa800a8c78f1e4108e8e38ca23e3c5810663aab622bd410737fa5fe6d491a6a4e98ba0b8805a25781050c5c3161fe97e20c687be0e8831a87d9c961ff83161fe956e5e6946663998961d5961d0c6c3161fe96da1ff83161fe956e5e694666078676639852aad8876258787363c643171ff867611480d6473831657296520c697e90c5c452406874203587fe12093aa0c59595120c3a211491ce01b8a428d18492406874203586761ff86f630f848228aa84656e96265779602151c2d6163448303594720c69395114c52a47386761ff84520e8c5461fe802212086761ff98de5f8979a639946628d83a2113972e58743a31fe94665f883a21cca59a587448347385461cca55a03587fe12098ea588831a5b844830358a26091a89e0c884825f047ffa678021151c5461fec0221fdc3fe27a43170a283151efd72e00847bb2bbaad51e4c35a91ba6051e0cd2242647570d6828a1da973d0fdc3f62e2455f157a6051cdce969814227438806e48440ef08980ed1c4ca463afa66e97baad51a6cade8ad8296810468742f8491187d26201b934515de7ba637454719d8b95120c5e2a11436b816a12a01386fa1839189089c54649a876212040ef4c092821d792d900fc68209f8671008d1ce00fa78a52e92a659a80ee01883fa0fb87b64ea95961d082d693c8e8e88f82265b89ec600896ba04d828e5c7422752ea60291885765a840ef9e2803e52e966a4a9914244f96da01b8ad6035867610195965b98af658f8a460d689268d19b2a59496a2187836a5ae40230d89ec601880221a180ed00fd1ce9e282260fb83fa22d86768e5813600f923616e93d9089e78a089840614ac732966422747386769e283de22d8732008822614a934216e979914aca5e8d184921cc87b61d0806e24989421bd8c3630f852a44896f2392452b01b89422b5835a1a6852a60a975a6ca98051bdcda634f88322e2452b0d6a3826f58fb214a85ba45e97765bca1e91a6d34e4bf9b5e4b54687293a34674a89425bc46771cca559188cd1219d45e31d787665e845778d48135157c2d23a3a23e1d141e729781e63698daaa65a48d155cd5a8b4455311d875e7bd45471d98481140e01a98c431f1d9aae503bca622a2403f287828e140854603b402300f802210a84329d481b6329855503bd27e57795ba03b82d6ad8a56a0c74547a46876a5a5450360a97a21a69625137e3763298aea4908ce20408c6a1c441d70758a7912ae27e90a448f124848e2dc802e18444834b2876a49b431b0d6831a28a84825e9844e5d644830d68766357a8468b497490c6d40e3578319114d4ba4dba61a524936e28a952255d94fe1d9ab62357858e3c5a2d255190262a18c3ea2b8de1113c76aa1143f731196610f3d4362c1944d0e8ca36607979a1d7a8450c5ca2aab941f735b81f50abc2ae29185fe4efa33a19b8c9a64342a30ab8a4634d82731a08676194aab108bc76e17f815274288ce4ef8b4e08ba09a273422f23d999223e400b05481aa002a7523299eaa926855e33a81021fda13903ac02e154406f0358136012806e185829603a8272351821a0a8822e1dda5ce32b8cca0e6820e47198c65e398163469d4108bcb1a08b42a30358136012806e185829603a82720d68b1a1dba1d263f81d295ea16e0fd876a63a4273a849b5a5f0895a973821f332961503ac136284806e0a5804a03a835a8b78ad609c821e2659b5a4038f7e25a871a6f5815612a9b561e4421f0a88ad604d804a86e80ea09c835a01b8b1a344a2e63698d523068c3e0c581561cc901a00a8742188821e07483a23a39bd63c58fb23eaa73e60143170d6829628481721228fe639d896a6f5980693d98a10a8c136012806e0a5861608680d62c68406ad240eb86e80d6589911e448813601b829601295ba09c95de35782a203a96160c58d126d6896a89196010c5c0d644791221784273012821a0358b1a1dba576151423b1db844d01bc04a01b974a16e965101bc152956806e01281362b58b1a96983160d683ce08e822f08b98fd08ec136284804a297827248792225e8ab4225a895a628823a6324273297a3460b7804a086813628489720358ad61d9a4f60848e12) (ReplayFast.packedGroup 6 0x7f6898a7f9405701585c603b404b11880490f0c00a05598fa00283c200281563fe851600281563fe8512728499705497a5264d6524ea828a52e496f2e5828a1fde89e519465f31b822d0d9c3662e543f300283c1041e25e1fd961d02cc3f21978105009c02602c459700985950dac0260da41fb00981f912ac02612a495b009a24516dc02616d439f009839d034c0260344837009883515bc02615b492700998d5248c02699f491f009908d17dc02617d490f0099115011c02601149030099079233c02648548b70098efd229c02688a486f0099c3921ac02688e47a700987a5215c0263cf484f00991d91dec0261de484700996f120fc0263b2482f009a539209c0265bd4807009ab21200c02692a47ff009a2b91fec02689d47db0098c311f5c026a2947d3009a2651efc026a2447a3009a7ad1d8c02686d4757009a3311acc0266ac468f009a129175c026885458f009a285113c02686743e7009a27d0c8c02688c431f009a0590bdc026817422f0098b91013c026013410702d87f6519956e0bd8152362890e58782d243ba606a468e8e634a23e08b981e469828685c98960418af50bdc44e081832236287f602d956e51997e20a28a3617598d20bd831e58742f700983e61dca24a0bd89e2163444f0c88d8a1fd80b655b94665f8981e28d972e587844e63f465f0fc8dfe0c846230098aee25da8350c8c7f66398a2602d9472362800a05595762b580d658986220c8871a2fe46231fd957663980d658980b651c814260a82d697f806e28981521ed8742ab9904298182863a3a1723e6a23e3c598a26d4868e21785ea1888d95163d4c620043f362e87f637f98b102deade009858e19780b60fc800a5b6913e5b994ba01b8a4637f96e2ad4a346250946e4059c3a41b458f0fc800a3f1865e02d9acea4594ba1c2800a1ac815515ec58e7a0857a74146b345996da5ae96a2565817e2578a220d6a031091c4f26ed40b709180b61aca9a11cdc6be1f04733002996902de9a202d83f20d3eb5200d40b70fcab520798a5e0d3a3461268b8a30fa916086800a055843e1af9e722e2847263e91d27a18cd243e9ec27ad80b673f46b3197800a055877616a98fd1abc70e54e46770028ca9193c40e18fdd52791863e77b43d375483d277b45f313d995915dc1520188575179dca618a9c89178c96e36a450785fa2e60af445f275a3010f7df4218a9f2d0eec0268d196f10d7d9621449a390c3ddc27df862e7f242e314498490b7d92e5309ca618a9c4d089c00a055973a88b91d1081c20606ec1ba46e420700490d903fc43210aa75203f41bb00281562e38b862de8b6a44f85aa45d40bb0098432961404b9a3845e02484f900dc0364c497bd00dd652002815616a9749009c5f246f800a055803601880262e08b66012a37a0ff99d66938aea8f699b632a8505012d1be002803601880ba1f68b821f58b6601299fe32a81ba13e404b179a60a012a3fd00dc03602e87da1f5921a95192a106cc2de27c404b09399d500dc036012a25a19d404b00d821a06c82260c391be0029a06081a052012920d089c1b202e803644e82e242991c2002a916681a9a208986c61b0835e08142e348381b200d917a1e89a2a0ee906a4189082050876a01ba0520b843bb06c80ba00d821a46f800aa459a06a6886c61b082060d7804b01290dd081c00a2e08b669b28caa17841b31e681b2381864d06cc01244e90e1010c49a0ee4037416803608191bd00dd0f62e0800a01084e600981b21ab85e22e0800a01084e60098b66967846e45e83de0098b7600d81221259bc200d8b7612580260f781226939a2a3349a7a40f46af2e0800a01084e600981b20558b6667583be1199de5178c00a05580262d984fa63d815211b43df19d800a05583de17890de416817270c46a3371aa0919dd1be17cc01243743df43da1ee0f883de19380d643045e71f487daa9f45e3009804206c81b60029ec619390f603590dd14fc53e8e645a70b5a56d167cbde1a0421f0878cca6ba421f167927e076821d167ccca471459b6138012553459710c8f8d163c58e79b859e73d458f169859673e452b36084831ac86ba1ab445358c8012526431b1b7994d0abc4f2704898a71e41438748b1a05082ae0c6824617b431b002a1d20ab815616c8be90abc31a1db81420bc806e00282ae2918d6e87da3461ac85f20fca57a002806e26f897605584523ed8e7a0e88ad603581720e2835a1719595114cad60e88faa51696a10e8d45a4a941430c6876e1a8a1d22b580d601b800a05587b61c281520d98d6e87d8a424b9894285f8db28d18d1230683a2428939650d8b92288814239e8fb62c7895e25494425138cbe16d41430d68ad60e2814205b8aee70e889e24043a387d8ad6035800a0558a2a0e8828a2fe960256580fa10f83123c086450e8e1f61db8ad601b965246097c62e480fa16697d62c388a69038cbe280902e24e43672b580d65f08322a278a2a2fe431b52e800a05585aa53f4317)) (q (ReplayFast.packedGroup 6 0x6cc062336418f0818c222f88846309884211f80620028d220638b1202a418f0548892061c23e125400304f81520b0810e11f8db601a8ba230684261538002061a7360634187018800a04f8d4d000cba23f78fe28368ea2106a71e7fb9c6e71e80022f98185063cd8a05482063088be22118d220af413f12d806b04384ce05481b207a806a04f889233d823e0558fea6f9415708180823208b72936a72e055413f0bfa73218a9f7901ac1b207a82fe063806a18a9fc501ac18e06c81ea0438a1211f84261538206018800a7e59c8e7cc8bb201a813e7fb8e9e82b96ce7e488a60c185928d98902756418f06c81ea043847e1538db67ef9c9e0639fc10c1df8e723818e7e242c30818902354423f08180de0878c1217e8cfa211421f00b80162668d4629782c107aca1228984ce081800a3348bfe211833a25f8bfe0818062124849621383064268cfe37a8cf625e8d1d06cc00a06c81ea0ce8cd2043847e10984ce15382fe002849e3f58db60189efa7b99c667c288be15c8cb676b41eb7c081b20438a1211f84260bf849e07a823e063821e15985da3b88eda3a9a0ae355421f7cc862a259418f08f806a2ed88be106a0de3ab8012391818d07ac49e109854e3219c7d06cc1b27bf800a127833906cc4267c9849e58f85667d9410f04381b2a9b81ea08181b2240847e00282fe018a1f202a8f9e5d98f320a59db907ac1b208185323488d3506cc10e109800a01881ae164410f13382fe018800a043840a0f4410f14c88921338206018800a04382f206c8902297a1d23478cf611241b30bc889205480629968d4633e8a4606c85fa1ad878a16441b3018811f2c48591043c4ce002810e2be411b0878ccd043c53211f84ce153800a05482060bf806276f8b46047810e311811a06c868e2e2a20a334916a163a92e2fb87e604e81ea22a4b470bf825a5a4820a11c8b452bec2fe018840e0f445330818a12289800a14c81960f988a6a4b453314c8a5e08189028ab8d0d14cc00a14caa6e2be4d0f28488460c78d0d2bec062329453313382fe018800a102853106cc4522be8d5e0049586595967659c875e06c453314c99e27574d5f17294a1355d5da9c74317791831678a4d5333ea659169e37e89085a5352cd02a5b4d3b2848206a428d028328d37290815534cc2060f98dea42ea4d1345c31e1c14cdf1039c2a1f98bee5d981764c64cdb37a85910ceccd20818062353833a11249677d896aa7da44bf12f8fe918ccfce2598631335c2060188ce630f87da1648dbe5b44cb708180621f9833a3394cb3172952d2bec0621729681166c06216649f702a9e8d265c0621024727004879a19245cb00485ca53f42ff01882fe05497e10e2c0461ff42ff0548cb65ef8152543838a3358726054a5ce32b8cca0bf92ea0e697d50bfc38a3cd89fe277a5ce3328cae05482061dd885601b897633587260d68ad6265a1ba050800a1c280b632c8cda27d8cd22be8bce9e489b20fd9e060a182fe5934cdb83d83c132ccc9e52f8ce90e2c14205497a605497ea335872632c81520e280b64fea4f63a38f16594ab625d2438b054950e26581524ba8cd61c9835a2b5800a054870a05c838a39d9bd6a1da4f65d349970508995335c152035950d232c8962328c7e0f14cb70048cb3054950d0facd6608192e634883e91c9c15257247231c980121c843530d48b91168c86a1684cab2f4846611f4ca72fb9766281c0d661d466b19a95a68ec41f3097a075009caee9bf889a07ca7022c3831e1888026a0442732908d3609c44eb13a8a05012c4ea01243bb13a9445055c3ba0554ca313aa6b126fc4ea26f45971658155008c4ea0084c9ba3081550dac36a05542a313a82a1137c4de05543030c0815509cc4ea09c400b0028155097c4ea0974b5713a8b55228c4ea2284c9713aa2f92a0c4ea2a04c7b13aa4191a5c4ea1a5429f0a78155240c902055432713a8325160c5820554c774f3815531adcf20554c6713a9aa1312c4ea63c4c3b13a994530cc4ea6a34c0f13a99f12fec4ea67f4beb13aa6ad2e6c4ea90e48e713a88e52e4c4ea3bc4b8713a9629211c8460554b8313aa2552dec4ea5c54b7713aaac527dc4ea27d41c713a81c52dac4ea8e44b6713aa6b52d4c4ea31d4b4f44181552d2c4ea9ae4b4313aa7651d5c7560554b1f13a99112bfc4ea64d4afb13aa6852b7c4ea66d4a8b13aa57d2a1c4ea9a3488f13a888d29fc4ea6c44a7b13aa22d29ac4ea8594a6313aa09128ac4ea818454b152815511bc4ea11b454f1538155150c542055452f14b815514dc536055446713a8465289cc960554a1713a8ca9070c4ea07044e713a84e5284cca2055473f13a873d066c19a05541a3068815506ac1aa0554a07906886255e8aee05242af19586520ab49a7002815626c89a527cda9e13c84ee69149d717f8671273c51a13c9c71269c136118c462146851e7329cd22629c210abd99e0ab964a13d9d962629f490abc51a0ab43df0f79e85118d64a1489dce) (ReplayFast.packedGroup 6 0x133e0122778f36133a0122778aea90d8419133caea8de84ce54ea3967b1a01229484ce0598aea2cca37a277942657da42a1d0a919134dec62baa37a38944cf2baa37a7b18e262ba8b328048a524bc80128de8a0e277a27a9f7936e5518e1a0b48012a4ba1d253f8cae548a8ca3568a7512fc7ca82d8b4d114dec621d433b2ff85c10c1d2c24dd42c30b09a561479a450b0c50e1459b25080c0da0b0a39617282028ef8a4e7b183e20af830627f882a46a833a1e784521349dd9114d31a109d85625898410cec2be54292de5ed97ae5ea93ee2358962776430703682028efa3d62a58a922938b0a10c8bfa24d83b6282883e2408c3633a420303682c28e585ca99582010b0c00a0fb82c1080c2be0598d465ef8e261ca9425036c0da2ba841a226800a80489da2fe40db1728202036a39661c40db0ce80d9074c5d636940db0c1820203685ca9f78dae61e953a62098564c6976e0d88176074876a8c298421e5896274fa6de730433b2618306294820203685ca9f78a1a36b953a62098564c6976e560835a05d869aa9597be3a28e8e39e8c2a3d3a29e0a1833a2638d1210998423079689109ca52167a0550cec7de81592b50c1c5ca080840203683061068b360caca96a144307100931a056978a85393a692c8e1e34f83390c0ce2273b822a6eb42c32d48bfa2768b35080c0da018800a2d4a3962fe8136276883a20a8b364ed83fa24e8c6e2a2801a9b4880eaae8cea2858bd20178bca9b59a66364925a2c09649036c062036800a2d4aaba8e58bfa04d89da20e882a2cd93b688483fa0b0893a2a2a6d215f89a607a8d1249f925e6799235036c06203682020c1815a92f830233484510c1c30610989350c1ca02036820201882c20c0801a422a632276808e2cd834a10042c33348241080c3060ca40db172a64e0368b522c78bfa20e93b60b040db0368bc610c84be021a99608084ce80a97d9133e01e03a916d12fe64e12dc5ca0b0c1ea4c6420310c8a4e0908c6e24740db0568202036a40e92f93a609a8bc610ca9920b084b606b8ce112dcbc66a58a4e15b42c329287da84d82c28224473004925d114c4d6109ca96106cb2629ba289105c5d61df43df18382810ced67225896750bec2fa14694dd0cac0625a68022aae80968c8432342b8d450c1cc622ee8a150b0c40234aaaa9090c93e24e89da95c423f03594a107ac1ea4669be1087c2fe018896d07ad19a09041b32a28ce506bcbf2197419713aaab9063db0a18a9a41062c51217941876f58fb23a48f727bb89ba9f0413f0548a5e0bc8d6e120813e931a19a020a98e68885f904fc0020bc8d6e1aa815229781560028062103810e04f959a08241579da88320d2413f0bc84821aa8002043834a68b886217e410f0959a2d037df76196aa39032c31e1658705001ccea000c002001815234e40070818a12037885600180620029ac901aca46ab5a3668894007000820601a8846341800611f8426018800a032a1f22508f9e0378cee02a9fb215a9f39037c6ba00040cb001807b018800a164406b00180620028189001ccd22848a26081811d000ca122898206001807a0f980023348bfe0c88de9000c07a00284ce10980022848a2601a82fe054806242e8d320f79dae15c9ec101ac07a00280621338426000800601a810e284815208188a6224823e874a3a901ec07a00280621338002001810e2848a2605480de12f9bba02080ca3118156164a72e82540df054820644a8812649897e037884e426821e516407b018800a112406b2c48b0e68ea07a698857233b40070018002133806a77e82062898a12334807a047c3e6a4b407b33480020438a1211f8a2610984ce0548206018800a0ce85921f98cee2fb8cd66099eb62408c2e141a3662578846348959e27d856679e406b2848a260818062002806a24083e6164406b00284ce109810e0008006047832a0cd813e334847e1538062061a92e337821a334a92e00180020438a1211f8a2610984ce1538062002833a16487e6335929a11c806a01ea36679e418700284ce1098002001813e3348a12081836e06b819630b831e1c183be018857a33b413f79f9e962e28566114411f002810e109854e05480620af8416102821a06b813e04782760ed94e2096413f08180620028902164411f10981ae2c5800600084ce1538062002859201aca122898206168806a2118d22343406b30b8c067169e962e299067b8400730684ce2e280021099e863219e71000c06a00084b68dc80620028d4d000c00204f810e11f8db601a8ba2109854e054818e0478be29368c0a3628c223f78fe282b8ea29c79fee71e8006733411f000815201a8c1a0438206211811e3488496124a30a8d8411f05480020438892018800a0478185063c13e00081520b0810e2848206018800a0638d8a9348d46261899a1fb81b221081e9063c13e1068eb23e8800205482c2043806a2e88a1208180620028c223098be2210884633f818e351899a06c81eb1a78591))) (q (q (ReplayFast.packedGroup 6 0x6b7897649592e213681120bc8d6e8c284822e083a108cc18aaae9085044c0766b7800a02b82a24b892561369ace49d8a464bd87664a989be10f9a427ac86be1b1869647440af01d9ade37485ed01dc0765cd934101dc06e497400f01d89762f7800e0548b6a1508111003c00e02b807617f8ebd003c076ab3897601d8bde02ba8e619486166b487223c98e2a22c897600399662068b3e6bd41132ab8a9232640af25d80762f781122ab8a923268ab20448ab602b4113ab3807502bc52e1c0407721084ee143815201d865204482320029ae202b9a9e14b996623198565ae80121738b9d08cc50e01d86520548ab62ac8702044826a6bd41132748112279887d044c0760268bc611940af2ad8ab2130870101dcab22ad850e02b86560548702145850e00380ae2f689e6274853e167994a01d998a759887d01dd97601d884225f89e6274851e2e9887e65f81ae22e998e1fa8f3a59b40af02b850e05485265b0823210a898227989d2220887e2c7811108cc50e054842a25d89e6274933e2209b1e672823266e452702b853e6a784f2149453f13b9b45149c0ae10a800a152852e2ab897e2798a92274887e30f87da3708b261644113044875502bc50e02b85c216b852502bc50e02b84ee062815225d853d167c1525dc40af143815225d80ae002859e14fc01214f987216bc00e16b459f25d9566143852616b800e1434527003999502bc59e17096c202b85b21499995170c976559459f25d853e16c813616745b35b080ae14985af652898a65d459f25d87cd143c50e145453f68499960de9b35145c9d22798881143c9e6274a99621f44f76a784f613c996d13bcaae2798a9227488f623e888221f8b1e15243ff04d941e00493690d7c50e12b41c70d784ee17c418b0ff818a071800a2a191d10ffc53e145859e0ff8152002851a00a459f14e80090abc1520ab819115ecc5a2854517002857a2a1815206281c6145800903bd2464b4814203580ed15ec18a07191d2002454f1799c4d14ec54e4cb955506ccfee285418b062800a14f83fa3188a162f28bce6a28bd2018856e9b484dd062cc62071800a06c857a0bf853a1b28a162f48bba3fb9706062925a713457b318800aab08579143c50e655457b00281c616341b3318867615e81b1163c58e1469075163dc921439c4d15ecc623fb867506ccbca2ee8bd22d681b21eda55a1db849215e41b300280b605482fe1b2973a24281b115ecb8a2bd403f15b803e09f863600d453f14f873614f8c620028a162f481c60be453f1f1853e071873114fc152071800a2d280860999ba5071d1620028c3a071825e0ee8c56318853e08b808e2f2856d091c50e091449701896d9089c67e1868035071c15297780020bfaaba02d8a7a07186ca14e9739071c002aae8c4a0ee82fe05480b629ea5de0719732089861230c825e15e8496648457b00083ba3128152aae80b60bfa5de0718226184a1d229e80622e5821e1fd858e59041c700083baaae815202d8a7a97782fe071a7162f28c5e316a1d6230a96e2a7857a1c187ae0f4457b00083ba054aaba02d8a7a31281c69c58c5aa3b8a4230ca5de1ae86121f08d6e0958db2204859e02d81522648579167c152977816e0008c7e0bf843ead684a67c1458f000aaba05480b629e945515fc4ee768457b1f0824e204963e15e9d1613b9d9915ccbca996a4d285283b915bc6823eb8035159c6e61b8a14913ac4ea471927d153d32e16b45472d491e107cc1f227a4533318aac1145dc7213c9c9107cc51601883ee0ff817a00285320368c629568a1607c8bba33945330ff817a002aaba01889ce37945170ff817a002aaba01883ee13e80da338810231ba55a33344df31884510e9c326006a92508acbca23b8d49077c17aaae405fa828aba332a5463ae805e08a4187225894a1d481de06183a6a2289c6a3844172e384150e2ca420e243ab0ea8009075c95607544d328c8545133c8a200244872a0800911ac24eabc41af10c81ad0a7ca260a741c70718001114c4e6002443710d8d0208b42372d8856d08ac836248422325387e2088823608a848680b42231d3822209843072a69a6905ec17a7b184ce4d284ce11a84520c1817a7b1925e4c6a01221e8b3a49f84de8bd92fe94992e9133c46a11483062ba9ec68de84d228d84ce54ea396059828e5db876aab944dfa198e3d133caea8de84522cc95f511ac17a1338aea4d3a37a0c2430711a817a2baa4e6a6c923505ec30605e8b3a28b430780484ce28e84dd09bc21a0c1801209b450714186ae5434507004871a5ef446b93e84ce7b18c8a509417b8dd817a086889a2baa3962c989da72d43cf1cb954505ec4ce2ba8b268dd8a5205e962663298a25c3947105ee3762ba8b262948532086845205e887a14184ea145876a11a835a3d281723a28e7a0e083cd14cd5ba5e397765c393d9145c45257d851316c8009114c4ce11444eb08684ea6ba45072ba8b26294a60a002840113ad1c666644d70028e25) (ReplayFast.packedGroup 6 0x188a5e0208f2e9da80a2349864a00480ee018840e132820903bc0120d38062109811679c9bc612e80f622284a1032c18a0b8407701d861d020ca5e8d18c82349815201a8832028808203b8c3e015a4ce880807e0ba8afa00287c21af91d1015c0a201880ca0158ec633b405702882fe00287ae869805618940cb0188bee03240ef0188bee054aad21bd80cb0d780ee144963d020c06a08180821dea1f1020c152020a98e0cd832e297a346320806a20c820603a9d6e0b18d2e267831e6888c4e1bd820a0028c7a0d49de5028c15208182fe0188d662018cca86ea436146840e08381e60f48302020832e01a81522c48d669cd8bbea508c4d01ac06a00280a202d85c616a92d5028c15201a8da68b98d628ac99d202d806629780a21849ff200b801e02ae31a0d240a3054800a3698b8235a845e30d82fe5ce80ee002815208194ba0c78172065854d01ac16236980aa028873e0198a5e08182fe018a2ae1ff8c3630f97662fb831e92e806a103831501ac20608b829e1658062609800268b816e06a87e6459813a0e38f3201a8a9e1e580c9058cb16297815201981eea9b80aa02882fe0188bee0458fd502acda630f86ca01986ce028873e0008a5e0549a2e02a8096078881623789ae23a845e34240ab054806602aa0b22509ff102ac73e1b280a20009a2e02a88b206a86baaa2834e054873e1b280a20009a2e4fc8c3e1b382fe018844a5d998263cc80f60a583c643e83d605843c76e29b8e6e89b9a110856a3b040ab054873e1b280a20009a2e4fc8c3e1aeaa8a019848e0bf806211297663cc80aa0a59d8e1279d75028c73e0008a5e0bf815201888523af80a21aeaa8a11297668aba1ea23f83c6369a99610789b23cc80aa0a59b9e1299d8d0f1c0662978152126a92a00ba992aad40a3297873e00080a236981523af8852018841e26c88fe2bc40a3054820629787fe0188bee5d9a2ae1cf80020bf87123cc82963698bc6a648c3e0c7982692e822e0a780a21f983c661940a322780a10e3c2fe1c282961f8838e844453f035953914ec7721bc450b194a855135c00a13582af0ab8135135caee26d44772dd82fe0c386ca64f423f142823d11bc63e99783d109fc68e345423f35192369729a5a4cf41f71e182ea2c581f5047c1524fcaad6851411b29782ea055411708f95b6035853901ec00a018859201e8152371827e8688b12000800a081806211b8bbe856a942351a71645a885635087fa267811e90d86be1b08ac668b814a04588ae2ea840a1f282160469ce511bc07a371827e874800a17280620bf9dae35399263f58476600427f054827e1aea11637b407b00282060bf806211b807a1358dc65cc85ca37b88562778bc226c98bd135c2fe11b800a1358d1a0bf80622b49ab911bcbbe054a0ca002806216482fe2ef80020028152081a94245a8d42215a4361af86c268b811626583d10a4c0922f1846d058c2fe018864d052c14a0589a2d045c1523518dc62c4873e0818c5204587566ad9a95045c1523518a460818afa14f85ca267931a2b1814a9f881160a4452354f95169b994e912dc25a12d451b17293190c3c30e148851a705454b558801261b418f0639abd14fc0621039e3d14ed51611d94e914be7de38644db25384d90b8c2e23fe45270bf813615d8d1a01b9571146dca618b9c89145c0b61cf4163058a0810d4c6be1b286d60d4450f05d8ae2444a1121f8868913be34608b43e78058dee31683e5136cae205d918644d82863d5918d130ccea5f68ce112bca528ce4123769866e00d40cf02181320488a4a0334427216823d0fbc17a00a43eb37185910e8ca5e247439719c80350d8c01a119435f103823f08f96810a4c20601886320d787a20a485990d7ddaa25aa8bd03bc0ee4aa434f03b931e00492610a8e99636c42230d7851a12b41433598a4e0188dc6a418cc232e82a2aa2874286eaa6e0888012050803636b931a0d6aa5a8e594263959871088c142497a25a0508a4ea9ba1d208880364978daea96a8062c9936e8e5a2da2b29566344a41d088e90632e8cc2359841643682210a8c4162c98a9e6618223175844ea7541430a880121e6a54e05e81429f7954638695565598ada08842a3953817a9f78d66a9b8dc686e8dae109953a61998565db835a6ff414305e8d662b987b20fa8eb5044d26203bc5ca4c68dd204480ee07c85ed044c07648d40ef03b811205083ee0d34143044927e8e5817a497933e0a38a1e0d6800a14e8ff60d8a7f9044c0ee0bf807649793420359c4903bc0ee04480ee018927e0fb87c5044d25e49f80d64d040ef00282d204480ee91a925e1c6828a05092fe1d9958a4d04143050934103bc11201d800a37482a249791661c6a9461da80ed0a8c616018a08a4cf82beaae925e14ea91d044c0760e58406002817a062aaba0189a2600240af0628ce101dc00a01d9ade29180ae0a88112050803649792fe03584da49f92a626f876610f9eb21eb9ded044c0ae01d800a0a88a46)) (q (ReplayFast.packedGroup 6 0xbf81522fa8bf60c8973901bcb62010801e04e8dca25f805601b8d02028908607186922368115028c01e0188b960bf80a22a3817223baad60478136149829668540a3015a14a63e406f010801e372897e01582fe05487061eb83aa77983166888571010c056054820601881561cf806e0238862850a1460af8a7a2ea827a2e1827605286220288b622dc8b7e04e827e1eb876e63f8cce01040a31cf806e055815285182be29ea1422e18862023827a09d814a06388b203d8b5a0ce810204e852a24480b203a80a103dc73e015820603d98f9063caee05482060bf8aa2063a4da268890d052c0560528aa668887ae1c1414b2508a4208186a6233406f1cf815608181720628c9e23b8c920659146256886a0528136018942e01b414b06288f223881521b4814a1b385e101bc2fe5ce8d1201b41970628c9e04e82fe054806208787f606587ae11b41970188b9606288f223b816e054870a0df8e7e88f8f860658a3e26a822a283a71a97596bd065c136149917105cc05663e41639918d41055c056474414b08a818904fc01206f413b081877621541273008d85045c7ba14940eb09587c1015c05600280e9041cc36a4290a9015c0561cf40d35098efa51c4057015999201581520e98126034805604582fe0188b962bd843e171964217b80b61fd40d3015818a32786ca318815208182fe018801e2a180d25ce8d1204e813650b806f04f813600782fe1c2843e51485c64db923601b900e0d6810504fd4ba01b849504ec20604e4127015818a31881520818126327801e0af813b2508a4213b412701586da0628c6204989762bb813a2c58b9104ec056054813a02d890a0c9413b015818a0498aee1af87c21b281522d086da1b582fe018840604e89a204f8aa223e413f015818a1b68aee25d8c622e4413b2bb8976ab5818e23641271b280560548b4204582fe01882be35180b6305854d045c6da06282061af8c9e0f940570158b760b881132988ce1028c0b605480621c296be2bd836612c81061d998e1015c0561b282fe0b780561b282fe5ce814e29a815231e80b60af8aee02382b621880561b282fe06380a1015c15203a800a1b282fe0158c960c340eb1af80ee03a873e27b40eb01886621cf80e9043cc6e12a40efaa280c903ac0ea01e800a01886be353859237d8b8903ac00a03286beaa240df4009801032c0621c980ca2818649032c0625d9801201882fe1c2873e00080ca017844a0d6a1ea60980fa9a69875032c01e36740ab36b830a17298725db953a4f5942501dc0ca05e820601880de0ee825e01d8bce08b8c62064881a8d488c101dc17a03783ba032806202a819201da396a3b407705e9a8a319807502ac0aa037c0ca01890e642480ea023809603740eb053817a07040df03280625ba80761618cea0408c3610d8121032cb822d98da502fe11e13e40ab318817a06c40a300e8b5228a83722b14083018817a06284f901dc06215b406b1df822d015c152328402f0a48ce9007c056054801e297806a0bc81568c28d6e01d8d02081813e12086ca1cf8bfe02d80f64218b56204401f01a81520159f76007a5ee1b2802e02d873e0009f760b9865a29780de043834900bc06a05480567dd82e6007802e1968a5e02a806a05480567dd801e97b86ca3408206020800a9cd8b8635a80f6421408301a81520158076018840e037407701a815201580826b386ba2979f7619680760188f2e03a80a2a428bd602f9289028c2ea01d806a2c581520158082a399f760078062297865a6b386ba3cb8c4e8e1873e0818d2e168829e4a24083015815207daa2501dc05601a81520aa83da037405f2fb95f5015c05601d8d669cd8152081806a2ef882e1b0a92e3718b1202d80621cfa942000805e4df804632e8af27558ac6202814a22b4077020805602d806a0548686032807604480a203b811a2a68a9e21c411302d80621afaa6208285ca33b9802154a6e617740ef01d80ca00080821a1805602d806a34482fe0548062028843a3af811a10887121e5820a33f85ca1c185220d58abe241864203b82963cc40ef0bf870a0e18e7e3c18645028c00268b407703280821a1805602880b601a8a5e0548206018a77a14d81a206681aa1d580761a389820b98c521a985862bc80ee2ef83f608240ef1a380b609f87d21e58eee22b40cb1458055028c06a2978152081802e1ac80b6082801697b80621a187962fb8cee600a6e6a8d875e177408301580b601a82aa1cf813d01dc0624a68449015c15203b80ca08e806a0028b6602081260288076015833d032c15201a80ee0028b660208a5e8d182063488d2e08b831e03d81120d282ee032411325d800a26798fa138835231e970903dc86e06240cb0548206297a346020834a1c7831e27e806a03b800a2d98d2217d86960324077002815255e8c7a01d811217194b901dc13600282fe018806e01d848a05c8e7658b9bd656496de93d966503bca5e8d1806a1cf80ee124a0e68a8813d03bc06a) (ReplayFast.packedGroup 6 0x5fe411700280ee05e811e61540f702d814201297de002817a03d9856002aa5a045828e509411725188c903dc00a14b409f002a7de02d8142012809e5f78e1a002817a615800a2cd89de8a28a9a37a8caea968142045aa8e0a39421032c00a57d409f002803257d800a9f78e1a00280ee02d817a1908142012809e61b811e614409f012882202d80ee0d6817a1908032075970e0278dd6443918604780e60b3828603d83fd027c00a03ba7de05e804a03297f28a38d7e027411f05d91361f88f569ec41172cd847a277a28a32b8f79043c00a0a9403304d811e0458012012956e4b1925e19e8012442936e08785ea0438e5e3c4803253f41370478e0a045411f002811e4c692c604d411f012811e4428137002853e61d411f002821a3f4800a047a1d29f78a6607294266009b4a386411f00287a9046c00a509411700485bd043c2d6296406f002810e0058c9e31c843205e806e32983a210282a9043c016327843236f903a16d410300283e9000c216066885e091800101bc47e01c806d02fc01e2fb40b7002953902bc00a082408324096ed015c23a0978da1012c00a0f340470028449007c2060078d660508b1200d86a2a41aa8a3308cba87ca10e36a8cd2028818201180560af81be3af804a24988fe5d5825d015cdaa028873a01581be9a28015015c00a36a811a107892697b82a266b825a3cb401f0078082004814255b401f1a8aa6e371801e0208a426e1401f00280822958a5e290814200d801e00a870e0a5841208384ea739401f9258cae0208a562978a0e00d8142874802a02b801e62197766238186580401f2b38056510801e62a40af605980e4319805020ca562978a42283814200da1d2371aa0a0028082610409b0029875020c00a509987661c98666008ace00740730028505018ce9a1e3810e07d4057158863a4c8400b015818a01882320024057015806209c80722ae8abe133815101cc072015806209c800aab3858a0a488f901cc056002aace23f80630fc81f2018800a0458029018d162015c3c2018800a0158072212818a664827e159810219c40630158072212806202d800a064822200586de1378546062801a00e8aee0ae866d01cc00a01580360f0822a00286de047406301c800a015806209d86de1b886e609f80b2064a14a0624063048802e0188016023802101cc00a0208bc61198072006845231b80ae026800a0208afe01caace0e788fd020c072026808204d80be32a801a1374137026808206280bf00280be36981362f68361020c48602640730268486020809a121807204e842a04f82e210180063fb818a32483a101cc00a3288071026c09a00281b2131409b002817aaae809a05e818a002aace2e68bda9c3846600681371148005026c00a04e817aaae818aab38b9a04d83fa09e8006026a6d21198b5e114427309c80561b7800509cc072062800a01586de1b886e60b782b623684d504fc072194800a09caace00280561b782ad01cc00a04f8231000c00201c40bf00080bd0b8c00214e42df00084f5048c002048422300082210b0c0020b042b70009971089c00208942ab00082f90a5c00212f4293000830509fc00227c427b0008461012c00201240ff00080fd09dc0020c640230008021099c0020da425f000858108ec00231d42330009a2508ac002315421f0008e41085c00213f41f7000aa3107bc002a5e41e70008fad078c002a1041c7000998506fc00276941b3000a55906ac00264541a30009941066c0029b64197000a651064c002064418f000a29105cc0020bd416300086fd055c0021be41530008701052c0021bc413f2a1800904ec0021f1411713c8115047c002769806218d41171479f3d040c06219b40f7294834103bc47207c931903adb0e8ea40cb611930a579982e5c3941502cc00243940a32ef843501ec17a14c406f00083ed018c00229f858e0008a7e6648c5500fc00200f405700087b5010c00215b402f00086360e5402b0008029005c002424400713e8003001801600081522a14017001815266085ca005401f25485a5005c01600b800a03280ee1e3801600b800a0328dc69258cae03b87421a8801e0018542010813e00b800a0018542005801e03286a203b8742371a49632b8042018840a015806e0838bae49c406f00b800a005801e018840a001854209940572b58006150800a0bf870aa51941a0e6826648d4043018840a54d947e32c917e0999249005ccea00b800a01885920018bc600b854200281520818dc6215a1a2a648c42005801a1d8878e08584b500bc00600b88e633a402f001815200b8475001c042015807a0108005015c152010800a03280ee00782060bf80621ae878e10283d20e282bd010c06e01080561cf80b608c406f010801e054806e028a65a05840a301598fa1cf804200780560188c9e04e8b96474873e02d801e01582fe05488ee2e188f2ab58136149a68a0a5857e760406f1cf8dca25f804202d806e2a78aaa1b38376055801e))))) (q (q (ReplayFast.packedGroup 6 0x21805604baa5a04a405700e817a00b8ae62f78a96000882a292a3f69e7887e0308086a658b360019a520a680b900ec17a00b8ae62f78a9600ea3f699da79d00ec05600e824e8ef8002130403b015817a6d1802e2a5893a32f8b2a9c08a9e2a6842a000a7de00e8ce9024c42a2f180de08b405705e9b46024aaba06d8146015403b2f18039037c2365ab405700b8a9624d89fe28089da24e8cbe9c08a9210a800233a8bc608b80de08d8055037cbc62c296ad00bc02e0008ce9002c00a037405f002805d02ac00a02a40eb0028309038c00a3b140d30028459033c00a38640c700292b5029c00a6ae408b0029581020c00a5d9407b0028f3101dc00a034406f0029dad014c00a600404f0029319010c00a619403f002976d00ec04208b402f89ea3d65f6801b3388003002803a0008cd200b82420efa7de1e5a396006804ea968a5210691f292f803e0b1a339013c00a0008cd200b803a9f782420ef801a8e580aa00d401b002801a00e8002334802e09083be9f78796930a3962ee85fe013a40e24c8aba2af8152020aafe275404f0008cd2006a4c22ee8b0a2768a0227996ad006c00a00e8002334802e09083be9f787968e5a3d62a58a9a2a789320718a02013801a1d6404f35b8a4e30b8b0a01d8106426884500ec206013803a00f80023348a9624c883a9c08a9e05ea4c28e5a7be0908bba07b81962859992020815a0298265006c002334893227fa7022ee8c621758019013c00205e8cd2090802e11a80fe00e8a9624c89fe9c08a9e2a68bba014aa5a0138445014c03a2a78a9a014a6560368161014c00205e8cd2090802e11a80fe00e8a9624c89fe9c08a9e2a6a3962ee82be013c162318801a10d818d006c01a1df859500fc002334824205ea67600b82522a5893220ea4c204a8132021a656036819100ec002334802e93082422c98a5200e825204c403b0008cd22c989da24c8abe2aea40e8f5a3962ee81e20588156664808281f803e00e800a0008bba2c989da90380822948cd224c8aba93082422ca80ee080813684980ae09bab5900ec00a0008b26294817a334a4c28e5a7be090841a20080a611185fe8499aa602b402f2cda28a27694d9000c02e33980022a5804e00ea722014404f0008a9e2a6802e01b804e3398cc6316817a2f48082073822e8e5a7de01081729958b2a181850a03b803607a83be8ef823d000c00a00b806e0138ce6316a4b205ea3969efa7de2c989da0008b620228082031879601e860a9d040c7022a28a013802e05e8b2a0ef80ee03881e901ecce62c989da8a2a7de372807a0108abe9d2893501ecdca9f7817a2ca83be0ec80ee01e81e9022c02e05ea4b28e5a7be3398b26276806e00089d28a2804e2c2803a02299921ba86ee24a825a0368786642408b9f7817a0648c8e24d8aba2af807b010a2a22ca80e901bc42e10a8039000ccc63168001013cce63318c5a05e802e92ca3969ef804e01b8b2627681e2000c84608b8c0e2f4800101bca9e2a6804e3398cc607181962118826664807a062404f00ba4b23398c5a2d8804e01b819606399920368082182825a0e4803901bca9e2a6897e9f78b0a01ba0d601f83ca2c88a0a3588d76049815501fc9e20ed8b3501bca9e2a585d1013cce6316a28a2c989da278804e01ba64a24d406f2e38b6205e815e0eb87bd013c00a2c989da8a2897e2e38b6205e802e3398cc62c2841a0c7804e2af8936093806e052860a0e4813d01bcb6231680820318039013c92a058999209640430028152058860a1e5403b69e80ad00bc02e01b807e05e8a1207782562cd81c227699c100bc17a00b803a2898a128e5a5ae0138132294a9ca2c983362a58042048a70210d404f00e8a1205ea39696b808a00b842a021826a3398cc621180ce294a9ca2c983320cd804e0308129013ca9e2a5808610a816a24d883a0f7804d066c00a615403b00e817a15e8ce500ecce62f28bd2062401b31884e62de801a00e916d00bc02e2f48bca2848ce6062c1925c096fa3038d9267d80f5020c17a285826900be39605e8b2aa9680e69f7818a094824203f8c5a1728a16020800a00b418b0028b2aa96a3969f7a3be172802f059802e044830a002876a54e855e50941130028dad01bc06e023c24a0958b360caa28901be39605ea5ae156402f00285ca5db402302c802e053a396010817a0239feaa9691d5003c00e2a78ab62aa8ac200888ee324aace2e48191008c00e6ccaace04480b1003eace003802201b41030d6855501bc1aa00582222364023003aace064817a01b8101003c8ea23b800e0089152ab38a2a02c4023ab388ee0258021003c8ee06282c225d800e82d418b00288ee23788ea2b187f22da81a1061c00a33b418300287e504fcd3e02b40030008886012413b00280126ae41370db878617f8155047c03289e8a9a85a4117002859103dc00a389409f8e5800a9f780b600c804a02780f610080ca386800a29480ee05e8642050811615298ae0758dd6461a896) (ReplayFast.packedGroup 5 0xa46817e1d08c6a215401f003801200f800e004a1d2014801e044814203d835a15580ad007c00e004801e0478051007e656003801204682d605080f600c8a4a08682068dd819a05d801e64a897291882b24348e5e29c87de33c881e299806299ea79247f401f8d48031006cb1a001400f17280b5002e23e219a44a0c44007003801a03d80a604380d6003800a8748005006c13a003c00a081a9063308d660078cba105844e074400b0438116002804a00b8959002c02e045802a210800a257896a25481820058bee010889aa16a702008800e01c801a069819e22d868e22386020a487d5008c0260a5401b003807223f91ea3278021002ca2200d8076011804e01780d2006802e061811600a808201cab4200280ea019a30a1e089ca34b8c2e08b829e0104047011805e013c0d6020404700d807601e80468218fb26f58116297818600a804e020a87600280660bc8d126d682860de83460d28256726404f038818500dc0462fb8116013800a03e80568df8fba01a8036a81807a88f808203587460b480c901ae23e03e83120a28081015cad6020404f06184d203a402f06e8e064874023175886a01a401b02f8139005c472013400702b8052032810201b40030008006006802203b808e0054023008804a086801a001800205e805642180da995802d015ca4a20aa67a140402f086801a001800205ea9c698c8015008c842086801a001800205e8022156908699580d9008c842086aa86005401b01f804a8e585ca001800205e801a2838a4e2948166005816e01580ee2ca811202d819a04680c60d693c5006c02e0068002001801632f814e008892e280807e0128cc68e585ca10c817a2c98a9a2a78aca02180ee08080da7fa9aee90286de08985d601540870008cea00b801a00180162988cbe05b883a2808cc617284322ca8756a96808619986021d082820a1811202d8792046408700d84460a080a20794023001800200580222c98b362a5a49d008c002001801600b801a33180da32f8b262cd8cea2a589360ef818e028802101fe396001800205e882a292a79e84d80960054057059803b02d819a4ae811900bc00600080b1001c0aa03b8086015803a00b8a969c08ae62a68a9210a80022c281ea0018cea338a0f205682020368cbe2b7845607f807e07e8266024866a27787a502aea5a00b8b2a015803a2b980029f7800633a8ce21308bc606b8cbe293823602a8035021c02e2a580ba24d883a02140bb0308087)) (ReplayFast.packedGroup 4 0x380120028006007801a03a8002033803e004817a06694ca005894e05d81da98a8f6a3dd8f5a396aa721f7802201280c62b98b2eaa78119008ce6aa35401b008801a0054023003801200f81120d6800a36280062c6801e383903238c817a066800203380ea4618dd627085ba2c1805a0b682d2042400b002801b0038012006809a0078002033a39664a80eaa96811a0a38022044874a00f40238e5992a05e819aa60803eab88049002c016002800e004801a026801e05e819a05d800203380f603a81120d691364618dd61368e763d58286039992a0e0aa7225c8a1a04687de0318a5212b8882014881e084400b0038012006809a007817a0668002033801625380ea0028ae664a8022012a4720f8811a00a8f6e009402b0a3801688f82ca02b402798a803d008c00e004801a026817a0668002033894e05d826200e891a143400b0038012006809a007817a06680020338016253817602280f603a8b2e89e811a0128a3603c92ba64a800a8ba8f463d9871600f400b28e80f22538896306800a3db8f5e2458b6e234401f001800e004809e00780160038012081817aa96a9828d4819a046811264a99b2)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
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
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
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
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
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
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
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
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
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
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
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
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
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
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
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
  have Z2003:=zu 38 0 [39,34,6] (by decide)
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
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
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
  have Z2382:=m.sepC 46 (by decide)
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
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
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
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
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
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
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
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3218:=zu 62 0 [63,58,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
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
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3548:=zb 23 3 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3560:=zb 24 4 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3604:=zb 29 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3651:=zb 34 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3690:=zb 39 1 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3737:=zb 44 2 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3764:=zb 47 5 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3769:=zb 48 2 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3774:=zb 48 5 (by decide)
  have Z3793:=zb 51 0 (by decide)
  have Z3794:=zb 51 1 (by decide)
  have Z3800:=zb 51 5 (by decide)
  intro h16 h24 h28 h62 h64 h78 h84 h87 h88 h92 h93 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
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
  have good : Claims4 f s32090 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 57 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z824 u78 78),(zp true [11,26,31] [] 0 0 (by decide)),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1775,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1775,Z1775⟩,⟨bk113.2.1.1.2.2.1,(R (R (zp false [5,6,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z163,(zp true [14,35] [16] 1 0 (by decide)),Z163,Z163⟩,⟨Z1103,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),Z1103,Z1103⟩,⟨(R Z1993 u104 104),(zp false [3,9] [40] 1 0 (by decide)),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨bk113.2.2.2.1.2.1,(zp false [6,17,29] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z347 u87 87),(R (R (zp true [47,61] [16] 0 0 (by decide)) u62 62) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1286 93),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨bk107.1.2.1.2.2.1,(zp false [9,51] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 Z3271 64),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,26,62] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u93 Z1517 93),(zp true [21,35,59] [] 0 0 (by decide)),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp false [27,54] [46] 0 1 (by decide)) u28 28) u92 92),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3564,(R (R (zp false [18,27,51] [] 0 0 (by decide)) u28 28) u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z898,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z898,Z898⟩,⟨Z1837,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1837,Z1837⟩,⟨(R Z2678 u84 84),(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u104 104),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u84 84) u126 126),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1138,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1138,Z1138⟩,⟨Z2048,(zp false [3,57] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R Z2994 u126 126),(zp false [6,30,57] [] 0 0 (by decide)),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u24 Z372 24),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1330 u28 28),(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u87 87),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk107.2.1.2.2.1.1,(R (R (zp false [17,27] [46] 0 1 (by decide)) u28 28) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3375,(R (R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z613,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z613,Z613⟩,⟨Z1572,(R (zp true [22,25,35] [] 0 0 (by decide)) u87 87),Z1572,Z1572⟩,⟨bk49.1.1.1.2.2.1,(zp false [33,54] [40] 1 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3651,(R (R (zp false [20,27,57] [] 0 0 (by decide)) u28 28) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [11,31] [32] 0 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z959,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨(R Z1885 u104 104),(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [5,20,53] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z268,(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),Z268,Z268⟩,⟨(R u24 Z1156 24),(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,39] [46] 0 1 (by decide)) u104 104),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.1.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z455,(zp true [7,14,62] [] 0 0 (by decide)),Z455,Z455⟩,⟨(R Z1359 u92 92),(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk45.1.2.1.2.1,(R (zp false [18,39] [40] 1 0 (by decide)) u104 104),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3458,(zp false [17,18,54] [] 0 0 (by decide)),Z3458,Z3458⟩⟩,⟨⟨(R Z693 u16 16),(zp true [11,14,31] [] 0 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1608,(R (R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1608,Z1608⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,6,29] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3708,(R (R (zp false [24,27,57] [] 0 0 (by decide)) u28 28) u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1042,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),Z1042,Z1042⟩,⟨Z1959,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1959,Z1959⟩,⟨(R u120 Z2818 120),(R (zp false [5,30,39] [] 0 0 (by decide)) u104 104),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z298 u78 78),(zp true [31,62] [32] 0 1 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u24 Z1212 24),(zp true [14,25,37] [] 0 0 (by decide)),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [6,39] [46] 0 1 (by decide)) u104 104),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (R (zp false [9,27,53] [] 0 0 (by decide)) u28 28) u92 92),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z509,(zp true [7,21,62] [] 0 0 (by decide)),Z509,Z509⟩,⟨(R u93 Z1495 93),(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk109.2.1.2.1.1,(zp false [24,29] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3517,(R (R (zp false [17,27,54] [] 0 0 (by decide)) u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨Z767,(zp true [11,21,59] [] 0 0 (by decide)),Z767,Z767⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(zp true [25,35,41] [] 0 0 (by decide)),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,18,20] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3762,(R (R (R (zp false [27,39,51] [] 0 0 (by decide)) u28 28) u92 92) u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z828,(zp true [11,31,35] [] 0 0 (by decide)),Z828,Z828⟩,⟨Z1780,(zp true [26,38,59] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,9,20] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z174,(zp true [14,38] [16] 1 0 (by decide)),Z174,Z174⟩,⟨(R u24 Z1107 24),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2006,(zp false [3,18] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨Z2946,(zp false [6,18,30] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R Z351 u87 87),(zp true [47,62] [32] 0 1 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1304,(zp true [14,38,59] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨bk43.2.1.2.1.2.2,(zp false [9,57] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3318,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z3318,Z3318⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [7,31,47] [] 0 0 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1531,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1531,Z1531⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [29,30] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3572,(zp false [18,29,30] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,(zp true [7,37] [32] 0 1 (by decide)),Z35,Z35⟩,⟨Z908,(zp true [11,41,47] [] 0 0 (by decide)),Z908,Z908⟩,⟨Z1849,(zp true [31,37,59] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk49.2.2.1.2.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R Z1142 u88 88),(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2054,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z2054,Z2054⟩,⟨Z2999,(R (R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z384,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z384,Z384⟩,⟨Z1341,(R (R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1341,Z1341⟩,⟨bk107.2.1.2.2.1.2,(zp false [17,51] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3388,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z3388,Z3388⟩⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1580,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1580,Z1580⟩,⟨bk49.1.2.1.1.2.1,(zp false [51,53] [46] 0 1 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3656,(zp false [20,29,51] [] 0 0 (by decide)),Z3656,Z3656⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [11,37] [32] 0 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R (R Z984 u84 84) u87 87),(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1890,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1890,Z1890⟩,⟨(R u120 Z2763 120),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u28 28) u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z272,(zp true [26,37] [32] 0 1 (by decide)),Z272,Z272⟩,⟨Z1160,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z1160,Z1160⟩,⟨Z2177,(zp false [5,54] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨(R u64 Z3063 64),(R (R (zp false [9,20,27] [] 0 0 (by decide)) u28 28) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z475,(R (zp true [7,19,31] [] 0 0 (by decide)) u84 84),Z475,Z475⟩,⟨(R Z1384 u28 28),(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk109.1.2.2.2.2.1,(zp false [18,53] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3464,(R (zp false [17,20,39] [] 0 0 (by decide)) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R Z697 u16 16),(zp true [11,14,59] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1617,(R (R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1617,Z1617⟩,⟨(R u113 Z2521 113),(R (R (zp false [3,9,27] [] 0 0 (by decide)) u28 28) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3715,(zp false [24,51,54] [] 0 0 (by decide)),Z3715,Z3715⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1067 u29 29),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1967,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1967,Z1967⟩,⟨(R u120 Z2867 120),(zp false [5,53,57] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z308,(zp true [35,41] [32] 0 1 (by decide)),Z308,Z308⟩,⟨(R u24 Z1222 24),(zp true [14,26,31] [] 0 0 (by decide)),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨bk107.1.2.2.2.2.1,(zp false [6,54] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3211,(zp false [9,29,54] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u93 Z1499 93),(R (R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [27,29] [40] 1 0 (by decide)) u28 28) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3524,(zp false [17,29,51] [] 0 0 (by decide)),Z3524,Z3524⟩⟩,⟨⟨Z775,(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),Z775,Z775⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [25,38,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,20,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3769,(R (zp false [29,33,39] [] 0 0 (by decide)) u104 104),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(m.conC 6 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,31,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2650 u56 56),(zp false [5,9,53] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z188 u84 84),(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u24 Z1111 24),(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2021,(zp false [3,29] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z2975,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z2975,Z2975⟩⟩,⟨⟨(R u24 Z356 24),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1314,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1314,Z1314⟩,⟨bk43.2.1.2.2.2.1,(R (R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u28 28) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3325,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3325,Z3325⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(zp true [7,35,41] [] 0 0 (by decide)),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1541 u29 29) u62 62),(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1541 u29 29) u62 62),(R (R Z1541 u29 29) u62 62)⟩,⟨Z2474,(zp false [29,51] [40] 1 0 (by decide)),Z2474,Z2474⟩,⟨Z3602,(zp false [18,29,54] [] 0 0 (by decide)),Z3602,Z3602⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z931 u84 84),(zp true [11,47,59] [] 0 0 (by decide)),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1858,(zp true [31,38,59] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.2.1.1.1,(zp false [5,17,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1147 u88 88),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2062,(zp false [5,20] [46] 0 1 (by decide)),Z2062,Z2062⟩,⟨bk107.2.2.2.2.1.1,(zp false [9,17,20] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1351,(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),Z1351,Z1351⟩,⟨Z2294,(zp false [17,54] [46] 0 1 (by decide)),Z2294,Z2294⟩,⟨Z3433,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z3433,Z3433⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1590,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),Z1590,Z1590⟩,⟨bk113.1.1.1.2.2.2,(zp false [53,57] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3675,(zp false [20,33,51] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z992,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u84 84),Z992,Z992⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u120 Z2773 120),(R (R (zp false [5,27,53] [] 0 0 (by decide)) u28 28) u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z285,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),Z285,Z285⟩,⟨Z1166,(zp true [14,21,59] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z2201,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z2201,Z2201⟩,⟨(R Z3099 u128 128),(zp false [9,20,57] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z495,(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),Z495,Z495⟩,⟨(R Z1407 u92 92),(R (R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [20,27] [46] 0 1 (by decide)) u28 28) u92 92),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3489,(R (R (zp false [17,24,27] [] 0 0 (by decide)) u28 28) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u64 Z1629 64),(R (R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.2.1.2.1,(zp false [3,9,53] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3733,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u28 28) u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u93 Z1088 93),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1979,(zp true [47,59,62] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z323,(zp true [37,41] [32] 0 1 (by decide)),Z323,Z323⟩,⟨(R (R u24 Z1226 24) u56 56),(zp true [14,31,35] [] 0 0 (by decide)),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,20] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3237,(R (zp false [9,39,57] [] 0 0 (by decide)) u104 104),Z3237,Z3237⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [7,25,47] [] 0 0 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u93 Z1504 93),(R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk45.2.1.2.1.1,(R (R (zp false [27,33] [40] 1 0 (by decide)) u28 28) u92 92),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3547,(zp false [17,51,54] [] 0 0 (by decide)),Z3547,Z3547⟩⟩,⟨⟨Z810,(zp true [11,25,31] [] 0 0 (by decide)),Z810,Z810⟩,⟨Z1742,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1742,Z1742⟩,⟨Z2575,(R (R (R (zp false [3,27,39] [] 0 0 (by decide)) u28 28) u92 92) u104 104),Z2575,Z2575⟩,⟨Z3794,(zp false [29,51,54] [] 0 0 (by decide)),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 63 2 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,35,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk107.1.1.2.2.1.1,(zp true [31,35,38] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u120 Z2660 120),(R (R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z192 u84 84),(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1128,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1128,Z1128⟩,⟨(R Z2043 u104 104),(zp false [3,53] [40] 1 0 (by decide)),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2987,(R (zp false [6,29,39] [] 0 0 (by decide)) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u24 Z363 24),(zp true [7,11,59] [] 0 0 (by decide)),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1324,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u84 84) u87 87),Z1324,Z1324⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3353,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z596,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z596,Z596⟩,⟨(R u93 Z1547 93),(zp true [21,41,62] [] 0 0 (by decide)),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R (R Z2485 u104 104) u128 128),(zp false [29,54] [46] 0 1 (by decide)),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3632,(zp false [20,24,51] [] 0 0 (by decide)),Z3632,Z3632⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z936,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z936,Z936⟩,⟨Z1873,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1873,Z1873⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [5,20,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z261,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),Z261,Z261⟩,⟨(R u24 Z1152 24),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [5,29] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.2.1.1,(zp false [9,17,30] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [7,14,31] [] 0 0 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨(R Z1355 u92 92),(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk45.2.1.1.1.2.1,(R (R (zp false [18,27] [46] 0 1 (by decide)) u28 28) u92 92),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,⟨Z3439,(R (R (zp false [17,18,27] [] 0 0 (by decide)) u28 28) u92 92),Z3439,Z3439⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(zp true [11,14,21] [] 0 0 (by decide)),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1601 93),(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨bk113.1.1.2.2.1,(zp false [3,5,29] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3684,(R (R (zp false [24,27,30] [] 0 0 (by decide)) u28 28) u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u24 Z1001 24),(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1943,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1943,Z1943⟩,⟨Z2801,(zp false [5,29,51] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R Z294 u78 78),(zp true [31,41] [16] 1 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u24 Z1204 24),(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2205,(R (R (zp false [6,27] [40] 1 0 (by decide)) u28 28) u92 92),Z2205,Z2205⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R (zp false [9,27,29] [] 0 0 (by decide)) u28 28) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z505,(zp true [7,21,35] [] 0 0 (by decide)),Z505,Z505⟩,⟨(R Z1411 u92 92),(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.1.2.2.1.1,(zp false [20,54] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3496,(R (R (zp false [17,27,30] [] 0 0 (by decide)) u28 28) u92 92),Z3496,Z3496⟩⟩,⟨⟨Z753,(zp true [11,21,37] [] 0 0 (by decide)),Z753,Z753⟩,⟨(R (R Z1672 u88 88) u92 92),(zp true [25,31,38] [] 0 0 (by decide)),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3758,(R (R (zp false [27,30,33] [] 0 0 (by decide)) u28 28) u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z159,(zp true [14,25] [16] 1 0 (by decide)),Z159,Z159⟩,⟨(R u24 Z1097 24),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1989,(zp false [3,5] [40] 0 0 (by decide)),Z1989,Z1989⟩,⟨bk49.2.2.2.1.1,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z333,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z333,Z333⟩,⟨(R Z1276 u29 29),(zp true [14,31,59] [] 0 0 (by decide)),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨bk107.2.1.1.1.2.2,(zp false [9,30] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R Z3261 u128 128),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,26,35] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u93 Z1513 93),(R (R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R (zp false [27,51] [46] 0 1 (by decide)) u28 28) u92 92),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3555,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z3555,Z3555⟩⟩,⟨⟨Z820,(zp true [11,25,47] [] 0 0 (by decide)),Z820,Z820⟩,⟨Z1756,(zp true [26,31,37] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,29,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 53 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 2 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z825 u78 78),(zp true [11,26,35] [] 0 0 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1777,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1777,Z1777⟩,⟨bk113.2.1.1.2.1,(zp false [5,6,29] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z164,(zp true [14,35] [32] 0 1 (by decide)),Z164,Z164⟩,⟨Z1104,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1104,Z1104⟩,⟨Z1994,(zp false [3,9] [46] 0 1 (by decide)),Z1994,Z1994⟩,⟨bk113.2.2.2.2.1.2,(zp false [6,17,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z348,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),Z348,Z348⟩,⟨(R u93 Z1287 93),(zp true [14,35,62] [] 0 0 (by decide)),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,53] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 Z3274 64),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,31,35] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u93 Z1518 93),(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [27,57] [40] 1 0 (by decide)) u28 28) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3566,(R (R (zp false [18,27,53] [] 0 0 (by decide)) u28 28) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [7,26] [32] 0 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z904,(zp true [11,38,41] [] 0 0 (by decide)),Z904,Z904⟩,⟨Z1838,(zp true [31,37,38] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨Z2681,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [19,62] [32] 0 1 (by decide)) u84 84),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1139,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1139,Z1139⟩,⟨Z2050,(zp false [5,6] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨(R Z2995 u126 126),(R (zp false [6,39,54] [] 0 0 (by decide)) u104 104),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1333 u28 28),(R (zp true [19,25,35] [] 0 0 (by decide)) u84 84),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk107.2.1.2.1.1,(zp false [17,29] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3378,(R (R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R Z614 u92 92),(zp true [7,47,62] [] 0 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1577,(R (zp true [22,25,59] [] 0 0 (by decide)) u87 87),Z1577,Z1577⟩,⟨bk49.1.1.2.1.2.1,(zp false [33,57] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3652,(zp false [20,29,30] [] 0 0 (by decide)),Z3652,Z3652⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [11,35] [16] 1 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z960,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨(R Z1886 u104 104),(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R Z2757 u56 56),(zp false [5,20,57] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z269,(zp true [25,62] [32] 0 1 (by decide)),Z269,Z269⟩,⟨(R u24 Z1157 24),(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2155,(zp false [5,51] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z3047,(R (R (zp false [9,18,27] [] 0 0 (by decide)) u28 28) u92 92),Z3047,Z3047⟩⟩,⟨⟨Z459,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z459,Z459⟩,⟨Z1360,(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),Z1360,Z1360⟩,⟨bk45.2.1.1.2.2.2,(zp false [18,51] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3460,(R (R (zp false [17,20,27] [] 0 0 (by decide)) u28 28) u92 92),Z3460,Z3460⟩⟩,⟨⟨(R Z694 u16 16),(zp true [11,14,35] [] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1610 93),(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3710,(zp false [24,29,57] [] 0 0 (by decide)),Z3710,Z3710⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R Z1063 u29 29),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1962,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1962,Z1962⟩,⟨(R u120 Z2819 120),(R (zp false [5,33,39] [] 0 0 (by decide)) u104 104),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z299 u78 78),(zp true [35,37] [32] 0 1 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u24 Z1213 24),(zp true [14,25,59] [] 0 0 (by decide)),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨bk43.1.2.1.2.2.1,(zp false [6,51] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (zp false [9,27,54] [] 0 0 (by decide)) u28 28) u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [7,22,25] [] 0 0 (by decide)) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1496 93),(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),(zp false [24,33] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3519,(R (R (zp false [17,27,57] [] 0 0 (by decide)) u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨Z772,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z772,Z772⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [3,18,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3763,(R (R (zp false [27,51,57] [] 0 0 (by decide)) u28 28) u92 92),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z829 u78 78),(zp true [11,31,37] [] 0 0 (by decide)),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1781,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1781,Z1781⟩,⟨Z2626,(R (R (zp false [5,9,27] [] 0 0 (by decide)) u28 28) u92 92),Z2626,Z2626⟩⟩,⟨⟨Z176,(zp true [14,41] [32] 0 1 (by decide)),Z176,Z176⟩,⟨(R u24 Z1108 24),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2017,(zp false [3,20] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨Z2960,(zp false [6,18,54] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨(R Z352 u87 87),(R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1307,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1307,Z1307⟩,⟨bk43.2.1.2.1.2.1,(zp false [9,57] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3321,(R (R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R Z587 u16 16),(zp true [7,31,59] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1533,(zp true [21,37,62] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [29,33] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3575,(zp false [18,29,33] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z926,(zp true [11,41,59] [] 0 0 (by decide)),Z926,Z926⟩,⟨Z1850,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1850,Z1850⟩,⟨bk49.2.2.1.2.1,(zp false [5,17,33] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R Z1143 u88 88),(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2056,(zp false [5,17] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z390,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z390,Z390⟩,⟨Z1342,(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),Z1342,Z1342⟩,⟨bk107.2.1.1.2.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3392,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z3392,Z3392⟩⟩,⟨⟨Z618,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z618,Z618⟩,⟨Z1581,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1581,Z1581⟩,⟨(R u49 Z2505 49),(zp false [51,57] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3671,(zp false [20,29,53] [] 0 0 (by decide)),Z3671,Z3671⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [11,38] [16] 1 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R (R Z985 u84 84) u87 87),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2764 120),(R (R (zp false [5,27,33] [] 0 0 (by decide)) u28 28) u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z273,(zp true [26,41] [32] 0 1 (by decide)),Z273,Z273⟩,⟨Z1161,(R (R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1161,Z1161⟩,⟨Z2178,(zp false [5,57] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨(R Z3076 u28 28),(zp false [9,20,29] [] 0 0 (by decide)),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z478,(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),Z478,Z478⟩,⟨(R Z1385 u28 28),(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk109.1.2.2.2.1,(zp false [18,54] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3465,(zp false [17,20,51] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨Z724,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z724,Z724⟩,⟨(R Z1623 u87 87),(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2522,(zp false [3,9,29] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3716,(zp false [24,51,57] [] 0 0 (by decide)),Z3716,Z3716⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1068 u29 29),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1968,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1968,Z1968⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R (zp false [6,9,27] [] 0 0 (by decide)) u28 28) u92 92),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨Z309,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),Z309,Z309⟩,⟨(R (R u24 Z1223 24) u56 56),(zp true [14,26,35] [] 0 0 (by decide)),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u64 Z3213 64),(zp false [9,29,57] [] 0 0 (by decide)),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u93 Z1500 93),(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨bk45.2.1.2.2.2.2,(R (R (zp false [27,29] [46] 0 1 (by decide)) u28 28) u92 92),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3525,(zp false [17,29,53] [] 0 0 (by decide)),Z3525,Z3525⟩⟩,⟨⟨Z776,(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),Z776,Z776⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.1.1,(zp false [3,20,30] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3773,(zp false [29,33,51] [] 0 0 (by decide)),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 62 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1807,(zp true [26,59,62] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨(R Z2653 u56 56),(zp false [5,9,57] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z189,(zp true [14,62] [32] 0 1 (by decide)),Z189,Z189⟩,⟨Z1115,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1115,Z1115⟩,⟨Z2022,(zp false [3,29] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨Z2976,(R (R (zp false [6,27,30] [] 0 0 (by decide)) u28 28) u92 92),Z2976,Z2976⟩⟩,⟨⟨Z357,(zp true [7,11,14] [] 0 0 (by decide)),Z357,Z357⟩,⟨Z1315,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1315,Z1315⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3327,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z3327,Z3327⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R Z1544 u29 29) u62 62),(zp true [21,41,47] [] 0 0 (by decide)),(R (R Z1544 u29 29) u62 62),(R (R Z1544 u29 29) u62 62)⟩,⟨(R (R Z2482 u104 104) u128 128),(zp false [29,53] [40] 1 0 (by decide)),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3604,(R (zp false [18,39,51] [] 0 0 (by decide)) u104 104),Z3604,Z3604⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zp true [11,14] [16] 1 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z932 u84 84),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1859,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1859,Z1859⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [5,18,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u24 Z1149 24),(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2064,(R (R (zp false [5,27] [40] 1 0 (by decide)) u28 28) u92 92),Z2064,Z2064⟩,⟨bk107.2.2.2.2.1.2,(zp false [9,17,24] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1352,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),Z1352,Z1352⟩,⟨bk45.1.2.2.2.1,(zp false [18,20] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3434,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),Z3434,Z3434⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1591,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),Z1591,Z1591⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,5,6] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3680,(R (zp false [20,39,51] [] 0 0 (by decide)) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z87,(zp true [11,62] [32] 0 1 (by decide)),Z87,Z87⟩,⟨(R u24 Z995 24),(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨bk109.1.1.2.2.2.2,(zp true [37,38,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2776 120),(R (R (zp false [5,27,57] [] 0 0 (by decide)) u28 28) u92 92),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z286,(zp true [26,62] [32] 0 1 (by decide)),Z286,Z286⟩,⟨Z1167,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1167,Z1167⟩,⟨Z2202,(zp false [6,17] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (zp false [9,24,27] [] 0 0 (by decide)) u28 28) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z499,(R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z499,Z499⟩,⟨(R Z1408 u92 92),(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.2.1.1.2.2.2,(zp false [20,29] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3491,(zp false [17,24,29] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u64 (R u24 Z1634 24) 64),(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u64 (R u24 Z1634 24) 64),(R u64 (R u24 Z1634 24) 64)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3735,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u28 28) u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R (zp true [14,19] [16] 1 0 (by decide)) u84 84),Z141,Z141⟩,⟨(R Z1091 u87 87),(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1986,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1986,Z1986⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z328,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),Z328,Z328⟩,⟨(R (R u24 Z1227 24) u56 56),(zp true [14,31,37] [] 0 0 (by decide)),(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [9,27] [40] 1 0 (by decide)) u28 28) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3255,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z3255,Z3255⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,25,59] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u93 Z1505 93),(R (R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨bk109.2.2.1.1.1,(R (R (R (zp false [27,39] [40] 1 0 (by decide)) u28 28) u92 92) u104 104),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3548,(R (R (zp false [18,20,27] [] 0 0 (by decide)) u28 28) u92 92),Z3548,Z3548⟩⟩,⟨⟨Z811,(zp true [11,25,35] [] 0 0 (by decide)),Z811,Z811⟩,⟨Z1749,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1749,Z1749⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [3,27,51] [] 0 0 (by decide)) u28 28) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3800,(zp false [29,53,57] [] 0 0 (by decide)),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [7,11] [32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨bk107.1.1.2.2.2.2,(zp true [31,35,41] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 Z2665 120),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z193 u84 84),(R (zp true [19,41] [16] 1 0 (by decide)) u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1129,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1129,Z1129⟩,⟨(R Z2044 u104 104),(zp false [3,53] [46] 0 1 (by decide)),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2988,(zp false [6,29,51] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨(R u24 Z365 24),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1325,(R (R (zp true [19,22,38] [] 0 0 (by decide)) u84 84) u87 87),Z1325,Z1325⟩,⟨bk43.2.2.1.1.1,(zp false [17,18] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3359,(R (R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z602,(zp true [7,38,59] [] 0 0 (by decide)),Z602,Z602⟩,⟨(R u93 Z1550 93),(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R (R Z2486 u104 104) u128 128),(zp false [29,57] [40] 1 0 (by decide)),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨Z3633,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [11,26] [16] 1 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z941,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),Z941,Z941⟩,⟨Z1879,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1879,Z1879⟩,⟨bk113.2.1.2.2.2.1,(zp false [5,20,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z262,(R (R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u87 87) u126 126),Z262,Z262⟩,⟨(R u24 Z1153 24),(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,33] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.1.2.2.2,(zp false [9,17,33] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,14,47] [] 0 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1356 u92 92),(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk45.1.2.2.1.1,(zp false [18,29] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3451,(zp false [17,18,29] [] 0 0 (by decide)),Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1602 93),(R (R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,5,33] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3688,(R (R (R (zp false [24,27,39] [] 0 0 (by decide)) u28 28) u92 92) u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u24 Z1002 24),(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u84 84),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1950,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1950,Z1950⟩,⟨Z2807,(zp false [5,29,53] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R Z295 u78 78),(zp true [31,47] [32] 0 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u24 Z1206 24),(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2206,(R (R (zp false [6,27] [46] 0 1 (by decide)) u28 28) u92 92),Z2206,Z2206⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (zp false [9,27,30] [] 0 0 (by decide)) u28 28) u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z506 u78 78),(zp true [7,21,38] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1412,(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),Z1412,Z1412⟩,⟨bk109.1.2.1.2.2.1,(zp false [20,57] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3498,(R (R (R (zp false [17,27,39] [] 0 0 (by decide)) u28 28) u92 92) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z755,(zp true [11,21,38] [] 0 0 (by decide)),Z755,Z755⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(zp true [25,31,41] [] 0 0 (by decide)),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,17,20] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3759,(R (R (R (zp false [27,30,39] [] 0 0 (by decide)) u28 28) u92 92) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z160,(zp true [14,26] [16] 1 0 (by decide)),Z160,Z160⟩,⟨(R u24 Z1098 24),(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1990 u104 104),(zp false [3,5] [46] 0 1 (by decide)),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨bk49.2.2.2.2.2.2,(zp false [6,17,18] [] 0 0 (by decide)),bk49.2.2.2.2.2.2,bk49.2.2.2.2.2.2⟩⟩,⟨⟨Z335,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),Z335,Z335⟩,⟨Z1278,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1278,Z1278⟩,⟨bk107.2.1.1.2.1.1,(zp false [9,33] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R Z3262 u128 128),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,26,47] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u93 Z1514 93),(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨Z2382,(R (R (zp false [27,53] [40] 1 0 (by decide)) u28 28) u92 92),Z2382,Z2382⟩,⟨Z3557,(R (R (zp false [18,27,30] [] 0 0 (by decide)) u28 28) u92 92),Z3557,Z3557⟩⟩,⟨⟨Z821,(zp true [11,25,59] [] 0 0 (by decide)),Z821,Z821⟩,⟨Z1768,(zp true [26,31,38] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.2.1.2.2.1,(zp false [3,29,54] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 59 2 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R Z826 u78 78),(zp true [11,26,41] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1778,(zp true [26,37,59] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,6,39] [] 0 0 (by decide)) u104 104),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z165,(zp true [14,37] [16] 1 0 (by decide)),Z165,Z165⟩,⟨Z1105,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨(R Z1995 u104 104),(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [6,18,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z349 u87 87),(R (R (zp true [47,61] [32] 0 0 (by decide)) u62 62) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1293 93),(zp true [14,37,59] [] 0 0 (by decide)),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2241 107),(zp false [9,53] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3283 64),(R (R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z559,(zp true [7,31,37] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1519,(zp true [21,37,41] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (zp false [27,57] [46] 0 1 (by decide)) u28 28) u92 92),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3569,(R (R (zp false [18,27,54] [] 0 0 (by decide)) u28 28) u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zp true [7,31] [32] 0 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z905,(zp true [11,38,59] [] 0 0 (by decide)),Z905,Z905⟩,⟨Z1841,(zp true [31,37,41] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [21,41] [16] 1 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1140,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1140,Z1140⟩,⟨Z2051,(zp false [5,9] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨(R Z2997 u126 126),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z380,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z380,Z380⟩,⟨Z1338,(R (zp true [19,25,38] [] 0 0 (by decide)) u84 84),Z1338,Z1338⟩,⟨bk107.2.1.2.2.2.1,(zp false [17,29] [46] 0 1 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3380,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),Z3380,Z3380⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1578,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1578,Z1578⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [39,54] [40] 1 0 (by decide)) u104 104),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3653,(zp false [20,29,33] [] 0 0 (by decide)),Z3653,Z3653⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [11,35] [32] 0 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z982,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨(R Z1888 u104 104),(zp true [35,38,59] [] 0 0 (by decide)),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R (zp false [5,24,27] [] 0 0 (by decide)) u28 28) u92 92),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z270,(zp true [26,31] [32] 0 1 (by decide)),Z270,Z270⟩,⟨(R u24 Z1158 24),(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2175,(zp false [5,53] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z3052,(zp false [9,18,29] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z471,(R (zp true [7,19,25] [] 0 0 (by decide)) u84 84),Z471,Z471⟩,⟨Z1371,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1371,Z1371⟩,⟨(R u45 Z2312 45),(zp false [18,51] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3462,(zp false [17,20,29] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨(R Z695 u16 16),(zp true [11,14,37] [] 0 0 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1611 93),(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,9,17] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3712,(zp false [24,33,51] [] 0 0 (by decide)),Z3712,Z3712⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1064 u29 29),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1964,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1964,Z1964⟩,⟨(R u120 Z2821 120),(zp false [5,33,53] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z300,(zp true [35,38] [32] 0 1 (by decide)),Z300,Z300⟩,⟨(R u24 Z1215 24),(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨bk43.2.1.1.2.1.2,(zp false [6,53] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (zp false [9,27,57] [] 0 0 (by decide)) u28 28) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1497 93),(R (R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,(R (zp false [24,39] [40] 1 0 (by decide)) u104 104),Z2329,Z2329⟩,⟨Z3521,(zp false [17,29,33] [] 0 0 (by decide)),Z3521,Z3521⟩⟩,⟨⟨Z773,(zp true [11,21,62] [] 0 0 (by decide)),Z773,Z773⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [25,35,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3764,(R (R (zp false [27,53,57] [] 0 0 (by decide)) u28 28) u92 92),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 7 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,31,38] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1782,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1782,Z1782⟩,⟨Z2628,(zp false [5,9,29] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z178,(zp true [14,47] [16] 1 0 (by decide)),Z178,Z178⟩,⟨(R u24 Z1109 24),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2018,(R (R (zp false [3,27] [40] 1 0 (by decide)) u28 28) u92 92),Z2018,Z2018⟩,⟨Z2962,(R (R (zp false [6,20,27] [] 0 0 (by decide)) u28 28) u92 92),Z2962,Z2962⟩⟩,⟨⟨Z353,(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),Z353,Z353⟩,⟨Z1312,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1312,Z1312⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3322,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z3322,Z3322⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1536,(zp true [21,38,41] [] 0 0 (by decide)),Z1536,Z1536⟩,⟨Z2435,(zp false [29,33] [46] 0 1 (by decide)),Z2435,Z2435⟩,⟨Z3578,(R (zp false [18,29,39] [] 0 0 (by decide)) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z927,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z927,Z927⟩,⟨Z1853,(zp true [31,38,41] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.2.1.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [22,25] [32] 0 1 (by decide)) u87 87),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1144 u88 88),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2058,(zp false [5,17] [46] 0 1 (by decide)),Z2058,Z2058⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1343,(R (zp true [19,26,35] [] 0 0 (by decide)) u84 84),Z1343,Z1343⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3399,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z3399,Z3399⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1582,(R (R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1582,Z1582⟩,⟨bk113.1.1.1.2.1,(zp false [53,54] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3672,(zp false [20,29,54] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [11,41] [32] 0 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z988 u87 87),(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2770,(R (R (R (zp false [5,27,39] [] 0 0 (by decide)) u28 28) u92 92) u104 104),Z2770,Z2770⟩⟩,⟨⟨Z276,(zp true [26,47] [32] 0 1 (by decide)),Z276,Z276⟩,⟨Z1163,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z1163,Z1163⟩,⟨Z2197,(zp false [5,57] [46] 0 1 (by decide)),Z2197,Z2197⟩,⟨Z3080,(zp false [9,20,30] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨Z488,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),Z488,Z488⟩,⟨Z1397,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1397,Z1397⟩,⟨bk109.2.1.1.1.1,(zp false [18,54] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3467,(zp false [17,20,53] [] 0 0 (by decide)),Z3467,Z3467⟩⟩,⟨⟨(R Z746 u16 16),(zp true [11,14,62] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1625,(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1625,Z1625⟩,⟨bk49.1.2.2.1.1,(zp false [3,9,30] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3719,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u28 28) u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u93 Z1076 93),(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1975,Z1975⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(zp false [6,9,29] [] 0 0 (by decide)),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z310,(zp true [35,62] [32] 0 1 (by decide)),Z310,Z310⟩,⟨(R (R u24 Z1224 24) u56 56),(zp true [14,26,37] [] 0 0 (by decide)),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,17] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u64 Z3218 64),(R (zp false [9,33,39] [] 0 0 (by decide)) u104 104),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R u93 Z1501 93),(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [27,30] [40] 1 0 (by decide)) u28 28) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3545,(zp false [17,29,54] [] 0 0 (by decide)),Z3545,Z3545⟩⟩,⟨⟨Z808,(R (R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z808,Z808⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3774,(zp false [29,33,53] [] 0 0 (by decide)),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 62 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,35,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2654 u56 56),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (zp true [19,22] [32] 0 1 (by decide)) u84 84) u87 87),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1126,(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),Z1126,Z1126⟩,⟨Z2038,(zp false [3,33] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨Z2982,(R (R (R (zp false [6,27,39] [] 0 0 (by decide)) u28 28) u92 92) u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u24 Z359 24),(zp true [7,11,31] [] 0 0 (by decide)),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1316,(R (R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1316,Z1316⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3328,(R (R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z592,(zp true [7,35,62] [] 0 0 (by decide)),Z592,Z592⟩,⟨(R Z1545 u62 62),(zp true [21,41,59] [] 0 0 (by decide)),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R Z2483 u104 104),(zp false [29,53] [46] 0 1 (by decide)),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3613,(R (zp false [18,39,54] [] 0 0 (by decide)) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [11,14] [32] 0 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z933 u84 84),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1862,(zp true [31,41,47] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.2.1.2.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z244,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),Z244,Z244⟩,⟨(R u24 Z1150 24),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z2067,(R (R (zp false [5,27] [46] 0 1 (by decide)) u28 28) u92 92),Z2067,Z2067⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [9,17,27] [] 0 0 (by decide)) u28 28) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z406,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),Z406,Z406⟩,⟨Z1353,(R (R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1353,Z1353⟩,⟨bk45.2.1.1.1.1,(zp false [18,24] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3436,(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u104 104),Z3436,Z3436⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1592,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z1592,Z1592⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3682,(zp false [20,51,57] [] 0 0 (by decide)),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z88,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z88,Z88⟩,⟨(R u24 Z996 24),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2785 u126 126),(zp false [5,29,33] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z289,(zp true [31,35] [32] 0 1 (by decide)),Z289,Z289⟩,⟨(R u24 Z1202 24),(zp true [14,21,62] [] 0 0 (by decide)),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2203,(zp false [6,18] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [9,24,29] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z500,(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),Z500,Z500⟩,⟨(R Z1409 u92 92),(R (zp true [19,37,38] [] 0 0 (by decide)) u84 84),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.2.1.1.1.2,(zp false [20,33] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3493,(zp false [17,24,57] [] 0 0 (by decide)),Z3493,Z3493⟩⟩,⟨⟨Z750,(R (R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z750,Z750⟩,⟨(R u64 (R u24 Z1640 24) 64),(zp true [25,31,35] [] 0 0 (by decide)),(R u64 (R u24 Z1640 24) 64),(R u64 (R u24 Z1640 24) 64)⟩,⟨bk49.1.2.2.1.2.1,(R (R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3737,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u28 28) u92 92),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z149,(R (zp true [14,19] [32] 0 1 (by decide)) u84 84),Z149,Z149⟩,⟨Z1095,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),Z1095,Z1095⟩,⟨Z1987,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1987,Z1987⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z330,(zp true [37,62] [32] 0 1 (by decide)),Z330,Z330⟩,⟨Z1254,(zp true [14,31,38] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [9,27] [46] 0 1 (by decide)) u28 28) u92 92),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z3258 u128 128),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u93 Z1506 93),(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk109.2.1.2.2.2.2,(R (R (R (zp false [27,39] [46] 0 1 (by decide)) u28 28) u92 92) u104 104),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3550,(zp false [18,20,29] [] 0 0 (by decide)),Z3550,Z3550⟩⟩,⟨⟨Z812,(zp true [11,25,37] [] 0 0 (by decide)),Z812,Z812⟩,⟨Z1754,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1754,Z1754⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 53 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z883,(zp true [11,35,62] [] 0 0 (by decide)),Z883,Z883⟩,⟨bk107.1.1.2.2.2.1,(zp true [31,35,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u120 Z2666 120),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1130,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1130,Z1130⟩,⟨(R Z2046 u104 104),(zp false [3,54] [40] 1 0 (by decide)),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2992,(zp false [6,29,54] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨Z366,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z366,Z366⟩,⟨Z1326,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u87 87),Z1326,Z1326⟩,⟨bk107.2.1.2.1.2.2,(zp false [17,20] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3372,(R (R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z609,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z609,Z609⟩,⟨Z1556,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1556,Z1556⟩,⟨bk49.1.1.1.1.2.2,(zp false [33,53] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3635,(R (R (zp false [20,27,33] [] 0 0 (by decide)) u28 28) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [11,26] [32] 0 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z953,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z953,Z953⟩,⟨Z1883,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1883,Z1883⟩,⟨Z2731,(zp false [5,20,33] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z263,(R (R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u87 87) u126 126),Z263,Z263⟩,⟨(R u24 Z1154 24),(R (R (zp true [14,19,22] [] 0 0 (by decide)) u84 84) u87 87),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,33] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.2.2.2.2,(zp false [9,17,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,14,59] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1357 u92 92),(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk45.1.2.1.2.2.2,(zp false [18,29] [46] 0 1 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3452,(zp false [17,18,33] [] 0 0 (by decide)),Z3452,Z3452⟩⟩,⟨⟨Z688,(zp true [11,14,25] [] 0 0 (by decide)),Z688,Z688⟩,⟨Z1604,(R (zp true [22,37,47] [] 0 0 (by decide)) u87 87),Z1604,Z1604⟩,⟨bk113.1.1.2.1.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3690,(R (R (zp false [24,27,51] [] 0 0 (by decide)) u28 28) u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1005,(R (R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u84 84) u126 126),Z1005,Z1005⟩,⟨Z1955,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1955,Z1955⟩,⟨(R u120 Z2815 120),(zp false [5,29,54] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z296,(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),Z296,Z296⟩,⟨(R u24 Z1207 24),(R (R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,29] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk45.2.2.2.2.2.1,(R (R (zp false [9,27,33] [] 0 0 (by decide)) u28 28) u92 92),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨(R Z507 u78 78),(zp true [7,21,59] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1493 93),(R (R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [24,27] [40] 1 0 (by decide)) u28 28) u92 92),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3500,(R (R (zp false [17,27,51] [] 0 0 (by decide)) u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z756,(zp true [11,21,41] [] 0 0 (by decide)),Z756,Z756⟩,⟨(R (R Z1674 u92 92) u128 128),(zp true [25,31,59] [] 0 0 (by decide)),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [3,17,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3760,(R (R (R (zp false [27,33,39] [] 0 0 (by decide)) u28 28) u92 92) u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z161,(zp true [14,26] [32] 0 1 (by decide)),Z161,Z161⟩,⟨(R u24 Z1099 24),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1991 u104 104),(zp false [3,6] [40] 1 0 (by decide)),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨bk113.2.2.2.1.2.2,(zp false [6,17,20] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z341,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z341,Z341⟩,⟨(R Z1279 u29 29),(zp true [14,31,62] [] 0 0 (by decide)),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨bk107.2.1.1.1.2.1,(zp false [9,33] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3263,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z3263,Z3263⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,26,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u93 Z1515 93),(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [27,53] [46] 0 1 (by decide)) u28 28) u92 92),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3559,(R (R (zp false [18,27,33] [] 0 0 (by decide)) u28 28) u92 92),Z3559,Z3559⟩⟩,⟨⟨Z822,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z822,Z822⟩,⟨Z1769,(zp true [26,31,41] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(m.conC 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 8 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z827 u78 78),(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1779,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1779,Z1779⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,9,17] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z172,(zp true [14,37] [32] 0 1 (by decide)),Z172,Z172⟩,⟨(R u24 Z1106 24),(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2003,(zp false [3,17] [46] 0 1 (by decide)),Z2003,Z2003⟩,⟨Z2942,(zp false [6,18,29] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R Z350 u87 87),(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u93 Z1299 93),(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2242,(zp false [9,54] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨Z565,(zp true [7,31,38] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1530,(zp true [21,37,59] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [29,30] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3570,(R (R (zp false [18,27,57] [] 0 0 (by decide)) u28 28) u92 92),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [7,35] [32] 0 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z906,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z906,Z906⟩,⟨Z1844,(zp true [31,37,47] [] 0 0 (by decide)),Z1844,Z1844⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [5,17,27] [] 0 0 (by decide)) u28 28) u92 92),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [21,41] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1141,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),Z1141,Z1141⟩,⟨Z2053,(zp false [5,9] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨(R Z2998 u126 126),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z381,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z381,Z381⟩,⟨Z1340,(R (zp true [19,25,59] [] 0 0 (by decide)) u84 84),Z1340,Z1340⟩,⟨bk107.2.1.2.2.2.2,(zp false [17,51] [40] 1 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3384,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z616 u92 92),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1579,(R (zp true [22,25,62] [] 0 0 (by decide)) u87 87),Z1579,Z1579⟩,⟨bk49.1.1.2.2.2.1,(R (zp false [39,54] [46] 0 1 (by decide)) u104 104),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,⟨Z3654,(R (zp false [20,29,39] [] 0 0 (by decide)) u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zp true [11,37] [16] 1 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R (R Z983 u84 84) u87 87),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R Z1889 u104 104),(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R (R Z2760 u56 56) u62 62),(zp false [5,24,51] [] 0 0 (by decide)),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z271,(zp true [26,35] [32] 0 1 (by decide)),Z271,Z271⟩,⟨Z1159,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1159,Z1159⟩,⟨Z2176,(zp false [5,54] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨(R u64 Z3053 64),(zp false [9,18,33] [] 0 0 (by decide)),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z472,(R (zp true [7,19,26] [] 0 0 (by decide)) u84 84),Z472,Z472⟩,⟨(R Z1383 u28 28),(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk109.1.2.2.2.2.2,(zp false [18,53] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3463,(zp false [17,20,33] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨Z696,(zp true [11,14,38] [] 0 0 (by decide)),Z696,Z696⟩,⟨(R u93 Z1614 93),(R (R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,9,20] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3713,(R (zp false [24,39,51] [] 0 0 (by decide)) u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1065,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨Z1965,(zp true [41,47,59] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R Z2839 u87 87),(zp false [5,33,54] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z307,(zp true [35,41] [16] 1 0 (by decide)),Z307,Z307⟩,⟨(R u24 Z1218 24),(zp true [14,25,62] [] 0 0 (by decide)),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u43 Z2225 43),(zp false [6,54] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 (R u93 Z3151 93) 109),(zp false [9,29,53] [] 0 0 (by decide)),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z512,(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),Z512,Z512⟩,⟨(R u93 Z1498 93),(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk45.2.2.1.1.2.1,(zp false [24,54] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3522,(R (zp false [17,29,39] [] 0 0 (by decide)) u104 104),Z3522,Z3522⟩⟩,⟨⟨Z774,(R (zp true [11,22,25] [] 0 0 (by decide)) u87 87),Z774,Z774⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.2.2.2.1,(zp false [3,18,30] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3765,(zp false [29,30,54] [] 0 0 (by decide)),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 62 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,31,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1784,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1784,Z1784⟩,⟨Z2648,(zp false [5,9,33] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z185,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),Z185,Z185⟩,⟨(R u24 Z1110 24),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2020,(R (R (zp false [3,27] [46] 0 1 (by decide)) u28 28) u92 92),Z2020,Z2020⟩,⟨(R Z2968 u62 62),(zp false [6,20,29] [] 0 0 (by decide)),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z354,(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),Z354,Z354⟩,⟨Z1313,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1313,Z1313⟩,⟨bk43.2.1.2.1.1,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3324,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z3324,Z3324⟩⟩,⟨⟨(R Z589 u28 28),(zp true [7,31,62] [] 0 0 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1540 u29 29),(zp true [21,38,59] [] 0 0 (by decide)),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R Z2457 u16 16),(R (zp false [29,39] [40] 1 0 (by decide)) u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3601,(zp false [18,29,51] [] 0 0 (by decide)),Z3601,Z3601⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [7,62] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z930 u84 84),(zp true [11,41,62] [] 0 0 (by decide)),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1856,(zp true [31,38,47] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.2.1.1.2.2,(zp false [5,17,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1145 u88 88),(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2060,(zp false [5,18] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1350,(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),Z1350,Z1350⟩,⟨bk107.2.2.1.1.1,(zp false [17,54] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3432,(R (R (zp false [15,30,39] [] 0 0 (by decide)) u16 16) u104 104),Z3432,Z3432⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1589,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1589,Z1589⟩,⟨bk113.1.1.1.2.2.1,(zp false [53,57] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3674,(zp false [20,29,57] [] 0 0 (by decide)),Z3674,Z3674⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u24 Z990 24),(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨bk109.1.1.2.2.1,(zp true [35,59,62] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u120 Z2772 120),(R (R (zp false [5,27,51] [] 0 0 (by decide)) u28 28) u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z277,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),Z277,Z277⟩,⟨Z1164,(zp true [14,21,38] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2200,(zp false [6,9] [40] 1 0 (by decide)),Z2200,Z2200⟩,⟨Z3092,(zp false [9,20,53] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨Z489,(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),Z489,Z489⟩,⟨Z1403,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1403,Z1403⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [20,27] [40] 1 0 (by decide)) u28 28) u92 92),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3488,(zp false [17,20,57] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u24 Z1627 24),(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,9,33] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3724,(R (R (R (zp false [27,29,39] [] 0 0 (by decide)) u28 28) u92 92) u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u93 Z1077 93),(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1976,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1976,Z1976⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(zp false [6,9,57] [] 0 0 (by decide)),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z320,(zp true [37,38] [32] 0 1 (by decide)),Z320,Z320⟩,⟨(R (R u24 Z1225 24) u56 56),(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u24 Z1225 24) u56 56),(R (R u24 Z1225 24) u56 56)⟩,⟨bk107.2.1.1.1.1,(zp false [9,18] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 Z3220 64),(zp false [9,33,57] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,25,31] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u93 Z1503 93),(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp false [27,30] [46] 0 1 (by decide)) u28 28) u92 92),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3546,(zp false [17,29,57] [] 0 0 (by decide)),Z3546,Z3546⟩⟩,⟨⟨Z809,(zp true [11,25,26] [] 0 0 (by decide)),Z809,Z809⟩,⟨Z1731,(zp true [25,41,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [3,27,30] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3793,(R (zp false [29,39,51] [] 0 0 (by decide)) u104 104),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 62 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,35,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk107.1.1.2.2.1.2,(zp true [31,35,37] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u120 Z2659 120),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z191 u84 84),(R (zp true [19,31] [32] 0 1 (by decide)) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1127,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1127,Z1127⟩,⟨Z2041,(zp false [3,51] [46] 0 1 (by decide)),Z2041,Z2041⟩,⟨Z2986,(zp false [6,29,33] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨Z360,(zp true [7,11,41] [] 0 0 (by decide)),Z360,Z360⟩,⟨Z1317,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u87 87),Z1317,Z1317⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3339,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),Z3339,Z3339⟩⟩,⟨⟨Z593,(zp true [7,37,59] [] 0 0 (by decide)),Z593,Z593⟩,⟨(R u93 Z1546 93),(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R Z2484 u128 128),(zp false [29,54] [40] 1 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3620,(R (R (zp false [20,24,27] [] 0 0 (by decide)) u28 28) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [11,19] [32] 0 1 (by decide)) u84 84),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z934,(zp true [11,59,62] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1863,(zp true [31,41,59] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,18,33] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z247,(R (zp true [22,41] [16] 1 0 (by decide)) u87 87),Z247,Z247⟩,⟨(R u24 Z1151 24),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z2072 u56 56),(zp false [5,29] [40] 1 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨bk107.2.2.2.1.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,14,26] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1354 u92 92),(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [18,27] [40] 1 0 (by decide)) u28 28) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3437,(zp false [17,18,20] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1599 93),(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [3,5,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3683,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z3683,Z3683⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z999,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),Z999,Z999⟩,⟨Z1939,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1939,Z1939⟩,⟨Z2787,(R (zp false [5,29,39] [] 0 0 (by decide)) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z292,(zp true [31,37] [32] 0 1 (by decide)),Z292,Z292⟩,⟨(R u24 Z1203 24),(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2204,(zp false [6,20] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨(R Z3102 u92 92),(zp false [9,24,57] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z501,(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),Z501,Z501⟩,⟨(R Z1410 u92 92),(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.1.2.2.2,(zp false [20,51] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3495,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z3495,Z3495⟩⟩,⟨⟨Z752,(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),Z752,Z752⟩,⟨Z1654,(zp true [25,31,37] [] 0 0 (by decide)),Z1654,Z1654⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3756,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u28 28) u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z158,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),Z158,Z158⟩,⟨(R u24 Z1096 24),(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1988,(zp false [29] [40,46] 0 1 (by decide)),Z1988,Z1988⟩,⟨Z2893,(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u104 104),Z2893,Z2893⟩⟩,⟨⟨Z331,(zp true [38,41] [16] 1 0 (by decide)),Z331,Z331⟩,⟨(R Z1275 u29 29),(zp true [14,31,41] [] 0 0 (by decide)),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨bk107.1.2.2.1.1,(zp false [9,29] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z3260 u128 128),(R (R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,26,31] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u93 Z1507 93),(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk109.2.1.2.2.1,(R (R (zp false [27,51] [40] 1 0 (by decide)) u28 28) u92 92),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3553,(R (R (zp false [18,24,27] [] 0 0 (by decide)) u28 28) u92 92),Z3553,Z3553⟩⟩,⟨⟨Z813,(zp true [11,25,38] [] 0 0 (by decide)),Z813,Z813⟩,⟨Z1755,(zp true [26,31,35] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.2.1.1.1.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u104 104),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 53 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [7,19] [32] 0 1 (by decide)) u84 84),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z894,(zp true [11,37,59] [] 0 0 (by decide)),Z894,Z894⟩,⟨Z1833,(zp true [31,35,59] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R u120 Z2671 120),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u84 84) u126 126),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1131,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1131,Z1131⟩,⟨(R Z2047 u104 104),(zp false [3,54] [46] 0 1 (by decide)),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R Z2993 u126 126),(R (zp false [6,30,39] [] 0 0 (by decide)) u104 104),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u24 Z369 24),(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1327,(R (R (R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u84 84) u87 87) u126 126),Z1327,Z1327⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [17,27] [40] 1 0 (by decide)) u28 28) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3373,(R (R (R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u28 28) u92 92) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨bk49.1.1.1.2.1,(zp false [33,53] [46] 0 1 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3641,(R (R (zp false [20,27,53] [] 0 0 (by decide)) u28 28) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [11,31] [16] 1 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z954,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z954,Z954⟩,⟨(R Z1884 u104 104),(zp true [31,59,62] [] 0 0 (by decide)),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2734,(zp false [5,20,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z267,(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),Z267,Z267⟩,⟨(R u24 Z1155 24),(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [5,39] [40] 1 0 (by decide)) u104 104),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.2.2.1,(zp false [9,17,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1358,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),Z1358,Z1358⟩,⟨bk45.1.2.1.2.2.1,(zp false [18,30] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3454,(zp false [17,18,51] [] 0 0 (by decide)),Z3454,Z3454⟩⟩,⟨⟨(R Z692 u16 16),(zp true [11,14,26] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1605,(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),Z1605,Z1605⟩,⟨bk113.1.2.1.1.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3707,(R (R (zp false [24,27,53] [] 0 0 (by decide)) u28 28) u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u24 Z1008 24),(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1956,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1956,Z1956⟩,⟨(R u120 Z2816 120),(zp false [5,29,57] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u24 Z1209 24),(zp true [14,25,31] [] 0 0 (by decide)),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,29] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(R (R (R (zp false [9,27,39] [] 0 0 (by decide)) u28 28) u92 92) u104 104),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1494 93),(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [24,27] [46] 0 1 (by decide)) u28 28) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3501,(R (R (zp false [17,27,53] [] 0 0 (by decide)) u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z758,(zp true [11,21,47] [] 0 0 (by decide)),Z758,Z758⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3761,(R (R (zp false [27,33,51] [] 0 0 (by decide)) u28 28) u92 92),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z162,(zp true [14,31] [16] 1 0 (by decide)),Z162,Z162⟩,⟨Z1100,(R (R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u87 87) u126 126),Z1100,Z1100⟩,⟨(R Z1992 u104 104),(zp false [3,6] [46] 0 1 (by decide)),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨bk113.2.2.2.2.1.1,(R (R (zp false [6,17,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z344,(zp true [41,62] [32] 0 1 (by decide)),Z344,Z344⟩,⟨(R u93 Z1281 93),(zp true [14,35,59] [] 0 0 (by decide)),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [9,39] [40] 1 0 (by decide)) u104 104),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3270 64),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u93 Z1516 93),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp false [27,54] [40] 1 0 (by decide)) u28 28) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3560,(R (R (R (zp false [18,27,39] [] 0 0 (by decide)) u28 28) u92 92) u104 104),Z3560,Z3560⟩⟩,⟨⟨Z823,(zp true [11,25,62] [] 0 0 (by decide)),Z823,Z823⟩,⟨Z1774,(zp true [26,31,47] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(m.conC 9 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
