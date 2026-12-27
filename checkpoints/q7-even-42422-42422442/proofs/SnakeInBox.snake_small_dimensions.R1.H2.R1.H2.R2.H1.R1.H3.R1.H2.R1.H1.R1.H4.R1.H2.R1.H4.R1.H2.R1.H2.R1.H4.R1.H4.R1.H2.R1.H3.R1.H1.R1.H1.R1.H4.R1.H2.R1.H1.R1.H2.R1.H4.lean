import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s29612 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 819747494782369820) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 9298023806540972556346) (lf 8523341883) (lf 8523341883)) (node (lf 6510321693) (lf 1099008065611399276) (lf 6510321693) (lf 6510321693))) (node (node (lf 11342520455) (lf 3391835) (lf 11342520455) (lf 11342520455)) (node (lf 1053944578863022218) (lf 17046683676) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8486430125394151096454) (lf 950349690455752712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 8707628891700623392780) (lf 15906709733) (lf 15906709733))) (node (node (lf 927828394254614662) (lf 123158389325852) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106114751766673) (lf 9371756729744811786280) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132620) (lf 1044951121556996110) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 855780696961564720) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237127) (lf 1144037463741677664) (lf 1237127) (lf 1237127)) (node (lf 12282405033) (lf 6863008549512073887796) (lf 12282405033) (lf 12282405033)) (node (lf 729111) (lf 950363986120392742) (lf 729111) (lf 729111)) (node (lf 16980599027) (lf 8707746005082144538672) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1335443) (lf 3326247) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 954857684640038940) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9371810785588751548574) (lf 9372080998813587701818) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 778319) (lf 936836692550746120) (lf 778319) (lf 778319))) (node (node (lf 9597722763) (lf 3244397) (lf 9597722763) (lf 9597722763)) (node (lf 7315234829) (lf 94568603549726) (lf 7315234829) (lf 7315234829)) (node (lf 128106595131529) (lf 1062972116733624328) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 1098966279539032078) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316511015053) (lf 918828892922937388) (lf 97316511015053) (lf 97316511015053)) (node (lf 102816485367955) (lf 9297996775047603634216) (lf 102816485367955) (lf 102816485367955)) (node (lf 8191291231262545068174) (lf 1044951121959649300) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679219) (lf 1062957274937262148) (lf 7852679219) (lf 7852679219))) (node (node (lf 1777801) (lf 6641539514444890226704) (lf 1777801) (lf 1777801)) (node (lf 105015911211163) (lf 105565196386356) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826967) (lf 1004410480452206634) (lf 1826967) (lf 1826967)) (lf 16980549853))) (node (node (node (lf 11074084997) (lf 3309885) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 12214255644) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953460897) (lf 7822338331533634011208) (lf 12953460897) (lf 12953460897)) (node (lf 8302034753247350751392) (lf 7674647250169005228040) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 81000834017453136196747268) (lf 3473785) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1062946280693858444) (lf 102265185058846) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893197963) (lf 1004399483322499084) (lf 13893197963) (lf 13893197963)) (node (lf 128108541542600) (lf 6567779561946705330196) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7674566190327676371080) (lf 13087719478) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64324987412501) (lf 9371873823335123632168) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085573325) (lf 127557510103144) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104664576213) (lf 7010555471708161441828) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1302559) (lf 94567664025616) (lf 1302559) (lf 1302559)) (node (lf 8389091381) (lf 8264979114614571089974) (lf 8389091381) (lf 8389091381)) (node (lf 1843417) (lf 1004417077924724784) (lf 1843417) (lf 1843417)) (lf 17114833121))) (node (node (node (lf 10134610055) (lf 3457353) (lf 10134610055) (lf 10134610055)) (node (lf 11342749833) (lf 1144019866924613660) (lf 11342749833) (lf 11342749833)) (node (lf 117111747289221) (lf 123159127523406) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 855771899526365196) (lf 1990891) (lf 1990891))) (node (node (lf 2080514063) (lf 107212047613968) (lf 2080514063) (lf 2080514063)) (node (lf 7449436175) (lf 9298113863140357341214) (lf 7449436175) (lf 7449436175)) (node (lf 114912724082885) (lf 116009215311886) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 1062939682751217700) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981046450943836164) (lf 1144021520621748288) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638307680295) (lf 7084369473998944649260) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728707) (lf 950367284521107492) (lf 1728707) (lf 1728707)) (node (lf 16577880247) (lf 9002803832771928522790) (lf 16577880247) (lf 16577880247))) (node (node (lf 12953329823) (lf 123154966773776) (lf 12953329823) (lf 12953329823)) (node (lf 11658900732827557789724) (lf 9371873831031705026614) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 2056413) (lf 1044951124778221630) (lf 2056413) (lf 2056413)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 1106053) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 918826688060915740) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216672799) (lf 109963645616186) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369933) (lf 720652915320127496) (lf 8389369933) (lf 8389369933))) (node (node (lf 92918464454789) (lf 3440993) (lf 92918464454789) (lf 92918464454789)) (node (lf 3020251173) (lf 7084306415907579953182) (lf 3020251173) (lf 3020251173)) (node (lf 44535120437257) (lf 950352988990685192) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 7674638245168773726220) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361898509) (lf 138551552344092) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318323159184) (lf 7600878305864728363048) (lf 97318323159184) (lf 97318323159184)) (node (lf 100949364644900102929465414) (lf 1071979316391034894) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 1098975076840013872) (lf 1957999) (lf 1957999))) (node (node (lf 12282224791) (lf 17046986878) (lf 12282224791) (lf 12282224791)) (node (lf 1499305) (lf 100067638165556) (lf 1499305) (lf 1499305)) (node (lf 974871) (lf 1044951123167608870) (lf 974871) (lf 974871)) (node (lf 17114816747) (lf 9003074054247129382960) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 872488965) (lf 3162419) (lf 872488965) (lf 872488965)) (node (lf 100616656707719) (lf 864790088797028380) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581121) (lf 7822338327135587500096) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 6493992579054663139336) (lf 1827023) (lf 1827023))) (node (node (lf 10403045515) (lf 3285391) (lf 10403045515) (lf 10403045515)) (node (lf 95119232770189) (lf 7600869293167915466782) (lf 95119232770189) (lf 95119232770189)) (node (lf 7969930299079227113608) (lf 1004380791624548364) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577847527) (lf 8707655914397899292686) (lf 16577847527) (lf 16577847527))) (node (node (lf 97317584773263) (lf 954870335466537012) (lf 97317584773263) (lf 97317584773263)) (node (lf 133603213598867) (lf 9298023796645367906344) (lf 133603213598867) (lf 133603213598867)) (node (lf 1712209) (lf 1098994317488193556) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 1099008062188847212) (lf 16846332147) (lf 16846332147))) (node (node (lf 3959660571) (lf 6641584550441164013584) (lf 3959660571) (lf 3959660571)) (node (lf 855786745484361882) (lf 8265060178308352278580) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076798002143725928598) (lf 1062965521945559082) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2089087))) (node (node (node (lf 13221601413) (lf 3440961) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128457) (lf 918836583665713180) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630403) (lf 123158724870216) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 8707800026287440527368) (lf 942187) (lf 942187))) (node (node (lf 112711552835723) (lf 3416479) (lf 112711552835723) (lf 112711552835723)) (node (lf 7449485355) (lf 7822284265248361283614) (lf 7449485355) (lf 7449485355)) (node (lf 59928820162635) (lf 950367282910494732) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108407095464) (lf 6494019607249497178132) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 7674638256168252833928) (lf 878307492936286266) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170917) (lf 123156577386536) (lf 12148170917) (lf 12148170917)) (node (lf 123709085573265) (lf 130856044986478) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104664330421) (lf 8707655926492527198244) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960982613777367054) (lf 100065222246416) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362510381) (lf 7379562420672666271798) (lf 4362510381) (lf 4362510381)) (node (lf 1007709) (lf 1062972119417978928) (lf 1007709) (lf 1007709)) (lf 17047716064))) (node (node (node (lf 13356032135) (lf 3359055) (lf 13356032135) (lf 13356032135)) (node (lf 15637815465) (lf 1144024264971190300) (lf 15637815465) (lf 15637815465)) (node (lf 8412634141899923931268) (lf 9298167936022699835476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 1098966279404814348) (lf 1990819) (lf 1990819))) (node (node (lf 87420906365067) (lf 13087408144) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450033) (lf 138549069316126) (lf 1450033) (lf 1450033)) (node (lf 130305886871693) (lf 950350790370050062) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429720636300764741676) (lf 855775199403425830) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10182981059645553156100) (lf 1144024269602144328) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 11437512780695877238806) (lf 7822257251347178405932) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 64327135043605) (lf 1062965521542905892) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050111280365750) (lf 9003056034351061729318) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 15100813457) (lf 756691601501437980) (lf 15100813457) (lf 15100813457)) (node (lf 35738356244511) (lf 9371900852629469298742) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826971) (lf 950373883738456132) (lf 1826971) (lf 1826971)) (lf 3178765)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 95119098552453) (lf 11274616860) (lf 95119098552453) (lf 95119098552453)) (node (lf 140200686117051) (lf 113262180548666) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305037) (lf 720654014831771656) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490069641) (lf 3539297) (lf 13490069641) (lf 13490069641)) (node (lf 3288703013) (lf 8264898036627138740254) (lf 3288703013) (lf 3288703013)) (node (lf 99135754527523827993837576) (lf 950357387037261832) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443547813) (lf 8707745985290935238668) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175837705) (lf 10603749406) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 9297978760649094119464) (lf 1466419) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 1004392886789505044) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773452495) (lf 1098976176351641650) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1319063) (lf 756683904920027152) (lf 1319063) (lf 1319063)) (node (lf 1581225) (lf 7527109350565335220276) (lf 1581225) (lf 1581225)) (node (lf 1777863) (lf 1071979318001647654) (lf 1777863) (lf 1777863)) (node (lf 9372081034555501134010) (lf 8781587032269226901566) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 1409392645) (lf 3326259) (lf 1409392645) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 12080021532) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575585) (lf 113262583201856) (lf 12953575585) (lf 12953575585)) (node (lf 12986944728738600517712) (lf 7674593206973476683784) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624500363) (lf 3228021) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577765) (lf 6863008537417445982238) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443753096) (lf 122606285062156) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 765699907515662356) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697043081) (lf 1135014320561684532) (lf 114908697043081) (lf 114908697043081)) (node (lf 8929061900174174208146) (lf 9298059825442386935848) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750412361) (lf 122606687879206) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 7674593222366639472676) (lf 2007157) (lf 2007157))) (node (node (lf 10671579283) (lf 8264898028930557345808) (lf 10671579283) (lf 10671579283)) (node (lf 1126002723126591642) (lf 9298113875234985246772) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 729173) (lf 1098994318964588586) (lf 729173) (lf 729173)) (lf 14093884494345342271550))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 12482723868) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681079912863791333380) (lf 8265096220299510841420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 6493893502061884063756) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835717) (lf 3408255) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259855) (lf 7822338308443889827870) (lf 4228259855) (lf 4228259855)) (node (lf 59928820162573) (lf 1044957718492545036) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 9002812830075578630164) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403094675) (lf 918841539252813888) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573477) (lf 139649252048936) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085524113) (lf 1004393987374891044) (lf 123709085524113) (lf 123709085524113)) (node (lf 1103514964915290292) (lf 8560226089090658467876) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 105014166282383) (lf 7379562399781945344016) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389140525) (lf 8265006136212335362102) (lf 8389140525) (lf 8389140525)) (node (lf 679963) (lf 950367285460631602) (lf 679963) (lf 679963)) (lf 17047486656))) (node (node (node (lf 9740061023700435124228) (lf 3375445) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3959791659) (lf 1144026463994478620) (lf 3959791659) (lf 3959791659)) (node (lf 5302198343) (lf 139654889193596) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 8560027917512914272268) (lf 7852597349) (lf 7852597349))) (node (node (lf 113810124972175) (lf 107214463729692) (lf 113810124972175) (lf 113810124972175)) (node (lf 4362477585) (lf 6715425583125804515368) (lf 4362477585) (lf 4362477585)) (node (lf 121510062301325) (lf 950356287928270862) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127639725) (lf 801734202898137130) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295408773) (lf 1144026468625399884) (lf 14295408773) (lf 14295408773)) (node (lf 16577388723) (lf 9371810775139363586092) (lf 16577388723) (lf 16577388723)) (node (lf 134704470204565) (lf 1098994318561935396) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693418338862825560) (lf 7674638261661448142890) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 303139) (lf 864777994168942620) (lf 303139) (lf 303139)) (node (lf 69823350956087) (lf 138550679928886) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056395) (lf 1071972722945146948) (lf 2056395) (lf 2056395)) (lf 3326221)))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 819749693805658140) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551866527) (lf 123157785346106) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980353229) (lf 738678308946083848) (lf 16980353229) (lf 16980353229))) (node (node (lf 1138699) (lf 3211625) (lf 1138699) (lf 1138699)) (node (lf 59926672416781) (lf 6641602572536254922782) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035271) (lf 950373879711924232) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 765699907113009166) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035389090457605750796) (lf 864783498371137576) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 92487031301390908245950482) (lf 7600896320263237877800) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405532717255) (lf 950356288330924052) (lf 131405532717255) (lf 131405532717255)) (node (lf 139654017663182) (lf 1062953976402378814) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 1220745) (lf 927820693310242832) (lf 1220745) (lf 1220745)) (node (lf 4228341803) (lf 7527136372163099492404) (lf 4228341803) (lf 4228341803)) (node (lf 2023635) (lf 950357389318963242) (lf 2023635) (lf 2023635)) (lf 14020088513050675347548))) (node (node (node (lf 4630683653) (lf 3522871) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 918834384642424860) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575585) (lf 9371900858127027437632) (lf 12953575585) (lf 12953575585)) (node (lf 15101304993) (lf 7674611221371986198536) (lf 15101304993) (lf 15101304993))) (node (node (lf 42334217707533) (lf 3375481) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062946280693907620) (lf 9297978755151535980574) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893214411) (lf 1004393985764278284) (lf 13893214411) (lf 13893214411)) (node (lf 7047028777) (lf 1044923084413141012) (lf 7047028777) (lf 7047028777))) (node (node (lf 114909770817673) (lf 900827140072210486) (lf 114909770817673) (lf 114909770817673)) (node (lf 3557187605) (lf 9371864816135868874792) (lf 3557187605) (lf 3557187605)) (node (lf 44535388905489) (lf 122607358967856) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852564565) (lf 7674611236765148987428) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550627467) (lf 6641602564839673528336) (lf 12550627467) (lf 12550627467)) (node (lf 4362559517) (lf 139650057355316) (lf 4362559517) (lf 4362559517)) (node (lf 15101272277) (lf 950363986791481392) (lf 15101272277) (lf 15101272277)) (lf 17114783983))) (node (node (node (lf 4764852231) (lf 3293509) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402121) (lf 918839882200645660) (lf 128104447402121) (lf 128104447402121)) (node (lf 125907840344261) (lf 138552156323916) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 738678309214519308) (lf 1925351) (lf 1925351))) (node (node (lf 918828891648401546) (lf 3539327) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 2886000655) (lf 113260301500446) (lf 2886000655) (lf 2886000655)) (node (lf 100344827885064449117683724) (lf 1071979316256817164) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943819) (lf 801730904363253796) (lf 16040943819) (lf 16040943819))) (node (node (lf 7748434236364146507923) (lf 12885426211) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443154581) (lf 8264952087519248678956) (lf 16443154581) (lf 16443154581)) (node (lf 1008921229322158224) (lf 1004399484933111844) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1040503) (lf 7010528451209908797478) (lf 1040503) (lf 1040503))) (node (node (lf 8191210140627843104910) (lf 9298023783451228373008) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8389042205) (lf 7822338321638029361206) (lf 8389042205) (lf 8389042205)) (node (lf 104576584825608356753915930) (lf 1071972721737187378) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227907))) (node (node (node (lf 9740205152083120300036) (lf 3408215) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 837764100167843978) (lf 1135023662652096540) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13490512007) (lf 950337595827666952) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 7010528436916257636364) (lf 7315693605) (lf 7315693605))) (node (node (lf 7600770206283894702214) (lf 107215269134364) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416572945) (lf 7822230227550390878248) (lf 35737416572945) (lf 35737416572945)) (node (lf 130306960629901) (lf 1004407180038225934) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307497500845) (lf 1044928582776586282) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 1135023667417153620) (lf 1237015) (lf 1237015)) (node (lf 16577388711) (lf 123156845821996) (lf 16577388711) (lf 16577388711)) (node (lf 9002984002601856041108) (lf 950356289538883622) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523849851) (lf 9003074050948594499626) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351843) (lf 954849988058529820) (lf 1351843) (lf 1351843)) (node (lf 4228341815) (lf 7600923351756606799930) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 1062977070374420584) (lf 1810525) (lf 1810525)) (lf 3178773))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 837761893560287260) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216705567) (lf 9371810782835944980538) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820749) (lf 1099008066416705644) (lf 6241820749) (lf 6241820749))) (node (node (lf 13490004103) (lf 3318163) (lf 13490004103) (lf 13490004103)) (node (lf 1417261) (lf 6641584558137745408030) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 1004392885984198664) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 6567833600744187363340) (lf 16443580645) (lf 16443580645))) (node (node (lf 1187857) (lf 1335324) (lf 1187857) (lf 1187857)) (node (lf 106114751733905) (lf 6863008542915004121128) (lf 106114751733905) (lf 106114751733905)) (node (lf 8707854107422429315212) (lf 1062965520066510862) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930401964) (lf 1044931881311469616) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1499287) (lf 16912449571) (lf 1499287) (lf 1499287)) (node (lf 1499317) (lf 7084369478396991160372) (lf 1499317) (lf 1499317)) (node (lf 679959) (lf 1004407181648838694) (lf 679959) (lf 679959)) (node (lf 16980599019) (lf 8707800048277673082928) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 11543085084) (lf 1368103) (lf 1368103)) (node (lf 1144019871287689374) (lf 7527172407557188288576) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1040479) (lf 1044923083607834632) (lf 1040479) (lf 1040479))) (node (node (lf 10403029131) (lf 3260781) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292645) (lf 9371720695450234617886) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668971721) (lf 1071972718918615048) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577798375) (lf 6493992582353198022670) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697059469) (lf 13087637548) (lf 114908697059469) (lf 114908697059469)) (node (lf 133603213615283) (lf 9371783751342576058408) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092566125297806) (lf 1062965520469164052) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986896947) (lf 1044949473497514064) (lf 7986896947) (lf 7986896947))) (node (node (lf 972865490509791368) (lf 7084261372214724771856) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 138001528610987) (lf 9298023803242437673012) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023623) (lf 950373881993625642) (lf 2023623) (lf 2023623)) (lf 16980484317))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 1135007169977434140) (lf 26940786647049) (lf 26940786647049)) (node (lf 1597507) (lf 112163608428616) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 7674701293364533772296) (lf 876645) (lf 876645))) (node (node (lf 81000834017453136398098436) (lf 3506553) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3288686631) (lf 9371783745845017919518) (lf 3288686631) (lf 3288686631)) (node (lf 15772246155) (lf 1004400582834143244) (lf 15772246155) (lf 15772246155)) (node (lf 128108541542568) (lf 7010501419716539875348) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7674638247921714299016) (lf 1135014320695902262) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3557072917) (lf 116559507521576) (lf 3557072917) (lf 3557072917)) (node (lf 114912858316945) (lf 127558315409512) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104664576181) (lf 7231916400593078714404) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960965571011592206) (lf 6715425569931664982032) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3959791645) (lf 102266795671606) (lf 3959791645) (lf 3959791645)) (node (lf 1777865) (lf 1044951123838697520) (lf 1777865) (lf 1777865)) (lf 17114833089))) (node (node (node (lf 11208351879) (lf 3375437) (lf 11208351879) (lf 11208351879)) (node (lf 15637749925) (lf 954873077803057180) (lf 15637749925) (lf 15637749925)) (node (lf 125908377182341) (lf 138552290541646) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925315) (lf 882793497290637324) (lf 1925315) (lf 1925315))) (node (node (lf 43432789811215) (lf 878301992559493136) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449600039) (lf 123155906297886) (lf 7449600039) (lf 7449600039)) (node (lf 130306155323595) (lf 122606285078542) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 1098968479770247204) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645553156114) (lf 1008916280780783688) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 11437260579116744491030) (lf 8264961094718503436332) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1990867) (lf 1004417077119418404) (lf 1990867) (lf 1990867)) (node (lf 17114783975) (lf 7010564480006927826982) (lf 17114783975) (lf 17114783975))) (node (node (lf 15100813471) (lf 138548129792016) (lf 15100813471) (lf 15100813471)) (node (lf 11658900736126092673052) (lf 8265096208204882935862) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1810587) (lf 1044957721847988286) (lf 1810587) (lf 1810587)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3473695) (lf 1138821) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 927833887449874460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341855) (lf 7822338323837052616762) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 6272523563778688778248) (lf 6241755165) (lf 6241755165))) (node (node (lf 11342520453) (lf 3473761) (lf 11342520453) (lf 11342520453)) (node (lf 3020251149) (lf 7527028273677414498334) (lf 3020251149) (lf 3020251149)) (node (lf 57729259970569) (lf 1004396184519131144) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 8560081960708442816524) (lf 15906676933) (lf 15906676933))) (node (node (lf 26939175854089) (lf 139651063988252) (lf 26939175854089) (lf 26939175854089)) (node (lf 105564995944592) (lf 7822239234749645635624) (lf 105564995944592) (lf 105564995944592)) (node (lf 100948774286038799349235726) (lf 1098994317085540366) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523735143) (lf 855781796473192498) (lf 8523735143) (lf 8523735143))) (node (node (lf 12282159239) (lf 17047249022) (lf 12282159239) (lf 12282159239)) (node (lf 12953493673) (lf 9297978767246163886132) (lf 12953493673) (lf 12953493673)) (node (lf 103367511432038938879508502) (lf 1044957720237375526) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816699) (lf 7674728344649111994430) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1409359877) (lf 3227955) (lf 1409359877) (lf 1409359877)) (node (lf 819747502366670982) (lf 918833285130780700) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4362592305) (lf 112163071557696) (lf 4362592305) (lf 4362592305)) (node (lf 2089183) (lf 7674584199774221926408) (lf 2089183) (lf 2089183))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125925) (lf 8264952079822667284510) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560226109437932765320) (lf 950340894631034892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 8781587005880947834894) (lf 16040911047) (lf 16040911047))) (node (node (lf 114909770817679) (lf 1008913530995081268) (lf 114909770817679) (lf 114909770817679)) (node (lf 6863008549520194945170) (lf 9371810772940340330536) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523156041) (lf 116009483894820) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662515) (lf 1099009161700474990) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080595987) (lf 6715371526736136437776) (lf 2080595987) (lf 2080595987)) (node (lf 1126004372998078634) (lf 112162266251316) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777753) (lf 1062972119015325738) (lf 1777753) (lf 1777753)) (lf 14093884496544902529118))) (node (node (node (lf 11074183301) (lf 3473729) (lf 11074183301) (lf 11074183301)) (node (lf 97318121824421) (lf 927843783054671900) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663171) (lf 138551887888456) (lf 1663171) (lf 1663171)) (node (lf 942147) (lf 8781587002582412951560) (lf 942147) (lf 942147))) (node (node (lf 95117487743109) (lf 3506557) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228259879) (lf 105563719991326) (lf 4228259879) (lf 4228259879)) (node (lf 59928820162629) (lf 1004410478438940684) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 8707628896098669903892) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 12483584058) (lf 1204243) (lf 1204243)) (node (lf 12148170901) (lf 9298167911833444024360) (lf 12148170901) (lf 12148170901)) (node (lf 123709085556937) (lf 130856850292846) (lf 123709085556937) (lf 123709085556937)) (node (lf 1135041812513980628) (lf 9002803831672416895012) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 86441664369572064459407374) (lf 9297978747454954586128) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362510365) (lf 7527136373262611120182) (lf 4362510365) (lf 4362510365)) (node (lf 761883) (lf 1071979318672736304) (lf 761883) (lf 761883)) (lf 17047716032))) (node (node (node (lf 7305658333200028598407) (lf 3440975) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637749897) (lf 954875276826345500) (lf 15637749897) (lf 15637749897)) (node (lf 8412670170696942895236) (lf 9371954912317672259668) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 6272631652368769122316) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113809185431691) (lf 1144021517400522768) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288702993) (lf 139648580960286) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323589) (lf 1004393985898496014) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824868412175078228012) (lf 1062940782262845478) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12147925139) (lf 954875284275494988) (lf 12147925139) (lf 12147925139)) (node (lf 11437512784544503480342) (lf 102266124582956) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726248130400632900) (lf 1062972118612672548) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693418338862825560) (lf 6567833617236861780010) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 15101075617) (lf 774706000279355420) (lf 15101075617) (lf 15101075617)) (node (lf 69823350956091) (lf 123157516910646) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728715) (lf 1044951125180874820) (lf 1728715) (lf 1728715)) (lf 3244301)))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 1138823) (lf 1138823)) (node (lf 125906229469349) (lf 1134999473395925020) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200686117023) (lf 8265096210403906191418) (lf 140200686117023) (lf 140200686117023)) (node (lf 16980386013) (lf 6493893499862860808200) (lf 16980386013) (lf 16980386013))) (node (node (lf 110512261177481) (lf 3162467) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055082509) (lf 92369580261406) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485877768) (lf 950363984107126792) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 8707800028486463782924) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361882121) (lf 13087522846) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439284441139) (lf 9371765736944066543656) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300559) (lf 950350790772703252) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144045712696983758) (lf 882809991307231294) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1237129) (lf 774698303697944592) (lf 1237129) (lf 1237129)) (node (lf 105565331554472) (lf 8264979113515059462196) (lf 105565331554472) (lf 105565331554472)) (node (lf 2023641) (lf 1098994318696153126) (lf 2023641) (lf 2023641)) (node (lf 2072701) (lf 9003056047545201262654) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 1135006070465789980) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1581247) (lf 8265096213702441074752) (lf 1581247) (lf 1581247)) (node (lf 1585320401457348696) (lf 8560036922513145774088) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1155085) (lf 3277173) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 7084369466302363254814) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 950349690724188172) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 792721505279934484) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97317584773261) (lf 1144021519816441908) (lf 97317584773261) (lf 97317584773261)) (node (lf 8929061901273685835922) (lf 7822338313941447966760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523123217) (lf 116009886548010) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679253) (lf 8560036937906308562980) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671579275) (lf 92368640737296) (lf 10671579275) (lf 10671579275)) (node (lf 9224227823600260169882) (lf 123157382692916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288969) (lf 1099000916034355242) (lf 6510288969) (lf 6510288969)) (lf 115457101795695841518534718))) (node (node (node (lf 1006706695) (lf 3178821) (lf 1006706695) (lf 1006706695)) (node (lf 11879653543) (lf 1135009369000722460) (lf 11879653543) (lf 11879653543)) (node (lf 97926681115941660810297348) (lf 116561923440716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 7674485122781442850828) (lf 1990885) (lf 1990885))) (node (node (lf 774698310208405636) (lf 3441023) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449600049) (lf 8265060166213724373022) (lf 7449600049) (lf 7449600049)) (node (lf 59928551661581) (lf 1062965519932293132) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 747687708834709540) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 954870336271843392) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 9372080988917983051816) (lf 134702322573461) (lf 134702322573461)) (node (lf 1008921229322191048) (lf 950352990869733412) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9298262528114529304756) (lf 8707800041680603316260) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 105014032031887) (lf 7527136352371890192400) (lf 105014032031887) (lf 105014032031887)) (node (lf 8389140509) (lf 105565330604086) (lf 8389140509) (lf 8389140509)) (node (lf 1007691) (lf 950373882530496562) (lf 1007691) (lf 1007691)) (lf 16913268928))) (node (node (node (lf 79791760605864921497911300) (lf 3391829) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532266470469812234) (lf 13825064988) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6912811079) (lf 122605076635662) (lf 6912811079) (lf 6912811079)) (node (lf 7047258149) (lf 8707601870102859120652) (lf 7047258149) (lf 7047258149))) (node (node (lf 113810124955787) (lf 107214597963804) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416605737) (lf 6862999535715749363752) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306155323533) (lf 1004399483456716814) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 855777398426681386) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14295670933) (lf 13826023502) (lf 14295670933) (lf 14295670933)) (node (lf 12819292327) (lf 7822320301741961707564) (lf 12819292327) (lf 12819292327)) (node (lf 9003002018649834406084) (lf 1099000915631702052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 206716105719896) (lf 8560081977201117233194) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 319523) (lf 900806791724777500) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 139650191573046) (lf 4362592287) (lf 4362592287)) (node (lf 1663131) (lf 1098994320709419076) (lf 1663131) (lf 1663131)) (lf 3375377)))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 1204363) (lf 1204363)) (node (lf 8412526040113757855906) (lf 837764092583575580) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140200551833759) (lf 9298167921729048674362) (lf 140200551833759) (lf 140200551833759)) (node (lf 1135030266232471756) (lf 765699906710355976) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 1006739467) (lf 3342697) (lf 1006739467) (lf 1006739467)) (node (lf 3020201997) (lf 6715389548831227346974) (lf 3020201997) (lf 3020201997)) (node (lf 114912455614601) (lf 1044951121154342920) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274567) (lf 792721504877281294) (lf 7047274567) (lf 7047274567))) (node (node (lf 10035389090457605750792) (lf 11275624488) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 92487031319405306755432466) (lf 7822257249148155150376) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 113813078204559) (lf 950357387842568212) (lf 113813078204559) (lf 113813078204559)) (node (lf 139654017630414) (lf 1071961175657136190) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1777813) (lf 9663905808) (lf 1777813) (lf 1777813)) (node (lf 3959840811) (lf 7600923348458071916596) (lf 3959840811) (lf 3959840811)) (node (lf 1728663) (lf 950363986388828202) (lf 1728663) (lf 1728663)) (lf 16980599029))) (node (node (node (lf 4630814725) (lf 3178813) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 927841584031383580) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953460897) (lf 123158187999296) (lf 12953460897) (lf 12953460897)) (node (lf 15101272273) (lf 7674638242969750470664) (lf 15101272273) (lf 15101272273))) (node (node (lf 42334217805837) (lf 3408249) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 9371765731446508404766) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 950352989259120652) (lf 15772262603) (lf 15772262603)) (node (lf 13282128667113555558440) (lf 1062937482922655764) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114910844559497) (lf 918841538581725238) (lf 114910844559497) (lf 114910844559497)) (node (lf 7852171315) (lf 8265069178910537269288) (lf 7852171315) (lf 7852171315)) (node (lf 53331750395921) (lf 116011228725310) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852433461) (lf 8560054952304818077732) (lf 7852433461) (lf 7852433461))) (node (node (lf 837756402512576650) (lf 6715389541134645952528) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8389140539) (lf 9372080995515052818484) (lf 8389140539) (lf 8389140539)) (node (lf 14564368585) (lf 1004407182319927344) (lf 14564368585) (lf 14564368585)) (lf 17114783935))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 11879653541) (lf 954868679756480540) (lf 11879653541) (lf 11879653541)) (node (lf 112713432342661) (lf 139651667968076) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 747685508469276684) (lf 1990887) (lf 1990887))) (node (node (lf 918828891447050372) (lf 112163272884259) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449436199) (lf 9298086841542593069086) (lf 7449436199) (lf 7449436199)) (node (lf 100344827939109294114947084) (lf 1098994316951322636) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 855774099891798052) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 12886237248) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 98967589650476) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008921229187940496) (lf 950357388916310052) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974903) (lf 7010555472807673069606) (lf 974903) (lf 974903))) (node (node (lf 8191210140627843072142) (lf 112159850332176) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8388976669) (lf 8265060179407863906358) (lf 8388976669) (lf 8388976669)) (node (lf 1827037) (lf 1098994319501459506) (lf 1827037) (lf 1827037)) (lf 3252619))) (node (node (node (lf 9731907719) (lf 3424599) (lf 9731907719) (lf 9731907719)) (node (lf 1053944578930204834) (lf 15033171996) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15503843527) (lf 1004380791356112904) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 7231889365801174908940) (lf 7852564549) (lf 7852564549))) (node (node (lf 927820697673220230) (lf 112163272884252) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11215908654132547092496) (lf 8264952085320225423400) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8707854109071898132676) (lf 950367283044712462) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 1062942981286101034) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3691241495) (lf 1144030866671910996) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 9371954890327439704108) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 1004399485067329574) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523833451) (lf 8707664940288851722288) (lf 8523833451) (lf 8523833451))) (node (node (lf 1368227) (lf 10603446300) (lf 1368227) (lf 1368227)) (node (lf 34638576148511) (lf 7822284280641524072506) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 1071984268823871592) (lf 6510321749) (lf 6510321749)) (lf 3227925))))) (node (node (node (node (node (lf 155655) (lf 3359007) (lf 155655) (lf 155655)) (node (lf 88253503491431971867082756) (lf 864783491727163420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309023) (lf 7822320309438543102010) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 1099009165123027054) (lf 8389369941) (lf 8389369941))) (node (node (lf 110512261111943) (lf 3375457) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288703019) (lf 6715371534432717832222) (lf 3288703019) (lf 3288703019)) (node (lf 57729796874311) (lf 950350789967396872) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241477) (lf 7010555458514021908492) (lf 15638241477) (lf 15638241477))) (node (node (lf 9346855575561) (lf 1597468) (lf 9346855575561) (lf 9346855575561)) (node (lf 864788446778294416) (lf 7084369471799921393704) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8707854109071898083468) (lf 1062972117136277518) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 1062946279820984368) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671546515) (lf 16912449603) (lf 10671546515) (lf 10671546515)) (node (lf 12953510057) (lf 7527091336166825705524) (lf 12953510057) (lf 12953510057)) (node (lf 974919) (lf 950367284655325222) (lf 974919) (lf 974919)) (node (lf 16980598971) (lf 8707908134668730171440) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691323431) (lf 819754091852234780) (lf 3691323431) (lf 3691323431)) (node (lf 1144019871287656606) (lf 8265042170506912530496) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 778271) (lf 1062937482117349384) (lf 778271) (lf 778271))) (node (node (lf 11476770955) (lf 3309933) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292621) (lf 7084360459103108497438) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035209) (lf 1071979315988381704) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 7010555459613533536270) (lf 15638257863) (lf 15638257863))) (node (node (lf 88520417992841) (lf 878307492533633076) (lf 88520417992841) (lf 88520417992841)) (node (lf 102816619585683) (lf 8265006128515753967656) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125265038) (lf 1062972117538930708) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8255332403) (lf 1062977066146562152) (lf 8255332403) (lf 8255332403))) (node (node (lf 1269787) (lf 86871082516496) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 109963242962996) (lf 102816351084699) (lf 102816351084699)) (node (lf 1630359) (lf 1044951123436044330) (lf 1630359) (lf 1630359)) (lf 139104664527069))) (node (node (node (lf 10000375941) (lf 3375425) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128485) (lf 1144014369366392860) (lf 57727649128485) (lf 57727649128485)) (node (lf 565315) (lf 113263120072776) (lf 565315) (lf 565315)) (node (lf 942181) (lf 7674728314962298044424) (lf 942181) (lf 942181))) (node (node (lf 95117487743115) (lf 3187075) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228259883) (lf 7379562407478526738462) (lf 4228259883) (lf 4228259883)) (node (lf 8634004080183119200394) (lf 950363984375562252) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1049465172316979368) (lf 9002749779680795328532) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7674638256168252850316) (lf 1144021519950659638) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7852171301) (lf 9298113868637915480104) (lf 7852171301) (lf 7852171301)) (node (lf 123709085573321) (lf 129756533358700) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104664461525) (lf 7674638258362913259556) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777399830) (lf 98965710602256) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389091373) (lf 9297996782744185028662) (lf 8389091373) (lf 8389091373)) (node (lf 761939) (lf 1044957720908464176) (lf 761939) (lf 761939)) (lf 17114603713))) (node (node (node (lf 13355835527) (lf 3391821) (lf 13355835527) (lf 13355835527)) (node (lf 128104447385737) (lf 13422362652) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670172896167502018) (lf 139651802185806) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 1044923083876270092) (lf 1925283) (lf 1925283))) (node (node (lf 5301739535) (lf 878307490117713936) (lf 5301739535) (lf 5301739535)) (node (lf 7449403407) (lf 9298167906335885885470) (lf 7449403407) (lf 7449403407)) (node (lf 114912724082829) (lf 950349690858405902) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 765703206855852070) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10182981059645083369476) (lf 13423370312) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11437512784544503578662) (lf 100067101294636) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728659) (lf 1044951123033391140) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 9002866883166711824422) (lf 17114783927) (lf 17114783927))) (node (node (lf 123705863954577) (lf 139647641436176) (lf 123705863954577) (lf 123705863954577)) (node (lf 1564735) (lf 116560447045686) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 1071972722542493758) (lf 1827019) (lf 1827019)) (lf 3293449)))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 954855485616750620) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691405495) (lf 8265060181606887161914) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389369885) (lf 6493884492663606050824) (lf 8389369885) (lf 8389369885))) (node (node (lf 13490004101) (lf 3490145) (lf 13490004101) (lf 13490004101)) (node (lf 7315234859) (lf 7600815249972386922526) (lf 7315234859) (lf 7315234859)) (node (lf 57729796874249) (lf 950356287525617672) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 8707655913298387664908) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361898505) (lf 10603487262) (lf 44531361898505) (lf 44531361898505)) (node (lf 105564995911824) (lf 8264961092519480180776) (lf 105564995911824) (lf 105564995911824)) (node (lf 100949364644900102929465358) (lf 116009215361044) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735119) (lf 1044932980823097394) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805764245) (lf 1144052854756982908) (lf 10805764245) (lf 10805764245)) (node (lf 1581237) (lf 9371765743541136310324) (lf 1581237) (lf 1581237)) (node (lf 1777875) (lf 1062965521677123622) (lf 1777875) (lf 1777875)) (node (lf 16846315707) (lf 8560226103384309628990) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483101701) (lf 3277107) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981128999074) (lf 954862082686615580) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 175926223028272) (lf 9298077853035035983936) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826975) (lf 8560027915313891016712) (lf 1826975) (lf 1826975))) (node (node (lf 13624270987) (lf 3178869) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 98966650126366) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262138234951729288) (lf 1004384090159480844) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911015) (lf 738678309751390228) (lf 16040911015) (lf 16040911015))) (node (node (lf 88520417976457) (lf 12080930868) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061901273753084066) (lf 8265042157312772997160) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750412365) (lf 122606553661476) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846315699) (lf 6272640672762163413028) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080595979) (lf 6862945479326081286160) (lf 2080595979) (lf 2080595979)) (node (lf 1126004372998078618) (lf 113261777895476) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288981) (lf 1071972721200316458) (lf 6510288981) (lf 6510288981)) (lf 14093884496544902398014))) (node (node (node (lf 13221666949) (lf 3506497) (lf 13221666949) (lf 13221666949)) (node (lf 11342766245) (lf 954865381221548060) (lf 11342766245) (lf 11342766245)) (node (lf 1613893) (lf 139651399532616) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 9002947931467330224136) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112709673787525) (lf 3359103) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288653839) (lf 9371810767442782191646) (lf 3288653839) (lf 3288653839)) (node (lf 44535388872717) (lf 1004417075508805644) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 8707655917696434176020) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 13087752250) (lf 3422724115) (lf 3422724115)) (node (lf 16443154611) (lf 9371954888128416448552) (lf 16443154611) (lf 16443154611)) (node (lf 114912724066449) (lf 134154579869812) (lf 114912724066449) (lf 114912724066449)) (node (lf 1135041812513980596) (lf 7010564478907416199204) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 88521357615247) (lf 102264245534736) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389140533) (lf 7600923349557583544374) (lf 8389140533) (lf 8389140533)) (node (lf 680011) (lf 1098994319367241776) (lf 680011) (lf 680011)) (lf 139654889996480))) (node (node (node (lf 1122313) (lf 3457359) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 13690830876) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412670172895966150788) (lf 138552693194836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 6493992581253686394892) (lf 1876069) (lf 1876069))) (node (node (lf 87420906365063) (lf 107212987154460) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362477609) (lf 9372080983420424912926) (lf 4362477609) (lf 4362477609)) (node (lf 114912724033677) (lf 950352989393338382) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944442740780) (lf 1071947981517602854) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 14295408787) (lf 1008918479804039244) (lf 14295408787) (lf 14295408787)) (node (lf 12819292339) (lf 9371783753541599313964) (lf 12819292339) (lf 12819292339)) (node (lf 102762089264516544363790356) (lf 1071972720797663268) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 206716105818216) (lf 7010555475006696325162) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 123708011454609) (lf 810734797835190300) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592311) (lf 9298167919530025418806) (lf 4362592311) (lf 4362592311)) (node (lf 2056403) (lf 1062965523690389572) (lf 2056403) (lf 2056403)) (lf 3260685)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 1144006672784883740) (lf 99517413499013) (lf 99517413499013)) (node (lf 105015911309471) (lf 116560715481146) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832804045) (lf 7674485120582419595272) (lf 14832804045) (lf 14832804045))) (node (node (lf 13490266249) (lf 3260771) (lf 13490266249) (lf 13490266249)) (node (lf 3288702989) (lf 9297915704756752678942) (lf 3288702989) (lf 3288702989)) (node (lf 99135754527527676485861384) (lf 1004407179635572744) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9003074085041038983332) (lf 9003074034455920082956) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44533509398541) (lf 1134996726899245086) (lf 44533509398541) (lf 44533509398541)) (node (lf 92484965266054652776169490) (lf 7379535391378320605224) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405666967751) (lf 950352989795991572) (lf 131405666967751) (lf 131405666967751)) (node (lf 139654017663206) (lf 936853186835775550) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10805747849) (lf 810727101253779472) (lf 10805747849) (lf 10805747849)) (node (lf 1531963) (lf 102266661453876) (lf 1531963) (lf 1531963)) (node (lf 1777815) (lf 950356289807319082) (lf 1777815) (lf 1777815)) (node (lf 8389615725) (lf 8707800059272789360708) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 837769590141796380) (lf 1384489) (lf 1384489)) (node (lf 106115691323553) (lf 116561118134336) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457348688) (lf 9002758780282980319240) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 24740957921293) (lf 3309941) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 8264961087021922041886) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 1004392886252634124) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 801728704534691860) (lf 1908841) (lf 1908841))) (node (node (lf 114909770817677) (lf 864791194952532022) (lf 114909770817677) (lf 114909770817677)) (node (lf 1482805) (lf 8265060171711282511912) (lf 1482805) (lf 1482805)) (node (lf 53331750412305) (lf 122606956314666) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389566549) (lf 9002758795676143108132) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550660251) (lf 9297915697060171284496) (lf 12550660251) (lf 12550660251)) (node (lf 4362559541) (lf 9298167918430513791028) (lf 4362559541) (lf 4362559541)) (node (lf 794713) (lf 950357389721616432) (lf 794713) (lf 794713)) (lf 17114816759))) (node (node (node (lf 2617319431) (lf 3227973) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289447) (lf 1144016568389681180) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681115943859833552900) (lf 123158993305676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 6493920523659648335884) (lf 1876163) (lf 1876163))) (node (node (lf 918813498284261508) (lf 3473791) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449485327) (lf 112160789856286) (lf 7449485327) (lf 7449485327)) (node (lf 100344827939109294114947140) (lf 1062972117002059788) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 765702107344224292) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 1008911880586788928) (lf 12013723795) (lf 12013723795)) (node (lf 12148056213) (lf 6715425585324827770924) (lf 12148056213) (lf 12148056213)) (node (lf 941365585509941392) (lf 1004396186398179364) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1135041811574325428) (lf 8707908128071660404772) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 8191075032088930599054) (lf 7600923328666862616592) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 3557138461) (lf 9371810780636921724982) (lf 3557138461) (lf 3557138461)) (node (lf 614427) (lf 1044951123972915250) (lf 614427) (lf 614427)) (lf 3162371))) (node (node (node (lf 9740205152082650513412) (lf 3490133) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 102815948431499) (lf 1008922871206674460) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893181639) (lf 950336496316022792) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 6494001588452941152268) (lf 7852630117) (lf 7852630117))) (node (node (lf 113810124955783) (lf 102265520603164) (lf 113810124955783) (lf 113810124955783)) (node (lf 26941055115281) (lf 7084360464600666636328) (lf 26941055115281) (lf 26941055115281)) (node (lf 130306960629957) (lf 950357387439915022) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 882798996190953514) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136283269) (lf 1008922877850550356) (lf 117110136283269) (lf 117110136283269)) (node (lf 16577454263) (lf 109962706092076) (lf 16577454263) (lf 16577454263)) (node (lf 8117540287063797563540) (lf 950352991003951142) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 206715971502168) (lf 8707655929791062081578) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 352291) (lf 918821190502694940) (lf 352291) (lf 352291)) (node (lf 8523358271) (lf 9372080996614564446262) (lf 8523358271) (lf 8523358271)) (node (lf 2056347) (lf 1062965524495695952) (lf 2056347) (lf 2056347)) (lf 3457297)))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 1335435) (lf 1335435)) (node (lf 8412490009117514285188) (lf 864785690750451740) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 864796144299327646) (lf 138550948364346) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1826911) (lf 792721504474628104) (lf 1826911) (lf 1826911))) (node (node (lf 2885787659) (lf 3178861) (lf 2885787659) (lf 2885787659)) (node (lf 7315234853) (lf 6862963501421172195358) (lf 7315234853) (lf 7315234853)) (node (lf 128107132035269) (lf 1044957718224109576) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 855771899660582926) (lf 7047274535) (lf 7047274535))) (node (node (lf 79724190736521) (lf 13087604776) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816619602099) (lf 8264979106917989695528) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532684431) (lf 950363984912433172) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144045712696983758) (lf 1098982773421408318) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1319049) (lf 1134986279256293392) (lf 1319049) (lf 1319049)) (node (lf 105015911276715) (lf 7822284277342989189172) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827015) (lf 1004407181917274154) (lf 1827015) (lf 1827015)) (lf 16980599021))) (node (node (node (lf 9463472261) (lf 3244349) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 954863182198259740) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581233) (lf 138551351017536) (lf 1581233) (lf 1581233)) (node (lf 15101272225) (lf 8560081958509419560968) (lf 15101272225) (lf 15101272225))) (node (node (lf 80999653353768227677749252) (lf 3424633) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907596) (lf 7084387480700872769566) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13758980235) (lf 1004396184787566604) (lf 13758980235) (lf 13758980235)) (node (lf 128108608430249) (lf 1098966279941685268) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114910844690577) (lf 954870335600754742) (lf 114910844690577) (lf 114910844690577)) (node (lf 29140480991253) (lf 113260972589096) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750363153) (lf 122608298491966) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329169461) (lf 8707628904894762926116) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1946329101) (lf 7084324422609508073488) (lf 1946329101) (lf 1946329101)) (node (lf 3959857197) (lf 7084387493895012302902) (lf 3959857197) (lf 3959857197)) (node (lf 1777877) (lf 950367285326413872) (lf 1777877) (lf 1777877)) (lf 17114718399))) (node (node (node (lf 11208302727) (lf 3408201) (lf 11208302727) (lf 11208302727)) (node (lf 97318121808009) (lf 1008911876090232860) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377215173) (lf 8265096221399022469198) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892547) (lf 765699906978791436) (lf 1892547) (lf 1892547))) (node (node (lf 918828891648401540) (lf 139651063988259) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228210703) (lf 8265096195010743402526) (lf 4228210703) (lf 4228210703)) (node (lf 100344827939107644646129676) (lf 1099000914021089292) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846250155) (lf 936838893184614436) (lf 16846250155) (lf 16846250155))) (node (node (lf 46732801187861) (lf 12885450816) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098977826827436180) (lf 9371756731943835041836) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 696403) (lf 950363985986175012) (lf 696403) (lf 696403)) (node (lf 8523800631) (lf 8560081975002093977638) (lf 8523800631) (lf 8523800631))) (node (node (lf 8191210140077751713934) (lf 113259361976336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11658630516849915559964) (lf 112162400469046) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1810643) (lf 950367286265937982) (lf 1810643) (lf 1810643)) (lf 3260675))) (node (node (node (lf 92918464454791) (lf 3490135) (lf 92918464454791) (lf 92918464454791)) (node (lf 1053936882281627786) (lf 1135030259721961500) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893165191) (lf 950340894362599432) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 7674611223571009454092) (lf 7852564517) (lf 7852564517))) (node (node (lf 927828394321764490) (lf 116559171977244) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 106114751766697) (lf 98967321215016) (lf 106114751766697) (lf 106114751766697)) (node (lf 8117504253868195217548) (lf 1004410478573158414) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930598604) (lf 1098971778305130538) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1237139) (lf 15033983072) (lf 1237139) (lf 1237139)) (node (lf 9076653868811560468630) (lf 138550008840236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 950357389050527782) (lf 729159) (lf 729159)) (node (lf 8523833403) (lf 8781505959779352690736) (lf 8523833403) (lf 8523833403))) (node (node (lf 1400995) (lf 1144001175226662940) (lf 1400995) (lf 1400995)) (node (lf 69823216705591) (lf 8265006138411358617658) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 1099005866588143720) (lf 6510321741) (lf 6510321741)) (lf 3277077))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608610) (lf 900812289282998300) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341879) (lf 8265042167208377647162) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 5239505895649074839560) (lf 6241820701) (lf 6241820701))) (node (node (lf 9731907717) (lf 3408225) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131661) (lf 6862945487022662680606) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874309) (lf 1004393985495842824) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 7231916387398939181068) (lf 15638241445) (lf 15638241445))) (node (node (lf 26939175854093) (lf 138546787147804) (lf 26939175854093) (lf 26939175854093)) (node (lf 105564995944616) (lf 7527091329569755938856) (lf 105564995944616) (lf 105564995944616)) (node (lf 1695823) (lf 1071972719321268238) (lf 1695823) (lf 1695823)) (node (lf 1135037413527748780) (lf 1071953479075741744) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10671546503) (lf 16913031292) (lf 10671546503) (lf 10671546503)) (node (lf 1581239) (lf 8264961099116549947444) (lf 1581239) (lf 1581239)) (node (lf 581655) (lf 950373881725190182) (lf 581655) (lf 581655)) (node (lf 17114816755) (lf 9003056039848619868208) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1089541) (lf 3244337) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 837768490630152220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1144019321196298398) (lf 109964048269376) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1843423) (lf 6125057697579801018376) (lf 1843423) (lf 1843423))) (node (node (lf 13624254603) (lf 3342701) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577771) (lf 7527082316872943042590) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769540) (lf 1098994316682887176) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 7674638246268285353998) (lf 15638257831) (lf 15638257831))) (node (node (lf 114908697059465) (lf 918841538447507508) (lf 114908697059465) (lf 114908697059465)) (node (lf 133603213631667) (lf 105564391079976) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092016033906830) (lf 1071972719723921428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 1099005863165591656) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080612379) (lf 9297870661063897497616) (lf 2080612379) (lf 2080612379)) (node (lf 138001260109995) (lf 9298059832039456702516) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023575) (lf 1044957720505810986) (lf 2023575) (lf 2023575)) (lf 1139548161054703836))) (node (node (node (lf 11074117765) (lf 3408193) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 864793387331960860) (lf 57727112224777) (lf 57727112224777)) (node (lf 1614019) (lf 116561655005256) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 8560226073697495678984) (lf 942183) (lf 942183))) (node (node (lf 112709673787531) (lf 3219847) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288686607) (lf 7600923336363444011038) (lf 3288686607) (lf 3288686607)) (node (lf 1679437) (lf 1004407179904008204) (lf 1679437) (lf 1679437)) (node (lf 128108541313192) (lf 6494001592850987663380) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7674638256168252850312) (lf 864793393975787578) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7852171285) (lf 9371900844932887904296) (lf 7852171285) (lf 7852171285)) (node (lf 114912858284177) (lf 129757338665068) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104664461493) (lf 8560081973902582349860) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613777399822) (lf 9297969740255699828752) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389091357) (lf 9371783759039157452854) (lf 8389091357) (lf 8389091357)) (node (lf 761931) (lf 1062965522348212272) (lf 761931) (lf 761931)) (lf 16980385985))) (node (node (node (lf 11208417415) (lf 3457357) (lf 11208417415) (lf 11208417415)) (node (lf 11879653513) (lf 1135017065582231580) (lf 11879653513) (lf 11879653513)) (node (lf 7822338331541218279556) (lf 123159530176596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 1062937482385784844) (lf 1990851) (lf 1990851))) (node (node (lf 5301854223) (lf 1008913528579162128) (lf 5301854223) (lf 5301854223)) (node (lf 7449600015) (lf 9371954882630858309662) (lf 7449600015) (lf 7449600015)) (node (lf 112713566560397) (lf 1004392886386851854) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788191944845590572) (lf 792724804620124198) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 83418980840616371454885892) (lf 1135017070347386952) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11437512784544503578646) (lf 9371765739143089799212) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1744981) (lf 1044957720103157796) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 8560226090190170095654) (lf 16577781943) (lf 16577781943))) (node (node (lf 12953329809) (lf 9372080975723843518480) (lf 12953329809) (lf 12953329809)) (node (lf 4362592315) (lf 9298113876334496874550) (lf 4362592315) (lf 4362592315)) (node (lf 2056415) (lf 1071979319612260414) (lf 2056415) (lf 2056415)) (lf 3326217)))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 1008898681950502940) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691405471) (lf 9298077849736501100602) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305045) (lf 7674476113383164837896) (lf 15101305045) (lf 15101305045))) (node (node (lf 11342585993) (lf 3514795) (lf 11342585993) (lf 11342585993)) (node (lf 59926403964941) (lf 7822176178857304195102) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485877828) (lf 1004399483054063624) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 9002803818478277361676) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398543) (lf 10940039198) (lf 44533509398543) (lf 44533509398543)) (node (lf 864788446778294416) (lf 100066832859176) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 100949364644900102929432590) (lf 950349691261059092) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773485263) (lf 1062947379332612146) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1237141) (lf 1144052856904466556) (lf 1237141) (lf 1237141)) (node (lf 1482921) (lf 7084387492795500675124) (lf 1482921) (lf 1482921)) (node (lf 1827033) (lf 1071972720931880998) (lf 1827033) (lf 1827033)) (node (lf 16846250171) (lf 8707800055974254477374) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630585349) (lf 3309875) (lf 4630585349) (lf 4630585349)) (node (lf 1035920284480454790) (lf 1008905279020367900) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12953575601) (lf 8265069192104676802624) (lf 12953575601) (lf 12953575601)) (node (lf 1843297) (lf 6494001586253917896712) (lf 1843297) (lf 1843297))) (node (node (lf 11476885643) (lf 3195253) (lf 11476885643) (lf 11476885643)) (node (lf 97318390243469) (lf 9297969747952281223198) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443769480) (lf 116009215295500) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 747685509006147604) (lf 16577781927) (lf 16577781927))) (node (node (lf 97316510998665) (lf 13087703092) (lf 97316510998665) (lf 97316510998665)) (node (lf 8929043885775664726162) (lf 109962437656616) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523155985) (lf 116009618112550) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224480056519836713138) (lf 6494001601647080685604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3959676955) (lf 7527028265980833103888) (lf 3959676955) (lf 3959676955)) (node (lf 1126004372998013082) (lf 116560312827956) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385289) (lf 1071979318270083114) (lf 5973385289) (lf 5973385289)) (lf 14093884496544365527102))) (node (node (node (lf 13221798021) (lf 3522881) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 1008908577555300380) (lf 92919941079177) (lf 92919941079177)) (node (lf 46734412161093) (lf 113263388508236) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 720654015100207116) (lf 1892581) (lf 1892581))) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485351) (lf 109961766567966) (lf 7449485351) (lf 7449485351)) (node (lf 59929625501773) (lf 1044951121422778380) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040960235) (lf 7010564470111323176980) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422740499) (lf 900827140743299136) (lf 3422740499) (lf 3422740499)) (node (lf 99517816152213) (lf 138549740404776) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556881) (lf 950350791846445092) (lf 123709085556881) (lf 123709085556881)) (node (lf 1135041812513849524) (lf 9002812838871671652388) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 105014166282395) (lf 9297996761853464100880) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362444829) (lf 7822284278442500816950) (lf 4362444829) (lf 4362444829)) (node (lf 1007699) (lf 950363986925699122) (lf 1007699) (lf 1007699)) (lf 139654889996480))) (node (node (node (lf 40134926016521) (lf 3539279) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 1135019264605519900) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 139652204838996) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 7674584201973245181964) (lf 7315726437) (lf 7315726437))) (node (node (lf 113809185431687) (lf 92369915805724) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288670225) (lf 94569274638376) (lf 3288670225) (lf 3288670225)) (node (lf 130306960662733) (lf 1004396184921784334) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127639757) (lf 792727003643379754) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12147925125) (lf 13691805772) (lf 12147925125) (lf 12147925125)) (node (lf 12282388647) (lf 105564659515436) (lf 12282388647) (lf 12282388647)) (node (lf 102762974726248130400632852) (lf 1071979317867429924) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 206716105818200) (lf 7231916403891613597738) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 1008911880453079184) (lf 819741997224149020) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 35738356211743) (lf 9371954895824997842998) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728667) (lf 1062972120760156228) (lf 1728667) (lf 1728667)) (lf 3293453)))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 810742494416699420) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551866551) (lf 9298113878533520130106) (lf 140200551866551) (lf 140200551866551)) (node (lf 16980353237) (lf 7674512142180183867400) (lf 16980353237) (lf 16980353237))) (node (node (lf 7379454313395251101828) (lf 3342691) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7315267629) (lf 9371702681051725103134) (lf 7315267629) (lf 7315267629)) (node (lf 114912455614661) (lf 950367282642059272) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 747685508603494414) (lf 1892455) (lf 1892455))) (node (node (lf 44533509398537) (lf 1135014319085289502) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031319406406334308386) (lf 7527109343968265453608) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405666967695) (lf 1004396185324437524) (lf 131405666967695) (lf 131405666967695)) (node (lf 131407344877774) (lf 1044939577892864062) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1319061) (lf 864770297587531792) (lf 1319061) (lf 1319061)) (node (lf 4228341811) (lf 9297996781644673400884) (lf 4228341811) (lf 4228341811)) (node (lf 1728711) (lf 1004399485335765034) (lf 1728711) (lf 1728711)) (node (lf 8389566573) (lf 8707908152260916215888) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 864791188308672540) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575601) (lf 9298113881832055013440) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457315920) (lf 6494019600652427411464) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42333143965709) (lf 3252619) (lf 42333143965709) (lf 42333143965709)) (node (lf 792728653582860428) (lf 100066161770526) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7181279307) (lf 950350790235832332) (lf 7181279307) (lf 7181279307)) (node (lf 7047274537) (lf 855771900063236116) (lf 7047274537) (lf 7047274537))) (node (node (lf 114910844559501) (lf 878307492667850806) (lf 114910844559501) (lf 114910844559501)) (node (lf 3557187621) (lf 112161460944936) (lf 3557187621) (lf 3557187621)) (node (lf 53331750395977) (lf 116010289201200) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389566517) (lf 6494019616045590200356) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627475) (lf 9371702673355143708688) (lf 12550627475) (lf 12550627475)) (node (lf 4362559533) (lf 138550545711156) (lf 4362559533) (lf 4362559533)) (node (lf 729161) (lf 1004400585250062384) (lf 729161) (lf 729161)) (lf 17114816703))) (node (node (node (lf 2617368583) (lf 3260741) (lf 2617368583) (lf 2617368583)) (node (lf 15637749927) (lf 900825483422728220) (lf 15637749927) (lf 15637749927)) (node (lf 117111747322053) (lf 9298167931624653324364) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 8707529812508821061644) (lf 1876131) (lf 1876131))) (node (node (lf 7527046280383705464964) (lf 3506559) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228210727) (lf 9298077834343338311710) (lf 4228210727) (lf 4228210727)) (node (lf 100344237589254090412032012) (lf 1071972719187050508) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846282987) (lf 792723705108496420) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013756563) (lf 1008913531800387648) (lf 12013756563) (lf 12013756563)) (node (lf 16443154597) (lf 6862999537914772619308) (lf 16443154597) (lf 16443154597)) (node (lf 1008921229322190992) (lf 950356289404665892) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023543) (lf 6494019617145101828134) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843104918) (lf 105562780467216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8389042221) (lf 109963377180726) (lf 8389042221) (lf 8389042221)) (node (lf 1007643) (lf 1062965522482430002) (lf 1007643) (lf 1007643)) (lf 3187075))) (node (node (node (lf 9740205152083120300038) (lf 3359063) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 129205167038635) (lf 14227767324) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503794375) (lf 1004379691844468744) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 6494019602851450667020) (lf 7315693637) (lf 7315693637))) (node (node (lf 711647915559436422) (lf 107214866432028) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416605713) (lf 7379508369780556333096) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886822541) (lf 950363984509779982) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 936842191719497770) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087049461892) (lf 14228676692) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12282290327) (lf 113261241024556) (lf 12282290327) (lf 12282290327)) (node (lf 9003002018649834406036) (lf 1004396186532397094) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056315) (lf 9002803834970951778346) (lf 2056315) (lf 2056315))) (node (node (lf 417827) (lf 927828389891653660) (lf 417827) (lf 417827)) (node (lf 69823350956063) (lf 7379562422871689527354) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 1062977069569114216) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522833)))) (node (node (node (node (lf 1597579) (lf 3309863) (lf 1597579) (lf 1597579)) (node (lf 8412526037914533249156) (lf 918828887084204060) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1144019871287689398) (lf 139650460008506) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 794719) (lf 855771899257929736) (lf 794719) (lf 794719))) (node (node (lf 2885804043) (lf 3195245) (lf 2885804043) (lf 2885804043)) (node (lf 59926403915789) (lf 8264916051025648255006) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 1062965519663857672) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 1071944681774759950) (lf 7449927719) (lf 7449927719))) (node (node (lf 88520417992845) (lf 1134999473396146216) (lf 88520417992845) (lf 88520417992845)) (node (lf 133602945179827) (lf 102265856147496) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125297862) (lf 950367283447365652) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1990771) (lf 1044942876427747396) (lf 1990771) (lf 1990771))) (node (node (lf 1777825) (lf 6198817656675055681552) (lf 1777825) (lf 1777825)) (node (lf 105015911276699) (lf 8265006135112823734324) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023647) (lf 950367284923760682) (lf 2023647) (lf 2023647)) (lf 16980549869))) (node (node (node (lf 10000343173) (lf 3277117) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 1008906378532012060) (lf 57727649128487) (lf 57727649128487)) (node (lf 1581217) (lf 139650862661696) (lf 1581217) (lf 1581217)) (node (lf 15101206689) (lf 8707655911099364409352) (lf 15101206689) (lf 15101206689))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 8264979101420431556638) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772278987) (lf 950356287794053132) (lf 15772278987) (lf 15772278987)) (node (lf 128108474212521) (lf 6493992585651732906004) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 6493974569610265067656) (lf 12215148598) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 64324987412517) (lf 9298086847040151207976) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858317001) (lf 116011631378500) (lf 114912858317001) (lf 114912858317001)) (node (lf 112434676543674628493180980) (lf 6567833613938326896676) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10478164980977407000588) (lf 8264916043329066860560) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 3959857181) (lf 7527109351664846848054) (lf 3959857181) (lf 3959857181)) (node (lf 15101272265) (lf 950373882396278832) (lf 15101272265) (lf 15101272265)) (lf 9408965512754617893054))) (node (node (node (lf 13355786375) (lf 3424585) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289445) (lf 12885426204) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111478853765) (lf 116562057658446) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 792721504743063564) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 89619861569552) (lf 1171471) (lf 1171471)) (node (lf 7449600043) (lf 116558836432926) (lf 7449600043) (lf 7449600043)) (node (lf 100344827939109294114897932) (lf 950340894765252622) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 1044925284241702948) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182836931262867980292) (lf 13087801408) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 6863008545114027376684) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 1004407181514620964) (lf 1745107) (lf 1745107)) (node (lf 17114783987) (lf 8781442903887011250214) (lf 17114783987) (lf 17114783987))) (node (node (lf 10805829777) (lf 116557896908816) (lf 10805829777) (lf 10805829777)) (node (lf 11658900736126495391788) (lf 113261912113206) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 1810635) (lf 950373883335802942) (lf 1810635) (lf 1810635)) (lf 3285391))) (node (node (node (lf 110510650499207) (lf 3539287) (lf 110510650499207) (lf 110510650499207)) (node (lf 8633913990596238000266) (lf 16912449564) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503777927) (lf 122606285029384) (lf 15503777927) (lf 15503777927)) (node (lf 6778560549) (lf 8560054939110678544396) (lf 6778560549) (lf 6778560549))) (node (node (lf 927828394321764486) (lf 116561319460892) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318390276241) (lf 9297969753449839362088) (lf 97318390276241) (lf 97318390276241)) (node (lf 8707800064226900869260) (lf 1004417075643023374) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930598572) (lf 801737501433020464) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1302679) (lf 1135030264486920288) (lf 1302679) (lf 1302679)) (node (lf 12953510069) (lf 139649520484396) (lf 12953510069) (lf 12953510069)) (node (lf 974937) (lf 1004400584578973734) (lf 974937) (lf 974937)) (node (lf 17114833147) (lf 9002866888664269963312) (lf 17114833147) (lf 17114833147))) (node (node (lf 1466531) (lf 810740295393411100) (lf 1466531) (lf 1466531)) (node (lf 4228341791) (lf 105565599039546) (lf 4228341791) (lf 4228341791)) (node (lf 8389402717) (lf 1071986467847127148) (lf 8389402717) (lf 8389402717)) (lf 3293461))))))
set_option maxRecDepth 524288 in
private def p29612 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x229c50e82a90d220aac0fc8fe906ae087a7f4ce0f1c920e1402782150096391427f8e1709a606f45154a1d8d2207e41ab821a924307e41ca8278914f38e43f48e3b1fbe0b1c45380631c29229e71c87e91c7607e47ef82c9045e1ab4725438583f20cd41c28395114e24841419017043e003480e8e4d1fd23ffc1558a1d1c81407619a88a72039405e4908283114e1a3480f4921914e0cd43f48e3b03f2086c10c868d008e39248118920943b0e6c71c48a7943a405a3f1c7e3114d28761c28395066a1fa471d81f9204a054c70b83471c9a1cac1268a1d065940961c28395066a1fa471d81f90656093450e5011918a20721c2c3350fd238ec0fc838520220a0c10d82190d1a011c72490238532383a808c335070a1fa40fc90230d1a086c10f82ab001a012c70b834706723934720872b20220cba811c385203d40860fc804f0d26087a490cfe91c9a392419a87e91c7607e47fd821b043239143278009008e012c70784ff1c2e134c1a089211c820dbc119501f9fd2393419a901d8fd238ec0fc833b068e390470b804b043e194c7ce836f143b0db450e4fe99c920cd43f48e3b03f21a4410f800d004e011c027804b1c1e391470b8fe90d9a38e419c8e410e563ffc197839d06de287650e8e42a0371a843614fe99c9219dc26984450d221ba445087db10aa11542b383391fd239021c2c385202f405c7205019913a1ba426384d31f96391280bc339202b405470b4ffd8892019428e86ab09010e161c28ffca02b065c71046d18da21b4c2fb50119c7238ec7ef82c506f6390a1c2c3851c2e054c19a81f920220e2419550118fd238ec1ce8e43049a28761658e30870b0cd43f48e3b202238e450e82a91c1e06f41a38e4d049a38c41c28ff5873a0b2c72143858e561fa471d81f9065a0db41c28e430856291a50ecff5066a07e4110800b001a2874198866104fd28760fc83350442405c0238e0f0fd238ec1ce8e43037a0d1c2158e4d202a0e1450e5017808e383c3f482951c7540560fc86910e560884006832ea0271cac3a6501184de3ff63f4824d1fbd1fa63f48ffc9fe7092c0fc9011043a193c3288ff2a0230024005822f0cb209f2807c6a70d85403636a827c905b053418a47df8fbe20b2805c447009e1a4c23450098f7a1f423ffc447009e1a4c23547e18fc21ffa411c8c51045401e36a8700a0030d7c1164ff3845e1416009827c89ff14142ef84fe8fd307e415882af054639247078e3920023fcc72286930fd2096c10f47e99fe6391434982b11c920abc70782a31c7240043668283066a0d5470b87e9069239023f7c8830fdd1fa601881bd088e02740fa839b029a09cc41187d70fd21fe40608167098e159c2364ff3855e383c1518e39013a0ac472486cd03ea0a0c33b84d3006a3fcc8038e41073609cc41187d70fd2227406086eb037a1e5c70b835b1c99401e01a8445069e0d4470b8e4d037a15a40608455200b1fac801c8b710a93fce1578e0f006a0ac472484d30cee11141518e392002027436681f5050607e412d821f0ca61a4472687970dd6227445087d70fb6208c42a827308aa0e541cd85691c823fcc70b5001813a1b340fa828303f20034013804f042a012c7228e17088a19dc26981bd01821fa43f587d70fb6208c42a827308aa0e541cd85691c8239347ffc72b06613ff612d81f91ff639147fe800b004e011c0258e0f1c2e3ffc10d833506920d5c7208e4d03ee05343908569037a059c3fc87d710520c6c1ca839b04f238e27ffc04b1c2e011c7078027001611140fc86510cda1a343488e491c9a134c2b4845510aa1f6c3f5827d1c72027414781bd01813ff612d8ffb1c8a07e410c821d066a0d541a483570ca219b43468e171c823934724814d0ad207dc39087970e7e22b43eb882906360e541cd827b1c713fee0fc804f0d2608727fcc8b710293fde33c803704193fd634883471c993fce0a98330924338c449082e91fbe0b341678e151c963fc60558fef8db609f2383c60f0b721902381c7030ca21c1a7f6c7f31fd7233c40240ff8b16202445f887a81fb03f400980fe9fd31cac1a887509fcf02c42fb4fe581561b541404fe38d5a1b3c38e4fe18eb21dcc460c42d117a22fc42446c98d922b3a430c8c1115621827efce311c760b0c71c4fdd8c4e16fc2a886408d931ae454946c78d92193c3634fdb85d62dba7ecc6270abe16e42d44e2d847e08dc7164fd78c4e150425c85209fab07cc0f881f51e593f4e05282a501a53f4636d8716998b331466385a89f9f18ac2128d5e8f1f1e3c3c6866a9f9b3ed40ee84b183660092255c4b10b2212aa7e5c4470ae21a3c23646d98f761f4236bc6d90dae17da25fc4bf0bee1b5c2934fc9910e3f1e46488729f8b18040df86311f87200c46488868f6b18ac2d487b50bed3f063148475097214fc29045258c4e151423a85249f7f11d431385450a412b86307861315c13ef63c287a68e371b6c14047198e36196438c4fbb8c4a06bc3be81c71f731eb41d5c80d111e235a1d4c3ab0bea0ea27dbc6cd0dcd3ed60c281b103b93ece38780fa9f631a0c3604faf8dde1bd43354fad8c4a069c7d24fab8de21bdc3354fa9836a075a7d3c31306cd3e961f78fa09f47187c2d685fb0c653e860bd81c49f3f17f429d84d6814f028c05385f69f3b054c1974f9b83e208227ccc04501a9) (q (ReplayFast.packedGroup 6 0x423e2078fa8a0db211442688cf111e2014446906d03893fa62af8fe8901f2144407508d8c22153c320508b917e20d2844c3ab20b1421e422884d119e223c402888d038a172c3195047a08e2332834d0691009421628b8716a10718ac3c584190f7d42060788520a0fb157c83e507f88de16a283ec6150aed41ee2af8576a0f3115c2b950778a8612e427e50758d021bfa839c55f0ae541c6447888ca0df189407081c8a0db1604319506b863a0eb2827c623209d41a64678884a09f18cc44288cf100a23348275067836603a40ea483990a220e2832c88d111e2132831c17d03020092830c88520bf233c466505d8c461d741f887aca0b722147d150598c461d7420487aca0af10540c48fa8a0ab11d425748739f9215ba42ec87311922172829c55d0b5a15bc828cfc91f45413e0e285890f592036447880c90072324401504d8ede412e446888f118541264029047919e2112822c805119e2002821c17f1f51130e0dc84c30bed1c1e3138706a08306cc0eb42098076082281fc61508ae15d2358c6b10d5e16a281ec6db0e2921560fd86b110a93f7e0fd839306f216a43588fdea07719843328157066140e605280d2a06b1a0436150318daa0294156827e81bb02bc2fb40d981b2002c06e481587ba1f5e3eb88148a0b1ab436d8505046540b636a827aa04f1a3c3a650258d9e0afa12ac6a704aa407280cc0ad0a3603dc03085a8a02b205c1ef883f915220fa800c1d108393fd63fe88a9102d3fa630785769fbf01a41174fcb815609f27dbc1bd07c13936134830c9c9707fc1a6872b065d216644188589c931a0480d4e458ca619843804e4181b638ee27484f90bed38e623b84ae9c6308ec7184e21885e0c3270bc4790049385632d86530d85383e222856908a532660ff86590cc208cc00a8332930b07fc4c24ba7837a22ba4c2c013003608cc32d83329307054c0bb492183e219f41a2820691631b2c37348af8136041c05e48a78b7616a244ec04d0ae205da42ac069046120760268fca8fd31b3c37f4361837206dc012416782ce09341b087e91fbd1f5633087148c931f54003438580c609f432c823286c307e41b083950c921b6c1408167049a38c4055838486c319241b08e4102ce0934718881d070920a634686fe903b059c1268e310fd238ec0fc80ab1fea1c6a1b0c167049a38c43248361070919263f48e3b02ce093471882cf1c950e163f48e3b059a38521b0c167049a38c41c283611c860d7c32447d7916e20f2324c4330f7a10940e88e20870b20a40b382631c8e0934718869d03e6215411a838503f20c5c41683150c8a19243908e17000a3934025835b044e1a44110881d05560aa43eb8e492032383a414c167049a38c441487d7070a1fa471d81f9059a0b3c70a8e4b01561b6c13e82a91c1e40543fc814d037a00c40af485585061fa471d81f9052a0a1414b8e0f1c723924052900c8e3f22bc463889888db111c27b846c8c97111433d856908a9059e3f48e3b03f2059c141864b043a011c14a8e0e8c97059c3f48e3b0d1a0a5c72441679fd23934325800d004e011c027804b1c1e391470b871f0f2e39243468fe91c9a192c0068027008e383c0278e450096385c38f87971c9207e40b387211c820d2442a41678c96012c70b8fe91c9a013c7228569008e383c0de802700160e1444e8215069239040fb814d02ce1fe43eb882906360e6c4908e38913b3fa4726864b001a009c0238e0f009e39140258e170e3e1e5c72481f910ab229c10d47db918a20a238fc5690cf606f41c287e91c7607e43ed83e307c210ac1ca8e430e3e22d40a68e4106920db4195471f83f21c7c3908e4106920db419747db8ad220f43ed87fb02d1192e7f48e4d130a39243cb86752062385c1c281f91932260c44e86490c961c8472083492042087c72286870ad200e472386e711421f6c42a84530d722be430b857a913b3fa472689851c921e5c33a90311c2e0e140fc889d1c820d2481082191c8a15a401c90250e7e134c4588e0f0fb60aa44508fb71c7122764c289831fd2393472487970cea40c470b838503ee053444e87d710520c6c18c8395072e0d7c7218433174e1a1c3498e471c8a111481b8e4b0f7a107a5d3c3852062385c0a681f7113a1f5c414831b073638e47f48e4d130a39243cb867503f208741548e0f037a00c445a85670ad23914223846d0c321e9c2f88500916b1cfc0b388ad8fc222d244ecfe91c9a261472487970cea40c470b8385113a22b439f85670ad23914223869308da131c813498583f21a34453821c930740c470b8fe91c9a0e143f48e3b1c9219d43cb90351c8e2e9c4c28b7d13062d3c4c38349042e08fc7208e310e42053481b8e4b200220a43eb889d115a1bb439f84c720594006356838503f2400281bc6cb0d3240ca81acfe91c9a39243cb867503f21a1c10f86c306921a5c3508e411c9607dc39086cb130a40ce37388938c9a22744628892a047408c4145001a0020c625d3c6b5070a408457f84ab174d40c60fc83552042087c3438e47095640c25d3c6b9174d40c61aa8385205f2e9435c8afca05b159c2b4846d1c8940ae03285a8a053111c23648a78556229a813cfe91c9a39243cb86750dd9409622284550e7e215c459c8a91165408e462883aa03f131c06a501d80c608ba80bc22b045a004c32c82809fd3) (ReplayFast.packedGroup 6 0x7ec119427983fa09e2320c6270c8108be0fd822e845b07ec116422b83f608aa2bdc55f0af515d62af85748af3157c2bc44c588961312233c44708cd11a622384688a4318a4290448188921202140c1fd050109ee0fe827a84ff07f413f427d83fa09f2291c6290a45147e314851e8a4f18a429347bf8c561efa715c1671c550cc60ff8330866707fc199432f83fe0cba195c1ff06550cb60ff832c9f3b07fc7ce41db8c5a076a0eac62d03a9075e31681d683b318b40ec50f98b7e43e20c4c415031140c60fe903084ab07ec12a4ff385463fca7dac62d1f6944260be81a2892b14e424a41dd8c5a0772883c4770b5144160e185d50a15440e23a8547095d440625c8500a1ff42cc3b745738abe1d142b950fd8c5211d42d450678c5a419a87dc5691b9943e631386110a961902465c1a72111214642888ca90bb217424750f7a1761dc2074c0e901da009287ac4ab09521a0c35286c2a1e705fc7d446338c3e18ca878c1a710e943be3ad876ea1db18442a084faa1d7078c82b50e98c4e078c82150e78c5e1f32848c1f92121046e5b783b9023543962c0876a96d71ae43b9411b82362daa871c7830f0219aa870c54309f5217e45f885ea1bf05fc0ef80910345233e3b988b9119b233c31188cd0f5920ae45b882aa1bb412c3b950db8efa188c1fe875d0f59433e300877d0352100c827d04f0b0215fc7dc50cd8b6a1df4201904ea10318b423a8547210142f63ad8772a1570bbc81fc2251dcd125635c806f089e12524ddc5bd13752dde3be862321992dd606680248adb15742b648498eb21df4867411ba07e1f0408d8b7e900b189485e476b8c4a10b44228849119e22fc40288bd038a14962c48772823740fc08d8b6f0c26189457783f7215639d429285810afe1dac46788450859149657781a71cea0fdc31287591fc210b435c884513822dd44678805119a071c3d880df01c61c242928b76a1572bbc86b90ab0b6e2dd2855c1a70eb20f2c3128b7516b61ae43b988b90706233c8558b64906b202445f883521b11fce43487f2a197182c86550d783d23f72855c8051f4942863cf84fea07f40fc5bc49bb8e9226ea7f7c1fd1fdd4266340866aa0f3157c30b90aaa0cb06e425e85f6a07f046c5b78aef111b0fcc4464fa18c4a10247d0500d8346060c1c948758c4a4282419c5a50345046e419811b1541214644788748fef21443fb4869919e21a27f8c6a10e253b1e3c2906a9ceb0be44e049b9807a034a08dcb6f036a184c313878515de078c2e0817f20ae410c32081d507ca14a406f830705da39d44e08d37085a0e4c2fb884b015a144c45580fb0fea005c02d811b1372068c11c83551dad39d682b839302fe06d43c2812701d2068c1ac834b0f4e0ec45bdc1fd20192dc62ae85b102ba1cec303856e96c7157c83c4b61816e14bc08c49bf8abe40fa446c2ed137920ce419888d154126f630f9064911b1e1420c888d036a0eb40ff8b6116c626f41d7862b02fe410c0ee81df01560e144df457388ba15ca4dfcaef16e226fa446c9bd0f0a10640da83ad03fe2d844464b7185f22dc2446c61f213e2234447884d15de0bb421683ed16c926f63c281b508320eb40ff89bd16c31d947f89082937b1064315904303be1e140da83af02fe077405583ad03fe2d841c289bd15de0c1413e82ef044a1b7c6bc81970bee3b1c30c81bd01b239d25b8c30507da08947ad49bb8abe185c84c49b98c5a07547738063045520ce3c28aef13722dc45bd8aa30c3e427c0da888d111e21344dd83ad10660c741e58b5c906716d430f909f110a233c419888d111e213446190d707da2d9a86bc311079610b45ae831d16ce1d6c1b2823f0ee526ee1f290d493732bbc5b790d713720fd43118a9f213e2234447884d21a926e63118785036a0eb418889bb20ae0c741fa81df15de26e4426888f111a427c1e58b5893730f2c21682f9137126ee1fa8aef0c5a1d64311904303be26ec4df8b6305f210b442288cf106608941b249bb8b6a427c442888d119e223c419884d118610b43b982f9047e0d944dd50d9844a0daa86bc3e50c462bbc176842d109a223c446909f16f14196832909ea1ab0bb421650d38abe42627f8c78b082e06d47f881889f73188c7dc50d1a1761dba867c5b50c3e18043198885119e233486641898c5a06240da81dca19b10043d650cb816e06fa864c4b90bed431e0b68024a09b16d47d1873b209943160b78024a137187c2ff877921351dae40288cd038a175c3d6449389261daa7dccfb90389430e2f085e3075943062ae87350add15de2af87490aed415e3169056a17f1f0421150bd838a4126824842ca1773f1c45d50b9810e01ec01250b78e761dba85ac8cf106521ce2ae85fb1f461cec43950b3a0be22e243bc8cf10ee162a858c75f0ec619aa857c83b07c14196832842ca15b175c82c50ab8b7a15da427c851109d42a6178842ca14f2354436c8ab10d9428e0d38625214542263128409211142960d386250b6a428e3008633110a233c40290a1880a3e827d3c75b1f4d427e2da86010c65427630f875b0efa0ff484dc7ad20c218ca7f8cff1075d225e338864d112e210c41882cf06ca0dac0a7831a9f5318b420c8fa8a13305cc2bb50978ac617da84ac0a70049424e38c8d4a8927161424950918d0e086a847c62d211d42263bc90891f41))) (q (q (ReplayFast.packedGroup 6 0x1bec28151f38a2e155a8f8c03d01a947be25a850ca25716c489551ed9f4e47948a451eb836e0cba396c72d065d3b3e19b8ecea3d31d6c3ac8a44a2e345c43b951e78e6a4346868856a9f4f05ec7d351e5901a20da8f1c3371d593e9e1fd8fa6a3c31d6c8dc47898f121efa8efcff90fd5477615b8fe505812fd63ad875917e9476e8ed829105120a6c73b51dba3b639b41458f36a3b70a1414a8e6aa3b3012c8ebc691044147568e9840b08022ac28e9c40507f2101c56151d1809a40a2251c4a3093216a2352c6a50d4616a28e0c5fb0add1f5e3eb83e29dc7470477151cfa36a18c28e0c33b23813c4634682b50441109e316862b084d3b8e7718f10a39b16c439d86032275472e2d886030e761d6c89d51c9889e15b28e3c73b138d471639b90ff8ef243fc3d64be98eb21d6c5f4504b8ede412c3184bef8eb21d6c5f751c3801609f2771c3371dc547061a28ed8a37f0ab45bd51bd8b9617247dc42fd85fa0b028ddc2770cd520e641c88d8a37316c439a8605227546de1fe8fa69c9f0f641e08a4c9c23393c70881111d35469e8d384a6a0df05ec83751b5919a22127e4cfc916e146ce29d80b7117d46c639a876ea35f10fc5b751ad808e034a8d5c0ab00490e16055838490531b5441451a9a25222128d3c0432051469622585f6a347412c7d151a18bf618c28cfc3ab0f6146767f59148a337169c0ee51998d421a0c335506f880a41ba8cbcfa307f606bc4428feb2219465636f80b104f9464e0d783ff038d464641b908b101a42b646990aca31f06d4763518d808e08828c5c7590edd1afe35e86bf0cd5462634491878d9e19aa8c2c31d23071e2c1d6514781c6451c286518181c6070a8bfc009046145f642d881aa2f71c44387866aa2f31a2c23447718eb61dc28bbc1b301e607527d0c1a71f4145d6434850aa2e712042d450f7a1ee15aa731c0b7089e398a8b8c8791185116e22d81c2a2df03840e34fb18d063ec48b6c65b0e9945ae25e85029f873f0c3195169918641c431947298e521d328b3c0a101a545963c587bea2c711d428f5161810206040d1515f8092119a8aec68f08d5456e2388fcea20b17ec2d68537089e44128acc0ef0049455e235868b0a0145560318232a26f1ae485e4493a26e1e9a037c06f0d72124a8a9d0690c614546193872ea29f1a4c814514d8eb641328a5c86d1115116e2c3850a82871534254814308b6031c012514987f606bc88651478baa070a8a2c4750aad450e3678700a28311343989072a27f113426b513d90da23543d8513ba1a215ba89cc04908d121463968f9c8f3321443cc51378be2140a89ac76508361efa899c86d101544c63bc9058a25f16243b7512d89f60124235512b96e21cec86844bb9f5e12ec27d431f8ec20c7c39751299fd6417c856d0ad1f412266398907a90ff21fc44c47dd8aba12bc255846f089a1f747e3856aa24f06d40ee511981563fba716c80910d638b282cc40922324162892c7590f59448e3bf87d0a24312f427e511f88e2142a88ec04308cd446e34486fea233235c40681c8a1432d8c22b90a0a22f3f242b551158c0218cc0d388851fd6070a822d045038541868308632a227429c284502d8bf61cec81651118a1e429c3d751058ada3f1c443863090bb180c227885d0ad943363ac87790f59107e0ea81b5083d427e3478468a13b42ec2b550878e121d5625c851e8e9f1d54329874ea0db1754285505381be070a816c6311f9215ba80bc68508d1192632487f89fef013c34982209fb73fac442831a9f9f12d42844fcd809a11a27e2c4b90a411f663ec87ea807f00fc02185748317062c7ddc05f0b5139d623a84a89c5b188488248c98c3e421a463c61f20d923163168fcc917f187c7e248bd835e433224ac5af092922de2fd9052916316d484e44bf8c5212fa455c62d1f9d22a62018fba85e70bcc73a42098cfe082244fc61f213d226e0fe9016870b07f41c248958cde22c2447c1fd205914160fe8504910708f4716488185e23f6a416c1f7105918de0f88ff6838f18940e3431b8c3e18da18cc1f706310c5e0fb8316862b07dc18d427383ee0c520fac1f504e51146222845088a711142294455888a1152103c1f1040d08360f8820c8a171884285456f8aba15ba2b5c55d0ad518d630f86348f5b188c3d641cb8c4a072a0e1c6250385072631281c88f5f188c3d747ab8c461eaa3d9c6230f65144631085108a1f188428745098c421422286c6210a19082e0f8820a840b07c41024879911e21e23ecc8b70fb11fee45b87fa9027231c409487f918e227a433c8ab10cd1fd645587f490f722fc43d487d917e22f22ecc8c90bb1219646488649087210c44d485b9086216a3f2c8830fc91ff645487fc8c932314324464d912a19322ecc8810bb1162e43f858a90f721ec2c5487990fa162a3eec8790b15001e3ee80068fb31f64003510f8d3a089e0f98226a21b05ec0e2c625038918c630f863096c716ec30a8b628f63188c3d84fa58c4a3e922b9c6170ae54236313908ca1bf170c86f50418c5a4102821c62d2085192e01c864a9f9707f47e5501d83f640727f2c1fd1fc93ffe0ff8ffea2171ab47e8471b83fa1c6a110c1f90441087e0fc821e88cb111c232446b888e11aa397c5630e5d05662b28158843707e410d421d83f2087210cc1f9043108c60fd82308467) (ReplayFast.packedGroup 6 0x18b42ed8351073a0c7466e87a7198e1e5c5a98a9508122c422bbc5770c3a31dc3148b190c5a2a1c403812b01ce32a2403c62d0c5226b408580fd19511876314862d027226b493e8ca9015649d22bbc629163217942ed8ccd0a021872210c1a70c0206fa10ac4210aee34d415e8357100e108466e8cbd041e085c10a85e90bce176c2c7834906aa0ec46618cad20f60e6c58d8b210ad21bec8148cca900f18ac3138793087e1f322bbcd350c56189c158857708821f3a2bbc5e70bb613261ab87a68843083c2f485e70c4e0abc21084c90aee0d241d88db707362c722bbc2af0992108469a820f0aee0d2431485e90bce0ec46db839b24fa2c644d68135019e370430ec52d162d15de15784c91a6a18a43168cf3099f047c07e44c99a6a083c31492831616132430e84cf100e15dc3ac88a9136226b409a80cf023e2c5c67f852d163126c62f485e7168926ae07e8cfe900f133c8de861c899f18a43158b41136e04d4067811f099e2ce230ec6290c5a2a344cf8135019e047c2678a8a8aef18a44d58b09026a033c08f8b07099f14b467f44c996164a0c15a8d35041e085c10a861d0c56189c31685db0b1e2d3454889b1026a033c08f8b35141e34146398cff0996132426781a719fa40a43ac8b47161a10248868807100617640df877902b615dc5a54b478c5a189c548862b169a17a42f388a9168a2c72585d2830842083c93d8b0b168e1d644544b47835e18a43158627169a2d0429a8b47162641644428feb038e0fa41bf8b2aa0b318ac3138b4d1fb716d418d4b478c56189c5a681af07f616d43158627169a18a47ed8b40967f16b48d04b0b841e18a42f485e70c56189c2ed858f16162d345a08b230a6a0ec41d7831d069e0d441f28b1320f605ec82c8b4696170ad410785e90bce189c2ed8b0b163a0ec418e8351161a1e9c0bd913116952c2e15a820f058a18a42f485e7161616243ae81c91fd6221459f8b1916122d1618e83b0967f15fc29a831a961718a45858b190a6a2cfc59085ff0ef246d431a4b3f8c522c6429a85e70bb61e9c3a48b1b0b6a17ec7ed85d7239d2c2e31485e90bce176c2c783b1063a0d3c1a887a720f62c2c59f8b11168a14d40bd90598b5a468483481c896171de484d85810b5a4164585527b88420ad410785e90bce18ac313862d0bb6163c54b8a9125022a1c1d883af063a0d3c1a883e5150a1e9c83d927aa50318b4107862b152e1df43138a910c522a3429a89e90c0218d444282c505924a02941c2c708414a0682f87aea4ff433c505527d8c5218b454380e3163149ee5478a950eba16b484d52738d5a1c72210c2b5041e49cc1c68420a4f30b346bb52778c52039459e44219b5617a42f3862b0c5a176c1a4835707060ec46d987a708421e5c6ce842b1651208635d8843104149d602d80f8a4e749c46cb82af197949c615182a9198149b63cb8a129a6b083c65882a9055e34d469c82c91a9649b469c526f8c5218ac38c526d858e0b0c6718d3124d71ab480e526980660812932c6290c5a4992933c6290c5a0b141688daf1a124996055806302012a766dd8d9705be372a1b2c40108162a721b1c3650b120d8a931c6d5054e3f2a930c6990ce6481c93050858d9e1ab4842526180663e6a846c5c103d242327edc0e30a6a3f6c0e3525f88e214c4285525d8e560cba911c03d023a488a92dd25b188614c4627525b8a5a14dc62252598d9e1bf2250c4a10d0a010c23552578b6614c431852558b660c6a81bc66f206d494e03192128a13235446b886d20e214242be8630a4a316f404381710345493e13d8281014a0b0291cc6d50d1a0aac38050b38552011c06d4e2f8eb242ca714c4871885389e7148245047e09247134e299c52091c11d8e2e9c5348e4714524d8d220d5c3a84f3ba49a0a141488f3aa49b3d1c1448f729ce3493474582911ce1493614d82951e8d492e925828b05363cf2925ce81051239ca924c121026e1482923c1cd015203da922c01f0022036a7a0cf6d05123d02921c68d04391fde3fb889083af07840eb52418d22086a91fce5d0512396291ec0470431454e8a981c2a4771b6c13d523984823cba91bc25d043148d600d8176a46741cc0bb52318d1a086a917c04502ed455635691548d471a8c3b4522d8b6a18ca915c50d0b8e18c2914c5fd0c61489e20980e8a44b03d40798024a447028406a52218e622d8a90fc0a501a94876025857aa4371ad48f152198096013c2ba52178cba198c38b50dda1ba18c290ac65b0cc21c5c3df521384661d8c35687bea37b05ec3ad85b5081246f48d4d1a90c650da60f981f706d148461d483ad241f06e413e45cd901621b4404862501c611c443d85cd0a154836344874ca41717842f183aea33f10248cf8fa0a1671dbc85987aa8e53438c39449bf8b7626fa776c2cd1dd9444e32c86c090a30114024857489631c3423884b522261eca074d20101d107661d78851075103a60748089a402076c0ec8187096101f6044807d00493c460238f10a413028407d52078d76210c40d52058be213ea901c1b503b1478e2ca85a509592aa623e80ef0a412a9e553852d15513b6633087509d6b3ad419c91e29d6b3ad41a18ed8a36f05ec41cd0db107246da900c1b1030a075a8ffc8890c6547f68be8450a3f70fec0bd8fa7035e47e641b880d039547de0c2908ea3eb)) (q (ReplayFast.packedGroup 6 0x18b407e80ab06021c6c1718de685af18ac16b840b07fe2c8a16bc62b0c5a2a5c2008a868007089c314862b0c5a000c18080fd0e320b5c16e8cef05ce36ba16ec2df05ba342216bc62d0c5203f46ce8cf9029f0b846f34003800602cc15e82d70e46053c6ce47238c5218ac16282cb05a635dc7f18dae85af18a43158dbb1b2e0b5c54e8fe31af5108e314862b0c4e18b459d8a8d163249fc5a042e388460b4c1714423884636ea323c2cd1b0515de8ef80bc899f189c31681ee88470b541678cf924ca360a10ac3ff08022b320a7c2c90c5218ac6f382c31fc6360a002c62b0c5a0fd41f983e71585000e001814f000a18a4315862d042a040c08580fd0e32342210ac6290c561c641418003029e001419a8577005a08144098825042a0bea113c62b0c4e1f4210ac62b0c5a10a42158de707061092002c14f00060ba410a86290c5a089c15c82b70846028400281011916018c1618c86884718a431582551fc6108c67782c319d5108e163927884ab36bc1638d08800b18a43168004844f053c0018227055a336463b86290c5618b47f18cb9059a32a40558254844f053c00182e90aee08541418335058202941138813104a49bc65284231a120b341688d911bce133c1688de70c5218b417d80e101ca2b1c21c8d4a899f18ac31684290e45108e314862d04ab016c080414f800615dc1418335029e095421182ad099e191a113c1f1041208141038921006e19cc33c82268c8f029419a82cf05aa0b4c323872518f6341401e86790d960bec103810310361f8c80f86e88e4b18a431680fd24ca047464344cf855a0cd412a82830c5218b416782d505a6191c26780fd02060bea267c02d040a206c3f186290c4e341433c86cb05f61ba408184cf098e155a323c62b0c5a10a43238ceb19f21c8e1b984248c8f18a431680fd023e499469844cf8c5218b408181171355108e0018273029d0c5e3398699240e081a17ec6990d7509ce314862d05920b3c16a8d7719de018c050810084ab07c414188271ff208241028207005a00dc33686730cfa19e411382ad0592368468b8db309ee15c48e84227962237e20a7c00305d2085415b82cf05aa32e49328ca8800716742cf862b0c4e16842c782550006053c1528cc5086e1f420a7c00304aa18a4316812d198e36749378de705c222ac67c412d886e18ac31689b10849000e314862d1982000c6cb926f1b960b8467980a10202018c16d8d7a800b047407e400384aa33042bb8283055a0cd46e48679040e20643f288110fb636ec0a7800305fa0012038c05d00490016315862d160e2a22001c3350c56189c3168429084a108c1af8395073a36dc1398003000a34e40f78103025a01c4647414f866a372433c820710221f6c8088dbb0c5218ac31684cf08521094211835f072a0e746db831704e6191c3918725000a053c0d582271af649946798fb901ce0e045a044cf866a372433c8207102e20fc6dd862b0c4e18b42678d39087210941c08b24899f37246dd862b0c5a1e541ca84ce8f2b36ec19a862b0c5a0f741ef81a70c021e5469c904f08722cac583c3810849133e21182fd887234e212ac2150bd2179c1f28255075e0eb418e82fd198218ac31684cf080e10141f68a9707162b32267c62b0c5a133c5428abb07ea0e2c55944cf8c5218ac316840b17c2039c67984cf1a710bf631582a7054a2c1c585840b07e62c4c17e8bd496172c1c315862d150a2aec17e83f515652c1e315862d080e10141f68b0b152d095610a8255160e0a9c152862b162e2c6c5968b2307e60bf46014b2d88162c6e58b862b0c5a2b0c54383f505fa2af258bc4010c560ffc3168a9707ce2c2e17e8acc960f095466080a50e36372c171c2e31af649941738cf284ab18a431582551b2e0b7c4d6c7191b9509562bb8335135a2c1c40d87e316160b7c141862b0c4e09546d388950f261f2212ac2e305ce35dc12a8cee96170b7c65e82b31b552c1e0f8828304120814103802d006e19cc33e8679160e2c441598ccb18ee32b45858cdc962332846928e031bde2c2e2b884a0935b18a4315871913592c1e6fc82b319a126b6314862d19b236bc16e8d091157048407e4577842a32d44d68d5516162c4445582ff0aee0e0c5834b119aaa18a4315862d16220c0407e871919ce0b846b74b119aaa2c2e6ac926f059235ba455cd550c5218ac31680fd19ce0b746af88ab136326c42114b078bd2179c315862d115610941d78a958c5618b48ea49b78de619aa4d6c215196a0a946ac89ad24ca339c40382d51add201e314862b100d26b615286290c5a26b467380fd023e34b24d6cd51059a3562403c6db24e51c76314862b0db63fc22bbc6290c56189c3168a97169a2d040738ce701fa033c0918b390a5a358a10ac20f042a0aa49388577072a1c743158629168218b454b80e7195202ac932871b19720b3c66c471d841e08541548577072a34d42ce859f0c561684316858f0e3a100c662843908451c76314862b0c5a2a34386871919b11876055871a8aef08541548d35041e18a42ce862b0c4e18b42c78577169a2cec5488b1d04ee1c340738cd919521c7407e86a1024a04ac6688c77095e33342468b2c8aef085493882a9055634d410785770bce17a430e83ad0bb6201c20684c9115318ac31387cc900f18ac31684390849187666a85e70c56) (ReplayFast.packedGroup 6 0x32d605290b29963010491b4209882a463a0f8c1f1041132960bf8ca4915316e44544cad86b647622b9c5bb0ae532a63be83eb224932960f0908e914f157c45348678a76137c4338b3e994306d431687850c3217da64ec1b503a9323e25a925e9263149c2a94929991e24a439a8930992b197432a86c2991f1cec39b8978924725bc37289229917111c22590ec990f16e4307907297c3112c33184490cba15245f04c83888e112c308854f09f531fe22384490cba19542df8551094e12a404986c2960b15345824c39888e199c32a85bd0aea41cc0b9874c8adf1cd42b74c03960a25925f0c7150a3d2e9e38a852696db097410e4aa38e1a262a441ce271546220c79982431c652d9e22384490b8612b2595c58903892c5e100829d24950e861d085f6952b18ac2b0844911171d9454a486790ce222a582c44708922b1604885c309512a8e7138e3d1e8e08e47ae4a9b84be2cd254ac1830b512a261538700936325c44b4844f12f51e6607584c10a4115be30287990add22a630785748c8f05ec0e1425584aa365c6e582e119e504b6096828505223552096cd590512365a001c0030c8e163c1c58aef025a10fc5f04647825a191c2c7843f1a5a2e9c69c46478b1e0dfc096843f0c8d201e4038291053a3722403cd59052e35aa236c0490d1611b22c7c12d00061c945b7858f1622201c6ac8289053a365c63b8dc8900f04b4001872516de163c5888807050a0a5c6aa8c771ad5201e001872505222dba2cfcd5f052236ea2c7c38f0006163c10e868d00061c945b7812d136222a22c7c58f00063fec2ed83550aea0d2439280410706167c316838300061c945b785e90bce18ac544880714c20f0c58b8c029513189c316838300061c945b785e90bce18ac52e83c3162e2ff2403c5b10eb21674316858f1f46222443e87730d6a12b440391bd160a1ae45e4480795121ae4562459f8c56189c3168c3918662b248de8bce888334e414a8cb0864710ec69e412d8bd2179c191812d07ca0ebc002837f06cb18ac3168a95190e474c1ff8bc6829f002c080412d829e18a4316812d19f203f40948d3c829f0c8c0968d9d24de053a096c12d06471c9400183350bce320c54d92630daa49bc13d921104fa0e5440383230026002c00f80a50b3e0d946af8cf91bce331c14d82e51b0608cc115864f046a1bfc934879320290d961138a9b19060d94001926f0daa09ec2f39211064609f4005801f0b3e02942208b2a8b3f1a342cf825f04392a6e11384411906000c69e8d4706ca31fc1508cb1014a011c13e8fd30ca20c0c10e4365800618ac3168b6715462a6c403836496cf000c315840b07fe10145b6880716cd321e315862d23a62a5455d434f869e0eb254dc62b0c5a2a8c2038a9a8b3f1b540fe859d0b3e3fcc34686b30cd5320e21b822698ff351c14e8d2c98f707fc0fe83b098ef02948df4c738dc219aa5f0cd39052234b24d8c5e70bb61e9c1ab89b0860b04bc1824ba7848631fa323c6471a712d1e32c827c93632d1c4d84b4d885a411c3d84b47852e0a446b54b45808e490a5a0c651043926c62f385db1b921e9c14e89b0967704cc0f74b39814a09e259ac687165b011c10e4b2b99620a6c6964b1b825203f258cc72106292c5e21283ac96232c44660829119692c4614d82951ab12c2e122829315dd2c1e353837304592b36343826505cf010410e425984b20b9a561c4d1143d2a7603987e5103126b632c8700915715a453c4827837a15a451047258852089a38ec031174d191e11a8d2d046e091469882e71a8515de2bb820c88631a9c11843198e42053418c42e78d4e085602e82308007000c11a862b0c5a08541c182e7045a08ac32386a700ba10c445542e785ce0d241c18215000618ac31684310bd2179c1d687251b0608fc16782c31bc6379c38e8d9c8e4b18ac31682cb23a62a546bf8397178d191e1698a8d24cd10c6219842485cf0b9c1bf822685cf000c10a82e724de18ac3168647046e364421884250e4910c610a800305ce191c11b926f1b2210c4392c2d31b05191e001821505ce49bc323443185d210c2173c23505ce08b411586a700ba1c946b3824919051c9611a824504861c92173c23506fe0dcc40380051abe09141218de30e46325210ac2e7044d0016315862d000a085441342e78c5218ac17389ad0876424a4d6c2e70c5218ac4d64a8d8d5a08b24d8c3571ab10b9e173843f1a710b9e314862d060210bc21d80fd19c60b9c69e43e387c602f44d5c7ef1081267e031822a915732541248de2904f0014315862d157a102c6014811902235ec64782391ab120464088237047a320a408cc8704863542403c5e90bce41aa3cac05d045d10c62188d391a5a08d411b8245048634c4392c22d04561a9c02e8c9c84e70174115425584e60952391c05d0d4e08ba16fc2df0e4635441228d8a8e4708fc11b8d6685bf35646e2823b1af5000e113800305be10e4314862b0e32108c6a546479aa20b3c6b744238c5218ac5a8870d16790b7e1c5822685af014c0394003844e0e2c11380030bce17a41d6831d05ad0b7631682dd0c5618b416f42d78c5618b416b82e385ba0b7e54b840516250b76205840715090b5e21f8d3c8007089c00182d70c5218ac31682dd19f20b7c93b8a8d152e267c38683011bce36ec403864685bf039c21142dd8c52)))) (q (q (q (ReplayFast.packedGroup 6 0x42d47f591c48e4b195401246458972150c28043698ce60832003c4290fa60eec00383d314a1009e1c19278800f49e419a802707a6191439a86050b621574312875b07de05ec87791e7237222e422280391fd642d443b8fa503920da40034645a4f20e0c52042f385e634d44d94163889a3372013c02707a629da013d2790b821c94214855f0e0e183c0b98383004e152c3e588a920f61e2c27084eb0bee06dc1e983d1066a0e3c72583570d8e34149558f0d1d723b7c0a686371fea058a013d2790852183c61c87cb066a0e540b987070c1e1704454907b0d1e41641c18cf91c960f4c0d1818102f20d5c1c7878b004e435c22f83d1236a237c4c98361004a09d41d84027a0d61b1c68280271e1a3ae476f816907a205343fc87fd0fb6205c18a864504194ac63d49284a55f072421680df05d2051a956c381045d4aae3638d051e494aa642880d4a54f039c539405188be00fc428921900a14a961768a10a2b714ac8ad52a38b6a17fa59bcc430d722cda950c0cf02914a7e17889c4a53b1504320529b8aa21c1a94cc3610bed4a563ad817b06ce20dc838880d25294a5e87788b911863fac83892959f4a172c31945ff8bfe18ca949c5ff209716d482552918e761db2947c2690d8d44be2c0912e8a2b18ac3b2818322ca14542d44a33972e0ee4519528d87762e52945c3cb079a0ed452950278aea409c83d5289876a29428e2c75b23894a1e5d286b907122bf2854c3f321514a1621487caa5070fcc78b5281876a0f2c529527f87e6071293ec4290fa549ee22684aaa4f349e493d83d3146149ee1e69279976e0f2c53f52778c5e1f4a93ac2f9085947161f7817b238901de0a68076a4e7113c93152718fea0462933cbd31742309c3ad8cd4a4cb309c6ce8b26a4c716c4301856aa487060481652378b122302883c767220d37be1548dee9a5b03842058d2ca4371d9420b9164a4231a2c232514f81be453a903c0e70a1516fe85a85bea3bf11d42a388fe8b7f22e439c41ad88ea15142df81ad094e1a3c0d587a6a1ef16c487b4d4ba016352c23451d987ee0bc4070842d1a5a2112460c8c10edd475636f84c4a34f0bc408c4d4785e205ec6a3514f85d204fa7f4c5b91fd1358e8a78d63176d45062df84750a8a12a270bc4491c2d352e34582b88eeb321c8bc87a6835b151423a85bf234e352a0d5c68b0d02129a02cc87d10be1dd48a0848e800f01640d581ad000e1ff40af46c18d021b02326c4b50c9946861f491a0a3a70bb45a451cf8ec61efa866c40b219947160e4836b059a10b28dfc74520f546d61788d46a3430fbc5e0518f8cae19a43a651858292145c09f516d808e36da8acc64f22d9453e6b1873b18d945163588230a023193c80851318cba199c3b48d08974f1974224866308962e9a88bc6570cbe1b0a6accd590f4d44263ad85b1227543b602d80f6a1cb013c8a744038eb21df420188cea1a3194432c86c2a1670d54856c04b043d42768c8840906cd129625286c6a137028407b50938cae1994380508f8d4a40d2033c22b045a019c358506b8b723fa484f88a8a0b3127c01f8468a09f1e1421983aca08f02c4140502d88f2229a26fc1f903fa0ada26cc4d90b8e137a80bc49d202d0d2e0a9834b065d144e28985f6a0471a3410f501f8daa1bf280ac68322da1b0a808c6590df9021623c808509593fce32886610e993fc6071850a9fcf1d6c3ac8b129fc71944330874a9b071d6c6c14fd38d220abc5964f5da0460f72799c37b06653b6615c8651249d35be3958d6e9c7b1a24345857a9c67194c33086fc8a1312d4296870d0a121ec2701c52d245137e6346822081df03bc0a34def814a035a6e5c0eb22b1372613a83ae9b8340842554db78d22087a6d9c759238936be7f5906e9b571a243a54da7901242b26d0c62908ea229a6cec6b90c06113c66e4d918b6a17f439d8d769b1714b46184d838eb22fca6bfc4ad228a12aa6bdc46d095535de29b844f222e18c26b7c6910e9935ae291852708ea156a3c4d2590f121bf26b3c62b0f163f9c1d74d638e6a1cdc5d74d598ca23b626aac6e30e621e9a6a8c03f0345352e2df854520a9351e07083f32092072269cc3f7119a16047f04d31835e0fa48728d309a6b0bcc17b8aee9a6306bc1f48804919b1d641fb842d100a21142eb88cc9a5b3fac82f81c70bae4492692cf4905123dd25eac75b0eb22f5268bcd170e6e1cd45ce4d1797461cec61b4d09889215842d44d0594ca1ae45084cff8c56157c30b877f014d33f606280cb004933e62de816d221133762d88cdc99e740d434089ac99df098c24e805086430c840ac4ceb8b1a166c0d14ce79d1e15a472a415982fa0562419c18100d516462c8883299c711e40354b67812232545b348ff895e12a4342902891fb016c01e80968fbf170c0d1809507251ce62d890b68c9b157430185d880f323f447f802480ef1ce439983150fbe1932000c077000201e23b6c76d0afe1dd266ed09d0ee9245e226921a8adf16c42b74915922a245c0124cd98302020c0d14cd58b6e180c227873b21a133462df85450c813336304844f23cd332e83d88a90e6211343ba8861091d331e311905f10ee33162e791248b2b152432085910b2a14842f981d4862f091418b4cc38c0246a242ec5b5205916be2d7885c95131b545444cb9882e46120ebc17f03ad) (ReplayFast.packedGroup 6 0x45a2467c759119d21ce1f486b90b6e292c43946458c32033c37d8644919b1cec6ce48738c120fa435c848310e61b1c58e88cd07252c763e085b713760e0c8858a7a90e70fa435c88729497069c3b5c3f305da1daa18fc31f1f5e1e9a466c417250521ce9528d3114a10fa630483e90c263f744668a4b071e21ca466c3e90c12184c7ee8a6490e70fa430488cd0c263f745328b2f1496184c7ee87c1070631341fb8759188e21cc5eb48cd8c1226ec1f487c10c263f745328c4d07262c7417688cc963b0f2c57b48cd9a720f2c94343e987d21f42439c5b110e50c860b5832090e705ec6d39191119a21f41b5823f21790fa64398f0d07d20e3c1e58bb287d33c340d38873163a170c048860907d21e147d38ffd20d2474c40291490306105c0d18cff02ee012c1f98d3b1a79453e09f81490a8e04027fec609114e3ff4834514987962e1a834c3cb15f53e9e0d3838323a620145f54f0d94f621ce43987d09a7b34f47d38e1e90e72c747868872a05b359c0124f0d913e22147f588871006069c0488f0d02b6108405983f3137a453c0e34f0d834e170c78681a290e70fa458e887320d24524816519782f60fbc0e451498b6a0e3c885c3f3254a10b442688c920e205ec8cb5069963a18241f48873137640b2028c5c302e20142816ca31257629027fec235072521ce2e180910c121e140c183890706105c0d1815b114e33fc0bb804b10e60f2c446c88d15f921ce2da8ffd13fe21cc5064ffd8c560fcc70f8d3b1f4f3b6c7ef82391dd133fe3b2856502a2054c87e910a914f060c20b8765054a45942e18a950c561e142af85730c2e229c816925121fa11dc1b086d722160c9c3354b1d963a312228cc1830eca105c15291650c561e142af86170b7a2a542d483610d56120428c85f6963b2c74532889f110a3fac7d68bd6963b0e0c5328a4b87962e92152c1ff03f60df20d2c4170eca45942af81830c5616f42d48ffd0346056c1c48a9524a2185c3c28a4b0282051c0598cff01b60acc15287a7075e0ea40d28b1d0e821d140ff917b24b52c7636385b5117e34147914a4b8b7a157c20b85150aa516fe3ad85bf1f4d142e09f814901be14a428543e987d2292c1dc8a7a949718245278a4b149e069c5e091a102f61d6c7d68805079620245c9887d211626ec1b58c130b621dcc11f838f1639292e1c1847387962e4a1f4d2c10fa218242398a4b07d20ed42da90690bf618042fe8a2d144a28ac9109296a0d318cc4428feb22920ee451243e9812226ec83483e8a32f3e8c51e43e9835e0ee48cb83e9229220141db8feb05d222149508fa314410fa61f481af147a17ec463842d076e0ba49508a18a32f28e48cb8a6aa0d316d42fe8633110a3fac8a48b5f87722902525c47307060ee41da8a3088e718242398a4b25760f2c51a4a4b8c1211cc0488a4b137641a4964888511223fac42792c70a9a0fcc5af817b255d4b2644f8fa314992d7e51a89bd05d24a841e78b5ea58f292447a8bbea0d318242398a4b071e16d42fe86331122213c444887d110a42d47f5847307e610b45e1817b0eb63eb41b58773047e280a525cb81144e23d67d69069113d11ce2da85c30122060c0d1815b258a0f2c2398873149911ce47a85c3152a1d940c1862b0122157c30b8cf924a2229c81690fd08de009467f8a4b08e62922525ca4b098e17f4319888510d24adc903c4b5240d4b161c18b94a5870e2468252c198120ee4532431785220c5a95fc7491fd145561c09154a57b1d048a852bb8b6a0fbc94b833b25294a9e1f992a703914ae60ff81fd07514a862a692a0a56f292c2968a48a41f0c7465c8417241e0ea295ac0df028d33363ad8ccd1fe918260038c3d0c1242343e950f790fa43ba860c87d0ed9333686088b899972aa41b04473897a11ca43bc40b038d18260038c2b0fa6001c66590f70b62182495a8bd30eb63332304c7350c1221dc5e941638b22058c2544877812215442d8855d0b8218940bd875b0fba1dbc35a8876a56b001c61352658d0a1b0a860d0b521b1332e00383891996120c87b873524c9332e3e98ccb000e43dc3e585b10e6a17040c186090eca309c7ee8551012217742f085e30706068c87e815b21823f1c45d876d0d6a12ac026817702a6297c1e38bff22171d9420b916506fa442c1d950f79996001c61a4ccb8fa61c1c2a88007199616dc6134ccb800e1f4c52f90f70e0e15242a88529071e05cc613860f0b7230c459384710d72332a87bc3d9174121de87b88b9089a21dc23784a8a56733e401250d982f6101486c52ab8d161a24839527f90ea2f4a93cc73721dd20d60bd8405106a21d2437c86f101e070a7e2c5431f8944fe25a913ea3cf1ae459351c98cb21bfa8e2cc090a6230428b8d171118546c63ad904aa2e341c495144738a9a115c27e40778c0616c42ae817b0eb6189435c8d9d1fea100c8b888b9117611cc85a905f1f8e0d9c89291c90ef601da8abc05b004944de2d891b09feb16dc89b4321836e0c8278fd15709f93ae617889e2800f3fd401381a7000e47144028bf09ccb1b1c7938eb9037a15a47328f1f22bf13b48af51c5800e49e41c791c4900b0fbc0bd8804a38b0bb45a750598a9e1c1a7fac00714fd2d0602380a505522d0413e471f8e7e1c7c35d4f0d82f249fa0a2c07b19fa051269ac5b50bfe224442788df910a)) (q (ReplayFast.packedGroup 6 0x69455480b3004a03ac0a0448f99f216f430c859120fa1cc42c5848f0c02297a247c48f2095162e2de8575088e14a443c895b0f32162a292c38900b10ffe2928a5e80b307141c983e902c6479c24186c7038a16dc30480770c3242340c183ff0a521dac30086310fa2350c6a088890eca0164292cc350a33245c5d040598b6e16f483f805887ff060c1f4816323ce120c36381c50b6e01dc846860914be069c30086330fa23c8c44385311f8e2e846188b710a4a12e461a83ff1552494428c8bfe8977391c7a882391ecd123e3ad8bd2834b18047e1842082c701dc84683e9034a3c34048854d038a123c25d8b9f17a230cc39d85b121de22ec7e38b7102c512ee24781c500ee3c342a68091034a42341f485b502c60e4c0d386011a7a18cc5b78885110e3fac40184bb02b610841ea80b3170605040bd90528977170c04887df0b2205e42578cc50385123e03b908d07d230ec78680910b86060c0d1815b038a01dc2a681a507d216d452f81a70c0218cc442888711123fac401887d084202cc0a080df0386162439c41c580ee423484f41638b8618945148a3714b6297439d817b0eb616c42fd913b0fba056c35a8162834b01dc1f486090b7a06940488b050a9a2d8c22b90f512b612ea0d2c1a500ee42341f48c25179216d48518a56834b01dc1f481a50a9a309a0d2c5bd071201dc786809116c6115c87a407787d230ac0d2848f07d2182432381c50f822f5403b8cd5186901de0e2860907d2191c3e081a5091e30d461f8bd312ba25645d0840900ee1dd61c78b268c8f069424783e90712191c61a88cd164d191e1c18ba08b5f056c2d741a587d218240d286130c8d142e2cd81812129123e49a8af50c120fa428581c50f82123c43e8c3f1b4e2f4a247c7c1187e16dc2418bd302f643bc41c873117fe321c7f48785009a1dd20e2c48f03892bd61f48c2b126a0fa457a87d10e0e15245e588b910d22f3461f47758c2e1dd25e6cc310e1a456a5e5c3e9071224d42db8bcb0eb22dac5934bcb95ea0fa461f4b9d88f616a257ac60907d2123c3e08c3a926b18241f48617034a191e7ee8c268a1726ec5d0448f87d2142c2478647126a2f2c8a68c28926b191c247850b0c5e06941f485370bfa36445e785b50c6222147f590f114b5191e247850b0c5e0694241909f07d22e649338b9c891f142c31781a5213e0fa424786471852296448bcfc91f45191e1f4862f213e0694285848f1b2230d2247c5b517322e7429b85fd089e18c4444838910fa217c57a86b9215e123a285c3e9185616d42fe862f034a14dc31883e90a1622147f58a5f034e49fa285c60907d218bc0d283890fa2185c2de81830abe18ac3b285a908de479c61585b50a6e17f4318888900b316f402c45098d4a1b0a0d2c1a50fa10bfe2fe8508834b06940e2c3e9187506961f481a50122309a0d2c1a507d230aa0d2c5b5213e0fa42fe81a507120714613876b034e18cc44288871fd6200c285815b084202cc05d8b6f05fe052409f852901be191c48b450b8bfa16d431988851fd60fa43ef88750a151ce65d087391869245e5c1885d179d142e444887d110e3f1c5c18bcf0e76498c48b876c838b0fa40d283890bfa16d467c8c27038a056c3b581a70c6622144438feb10d2200c21080b301762dbc17f8149027e151c06f81c30b0e05ec5e684b50a150716304861700a216f42af85fd0b6a427c1f487df20f615d466c81790e62111c52f81a70c6622144448feb10fa07143b783e50eb63e9c49a8361205906960d285fd0b6a0fa452f81a70c662e6e4428feb24fd069684f86090efe0fa40c181a5184e170c806815b173633fc0bb804d17f230d442e8ba097f314a473a8d8a9737427c1f48ba114be229e1df8bfe834b18245cd88a703492e6e0c185bd213e18ac3b2855f0b5211bc2fe85b507d2309c87e8a5f0c6622144348d8b240e2e6c1df8bf8a15f16143b9509f8ed60fa461d86010b6a18cc4428feb0706069c1f4927ea0d30f0c5b74ffd8eb643627d3c5890eb607145dec3ff17793c361f48c269b3b029c06d4d3d81260bfc9504d3988e2039c28744bb8c3215340498b6308ae1d0425586bd09761afa698d07b0af616ec8054cc584d24ad243cc53118611dae1f48a5e8b1716f48b0857508c200921f4ccc510f2069c3b583e90b6e182431283cb071234c469c86130b8219045c48d83177215240bd83ef1f5a2eb47dc880f08e2173c2c54d3997662e248de8bb89a630e241e587c1176623d45c44cc7809605da662c38f0ed521e63b583e90c1234c466285b70c4a29ec54086130b821d641fb83890c8229042a4817b14e611c4663887911720d9c877838f067628c2698c76b1a624aec1c48a409a631dac1c78a30909b21348389254998b1f0453d4b3d841e288a43cc759106e422c43c88d319892cbe3ed90ae914720fc4514873859e3c6a3b5c873034e1dac1f485b70c12189469c8b2f1a623f9c5878b51169205ec1f78fad0c2617043208fb9101e15242e7858b08e22cf2698c8730ed634c2597cd390ed62cbc3044d3990e61dac6988873113e22147f58fad0ed62c3a698c38307962bf2597c7c116912c7631787d0949715d484f907a90e71dac5084525910a22247f5887d0a4a07123b5c873034e0fa435c85b70ed521ce1f488730d722a049528d388b931d6446787730b92) (ReplayFast.packedGroup 6 0x316062839116cd03160f3809119f2157c18092a10b86117c06580c519fa385c5e4817307220e1c7b380ef0ae6185c6d7881d08ba0ab416e806304a90b760f38181070e0e445e48173012233e42af85c319c637bc09184af206a392432d86a5065e17a421182dd209e109c6f3445d85721e9c7de8783050109560338a8d04a903be04881e7060233e422f8cfd01de0e1c5e4817302b602cc94d92a11522117445f8a7b03ce0c0404892a108be02cc67c8cfd1792056c0b98387152203bc22e88bf03ce2f240b9929b01220c049508a0b17520f6462b4a0b834e079c1c38bc902b602cc94d860b037e20047f5887517d522fe2da8a0b034e22fa505ca0b0bfa16d47538a431476289407384b50e6e18c494988850b0a45d256dc5b521b9282e5378a2b14721cdc3ad929288bb2a4404881e7060233e422f8cfd01de170c5e481730196031470b818107223d9c1c3815b01664a6c9508529028e12bc25480df00c61ad422e8adb0b6a0694572875b0ee622e485a8a0b0a5a3ff45044a0b9ffa282a572ca3b0a5a28e2210c1a7208a108256dcadb17da2d2c53e84051ffa05ec0d391f895b72b6c57d83d9141d2b6e2af88110a112a4604881e7060233e422f8cfd01de170c5e481730196031470b83911ece0e1c94d855f2542391c7e18529028e12a4031881d15b62ad45558ae51522089439b8f611e6a090c71a4adb954e2b6c7e4852d07b227d27e4c3d913ed2b6e56d852d15ad03be2a380ee9f872b8c7dccad515d216d4914888910fa2adc93c8aac9f4f18042108803110e18d2723c62d01da019c419445f83ce024467c83012542170c09f8e47071a0e4422f8b850156385c7b382c10daa1bf422e9011206a12b27b3d021043e1a1c2564f5194823c361ec8b889d4f29fc3ad92930e6e28c222fc0910b86117c92881710af240548f14e75834e16d430091529ce71cdc9494e6d976647ec60c4e538b6a4452723c09103ce0c040a48551027e170c2b9861700a226ec06f8cf90abe0e441c3821f05820adc7f280ab194a1f0c012818100c637bc5878b49152616d40bd8e47222a2852723c5b5198628426f7c811211e220a6d7c0910b8612a425681230d861a9c4194d8b83ca3f723fbc7f7023135563c5852509721664280851722c9354681182bd04312e363ac875b1719350e51887c3078e2eda392c1f90e4a087a6a0c0411a7b1a1c10f4d358aca157c0bb4cff8b7a05c46a84cd98e560cb20e5c1af02f60fec0e5435b86b642b266ac66f0d3a123435d4cc5a3ba012c811821f057a1944055828097ab002c07d4b6197aa2d8264cc1b50f16420c88c83ae830f484c929818703b930ce2de90d29853147c291847d01ed3096009822e817b00c40de80bc97f30d5c6db4bd9837a287a5eac291053a0a6c7464b6196c20a5c1508e6c96c33d2414a8e728dbb1d741b546498dba09ea0b0c64902c11fce25a852f01ca14343f98b609737078c0bf841f17a92e2e2148058969b1d943df459581e216540f285df0bc614842d281d48f6705ec1c38b8a8b9f173c3d688d311ae21ec40685d10395173e2eb85cf01fe072a2e3c70d07ea0bc45a645878a6a12444428b9b0b8d14460e481c70b0e16242ea85d70a22429c3d94bd582fe078c0ed4bcf873a1c6a5e6c2ab1bf124d636a8fca90df1804458457d8c0218ca248c8691fd6124203bc80b00ee21b42be850e8b8f18d418d85c710dd172e49a88850b95007600b801d01ed16560f28594979716b48e0476b836e1daa304c5ad0c1123f63b09150823b047447e4bc98b8633625cfc6df208d26161bd839d130a3264140406f8b6e01ba2e6c5330b9912c629584b0965734b4442495582f625522e5c0e30a6a2cac18d85cb0b8e15f40e391331fe121be2c0886e9737172c31a486f81c621bc286445b81c614d4595863507ca22143df8feb10d21c2422d4b2b8a6a18d449a88848f5f3fac82f87af0f62175c5954b85857a408c15b4b838d121d4a592c44b088e140a582ce5302223a9a57ac5650ac60cba52bc5970a4121e643c8c2692ab1d747dc493590d23fac07181c9038e161c83648df85e22722466cb85209a2f62464d2631aaa1352354c6a90ed1218607091a68fbb011c6f74485a57612123a1c7450f4d0c7e18f87430cd61d1c18f47998ac246923c7cc270a7a275a3b5c32502b11ce62a1871f8972148a34dc6fb0f4d171639d90ee890b16d494b83ef252a1c840bd88c9085a34d43ad862511be18cc7d1831b0b9617147d2880910fa422c43d877306d61214338869b047e1c7a323c7fd10ad18262fd856a8b1714d45ef45258c524322230c4610ae9116e22d8535228d1246071914708b7161c28743ff897214fc8b141c59b5e22120b1c66b0f1e425a075c4b501c6116a03bc80b1fd621b4442922a80b318241f48077211a058c0e2805900da023c0758b9f0332423459286b914ba0ffc619848f8e762dc485d876c87ff423459286b912aa255c30c85bd20fa15d439887410e8a11341ff846f08e230bc2a1875522f61f42075c0eb00b2066403b85bd20fa1cc402c808f02c616dc1f491e714be430430091fe87ff16dc3b688610921016603b908d07d230ec02c80eb838a0fa41ff405987d2297c1f4807702c616dc67c86090a4a0164247815b02e203ac0d38601173618c2075c52910f2297c4af895b0972))) (q (q (ReplayFast.packedGroup 6 0x15bc0de8e588adf06f472f82371cb515462a88343068a0cdc76845518aa20ce41a38f4e8aa33b0419d8ec48a8f492c150828d1cd507260bd81c88933170c70b8025010612a2093c127092f06c40ea40eb90d23fac0d380ea88bf15242ca44558122170c30a8457137e153402884a902da385c063912088431d7484e4165829a15a43908165115a1cfa201c1650c8e11521fdc14d02bd0d4e347913882f30d4c7ce414f802a006c07d40ef8016100a062c14f02f20e445b3838d01de03140f383010866117c1d4827504ee0b7421080cb06c2413c1d6878b0f910b76004801502ee2f220a7c39116ce0e1c1c680ef018a079c04883012542170c1fd814f1792068c0be832f0ca6196c33082dd204240a415b800b0841053e04881e706020314077838d07222d9c1fd81490a8e04fc0bc8ca5070e4a842e181531f3a194c32d86c323a212b423c814f02ed117e04885511fba052486183fb8196260c24c417987222d9c0bc80ef018a079c04883012542117c065849902b6125c1c88b67070e0e340f3843301d22ecc04885c303ce1f1c2a887c5028e23fc06f846f17122e345d785b123722e5c55787b3177618941fd85ce892f079c077839116ce117c24c815b0602024495080c502f2032c1c38433092e03a42b787c70aa2051c06f857314720efc5df45738ae6303c8f08c0a8ae747ec3ad8ad123722b5a2b7cbdb15a630342df8c50893302442e18bc9034605f467e449783ce0e1c1c88b67086603a424b84990f8615bc8e6875b17d5126624c8bef239a2f8c60991b718d515be63483c11825125e04881e70f8e15447ee87c5028e037c24b8e4f15c2305c8fd8be6892f47343ac875b17ea47a41e38bc688bf0e341c884970122079c18081490aa204fc1c3817908bd126655a8ad315ba2b9c3ae91cc88bf037c22f8ae2892f0c040f38091027e331486f445f9cda2faa22ec1510375072e808903482f30e442da81e701220c0495080c501de2d9c0e5818102fa33f421181490a5204fc06f818302fe05e43188885110e42d47e3845d08be39d45b8838d1559117e4fd8a111ffa290222ecadf1ca629da211c5fb0bfa180453541cb83ce024418085c30346072c065804b058202442e181e70346072c004804b0602032c00582b70daa10860f38091229e3294140440381562e120e5c1cb03ce02442e180c50346056c1c3838d06024a845188a4114da472c53b41cb8122079c06285c303460e342118651039605dc20183012542006c3278387002a08c40ad842108ba220c81087c3095614a422f872e88bb02440f383012542031421181cb0b86477c328838d034605dc00d84c50806108431581510aca056c1c3862f092e40843e184ab0c3614a42fb845d0eee02cc09f80df1526180430f81a70c6a22144438feb0386160c2c4817b0bb2233425a8b08892f02440f383012542031421181cb0b86477c328838d034605dc00d84c501de2d9c20184210c56126400a81510aca194c31787c30c361d3c2fb86950f161e2424b87b48933193c1c3838d0b86068c0bb8015046205442b286531f3a056c31786e30dee408c3448def0c3617dc3bb8ee315fe15bc57c440382a20c048fb81d5080633140918d7a8843108c32781e7070e0e3404885c3034603140bb80150462006c0e583012542056c2da842108be0692210c499110640842558529084112667f38a8f15164734541442195be2174556440382a2006c18091f703aa331414081231b820ae20e5c1e7071a0e1c04885c30346108c329865106024a8406291df02b62d9c31780ef0d6a1a043418177002a006c2b28151098a15cc3c08499028e052406f80b30f061e243e184332402072c201860115b62e3456d885d17d1100e4fd8a31150216d442e84031499072e3d2842115ca4adc0e5880f11b2436c54047a5954e2bac56f8ad50f231d648e64421834a16042104789828e1314317861b0bee1e4491381008f07329408047818b86068c0a88565070e16a435187c30aca18bc30d87b48ae718ac3e485e70bb61e9a211c1e7070e0e3404885c30346031418092a123a2087c2118477095a12a435a86a70a521e04352862b102215cc2fd85fd16651e062b281768ae73f9c56d445f8166453a22ec38d070e15ca211c1e7070e0e3404885c3034603140bb80150462054c0a885650036087c18092a123a2477c0ad8b6701de108c059845d05721e048718fab0d8637bc25584ad0a52048c2d1859d03aa117a3c0c1e7071a087c180845d057202442e181a3018a4a848e8862f0122170c2199035095a168c3c487c888bb079c1c6809106024a842e181a3018a47440bb801b0aca05440a98423070e0054118821f23be0ab405981e701220c0495085c3034603148e8815b070e0e345b380ef0d86220c25584ad0a52048c2d1859d03aa11742b9c5730e5f3e9c7dc45739d4e280222ec387071a438c22f866b0ea209dc22e85f90f8615cc4f48a0113fe28342df8a028ae70e1c1c685b51fce06948258a830e762a3a22fc3870cc21cbc26287310bee17e422f85b520961d6c0d28a8488bf28048848a0c8847087c0f3809106024a842e180c523be2d9c07782c1170a1b0c36a84ad098a19ac37e85a30b3a1e0439787a50bed0b7604886c323c509563ad8834818b0314077c1f903f6197c32b809106020e4436188831235) (ReplayFast.packedGroup 6 0x16dc0bd85cc82f31cac0bc432d8ebe0cb20e1c1c3110a16043184c138a9a14025f1c22517c5303e1b98a8c88cf01342334c0da1b2479483741af835e20d20cdc19b031e16a25f6c22d133e08ac32e800901112f8e18983f91ec51fce178870d0fe51b962668e2883a7074c0548c2901f9100e276901682cb15a433b814d02ca1b94201473f8b7a41ca017c28d053a1b8c1418ed5005e120c5f68ef517c6011c14b8eef04b61cfc10c83551d611cfe01c873e97e700e47074bed853a3b541418ffb04b62fca017c29d1daa2fcc12d829d1daa1b8c141802f1df22cd45f1402f853a3b54141802f1167012c1aa8218805f2fb470d829d1daa0a0c7fd8ef5091600bc5f986e31d622f8c39fcffb1dea19dc0238fd304323bf419a85691c1e215c45987970e7e1c841a48ef098171a7424586ba97db2fb45f9c2971ddd2fb614e8ed505060104371825d17c604bc5f64bf18026034a5f6c57301a52c660a68b1897c72f8c72e828d1ccd2fae76a828d1dc12fa614e82891df52db60208b6c97cf0a2c14d8ed48ea719843a94be594d602e44ef4be385420a2c77d4bdb81b22f6c14a8bdf850a39725eec2830e052f6e06c8eef0516397a06cc28301b122d62b48039029a1c841a088b497af07a402c4ba985e223025c6c79325091ebe1fb87ae88a719fc229917d03e12d7e03180fa961f013c90e4ab783de05fc893450f88e214cc2874a418e1a4442426c84d085927262d8893f8e6a1d6487f480b9b8e1fd63cb8dcc8b170fb417889bc87ff1d043c28f9d0759058e308854109f9046630b85f681e703cc5c4858b07962902079c58b14820ffc079858b05da2c3a079c321171a2fac2e08b5f127e250407981e902322adc0bf87b520ce049c07690c5034504660f48ba881e72e345f58b5f0b16058c5f989c901e62adc1fb80e11482069c29481c71016203c43687f511b2046405b8bdd0a9615045eb8bdf08e23fc42e9912481e7162c1908b8d17d62d7c214816317e6078c3da8b3301e62f6c5ef40f3971a2fac0f1817f0b1629044e485c116be10a449f89410a8203cc07a8bdd004a02dc0b7838f03460c349118e5e97b71c345e9cf0717870e3c1864ba99716162a5cbc17f03be32725c6c1630b1618bc5b24b5f8b162d7c0b18b6588521f425afc58b0852058c2e08b65139207a45af4b6596ca078c55b858b02c62fcc1fb8d2d0b16211493a8b0e96cb162c2e0842902c62d7e32088c78c261f2a2c5cbd308b22fac52087c717e20e34786445997a6162c5b284591481162e0b18a410c022f4c463922d111221f46c185b5018a162c5eb48df81c221da463c9c9148218040b18bf30b6a360c319888520be34b45bb8ab7194a2f0a3dcc3a9075e06dc92e458b87222e3222cc38d07aa2e220b1c8c702c62f4c65287c317862ea45f841639482231c0b189c910ba0ffa093c17f03be419c09390b882c729040b183ff87722f0a0b1c10311be231c0bf8419224e037c5208b9717d618040b185290c6a221c7e387f7016a02dc5b28bdd14820f4c1e581bd17e22e2440e89bb0e622f2c5f2416394822e5c5f5860116be2f0c0b188c702fe106489380df10ba27245ed88df0fed058e463885d139205fc20c9127036a24fc4a0853d0b162f5c07980f502c614ec5ee416388ea170c31584b907fe3ecc3dc871121fa17742b28163004a116404684a88fef1fdc31a4bdb918e05fc5af8bc30832449c42e8b9708521f4c4e48a41016e2f7405a8b6501661e2c20c81b50df618647de83ad1aaa053c7254bbf8f261f4a5cbca410f822e5a5d4c3c71481231e4638beb17521f045f8486196ce3fb44304ba997522efc5e94bc981d620025dfc3d314812ea646387c517d5231e5d48bd314822adc30081a707e60f2c4638b8921aa2c3e1c78b0e97530e343e18f5117e12e5e1e98bf0971b2dac5874b6787e645ba5a5c3f505fd23fe2ab88fe8b47168c25444938c321bec2494b338a2e1c6258dc69107520d4480945098d0e14221adc69106b52c260da878b08320eba573cae71e62090425d4ae78402091c25d4ae58eb21ec2570c22d151a473a56ec6810df92b5e30a845709f52b4e57a85f6900b069c4024ad18146035255ac26703450bd62b18330800f001c4d242f385e62dbc59382f513ad2a9e05680fa9523397c0828e1c951f019c4414a8b87e60fb41f38ab094774014060488b8c56222a51cc1811f7515de3dd85a8853f0a7c33c85769417193c8e449e99fc6446a4c1c98313bd126e24d805f0901142e0be850a93071cd48e3451383a6144a48dc0d90c32029a466c25f212122fe041808d115b00941b08dc8912f01ec048819322e521760ef90f2903b186437d8fbc9023074458d4191833e06442d4461f8c3e019a3dac17f03c63272385c6112539172638583f10eba16d43b785c9112e26f23d9c069045d1e962da906119511e268cd87be8f0700fc52547818c1e00fc835477781920344012472f969a1d94935837c8e030ee483445bb9c7a15ec83d84f70b7644e234ac6a72039191e2b085630bd617b4639446b8d0a11aa265c4cb0912114231bc2830e01187e1bb8fde8b9f0a0c18345bf826e0c322cac29d0c6d160e1cb839b1de5107e20f842485cb0b947838eed1d3d0b962c182d505ca3b9a2c1ce9b059e3a5a2b9c0130016025a2b7c56f1d663ab411b8eae8adf)) (q (ReplayFast.packedGroup 6 0x22d620c8c9881df028407741f1807607c233dc67b1169114e01d84528f0316e43c044cb8cee132a46bc5fd1aed20a6155882891930d0458c48a38d9e41d22cac3430b2921ee33d8bf28f1b095c58347138f1a1c4a43bcba700ed219e5f0807690a7010470747f3855e2a6a3f8c2b516891f3605891d48f57322c03b4789a03a19647e546038c06232218fc619063d06b630981ac8a2b105c28a426b84d633ba3bdc5fd10cd1d862db8b6a884305ec21047538372359a2e2c5b10b891c4e3b092bc8dd7067413646cd82fe4944074461b8f1a23f22e5c26317f11726366809d10a6216442d8823114a1fc40fa86eb078e03020f8c67f23fa07c22d5c7bd1665118630a84608b4f19443a944d78a5a277222dc5c3011a068a195c9ff044a289217fc6750dce228c1ef40e3a4020cac785407780ee2414071895f07a6261a071c07705fe038c3e442ff871a241417f889f111221f42da84d7082201dc33380230c360cbc07990ef1252430c61c42ff81c625f20f5c8830b4d038e33380770caa038c3a684470e960d6445440e380ee261c4b982ff0b56116c39a80190382007c63f80f903d63a8407188e88b57111c64382ff120a069c03b83870b5625e449e90890f8a25ea2d5c90512e60bfc03b83870c4215742d885ab08e217244a1875b02f621ec4048fa10f8a263a2e4c73503d61f144b986630cba1c4c5518f2a8b57069c4b389390f8a42244b444918cc61954248445b888e321c4bb43e990ee0eac221407789ae1e1417f897300ee16ac2e487c312fa257c48283e90c0223a4757845b0b961d941f780f28b9301dc331865d0e260bfc0e08973003e00640808aa312d916ae03b87c10b561f1c4af45ab8cc6197438982ff038225cc00f8019171603e447480e31d6501de03b85ab0f8225f22d5c07705fe07044b98663003e197400c871312fa18fc46b896503d203e42d588e901c6262a03bc0770b920bfa30dce4709ad17264af8905090a25041c183cb125d01de3e3897d0f860bfc4b981e700ee23ac551858680ef3abc03b45ab8a6623a217fc9130c5a05fc26b85c905fe1704875913085ff172448984d7194a05fc17f862d12e6112c2b0895713021d6430d9057208644c41f285ab0b7a170c221870d12ea258c46a893f10da25fc8ad8c028c370bfc2e489811226135c652895712e6112c2b081df1202239c3f982ff1226240426b8ca507a6255a2e4c9130f12135a17fc9130f560bfc652894c8b4f2d8457742ff92260bfc26bc7ab12990bfe31785a705fe1f3426ac6170f310bfe17f8799156d0bfe2d3862f05fe1f32221c70d07ea1ec217fc5a70b6a25cc22585611942110c4a888f912a625847018759110e3f1c5b8892504120bfc49b444388961584650861b0bf2169c2da87ab12e6110c26a875909ae23ec46d896b113e22144438889216a417c7e3887d16e2249c104893b21de41741f887330ef617243d844d78eb22d2c4b944d58896158465087930b6a110c46e897b12e2242c25a852d1c062214443888910d221947e3887d16e224cc10489450eb643bc3b987330b8626c44b484d709aa456c05d90368c37169c2da862f0c5a25cc6418c8f12f625c470188871f8e186c4858b711cba24ca647cc830b4e25cc3ac862f0c5a0044011801f0032186c74c8079191e082482688f09d333a643ac8e9f169625aa74fc89f110e3f1c3168b711d3e39744934e9f8eb22d2a74cc5b50c5a254447c89531c06221c7e38b71124a39761048c8f82fe44c2641c44b0ac2328455bc5a721cd25be55b92028b4f169c93b4789883206d400f801902fe217472e45a788961584650896f0f1610640da86630cba169c38b87888b4f25cc2da8e03110a21a4296844b0ac2328431780df191e47bc38490830b26169c7d48965088e1124641812b024a12a2641c55711ad12466418e99092125b60738e9e838f069c0e347f392fe32843f9896c992b00bc7824c03994225b22c2c7c512a115fe29685fd0afe1614318914b1f9d262e5518eaa8a230fb4216407781ce1c3420580770a2121de07388768923111c225854f0c2213f20e1c601034e14d407180770922070a3d5c7ab1209235e2e184470892129c254809519291eae768860112e63a9c2da8ead0f56235c838863124ae14a46018eae8f571f0c3d5898a9da325f475389050f8e3ab274cc0cf0dfd3a5e74b8e9905b63a7a762c41303ad3b0639a8f269d672a8c74f4eb19ee20a4479c4eaf8a6a23a2756c3c7130d3a9e4af83b912093a6e2b084490b7a222a736c73512a507960f290588f571df43ac870d0f5539ae4548cad190d397607d81dc9aef16b46bb4b178b063c2a2a3cb170a8d1e663c287989cb70fd48924e4f8b7a15d23ccc62d036a1e62723d217243535063078c3897d709946a04be997d22faa71ec5ed0bce16a271ac61720e538a63b287d09c37045417d4e0f84c22fe2704c4ed01a937be0838e0897ab05dc0048bd49bcf186429242ff880e0bfa6e4c1d50be642026e0c8d510da456a6d7cb7d18d31f1c5b78c69144535ee08d8a22998b17cc27d47af8f5e416a639c5b502f6038488a46dd82f6464436e4861816e2182635c7c516dd315e5b78a2318ae31a608d83cb16b70e3c5ad4c5787a62df2463c8c721ad174687987ca8b9b173443d85d123012f260d38bc92195314690c91d69853) (ReplayFast.packedGroup 6 0x34540008d5304b63fec6cf8569005a3224015855f0b2e166c2c686b5091612b45b981a3087600dc65d80470fe208646d48335069205946cc40378abe2dcc2f585dd016600dc62084fd027a0c3a01bc0bb14c500b60008d53008209742f785ed0abe17745fc8db1033234540168b6d19623fec34683491b3e36a43d38d99076215a43cb867b182e0f0c5be402d8002354c0cc8d15008209745fc8db10bda17ac2af85dd055e0ac465d8da90f4e1e5c0de8a790ad2367c87287ff093e1402000cd33033a01d46d18c8902be33b40868053005a08042418001153a1652000c03700ea00046ca826904b108060008d95251e00da0afc0011b2a19e401b80011b2a3934000815f1b2901d60008d9502be00dc0008d9504d20c3400089731b2900de64480370402369403a848d041611ac6d140759b4a322401682470b2a206c421867304ae368c03a82fd1b59095e15d8c89005a091c2ca881b108619cc0008d95006e044c0868cbb19da0acc6d48cd504ad01d66d28c89005a091c2ca88190fca0c14676805300e90c166d282bb020632241238305006e08042cb858d0a2e47cc2ac8465095a13ac15f42bb991200b40008d950ce6091c2ca88190fca206c421830b1b4600dc10082bb041611ae34782be8617123415dc07300a6015467682579aea094c80e86970d750006644802d0486165440d884304ae368c0008dad059e35d41698d9b0f1a3694339848d05f9000664482571b4600b4121859510321f9415d80011b490aee64482571b46045c01682430b2a20643f2855f0d420aec4bb81fb001e35d402a8073090612242358d9e8577322412b8da3005a090c2ca88190fca21641748037040236a415d84cb12d2367a12bcc8905d2095c24189751b4a0c2c67682cd127e35d2185c2570d82120c182851706161562360cc8905d2095c4ba8da50d8236b212bcc89005a090c2ca88190fca0ba401b820112d633b443f8cbb0576044403980551aea25ec6d2868104ae403a43fcc89048600b42ca88190fca25ac6768305024621fc23291f31b4a36b416788ea88cb00dc141846490ff090c016859510321f944b58ced1036210c33982fd1b5a21fc4ee8d7492f700dc141820119760aec84292611b5925d601b820104161a3c15d430b825634ca182c30506163222232c4c709da07c46cf430b9b2a0c2c232493f84ae1b1a360c2cf1aea095c35382d5203a33b2232c02d0486165440c87e50bd6157c2ee8da30002369449f84830912367c342846b08ca012428086c10d4e1a844b6c97b1ae924fe08b802d0486165440c87e512d601cc676805511d735d412b86948003045c121848d00010c16644802d006e10f4182823504d2094c2ca8da51aea206440d80550fca210c1858da3091a33544758da9056632ea347c55f0906122c6cf84eb24210c16182830c8b2b00dc1418f9b040a19f433983351b6200ec6d2433f8d4225da182c305061718fc69943058bba16340f4864084b332242cb858d048e08e46d28d750d8e1a9c93284a88417157c4b6403784b21a3c1298d7504d236941828c89006e19f4016893f067e082c40c87e500aa1654185810300e612344ba4305927e165412c826715de0a6c1828cba927f08d4347c595060e096233cc1291a6516560af8258806f36c401b855f0aef1e7c4f4415f887634ca01bc93f006d00ee2b1855f0aed00de6d48db104b200ec1ac8d15006e165440b87fd1b620d346cc83591a2a0cd421e8b6f02be0f4c1fd415f887a36c41ac834d1b3234540a68b7d066a057c1c7811a807736a433c85630abe1d44341868f1b4a26c46cf803b1b4a09645778f9b04ce094c40d8c891aea210c60549dd8d3a1aea4d8c2471912263e0ce8d3284b309646ca498b8ad2345219fc335067e36641c48af492f30e04119425984b23694122829115de0e445b7842b1b362d6c2b28335066e0d146cc8db106da497212cc29104b235d411b8aef07222dbc2158d9b12f225ee1678dac92f31ef43e58c690fa1259e166896684b30a442f785ed04ae2bbc1218c8904b20dcc1b78d9b075e36642158337072e2dbc1bf8b5692ef158c2b08681230d10e669984391b3525d66d18973827a34ca4b8c63f0fa525b6241848b091a367c8af8da292d7014c085807292d3157c024846b0806120c6d18117000101160228d34883f10dc3de841e92cf400467649658f3e36aa4b1c79716f9074e082811119da34cc0e98d9492c31ef43e5494d807a15842b280a122ad25063de87190a4218fc3e8493f853a0a246d4493d927a0a841468e76927b3a341458f7485330a4c14c8d6890230a0c18547b7a0160d6c83944358b6e23020e9c1d1025210d40e984250c730e2418641d3886a04a40e881ef0c7e18e42e088110f76074c31485eb20310e8e2698de883a704a43de81d310221edc28d87bd0252074431f851f0bd60e8a49cc64f0ca21c52268c4d11bd924de00c801f01ed24ce5958fa29253170c04a90548a3718a42cb851b0bed249e5d58ba50a722712260c015003603da1d1c3a3098203da1d1c06100ca18f41d149258c7e156a47ec715207a40922bbc6830ea10e8e314857687430e8c1d048eb8052044c03948e785e2278246ecce71d0d236e0da9182912b257c17888e88faf1f5c106487f8142048c28b8b5e8d3319bc34c889510fe1aea14fc033053d))))) (q (q (q (ReplayFast.packedGroup 6 0x9be2b185612331057e0de8a22805b00b413782e90166057c14342c386d2083433e8dfc850f0a1c51182c3037a10e2111c0330062343a0fac4cd09a1057e1a482b6805b00b4188828704de0ba405985630ac2346c0de81f504461b3c51182b7042e07e40af42239ba602cc2f585dd1bae0af42808ac283eb0c4401682c51b9e0b1c2d58cf482bf19ac35682c31af900b601682c9061500b618881f502be00b40de842b04460a1c13782e901660b246f28d4906f60d2415b8a1906c60b1c41b8d07101a07448cb89ea83eb0c440af82c503ea0e5418a41f5837a00c4143809d04de0cd42f785ed07ba10c441e883b10820ec418e82c9058e3fe441187ef1a0e07d405e899f0c8604441068ca3049e35b218ac5630aca0b246ec8f331bc90c461cd85ef0bda09bc18883b108620c5221ccd1305920b1c693825719bd10c6143809d04de0ba40598335037a286c15b820f14060bbc17680bd078b26ac1ee43158592349c18a82c31a250c5612b820a86170b0c6c743058ac615848c442fd849e1e5215dc23f1ac9095e35691552039082e1638cde82bf0b2469340738592000201bc103020e025c02d8cde805b0b246ec402b88a2120c36340018002354c0168355006e00b40008d530bde17b42af8d1502be00ac1e883bb06920d5c1d88db10f2e36a415a846d16d215a46cf402b82be01cc68a8037005a00ac6ca80011aa617bc2f6855f0416083c5b78297078a36a42368d9f06920d5c1d88db10ad22fea105c15f0f2601cc0008d53006e00b40158d950ac6157c3f88da9052e1e5c5b78db1042e1d2a0afc98f1a2a01cc0af8da90056365414b802d0002354c1a48d990bda17bc1d883571b6217743d38b7d041e095c1088d9b042e00dc0fc8c890416369415d83b9165208f46ba86a7181e191a15dc0011aa6011c0158d950abe19ec6cf90e50806033c6d181171339095e33a80011aa6157c4648c17106215a43f186ed1b3e131c872421188560e5c600420b991200ac6ca80011aa61ad4124820b03a62cc20afc0731a2a00dc01680011aa617bc2f6855f056a1fc42368d9f06920d5c13082631b320ec46d88c891b4a074c33d856909161c0460240759eba20b2039c38d005900de01680011aa617bc2f685eb0abe177465d803700e6057c0cc834906ae34546cc83b11b6206f403a8d9f21ca1ffc24f8ffb0a021bec53f873514ed01d62af856900ea29320afc391006d01ce01b8391191200046a9802d0056365465d8295006e01cc10b82bd02be3694724900f12d9057e65d80011aa600b41aa8d15037a17b42f783490762366401b802b1b2a09245018075872e10e2039c02b1b2a00046a98aef049208f46d28d750d0e1a9c1bf917f043901562b4867b149a0eec52d40378056365465d8295005a0cd40008d530bde17b42cd858d006e345401881bd06920d5c1c18d99076236c40a683fb0e421fe43fe87db0fda0c54457839719da366c4c79001034500de016800106aa354a016c5650ac617b42f78037005a0ec201bc02b1b2a158c2b283311b3201546cd842b072e01cc01b8c890002354c023802b1b2a09646d281d30492082c58a839117ed01ce2b280011aa6157c6638cbb0ac615941988d9900aa366c1cb8d15037a0ce451340558ac615941988d99005636540008d5300ea0d7c02a8cbb052a0dcc6ba80730082012c6448d15047a06f419c8a17042227fa039ccbb005636540008d531aa209641308da519120444014807280ab366401b8c890002354c7888da9008e0d7c0158d9504b20dcc6d28d75049219bc10580550d3a208488740758ac615941988d990002354c2af815f0ac615941988d9900ea32ec01b80011aa6011c12b825984c634f212bcc890002354c6d2820b174a074e2af85970b1a12b425784ed21c900de0008d531e2200dc6d480011aa617b42af85dd04c2214c0cc90211b621e9c68a8d9f0f2e15a45d840378002354c130803680eb00ac0008d53016601d4644804104c2354203ac0b30ac615941988d99005600046a980751aea074c126825700962e1445942578002354c126802b1b2a0a540598d15037a285c4ff8b85049200242188da48403157c2b28cc683a700046a9824d006d01d605985630aca0cc46cc80011aa6157c03a815f867649346d840758056365411e807502be0e440158d9512ce34ca0afcda500da00046a985970b1a40846cf84ad09162bda03ac0011aa6157c343807504c600ec8598d9f15f2262c6d84075805600046a981f90ac615842af90e50ffe3fdc81086bf0de60af2039c02b1b2a08f402a80011aa6157c887881f0fca01cc241848b0ffe367a015c0011aa6096c0008d530bde17b42b1856500560d24198802d865e0db41d7402b8002354c01582b11b520abc65d802d191217bc2f685eb0abe17746cc83b100ea0d541ab8d151b621e9c0de879714a619ec1cb8d9f1b3643943ff81d30a0215344ce40758002354c0158d99006e17b42f783b1056236a41578cbb0bd617748108d9f0a06134c5c88075072e2e642178d9a80eb17742f590210a060ee451540378002354c19c833b1a2a0d6c6d8402b8002354c0158a1d0002096c6a9402b8002354c6d8802b04b600044598d52805700046a985ef0bda157c68a825b1ff6367c2b4802b1b4a2cd44668cbb069236641d881bd0cf629341e28a208057) (q (ReplayFast.packedGroup 6 0xdcc6ad80751ab902661af824506de0dcc6ea8de100eb0e5c215807480e301c41228243193501c664082491ac90156029823501861e54116807106e60152038c07105a635b2038c24305a6328a02acd5d0486324a029c02d000202640a182350186014c0fe8c2500aa328c80e82d518f101562b08565008201c2029c1bd035608d40fe85ed0ac615842ee824906ae1e9c029866b0d0e08446fe4053837a0a5401880b300aa37f41a4869504ae376c6858df303ee053404d8053115e11143ec40558bba17b43d381bd0166084434a8257037a157c1a480551bae37443cb88aa80ab044403681bd052a00c417480b30abe07dc0a6826f0ad2277c510813f04ee10fc02a426f852a37b467d87970136014c45789070fb1095e2f5855f0bba43943ff849d0a0108466fb879714fd06ae0fe85630ac21b54346866a8133050c11a80c3005a00042af86970d4e02641248dfb06920d5c6ea8dfd03ee1c8414a81bd020e0aac7fd8a210ad237aa083cdfd0bda17743d38df70d961e5c33a86e7120e224a04cc6a7028608d4061802d000217b42ee80991946326c14a81bd06920d5c6488ca703ee1c8405e82ab193e1e9c3cb8907206d02f62af8ffb144215a464b40998c9e08d4061802d000207f42b085650082017410e8025055602ac04c8dff05aa340a04cc235005a00043278041043a15842b281fd00ba009413a889b01560aac2f685dd01320d241ab837306fe33d43d38d0b19ee1e5c1084099846a00b4000864f008208742b0856503fa0174012827511360264141814301860d7c19a834906ae041c05e87eb10560b546ec83191c09050e061802d000207f419a85610aca349c0a182570d4e34841248c7d0082017401280ab0355095e19a802d0002050c0618d27046a0bf463e82491a421a540d5c2d519bd050e11a81fd0ac615842af82231a1e0a4c12282431a4231f434a86a70942337c68f809b020e19fc10688190fde02fc14386d52131030e01680010286030c0d58cdf016617bc1668d130d5a0c4418a88fd19720e3c54641ab8186343421f80c304ae344c1658143018600b400082e9223202cc30e82c11a3a0e741ae87bd0f3e1f2a061c02d000207f40a1826f2232187417480b30582095c19f83950506088c0de829f0596050c016800103fa0ba488c80b30c3a0b0419f822305060e5412b829f05760cd4061879307c220f47fc92691aba0e743cf835c818706ac21480c2835706ac3278143005a00040fe82e9223202cc30e82c1067e088c141839504ae0a7c15d83350ac6157c1ee883d1ff249a46ae839d0e960d7215dc2370575030e0d58143044600b40009119050618741ca82e901660b040fe833f04ae0a7c19a82c3046e08140618814858725846ae40c3840a030c2639010818720643f782f1018506ae016800103fa0ba488c814301660b0419f80ab0db6158c2b085970b1a19ac18286f90d163f441ae8517179e06ac6ef8de10dca377214fc335053e353c1028817107e0f741f0842908561e4c4b08d80853f08d4935836284df050c14a81bd04de0c7411a829f19ca33a412186ad0f2a31e214fc143044600b400082e901660cd404d8107115e1fac7fc82c305820c446a7829f1b190b0e11a81fd067e0b0c18286ad06c7353c1228d8885870cd41ae82c31a9e0dbc546431d84de0a540a18223005a000436d81fd05d202cc19a85630ac20c7445787eb0fda3fe441f92691a9e1ab418883150cd60b041ca868907ba0d7421589851ab90c7636d81fd05d20cd42b1856119ca33a410286ad06220c5440b866b05820e5441f868907ba0d74215898519ed09be14a8143005a000436d81fd05d202cc2f685dd059a0c7419f826f05821e9c68189631a150c760a18223052a0c7411b82cd01660ba42b1855f1a0219cc1b182c106f61e4c2188391141a1cd46d58d0a8863050c1118295063a0cd411b820510321fbc1668d010ce60ba4059836305820dec3c984310bd6165c3de871911fa1f3c2908541202110c614a82cb06150dee19a85eb0b2e1f5c214842b19c2250467b4363871e2c2a18ec2cd19c90c56356871b002625e411743118d5a3fbc28280132559050e18885dd06ae00b400081fd0db60c742f6837b02863484694823f062a4464155820f1a461e9c3cb8b4e82870a541ab834903fa1b6c18e82e90ac2157c2b285970b1a06f41b184310872288413e82cd0ad2004c67d843321ca1ffc7fd888104c2050c4c944398bda1774155820f0f4e10e411f82cd1a0110e650982cd0f2e340a218c2cd1a150d8e0de81fd0db60c7419a85ed0bba446430e82ab041e0e543d3843106c637f2218c1bd07c637546eb823f24d90f8e0de8031119220bc3f083fa86f70a541888431005a00041ab8349066a364c6898d7d037a0dec88c861d05560e546c688c90f2e2cba1bdc1bd052a0dec1ca83e28863093460743e38062364c6be8ce9119222bc1e2c7ef105d0dee0de8031052a0cd42f685dd06f648ec38d8d9319d20aac1078099020e1e9c6c6879714260bb41f14311869200b400083350bde17b41d6861d06f60a541888d811a2635f4674842b006206f41cb83c5115d0dee36d81fd0ac61584356866b042e48ea1b1c23f14210c762b185610d421a1c3354315859a337a188c2cb059a33da185cd1d0e3a33da162c1bd07b90a1e69184d31a3d) (ReplayFast.packedGroup 6 0x3c7401987371e2a3c4c1b4848723f90d46208831d1db61f0c18c8703098e3bcc1a886cf11461bfc78b864f0d161c5c789835f1dd208ec0f884871e2a0b6428b8e9c86bf104478b83190f160d7c1b783a886bf2b84909823500ba07c42458e1e86a310443c5921b1e360b6c1708ee924a63a7218ec4110f861e2c34688290dfe3bcc367921b1e360b6c1648ee91e02092c57043198f86104418c8f19063a20a418e841106323c64779833305163982199c7f107163c4218ec4111db60c741448ef2863b104476d83191e3231dc14d8e608633104418c829d1db50c66208802f05060a847308047014a09f4328918d0716087218ac237047e3b6c78b86870d8507160e292a281f7016c07e80fb0366075a188c7870e4e1efa185c1b5075d0c160bd8e7485fb196c3ea42f587521cb41d742d38c321a6a168c653043d0b1658b858307323bc2161c2c308020fe458942c39606101c59142bb8a9a1bec27f429f8c2a45aa0a7c5c3220505060a78bd4808717cc2f180cd0a8603c427e804302810a6625c90e08527113424942878ad217540df427b83da4162137c27d232a09ec0dc85f684cb2a2c13283f9080a2af2132cbbd1565095e13d875304f9094630b91be8467321c7e68fe88447106446d42178cee00d42284211815603ea106c43f0e0d081634682b116da13ac15887ff1ff6097c25741f78c9e26b20f9c6190a01057e30a8524829b184c66841438c3213f204cd1670012482203ac09900ea0f1c04c807507b21e2c5ca410790ea2e0204cc78b0132294205fc5b50e6e45c4877409994620f0403ac0750bea0264762815e81331dfc05f8099020e050c0a6409b81360df20a1c77f0f161f140a140bf83e602fa0fac6850d0641ca0f9c10702be0e1c3bf878b077e2f14202877f0f16069c1df8bc50b6a44347f588850af9057e3bf8099020e05363c583bf1801050e1df8c1a824b003404b41078efe2eda04cc0990efe2edc3c580992519030e3bf87d281330f3404c40bf8efe2ba205ec197204d026e1c4861e81331e2c3bf928080eb1dfc53f40718aca0bd202ac541097244b4880403783ea0e8c6fa402d83a204ac0f7402b806e00b40008099005602f42b1855f12ca0d72015c099066a00ac01b822300aa01c410288190fde205c41f80c3005a00042f685990f7e01d41858d1d1fca0e5404d8b8d058901d604c8335005600dc111805500e2081440b883f018600b400082d105a6349c68381bd085601d205ec5630aca0e741b6833281373edc68e409980560154174803701660b041c78aee80eb0f741ca8fe480e300dc687802b0132026c01b80c31ada00b400082e901660b0416a8ce5070201d42b1855f00c63f94119864f05a635741ce8070813700dc687805502bd01c6038835c80eb0b3c6a74055852600dc016800105320a0c0618d6d126a015201bc29500ea1774015802d000217b457782ab042e00dc69181bd0992157c50685630e96284c39a8e00806f00b4000802b00ea2bbc15585dd006e030c2f6834906ae1e9c04c8d271a42346c69481f70e421e5c48f9036813306f45084075870201d414a820f0bba030c0168001066a17b404c838506920d5c1c887a716de2df404d83bb017a348c6eb83e31c0102f63cb82cf1b25026e6ff87971c090266061824d0132363c1668d0681330b3c16a8ce880eb00dc061802d0002165c2cc81ab049a1aca038c79f0e95014e6918e010ad237b201bc0b300a6095c0158295006e0a1c0de8b3d142100de0158053052a02cc2ee85eb04ae140c03a8037037a026463e4037959a0a0c13280410166177402985eb04ae140c01580c300ea06f46938d231a3e343433b8071006a228445290030fde11442418037135e02fc092809b19bd026614a80b30bba014c2f582570a0600ac0618075037a349c69180991a3e19dc03840998052044445287ef059e02fc689809b04a21a9c80e8cde80eb28241078a1e80a700b400082ab00560a541318aee8057030c01680010abe165c2cc823500a600ac11e829500ea02640d582ab0d662b3463e81bd0aee02f46534099805a000403a802b057608dc11e8c810abe128468786d5046a02cc2f585dd0132129427e4099837a157c2508d6115ba1e7c6b8856914ed01d614a802b047a08dc17480b30bd6157c2ee80751a1e0aec6408d690942140c6b084d305822f6203ac295005608fc11e81f3046a030c1a4835700ea34846fd8dd51bfa06f434f8721020d01d62ee85ed0f4e02cc2f582570a06026463e8c9f194e06f403a4099816617742f582570a0617b43d3855f0132348c7008ded037a15a453581f5094a37d204cc1f30132349c68f8d1b1a521a7c36584450cee01c43908892813306f403a82cf1c0901d60f987970cea241c53784d31be2374434f86cb0e4240ca015c2950056014c05985eb0abe177403a809921ca1ffc12b85011b12127c1248c848133014c03a8d8d0056344c01880c31b1e0cd46c2867709a601c445090030ff6192c6c981bd06a20fec6be40758056014c6898235005a00042af82ab1ff63614414879f104e364a015c053046a157c6a78293048a090c6c48c850942361401584cd094a361a015c3351a9e344c018867f041a206442c802a80e31b2c26986e880ab0b54672405380a6050c19a829500aa1a9c0de8071046a09cc1af809906de))) (q (q (ReplayFast.packedGroup 6 0x1c762e0861303c6410c3da86410b562f4a381c321172e06d40768c7b0e051c6e076870383d205fc833845f00ee42e4012816f09951c060788b968df30fcc1f68aba8de71d748cf4473877211ca376c61920ed015630880548dd315043aa46e78b521ac43d946e586f6234207fc75d0c463e840bd80fe8d9f1be44db44dd8ad21372365c1e321e51b161e783d31b5d1b061f690d4892702cc24946bf8eca106c061c0c30f7d0ece20c81b507651aee7738f030482387234fc03d0ae60352278c4e509e217da34ec01502fa45ca34dc2b922da0af233fc65b0cfd1a5e8bd80fc8d2b0f2c5ca468f87720f4c60e446b88520f2c23546858bde0752340d1c5183119fe33087168cf303c439c467581e23f12336c3cb07a62aba30fcfad01e517568bb80f50049162e22c8583986a0e042e0858303c6162c63783f50c3e277c17885d50772184c60a864121d61ed4294867501be1c2c2168c53109602dc938461f986a31bc3ac908d08be314c62f866d08862354436915b118e311a2c5c1e302fe30d47d487c10c3d160e61a8adf17ae277c6a385828703116461a8c6707022b7c3e8867913be162c2c1c5830cfb0e0c0794679913e2244427885d182a0f9c1e590d5175e0e3c5a14381986a319c44f88851fd6069c1f98fa5113e224442790d516860f2c5d7838101e519d62e0817f08b22e6c0f187190cda3c1c1868ab5071e050230fc3b90c3d190e076806a8c3f0f4c60b451b883225ba28bcc3508b329dc30f8ca515be190c28b87c3070e10a422c91bd18dd145e30f8ca515be190c28b89df070e31cc28d45178c3e329456f83870c3e190c28b8504829f1ad40a745178a2e146a337c2251ec9190e32187c718cd190e1c3866f18da187c652864315bd19ce90f82b88c3f187c3e18c6f0f8e319c4248c148c3f187c60a466f8f8a319a336cc6f0e1a317a326c041056d12c620084b08c9735ac2ab45f18be217cc1d64647896607ca321cc6f119603ca1d5c8df07564332310c7311751187e1e38c6c8c3b21743e8460d83be415a2eac3d318d916562c580f28b070f2c5d7457791ea03ca2b0c52700ed147e05a87f68a3710a422c451783ce13ba282c62f0f9114060638b7489df1014019414f8122053a276c2c1056e4aac80f44d18e320b92266c7cd074109ee59c8b60846707b494d827b071a1c1c3e288670f8e134426682330a9214a45dc8bad176e2ab45d284710ef21402119c1ed0f8a183c276827b25361f1c19a82330b72189c21e83350abe0e441c3843b09de2a3c5a844ed83da1c1c2a484ed0a0a0f64539450589da07b494d850507b22992282c4ed0e6e1de42db870d1c5d08ce30785b91f6207d411945018816039c52044f58f9a17da277d2190f6e36dc69844ed83da4a6c3e3827b0f8a1c1c2a48c7118963164631870d0eb2456c435887d0ec20e445a744d18cae463c11944cd88661b32265c5c103c605fc0d144c98c221492252c0650b2e17dc28d8aa688d7123423544a1a3b60adc577449d83fe07e42a8448da51a28ca235cb8f17460f1c5144465955212e406d44539d7e0d1c7a5443b8b7a06643c143e19d620a241f044398e4e1da2218c1a1112d10ae4cf8273027d08c611880db8012004c06d44118f0a0ec21fdce8705163dba1f1c1bd0cf50f8675882851e890f7e1ef828905223bba1efced7050a3b521eec4490896147c03b43a387460f7414282971e790f767a4828d1e6d0e8e148829d1a490e763c2864886bf02941af4395a38608721c2cf2d050a3cba1bec29105123d5a1bdc6210c990da61b48cc10516365a1b4c285052a32f21b1c93d050a0a5c14a8e8086bf00f406d41198abe0462010c00f004205da1a8c015001205da1a2c5bd06390bee17d845c866f00bc77d431d8c2e3fdc6288e348633185c2bd4317913e2f020abc15703750c5600681571c810c4635286c485f7002c91a42378d2246320f8c04104310446174811702162c12019c391082200cc78c87c302223b6c21e8f0103e21f145a78b490f2e4a8c2da888910fa1dbc3ad8207870e03ca0f8c237048a090c78b8ee90e46387a088c43d08223c040198f1906321f0c2148395040e07c40888a1d1e39081e19a82071e3a1e5c19d83471e163adc85981530c9e194c197836f169e0c547744207866a0d6c6b78eb706723c2a088c4111e0200cc78c83190f8610a41ca81f11e3a0d5c42986910e9a456458d8ff31c3e081c188871705523c5c8c28e61049204444d441f18f2e0f7c41e882b176e0d541a48eb711923c2a019c7c3082200cc0f88edb05561a3415a83a9241639841a48d6f1e3a0e44859902320423adc5878f13037a0d1c2b48a2c83e310440f88f170d020e44103c4110d86406c3b1916483e319cc20883190f8610a43e2843d1e0209141a28689066e081c17d8813062e209478d9259098e07c418e8f12866f0cd419b920d0e563c2a17dc4830e6209143398429072a0e441038817102620fc41283df07ba18348178b4905f60dfc29e91b101e50d162088f1d068a0d442418391071a40ba1a8c3190852104478e8345072a10f478082451242205c41f83df102620943e183170e6a3c6c22986cf1e261a2c37e831d89ee13ac7308e1b1e2900ce18c84111a761f0c3c5862b16fa1c0c263831d1db60d4436a8c7704de1bfc83a911b1cc213bc27a866d1e2e) (ReplayFast.packedGroup 6 0xbc41fa85c71fc22b6435a81ac85b702b40938055159e0f2c556832107a6001c2c58607121e244c3c286130a961b142d882d30df61cc48c588bb1f8e15ac22684fb09fe12f4068849880ab1b1414180ad024e269402a8ad5000e162c488890d07962ab41e9879305e2137433e4055800e02b409383cb155a0f4c36284830f0a1d6416986fb0e8e01542e38ad8824f119c84683d308be184c6c58127000e162c16d8c09188a310c0d4877d0dca32a2233c46705b6049c1e981e30eb2184c1dc85a119a21382233c1270772273216dc2db024e0f2c1c1866c85b7049c003858b0b620f2c07983f1077219b41c782db163d049e1e986130eb20f2c0938d8b08be42342658ba5175a110c5d54435889e180a093c1e30f6a43ac1e5842901e6049c4e2838f061a26cc4cf82ed207d0b6e35c82ed1fc1049e87583d321d2078c3da8613000e162c2d885c10c8205fc1e584290d8a10d40938cd121f2119c1c7830d133e0bc487481e30c26189c214871d1a6e3b9c26682db1ddd119e0a087de824f1e141f28429174a049c1c782f1093510d63c290e907ca078c3da86130b6217043208483024e1c2c04d84671a7e113c5d5838f05e22cdc7f041278eb21554310881c815b0f4c0568435211a0f4c3e08c5b000e162c1e5812689971e143814467a23a119c265412783d21f0443386130b8219042a4852921ae1b344c48c4d18ca0e3c093847116a2132c35c85ae815b0f4c3e080ad0772307a056c3d3015a0bc426444d985e22792143ce150d4502b61e980ad0f8243ac57540ad8d8a0f4c05683e521d21f0437c40ad87a613241e987c1015a0a1c079449b861a34dc04d428787a6181c2d887850c261d6c460842d0e62211c7de82d3100621943718c5b016e126c26d828709b1126e2e08529093619020a2c145028d137605b83f10c0e16c43ac88c11fc210b43998845108e417c401886520ba2b942eb85d3206e137486543d3a5621a3c2a0842917ae1d4c1e98541034e0f2c4e3838313961d6c41a85d08a830f2c1e9854121d60e0c557454187a61d4c1e584290a82279c576898d17761c6c5cd47d585da2c7a38dc3210e351f3e12a80f28ea70bc43a981a70f670fcc8248b668ed712f478f4753a50a0f4c34785418d962ba2056c58b000f0f2c0568007137619b2270c5c7182113263e089e48937078c57544358f822baa1f4d13f115102b600389bb0c1e0fa486b83f7015a001c1f4843501e6060c2dc86270abe441c389860f13760f2c497892d0d8a3eac7de87310f6510d600383e90c1e435c4dd843501590fa61f48007137610a40568bd707ed0fa61f480071376040c05681a707962eac4938860815b02b400389bb093510d61e5929f10090fa61f48007211a26ec1fbc3cb13890fa621a875908c2001c05687851376157c24d81a707960fdc497892d16ce0fa44078bad11b213242a0908715c910d600387c1137610d224dc3cb155910d61e58bb8815b078c307855f0c4e001c3c281b50bee1ed405690e90e0e026c2dc84d502fe43ac3658cff093610d4262449b8abe196433286610ed216a4032849b256510d687580070c1e1b2c6c1855f21d21e140f187070f6a026c1f28627036a17dc4dd85b9211a43e42708e350e6210d41e58bad0b8e271221ac9e5189a0bc421a46cd8f822ee2336c3b9172916861dc8c088a2b077c36645138a5e2f22285c0491c111236945848c8577033c15d40eb8a5e03aa1d9c78b0765085e269821688d7116452d44618b7a1182201c04908050ffe2b38e6487df4ae445f436b8e920ffa152c5a10a15026e314851280db07ec5f6401780da2b9a003c09b0852005c00380590f9d001e00b82a50136001a00bc36b0136183c2dc817f19fe005c82c929b149605cc2354017854a278c04d8d4108521f2c00b82a5079a27121b5c3ef01360dac1c190570852016433643ef81360dac82b82a5000d0dae21483d30a2a0dac5eb8ae886d70a94307876b1396269c619875b100a0fbc7d6817b0e62202443e908b0eda0dac11f85d1871e26d228ac09b08521742152c68f0852026c3e581030e0e183c2dc855f0faa1f5c0c187170a2a1d94445841719fe0a942aa87531c2d1f5e214809b0f9643cc1e980f31a8e2ba23eac09b07a616e487c870b07961f541c18bb68fab10a404d87cb21e60f4c0798ae91896318c3ad8c291f591f3e1e98ae881133844548810b1bdd005e0b988a90e0e183c2dc86270abe05fc2658cff093e0e3c04b80171472016c3dd80888f6f385c25747b387e646d41788581246d1e3605392a88dbb0fdc36e409b88521f2c0f183d315d207a404d878d01e5026e214809b0d1d1e561dc8ac08f1b3ae4402476b8796271a05ec0a709f9026e30785b90c4e157c1c184170eca026c19380bc88871c346e084428dbb1b7440282cf0de51d86307855f0c4e115c028854b2142029c24c471782da1daa264c4c908fa0d8236bc6290ece2e7225ac4b50ec11586224844b0ac114762af85bd11162a543b281830c561afc20d86ab054a0e0c3e9861701361b5c38b851d08fa3ed44628fff02e241ea04dc18301351e1e4dd87d28f071d147de4779938a0efc4e647618a56447a230c17108c11d561d491eb075d11ee23d8fd68daf40ec36b474d80ca1474108472d81e608945a447239702089457944eb89d60b02390c6d10dfd)) (q (ReplayFast.packedGroup 6 0x17d431681d70bde01741c381a12262066428281030c5e076c02d904124021f242b789b9007a488c37d876f057101b6219843d0a0a01b40f0817f03b60e1c65281410586387c7808ee9022e3c5459988728283141403683870c5e075c2f7810303c205fc31681410a120bbc35d45098d8e170c284414183ae17bc1c68ca502fe18b444187c90d8e05042e1868480db07841c3806c868309cc10390ab068117d602087248a0b32941c684a30ef105060eb85ef0bc607840bf85f50d8e170c0a081a289470e441c386f9087a18bc652838d070e1e0c0c4850509460314363843301db07840bf81d72402076c03685e30be603b407887531105128e0f08387071a32943c185050866075c90085f50bc617bc25145f583c2075c03685f511051e0e57e83bf163d1d4e0fc902119fa05248fa85528df310cc07444a382fe18b436390df0b861b1c70a86a503ea1da491784a3029117d62fa85e3248248c43d3468591061a9481a8ed90d8510c6316899f0d0a019a0a0d2010096076c316806d11061b1c70a86a503ea1da487e814080970d6c810804b246503a6043818903c205fc31681d703b603a42f780f10cbe19a43b4843089ab135430b8fab0f0619aa17ac27505e9057e2af815e8d3b245c22c45c9800e257a056d00b01590d065a888b1163d01761c8805c824f0d04093446588ca1be218cc745063116be22c8752868b26ec1a2459d89ee16ba18ac01b062912962b2869c851f0a3c2e443858b3a12921bec37d0709081610290e488c703443b740438972150c5548525036606c402180248633118c18c44438eb2110a3c6c901000e255a1d9cecd1f0215a47c441ff83fe07f41d989468edf07f48d588c48ceb467407945a581e219d42d281da8ed71d6c895447181ce11c2312c7c714dd173663a802b191911c623885b70c4a05ec3ad85cd1c591c7638e8c3c8ec341bc07947539592001c4fc47478ca2444a123ce1d1e06091c76b472d8e623fa46b1471d800e29fa08ac10f022a381a089c1131ca11c6e1558ffa86f3001c532437786ee0de2386c4d713c114ae92d8c4918aa14ac63044978b1629da0c2c185092d1c0e36a888f0f0a09ba02ec05d03260e1c0d091448df300245f846eb850609f2372c0a5055246b2371c3cf13351b7614180d28d9b056485c46c58bc63312360c21b043219448e141dd82fe0772351cb27000e284234ccc3b000e29ea34ac64f0ea1168e116822b0c9e002410e45938b26168a347c22b045a004c5a3468b94260894521445189a6114233ed2a514bd0bb633e82f105da264233eca0505de265a336c66d05da0bbc4eb466d93660bc4593461f8b863d9a07cc0f90c3e40aa310c73508b1187e03080f88c3b122c34c460385de266a2d0c5a11335175e134843d06190de61bc85a889af135c4ed45d18d1a0ac45b64451806a28ec22845af8d1644e22d0c2f114bd16567e392728aef474c61d44dd85060c3a1fac577148e0fe451b43e789ba0f9c1fa8a548aef0f9c1f68a348a83150407080e713a915064d180e5158d147607080e7133113fe4fa89f3089e27e2270ca71089e29a226eca470802298226dc6530cc21bfa26cc1330e0d12c614184b0899b150c25c8ccb0a49132600380b50176274a258cb6123b64aac80344098812255224dc55f0f1911ce3b0816d137d0fde5ff8c27185630c43be84b087a71c3461843cf800e275a1e5c4b915ad0ee60038bfe85b70efc4e7426d937e025a11cc36105e908a6114826c80ab1cc439a8c330b15001e02a8239070615dc003405584720e3c11c8383000e227c448884f00aa03cc3608a9284730b6c1c483cb0472223400342db800e227c4428feb0c3e08e61e58055155906b622e85f6800f0b6c00383830359001e11c8007034e474c3e78805161908e6003805515c5062603b80f110ed059639882d2824f00e40b2411ba4a24aca02ac3cf00a902b68bc82c080ab049c02a80ad0772046c44f88871f8e001c214851d0b162dc4962411b8d2a0e3c07983ed0faa26f202ac12700aa02b408d921b03120e24935411b800e10a43e9921b070606243069057113e221c7e38389032e067c0ce830d02362c243a6888b0abe162c5b8929f1af2323468c81bd197e0aa457e82391aad01560da8127015a217487984190f16061c02a859501e6270444f888910fa1d6c2da87730d6a224442786c107da26cc4de82e907a5015602a842910ba001c28d889f111221f44438fc70b6a16541fb858b16e24a7c4e183ed13790fde3c5885d036a05fc316855f0b7a185c25285a904461d5c3af876f1f3a22621e9c20f0dd5049e09383f707060f4a0fac1f50d85119e005876a87ef01540c480ad0eca22d490d860d036a1054763818920ae2c241c4874d0eca001c473862d08520c349358197033a06446bc8c8d1a320f2c0de8afb197e08e41548d56824f049c00383b918310f4e0038472824f001c214861d01e602b409382db871e06b61e580071765049e214800708321e2c0da818711ce0c341f6872d1eb502b60038b6480ab49f4003c429000e2f5c0038055015a1b7433e40ad87ee001c8ec805587a6132400381a707a61f0426c87b2800f02b409387950b8202b4093875907a6184c00390d7211a07a45678ad50c8215242218ad8800f0f4c0568127000e162c2d88785134a015456782db0eb2) (ReplayFast.packedGroup 6 0xa4a024c5c1034605f40c0862719d6019c10392b900921b1c44182a9008e08e207bc0ef01ed01262e081a30302189c67580670b22426c02480470c3d012644181cb036201248a084d085a31d3c4c189a1067a270a0acc04b006605641068781093e22a20acc3910326012c01987c50b82017e313874f02b215cc34f8385024a0b44020821f0e4a193c329805f0ed20cbc51c8e3d05bb17bc1d642d185821544719832e82b30e440c98273009600cc3e2820725720b7422d8361003647c40128b850aca05641d382d121da177c7df84d085271d3c14942d18c4e334427a401b80360bd2025c39100962d3c57e83d9142108461088a14812f26444da83d91351012e019839121f21b1c30885c10e161f143138097031e06640258883045a08ac42a86af1fb20d42025c04b2166193c32987690949025e01983910b82184432082d1012e07fc27588a8812f0b4401985c10e1603f43a7809701120a4e4c182931335025e3a7803307221704308864121f2189c1c280970c9a2e1204bc0970be2154481082ab0a05025e1d383a515ea17dc27182c10082025c10f801507ff194c19742d1806617043e282072572034406482d120c6068a168c03307221704308864121f2032428588a90e9e13cc27280d10c4e025c00a838507fe0ea415c82d1065d0ffe1548551074e0e9456943858e9e1b1c817872d1e4d0d6e116822b0cb600541974341880e272219ec4050cdd084658083d916a500ce01987c88027007c00941ff8b7a08440ff40138026002c00d810684db118413688831b6e07fa136c4610b7a157c0cc8a3904d9090e12382450486388a17fca7313f6161c4cd42c3a09a28944f68c0d132902fe57d8b0d0ed6283a019cca5070e00cc079838d15c62ba405f8aac85273af40de8e6884474aa42764211a0420d6c6db8575001a497486141ff8b7a408439f8579218605c41688f9c83b3482c2de873f20f6408402681d9056e07fc15c4207926e21da0ffc4f715a100ce21f8033080a03ca083d2b9115901b6036805b15d20e1c0ff8c1d00db0e34036810700b60f04556406d80da041e1e3810683ff227c33a8884830f1ae460441078b6a15f4444887d071a0e1c083927901e5041e2da857d110a3fac0d38106824b0054092416f8676108207ac459122e0e341c3845901ea3e8c4428feb034e21d45c440f5871a1a7402d8aac811b069c43a80f280df2abc3b58ab880db2b0402dc0f5011a16f402d80fb0c5e06fc42e851b02fe01bc00381ff00da05045b783d5174105063c581b50c5a046430b855f070a2c242d486df0ec61d7c26a40f5811a016c3178786811b016c003858b0a32001c02d80fb037e0e0c079875b04460c844af858b0b5a1e2c317885d0a3610640da806f03fe1804319888910fa0844912818701ea02341c78b27061a0d24713877281eb03ec10880070c5e016c03781bf10ba146c2c5817f0c0216b431987d30f26221c4328b090642081c06f878f184e050414180f502de30aa108c0070c5e016c07d81bf10ba146c2c586010b5a18cc3e9888510d2081c06f8c310a6a0a4c613821102810a4e92f850f096a12cc3848c2b1942166484142118b86088c584878b0642217420c807704220fbc00484790fa60d3440e88fe81eb03d420c81b50c321bec3cc84631aa9081e07d81bf00b6217437141bf80de016c1dc416f816e001c0b788d7089e3e7c3bd84b705fd05be0ae910482cb1974331871507b90506300800716de220428f40e38122437c2e1817f03be419c1c7816f02d60e0c0a0406f80b6001c03783bf174101be2da81a900b6001c03789d7113e221c4018fc707862dbc1e38c3d1376162c071838301e621bc61f877f0eea001c61e8b6f113e222443e888710ca25744ac85b5217a43bc33886b70e621ccc2b482d3185602dc7cf877b096e40ca071c601000e46cc45b81bf0ada30ac39880b3052501be03785c300b605fc00381df20ce437c04880e3071e05bc0b5838300ee256c0a0c431028101be2da81a900b61804003806f02b605cc2c581650f1e18c444388031f8e2f2c2b68731089a081c161910518560f0c0df849316dd0b0e0d48601000e27441e190cb037e2dbc2498c22840f016c0eac3c70e3905961c7817f03be016c300862f000e075c1c187d101e61d6c0ea8ada80df0e3c02d820701f618bc3e989bb0efe162c30085b5000e1e3c318888910be21f44eb8c27164e0f0c24a806f16de0594615420781f616d402d817f0c0218bc00381df071e1b1c0eb87d31376162c0ea863111123c8c43e83ff0e621db20eac52910f203c40ed81d50f7a17cc29141e1a01216920ebd1e7184d06ce29a8c30836319cc1604141804a385c32140fb80b62c72071c0f11b9101b693b805b80da016c1c38ca50282038c0eb8459129607840bf8ec50bc633fc3e18c390b7a104c0ed81b3036217bc652862d0c5e1754012839101f601942d487570ec607d41038e731839081e29484af0d01075e3b580f281c701b4071414180da07840bf805b0826076c65280f100ee081c071876b08b2252c28a40e3994a0e345ca406d80b60e341df8d4280b70e442828387194a0784300806d00b610bc1a0405b887a05041c6806d03c248040bf904103b6016c2fa8199070e329416180e31d6e3b6c19e8afc82830e3403681e1240205fc82081db00b6)))) (q (q (q (ReplayFast.packedGroup 6 0x29ec0328033002602fc5018a15140227fc3be875d07fa0c4c3d688d3211603141b3858101d902fe03280bf148a004c51a877d0066031420085b501db341446740bf8026019405f80650066062403080e988660314363830101d203b205fca51150227ec3ae81ae80cb1f0c030c38d0026018405f405f980e333455f40338722017c3e38065006604940a2c38d078e0efc57f412580ca00cc0098b21071a0f6457940658722019204bc38d0f8e27fc50987c5012e2852056c38715e101960198a1080bf0e341c880130066017c03280ad024a0e1c586412581de06fc1c38107950a433c3e18b1281df0e1c58140ad8066019402f803300262c7c05683bf15f502b658f81bf15fa21bc8f687c3152d01961c88a1080bf004c019838d00be0186036806080bf0e445018a13078227fa019c38d087a0194056805f00261f1c1c3803300b603bc080c3bf176503be02d8c18806700cc0778101020e21bc0794107877e2aaa080c77d0352433c20483bf170d03be57580f3019747b45dc4033983e2b040198c1880df01bc3ac876d0ee616d45e0816f172501be45c88c3225241c418b4065887e02b400983870866180c032806f1e0102b63e1805f887a02fc00980cb00be0dfc07b8c1c80bf0e3400980bf00be032c0778433015a03de1df8bb6815b30845e28407015903be16d89c6819702fc00980ca815b08d405640cb871a0f1c1ec8b9480bf1f1402f40bf871a004c05f409787fa20e42c08db280df01bc2008a4480cb08d451a806f012d017e21e801300be0194065837f00c1019602f837f00260194065c06d06fe02fe5288a7f078228c2056c2ef012f08947ad889b151a267c7b68f7d05c23a9203aca43146a0f04512406f87f2101c52a406594fa293c1e08a2e80bf10cc11a805f071a4564116801319b201940308a3f149e2f8c51740658026017c1c68cd9086601b4301843f00ca3c0202fc7c90866017a032ceff072e294202fc013071a017c53d806180c2306c1df8bb480c30f641e38b9280bf08d403a8ae100da28c44cd82ef087e3c2477387370d15012629d8a6c8037091c1218e1904923b7a009c061003601241c880c50026017c1c38bf9001a392c1c6916d20421f1c21987a10f3e07fc2f8850300c9017e2198013003601241c880c50d8e079c3e38387071a329403083010f0a1f0c3c9828325721ee417182770f421e7c16080cb019e0d4c032855f0b7a1d043a2843b19f215d40c7836b0bd2025c89881070cd611fc03585a91b96048c354852b1f1a3e447218f8b0c3a3e3a009c4330092079c00d87c7070e0e3465280610e620c043c287c30722004c03781ff22da2fe40208459001204fc0a4805f020214a42a191e914f6108c825406f80c2006c02481e706021e7c3d0838725721f1c062838d194a1cc43e183910582033c037822d151a08ac4cf885506b6197400a80ad028901be3638387071a220c21d845900be29ec682876d084622e466e90b509fe3ff4079406188660182032c06508b1018621f8387071a006c02483010f8e1e1416987c3072203140378061151a09cc4cf885506b6051c056c5f1126101be3c282d30c2e1cfc83c8fbd0b3a013602680ac80cb019407a80be80cb27fc5078a091b22281a030c4590d8e017c5188d050e763e4c7b482cb1f0d01261c6804880971bec34d881c80930e1c21e8391009203bc025801b0f86329417190ed133e10cc21f8f011dd2387c1678f1b16663c5408b89b28093049400d804b07221e143e1843305c601241168a8d10aa0d6c35783ad0bde17a40c88e9d1e020b5478d4049887e0122025cca50722012c077899f003603dc07e90ed00ca018431487c308661f1c037855f0b7a07fc2d482871105012e0258125881e10fc901404b8866012a04bc35b05ba019a025c01b0f0a1f0c1c887c700960ea43aa872b03b201ba025c01b07221f1c3e188770f0a012c9378a8d0e320bf449c86a9207a406c3558097218617c41d68521036e04943a885bd03fe09b40ac849b058104963c282d31f7a0aac2ad83ef1105025e57a832f001a05f410f85a90342220a025c39100361e1409283ad012e10fc02541598b7a1e1437b86fb0f3e41e471a818f033205c47e68ce3020d012e2f785e90b7a012a092c39106b6006c3c28013087e025c0ff81250f3e41e41a581991c2a220a092c6170b7a0b043d392a902f2392c4df812519f1025e00d87c70f8601be22c805f23d20b0c53d405f81ea2fbc8958bb2806746f4079401b994a0e1c019801b0f8a017c119845900de0e345fa912b176d01be019801b0f8a017c1198459071a00cc0f6823307221d3c06286c707b240bc760405f870e08cc22c838d018a42345188a7f00be27f41a089ee80bf1cf430285b100be22ec7e3856b09c2102c4e4401b870e10fc00d405fa3d244da00dc4330035012e03382e480370e3400d404985c63ba478082cd1d39006e21e801b00660e44025815908b2017c0248351045603dc7cc8089012e260c3a7899b05a20f64037833d139501261c880330096056422c87c500920b8c10889c9169d017e1c88033009605643e285c10332064c02f4159803617040ff860f0445006e0dc801a8093012c01983910b82189c0ac8ceb00ce01240ff860f041a22a42768403110501261c880330b8205640d1818101ee012c3e280490112) (ReplayFast.packedGroup 6 0x1a63e1806914bd05963e0869880d326ec034800f14460f2451840698f8626ec02640618d321b8c56581c31861012e1c3801792b6001c481400f9376185c1c480c5070e001400781830b7a1e14389801700d22e1415c804b00c206fc37b86f103ea17a4684849b0cd607ec0d68883012210ea034c7130f0a001430b81fd00d202fc7d5874280d3005c4dd86170712031400285bd088e15d40cc8019045e07d4441891c802f1c4c3c28389070e001430b801703fa0a9c13b87a7061a1d1433580771d3605942a487d0802f1e140c185bd00c217a40df8d0907120e1c351800f0f0a01840b883610306157c2de85e9037e16a423e80690e2600147d585f30c2e1e9c3a2866b0dc226ec1c480c5057e06e40fa8717070e068c0d780070316005c3db81b114e506fe1ba8371075101a6034837683170e1c2de855f031606743838e288363141c0d880cf061906c624d84d90a5506be2f48389070e060c2de855f035e141c0d887071c5216a4921818b00d20c3400b80cf0a5506c61c4838702660c320d7c5e907120e1c0d781b10e0d06be0c185bd0abe38a43e885a92486062c3878069002e21e461741a38e2600140b88fab0c2e26ec1c480c5057e0e1c2df41718c2e0e244dd80c5070e003c32b92b9082e38840b8813703460afa0b8c38707124ae420b8e210cae185c4dd80c5001e068c0b841ad9232001c47741a38c2e1f4486b81ac82e30afc26c87d0817f07f48dd4061875e0db42084005870e157c2de8183017e0012026ca5f007f4a245184005870e0e2401f830d000900fe1c483871376185c062865f0cba00142de855f001e00fc83c8a4b02e21e7c0d1847f009a01840f980250e2e0c1c5cf82be8347423444587d082e304cc097900c82530f541de83c9148d00fe0b689bb0c2e03143b3864f001e060c2de855f034606b401f908d019e089c2d481710d5615c414f8128807f003c32781ad1376185c06287670cbe19740c185bd0abe11a439f879b044e00fc2d482bf08fe33f20d6c6170f3e1bec234873e83470c1c0024171a2461e9a0a2c00700b227ea030c0c7097a07ca026c13b027a1642002c04d068a1d9c0c185bd0abe0e1c1c481450d621a9c1b9836f0bce17a41d680051abe01842cf8de3048a2bba0a2c387044e0e241c3804d068a05c40a28b611af50516007804d0712157c2de8183220e1a943b385a908fe05143cd8171001e01341c383890abe16f40c187670b5211fc1a2865f0cba196430b80a7004a1c5c13f83a31af505c6007804d0712157c2de8183220e1a943b385a908fe1e7c0a2c3450c9e185c2af90790e7e05b40cc8fcd11062bbc0a284f70e0612820a2c65f0cba2d842808144809b004c113800f0abe16f40c187670b5211fc026865f0cba19640b882c1057202940128717249d05c64dd861707120312026c6fb0026003c0c185bd0c2e157c02682ad0f3e1cfc05f8d4a809b1e7c37d8013030616f430b855f20f21cfc02680bf844e441a01fc5bd0abe060c36b87cd0ece197c32e91070b5217dc525847f015e431a007c5bd0c2e05c483c803f001e1e7c05f400f870e0e24186800f0306157c2de81ad0ece16a4355861710a248640b8838720f200fc67f800b03d21e7c094c659057e0a0490d87d0801f06bc2af85bd0306002c007801108c2185c428921902e20c6483c8741007e068c0d68cff001219ac8718fab0bee02fc15f86db037e148c0949246837f003c0b890790e82004401f86170b7a3eac05f818307120e1c67f80510012157c240888b0fa206c60f4830c835f00fc0b890790e82185c0c18cff00a21184008800f0b7a06c47d581af017d06c62af85bd0306185c67f805108c21b5c2a981e90aa906be09e8924802f005c25d8e311c55068e0d1866b1f561b7c15f403f82e20c6430b80510abe060c2de8389035a0c4483c838719fe4864428803f08c206bc3cf855f1c521b9c18381ea835f16f430b87931b5e07a418784b0835b0e1c11341a38cb21b5c262419383260a7414d8e66832739641508ee0831f185c2af91db074604b4063879f0f3a13a40d685ba830f32541428336830303d4518417d82fa0a4414e8f0482fb3b5c14b8ee082f30a2c7b6416f9cbe0a4472c41598abe18540669298828b2d8481c83a2824b09ec1d141079ce22ce479d410197ce48fa07bc6150e7d03be2da8cc281db038407289f681d319dc22840cb921603d44c040c58b7a408490c8db70e7d02fe90c88510581025e29f83ca80eb2a048de8a7a803b007449b869680df14e462a406596e234b443840619b7636e4373405f85fe29ea019c78b06c20eba009c39100be00cc00987c7028a0e1c04b8a00802700cc0098b1e80670e34030803300be08cc22c8013070e03143e3908d00ca1f1c1e380f680cb28c42d88d050e7601d41e0877114ce18942ca88ba80c30e34019805f046611640f68233002603143e386c70e9e30740c38ec080bf01bc5a480650066018402f838d070e0624074405f80de02fc1c6810100de0e1c01980c50026017c5e0406f8066019405f8061094601bc0098387071a18042da80cb01da0efc54140ed8c0222f408391ed1601032e0778b2323522a1a037c033017e01942518013071a0e1c062806f01e6032c1df8aac819746f4065406f8b6a061c0378c1f19862b02037cbc700de2ac205fc387071a)) (q (ReplayFast.packedGroup 6 0x2b1202bc235071a004c05a804b06fa3f5403691db070e3cec441823b0122066403c811d1e6e0f542ce8ebf08a63a8c7a1833900721a2402b809f088a3cfc92e872b02961d442b3816082cb0a347b7416387b60f0c60e415998320f0c53d40ad84e602b20a1c01103321b32095c8791875041e6de90fb1a3103be30a920d0af5036e1578ffa81af0abc1258b2c81ab3d4c14d8e9281a7034c386852f0a6a3152069cc6109ae14ec62740cb9ee60a5473f40218042005a05dc79f0aa101de0fe81f909be476c025406d85720e8c0254021887a07f40fc80130096476c1d186570cca01b438284f700ce19a4906802080db10f4009804b03fa07e41d1909303fa004c02581f923b60e8c27b80670f3e008624e80f70041019e00f8a3080c32074025401f800e2e84009804b003a2ecc3e383db176d007600f801d138a004c0258a31070e03cc03083c3172900760048a3100b601b4556801d1742019c4e2800903ce2edc518838701e6232c2778bb880cf007c1c380f300c301845db801d17421f0c6528bb9237a2ab2030c01f194a071455640238bc24812004c0230026012c0f3838700c2019c3c2843d00f20e44056800900ee02d69188219008e060a03bc01107220e1c009804b07460df4219832b25720ebc3aa80f506c211847224009870e004c025800904320e8c8ed837d0f461e7c03b80da815b08ac21585a300c6036c1d184f3028d01e6048808f03e240bc3638f3a80ef13dc195873f01e9019e030838703ce004c03c855f0b7a0c74056830300ee019c2138365064501de009804b070e02d45128a2706560fe41388076816b004c02580b507861c8a05ac01300963b4c1448ee4815b01e42de806100460e4430b801300960c748ed8851025a0e8c2af838700ce0df4195805b0f3a063c6ce40798302008a03bc4371eb1018621e801300460e44360804b03ce018403b8b61126a04fa03bc013070e1a3c3608b39014a1f0c652827d0ca21964361888313fe2c0405680ef150501860088013009607f41c886c1232a024403d86c7205e39c408380a518ee0d7c3c2827d100e18640ac8d5880472ecc3e3801f974200760038a30803332941c68a511462004c1de804a8023241400e80110c2e00643e18447003e16d41c385bd0e7e15d4398815b00c215f4011888921ee2512030c01f00b6244a011c019003e0e1c2da80130096004403b8447034a330c05980b50176238c376893a803f007400889bb002200643e3801300960f54495401180220066030895e8023004400c80130096198c32a8705248a007c4bf83db1201007e00e84471cd6062a008c013003a01dc22380110cc6007c32a86150196035406940198b6a0044011801f00320e1c03c89091286016c851891480f301e448240cb803a198c32a80ca81ab1bfc14c40cb8c2a068a03cc01307b6012a00ec01d00c3001c482401d80c2261c00e86211cda007606a801d00f2032c4a8407980f201dc33184490cba1c54374401d80f2199c32a80610e9601dc331844901ae124400e87ab02c61ba43e286ff18ee1ef40b282b316123dfc7bb83991291035e06a858500f10356263895f0197195403086630dfa01e4333874b0022007c009804b124609f47bc828b1d2a035c3e2886680f301843e9807912090186030800712be0184065807981ea25f2030c0cb00c206c40088023003e0064485807911da240406a8387237a23ca06ac93311c223e402c87af0e120f740958560819706c4433820700c306c4030845901aa032c0c4814300b625f20a1c0130022007c069866312020e1c47988e102862cfc442905f21b623dc3c281ae8287111c22585290a76050c47d40d58f8e018648280610f1a001c4a9800700ee117c0d684470022007c2e081e30e16053406a89511cc6253a030c1b10022008c00f801900b6242c03c85fb00b616d447c80771f461e94444889111ee21f4427806111e2082447983f1085a1c0417881ac836306c4482401d80ee199c22486550dd200747eb41b18f8617220d7c27d081e0c2a0d6c8e1000e23920d1c6ff1649062e331801f04fa03120c1c363057a012a0b1c077088e112c0b14171884618d20b2c8950026012c17588e8818b0afc2a3804a80c31d6485b404b9446001c5b780c502ca01840b88b7d03060f641e38b5916ba2d5c025856711961d3c5aa840d16b2012c00391af0e6a102c78e417182ca1e4c6d78b7880c3059403080c502e2288a0c1c1651446001c5b787c516f105c65be800716de0f641e38b57194a2a62030c7931b5e01820b2ca2300b62a84511800716de0e1c07990a5144503165118007071a2dba030ca9f1446016c5bc404b809601841198c5680c327040628061154103160628daf02ca2dbc6528a23071a0f1c1ec8b5682cb2e346d740c58f8a315a030c0c500c20e1c5b740c5818a288c6d780f311962dfa062cc6b00c3001c0308d47143101866d7800707060f3450b404b88b22dbc0038a20801f012c3e08e9b00d2001c3e18165159630ec0b8870907121a8c3b281830b7a0184729800f20f209443a0917b01ce30c2007c5bd0c2e00141c481f5137603140038ba10332065c1df801b00b22ffc007830e80c3001c61d8acb113e222443e85b50b1244bc3b9873103ae41e46d0819700b201820b8c9bb0f86001c5d0921b114d05963e1805b02c9) (ReplayFast.packedGroup 6 0x916141834482c30584025424385061c8211dc28316f508e61418394846f1a6c02541f1850607c2119c28308c908c6141891a845f0a0c11b422d850646b2115c28304dd089e322804a844b0aec025422385060c52110c28304ad02661418098843f0a0c179421d850622ca10dc283212108661418934842b0a0c8a1421185063fda107c28311990836141918c84130a0c45a420785061922101c283232907fe14191d683fb0a0c88d41f78506483a0fac2831bf107ce141888e827f04fc02541ed850633ca0f5c283159907a61418b3483cf0a0c7f741e58506459a0f1c2831961076e1418cac83b30a0c7fd407b80f6012a0ebc2b500950756158804a83970a0c11041c5855e012a068c0d10095070e155804a837f0a8c02540c98192012a0d8c20f009506be141821a835b0a0c10e41a9850608620bfc283061105d6141827882c70b04025414d856e012a08cc275009503fe169804a80d31bec025406580ba01a408c803f01c601941c180f314be157400f85b10de603fc384846f0dd20f4a032c05d14be046407880e300ce019400f406980ba038c0a68383003e03cc8c88ffd00d10536078805d003a297c615811901c6019c0ae8790803b038c8ec801c8233160c53b40f180ba1b8c078803f03d200fc309805d1fba016408c801d159630fc52f814d08be1d642658bff07ee0f0c067c0cf0095053602c86131fba2b2c61f8a5f08be1d640a684970aba181c265862317fe0fdc0d4877d16ee0f0c2a788d10096176437d8646829b117c3098fdd03ca1d2495f8c8702ea45e47de83f68233017401f80590c263f74033801d159630fc52f8c2708be1d6461883bf17fe415c1e980f3080e1ec43b588d5092e21b40f2915b185503c602e87ca81c730fc0038a8080bb00fc02e87c7071a29fc009804b07ae019a01fc03f071a1a6201fc6990026012c03383d514f5007e00e803f003e03c402d86990026012c65283c31831007e01f801d01c6050400f87c50d962ffa00fc1e302fe1704313814d187e1f2c5ff87590c2606d487590e9193a1e1432080f307ca037c2d5852902c6007c3b58c350abe046404d84b318620f4c89e850c82c743a40f185c10c2619043c2817f193a43ac26580f302fe0e3c71086a3086219b41128d791ebe026c1e9414d8026012c3e38ca502c5050601f801d01e3017456540e3807e00740718acb00260f0c02540e381c61f143e081d481c7038c1df801e81c7038c1c68c3e81c7078c0d4877d0786012c00987cb1376162c1c180f321b62344469887d01c6309c7fa806881c7053487c8c3106f630aa034c38f0d4500fe00e8a5f003227ea00ec429000e06b454089fb003a1c743e986cb0776294200ec0070f8229ec01f801d00d203cc078899b10ba294407183b70095038e00389030f8229ec01f801d00d203cc078899b01c629943ad89bb14ee17ec1c78d0515b614c429b8a730c8a29b2078c007137629dc53d842902063e8c448884f0b421442034c0070f8229ec01f8383003900fe00387c114f61dfc0bf8429066a0504034913514ee1cec0788fa3110e22247e3887d0c121db422686b5007e3ea428d8b090e9a067c0ce8389095a3412078d135083605fc0ef860d2402076c078867f06620e243974141866a001c3e0842901e605044cd885d009905063ad800714f605fc48184290206413453b85bd035e146c0a083c9009506be19a803f800e00fa0d6c1ad0f52001c21489fb0fa2001c0d7899b08be29cc8468a6d2562184c6c5844314c906be3d484290f961ea421487d10c26170432085290eb2040c0038429035e29443c287b521d20f942d0842d0b8e21144238a7320be21947e3870b19a2026c72d8a6d14ca157c2e9843514ed06be00383eb076a32a403388d9109e49d41c78a10835b1ea4003842913f6078c3e841a380020a141448d568343184c3d341999cbe0a5c733418f831e0a541428e0a831f38341458e36817f02fc14a82971d223a542b48e56817f0ecc15088dc8023004405f418b80221dda071c01101c5010e008804283130044266411b8022046a0c0c01108e5058600886ce82970044280407d802201f20a4c0110549051e00884988287004418f413f802233f208ec01106c103560088728816b00448bd40ad8022438a04fc0112161021e0088fae80f700447d54079802219aa012c011004900261c88009142201761c680130096015e1ea8066801310f40044033802200ca00dc0d5053a0a847374009846a079c00980090d8e024400d807919e615340a4401b8026015c1c68235001242440258b61014a434413e400980ae0e3411a80130d820e34009804b00f6002400d809100ba021c148829d1f09021e7aa82971e8d006e0f3801a80bb08d402e407b80ae0e3411a81e70026012c738807b11061e2409f407b846a024402ed02f07aa08d468240098022015c1c68021070e079c0099031014a027c03d808721720d842b28143074e0ca400482df06290026048859d034206641c3838d046a004c025805d042a176c3278a0b0aea1d4400482031ae60d1c688409f846a004c4418789028e13cc0fb823080af08d4009804b00ae0e1c0f380ac80bb00441c68021070e08d4009807b00ba08542b2850103ed015e009804b046a0e3405a91db00da01e479d837d047e015a03cd03519e61b1c23b84f709e6))) (q (q (ReplayFast.packedGroup 6 0x21ec0de88570ffa05a2074ccdb00563732022c0350abe11642c68597006e12a4256825f01ae042402280e88213097c0f681d48187157c2ee84590bda1e9c66980838f2e29e40038c36806b16342cb8037095a1a1c01d80d7090600d404180d7007616342cb8037095a1a1c25480c3020e097c0848045002603a60df80e8806b030c0838cdb0212011401a805282132a240ea828b0001030e1748108806f00ec01b85d1018604640838109821200ac66d41198abe29da061c03b006e174406181090abe162a084c1070056020a01bc03b01ae17b42af85dd0f4e01140098109000e030c08c8797186e30b404185ed0bba1e9c2af8007186e00ac08380b7006e04ec4ec411999a606f469141098076035c02281b1002617b42ee87a70abe04246298a790232334c01580370356371a08cc11909a61e5c6f941198f2e336a084c03b008a120c0298035010617b42ee803b0f4e035c0298483008a00d43cb8a6f0362004c01580370356041a01acdf319b600d410b867709a600ac1478107037e0002022c5ed0bba1e9c022811900a604241508cda8233157c53c83d108d501162f685dd0f4e157c061810908b20112084c0530542020e6558569199101162af800707b630da01dc03b022e158c2af80450d221d42022c03b008201141309022808b011409882010bba07a4009803b008207e42f6855f0aca060c3d380950122020c0128119091a0bb468b80c39a5206f466d403b840233ac06180130075030e2c68597095a1a1c2548201008a072c135821a807716342cb84a90a5212b435a82010262011406b81f90abe1664131803b03c6070c19f80010c7e0e4c3e880c30d7e0f940f4857702e222147f5867d000e042416381c683d3157c68c8cbf020e37341a381bd1459078e2c68597095a00ec25485ed0bba1e9c4b841318abe159466380450b2e163409884ad0952083c12f8013037e0754074c00101d204f418640e9890632bc6a28d3f1a1a02740de80e8835704ec186413184ba078c2cb858d17d6129c09d8013061901162cb858d008a04c43f981c503c612b2098c0470b2e16340988259095904c613085970b1a2fac253813101ae1f7400081f9129a3c448b681ab1e2245b42f685dd0f4e06bc2af8d62835717b42ee87a70abe34646e387f5020e06aa0d7c2c71a1506ae6e683471761035e0d780d70a9a17ac2cb85dd0b1a07a4281868d035612b404a8248835706ac12f817e83571a34101800103561b5435e823883d306bc06b854d09e609ec0f4825f0dca05ba13dc0d709e6011c0d7854d03f215942cb858d095a09f40b780a504f6009213ec25d02fd09ee0428b4084f30004101c28b050a32fa0d7c0d70a9617ac2ee81af0a0601a400987d2835f004c06b854b03f217b42b285970bba163402381d70316020c25685cb0f4e1f4a06bc5eb0b2e17742c684fb09fa12a425381eb03ad00be0d780470dca00bc0f280010d1a33841428d3701ae0b6469741af840606bc13c4203840600be372802f1a8909e663b800081970a2c0654243852a0fea0bcc24302f109de1fd82851cf505d60ba8e7e84eb090c7424273997e0a4465942718026072c1c581ac84af00041428dbe803b07d400e4243852a0a1473c417382e6393a11bc2370da2090c31b879d1c7508de3d184f917b9080e6a2829d1a5503d6101823701e908ee69f8d0d0ad23532103cef705123b72035c59b0b2e159403541af851234aa0d4c0d90dba13e405180a70f3a090a06ec203074203720bac2851d150376101820701ba05d2006c1a9035e00341ff42378476002c5e642238a6611c20fdc00917ad035601080d480c707ec031414da3b605320d9c0130fa106862b2822282c72d840b141818d4a38e20b7c001050a0a346e3406b80d60092089c0a7045904460888d57052e35a2088c291053a371a084c9f10b5e123c552407b80f6059c08881091c2501ee03d8112823b047414a816e823b05bc14d8ed681433a4c14b8e8880c702840318024822b04741d84111822a04440b341299b8637142fb41158222045208bc26103e1038e09480e307860edc514410f97a2016c51b410d98a6277c29d852f18b9042608781091c1901ee086807a82272c1408b811281f706cc4eb40f58422140a071ca27000e2e3a03dc111160a0414744407987da0fe45fe40758d1a095a032c411075e105492e405d8d6601e200ec21109f50066828860880230044002805d070e03cc317801900ea27ea00cc00500320046002805d002603d407d83d507b6019c00889bb15d10046002801307aa019c1ed805d01ea0e1c07989bb237a31c2002c01d04e22e8452f88a7003a09c45d08a5f000a0f6461e4005803a297c071800501e6004407d91bd1595004600280f30f0a00741388ba114be038c00b803f01e2019400f81a71b4e44a4210887d10020ce419d90ef219616dc6158181184d00160d0801d04e22e8452f8017163a00fc032801f17ae1c4c002874507aa01ec0088389061a08da0d0c7850c362c7400e82711742297c00b803f00ca068400283d500f509c658e801f003a01940788a5f01c6069c4dd83ab1879007600e8b1d01e109be1418a1c84db0a0c1ce425785061fa2092c2832479012e141812480230044025418b8316012a009c0130095094614189b884970a0c381424985060b9a123c28309b5) (ReplayFast.packedGroup 6 0x314067806d069a0ea41c78e20802b1e14034806d018a034406786190042019400a8565036e04541d78525064a055403f80d52136107c062806d019e0354009839304a600c400f407f80ca1e140108069018a034400a8115064a018439586190aca06dc29283af0046033c0368013099e13c42fb84e71c9e067c05b819d0ea212ac32784a50f760272032c069018a033c03680130c7201fc030806500d20314010818b0f0a008c036801324ba1ee420880810b86030a040c06101a2033c034801322ba1b1418680850c7607bc040407f80c2019403480c50042062c3c2802300da004c03f87b90b7a030e1c980858026458421287c11675020675a806680ff01a406280cf00da004c31c405f8e12017a032c785036a0192011c0530026043c0c28069018a042c0a9818b0026033c08780d100da0d640bb889d061a1d042de80d11a6a004c06781ef019201a406180810712094c134808500461564314847d033620cc07e86d90751008e01186c502be01fa07ec6190f3603f203fc41100fd00c60188e96830b448c07f41538026005a085c10b021f004c002410b82a2054c208856500d20314067806d002618640d9862b0efe379c27885f709ce014c0f7810b061a175c255838900ff099420e8e1f1e2a01fc789410b8026042a03cc3f5000e016c03c810e804b0c84012410b84ce0c3204cc0090d4500361a4800c80af0bac1e7402f805e0f6c38e402f8f821e2c3158057013207bc0178231045a20440c08c7702f9026606c86190f1606d428d81850a4a026202bc0530f82001c0f7810b009e015c1c7821f09ba397a085c7c103de18ac30c88110216204408e824b0211061620c859b0b320824893412d814a028c09681a31c7506060f783de806f001c01b8bfe82fb07bc0be4009887e00220bcc43d0b9d03f626080fd037614920bac52d0afe412a07bc0f702ed05b601f805b14bd002e005816c82e3186407a416d8b4e1baa002c7c1000905a6408814c82c329748d18a370b8a019a05ec58b017a16bc53a848508d5056e1308248827f0a5c1508e0c82630a5c1468ec8825f04c409741359d960a14766412f825e3e22098c297050a3de2097c28d1eed048e7b8828b1d11032e06581748233011c34681a8801304640918c770232048c21e801302fa004c05280090459048e21e8013030e046419983de823310f40098119023b047414a828b1ddd04765ef8e5e8233004c21e810b0882042408e882900261e8c125410b995e0a5469b410982123c1414a8e6682130a840cc41078c56004207dc17904e903ae0a681630daa1e7c0fe40e9808207d202ec5970ac6017206dc0fb007d01f603e822881af05742c540d5802a48240c240c387120d2a060c7bf169a0cb205ec58b147902de21e82690725017e01f86e300be001c61885871595016602c86c880e714bc039400d86de0934006409d88721c9c34a4093807e03cc041c485003d01fe095848906f1014630780510b72157c010862721f2152c4df845716c605b40ca818d0956051c0c08683097a035405e40738c1602dc28980eb02b6218c1f44063848609da027c4c9132e02e452c403b83de064a01cc273052a0a6c6ab4037878e30f2018c541000e1472012c081004900ae0998810805300a412d8036805300a401581d904c2098c0e9803b006900ae014807303620d5c027869304e200e42af90e5005611b4067866d101500ae03981b106ae0d2403180390abe00a487284c701d21e5c0158d191b8e32fc6da80310e3606f4000809d073603041e288c8805701cc1ab806301d200e43cb80290362013c34982710abe43940fc85630056334c38d816100020b2466b86a10d5a333c65b823f0d4501ce014804f0d2609c401c855f21ca165c2c6902104b20984257854b177d018e014804f0abe15941aa8176806f00a40ec80130abe43942f585970bba163410280db006d00ee01480390f2620a401d40538382007a01cc0390abe158c9264039805200e4108838f03b1011621e88108077157c000816f08da080a01cc55f005243942f680ff00261c7201bcc13061900a601d8355005100d601a8cd3052e32fa01ac2950542371a014c03b06ae00e401a8029006e00046e6803b050a06c40238045194e0d2400085ef0bda15941d88ddb07360b1c68580631b2608f458f4045807200d40148037000237340fc894d035d00e601480d70b2e16343f981c5095a04bc06c4035805200dc06b8483006a041c68c8dbd10f600e442d87e700a605bc06c87f10206011411a80930246323416b8cf080a7004c2f6855f0bba075c3d380831b8d00d601480370002011c01d81f90bda177401a828503ae06c43d38ded0f2e0b1c67d8565129a018c64b807f1b0901160fc85650b2e163425484a703d6011201ac029006e0004023803b03f217b42ee828503ae06c401a87a700a615a43cb80730186253410540c38aca31f44f1810b19be018c689807f847a2d3a039c5650b2e163402284a9026a08ea01bc0d7196900d6014803b03f217b42af85650bba004c0eb81b10f4e00dc022803513bd011603f813e806f004c2af85970b1a12a401a89df026a29dc0038d450f2e30da01acb4305f230d2014c03b01ae120c0fc85970b1a00dc2568035008a17340748029197e030c19f923900e6335a014c0e9066a00ac0148d191b7a)) (q (ReplayFast.packedGroup 6 0x34612f8178819f04f40c940cd802e0112064cc770005015e01982f700ae020200ec5e501260072004c00901f502f63d18036816f1f0400840b585ee145a048c1cd0085021e06e822080fb02d42934065811200ca026c1651f0100e62458074806f05345888039049500ce05b8017803e019401f8037002200cc2da807d002e01e42fe877f090a18cc0798889169a003c1c1887d0e12125c03380bd0e7605d43b6814f003100ce03e8065007e00440198419082e050424280f2806701f4003804d003e07041c1803280fb019401f8081002200dc44f88871f8e22147f580710282069c03e910d01e6003c24b8b7101070e0c033407d802200dc032803f010201c40a0840501e60e0c0078067122e125a032c0110f8200de00f81fb00b1005e8468016803301940424017802e0204043838100b200fc00b807100fe02047d188851fd6004401b878b0106186400c80ff1f7a0f54377806703ee023200cc54d0e62006445b844d02ba170c0488067071e43d201bc0170102020c2a6803f002201f401b83c30efe033c07f822521421cc422680190701005e00f8083002e032422a8496819300fc041854d1f4622144448feb10fa032407980910706019c948873b0d6a49ec00c40c9800e05ec8cb80df1f824a9a043c083002e1152041c011010603cc0438497001e0162043c08301e6021c05ec03f000e3e8c444887d0706019c9619290810700fc0418087807e01d42d98053010201fc2be88851fd602340438081007e01d42d9805300fe15f444288690192033404280bd1a71033604080110e1e1c44066807d00221e2c01f801700b2003c0a18381122e019a066c3c701760f0c113408780a601fc06680868193014c38480c900fe021c38480cd81be039c39c808481931c24066803f00ea16cc029800713f60c6c4428feb0192037c073873914e5033601f80750b660044029852900d61c7c06f8087000e27ec0648feb110a3e8c2ff84970176121400780f28193001c0089197232603cc90d8a50810f00fc03a85b30022014c040807f0afa4454442817b1fd603cc8c9921b00f901e65368007010d0026004807880af002402b4037801200da017c009005d031e004817c809f0024027403b801200ea062c00901c5005e00480168187002406d40c18012087a05ec00902550136004804c8177002438e40b780121b8a050c00907cd027e00484c8813b0024804402d801200b2049c0090b1d023e00481ee810f00246154085801230c2040c00914bd01fe0048aca80c7063c245806280e7144c03980d680fb00245ff407586f200246134071801205b2035c0090256001c5328a730a6200fa032c00714e5018600487d080bf0bc41f9884c8017002c075405980121f4a021c00903de0472005c35703b60844021800b0c2a03d2005c1db0422010c0b8800b03fd010e0c1879f048e03bc5c1403380121072018ce95052e3a3a015c1d9043a09bc05f402383f201d438c82fd08f6021a009c557002500860988134802b04fc71f401381a6001600282a1014100167c182951d25000e0048021000a008c01584f309ee000c04884aa8007004c00a80210dea1e7c3ce802b000600cc00284f30c32010c02c8207002e052c11981450255000e0018565006208da02cc7d109e62c24103805903c219e202cc681076e04aa021c0c7019a13cc0018133023e068c1f082370062077c0dd83830086062438f90092571010e049812a80670014081862f0f8203c2015c013029a173c1c780148047004c01185cf04d2008e010879d000a0054009814d004604b4015838f0d8d00ae3cf80cd00561e7427b80328063000c0a880308067000c0a3816b006306841ae402b871e445a002c01302d20014010879d002a004c40887d10006068c71d818116120f7c0e7838f0706087c03c8f40804301b406280130056008200ac0150021008e0a684f300d900865f48012802b1f0c3bf80210026186400a814d00da04b40d186ef0dea027c018802300661e7c03380cd09ee18ac71d8021008606ec07b81890aa20e7c90a832e808706840a88550806700c400a8032804700c400a80230067004c3e081808047008400a814d002601b43bf812d019a00c437786f5013e13dc0d1862b1c7613cc011841724360ea401981b7064e021c35586a11e7601f40a3819100b1008e036845d02ae008a018c0131612038a011c0bb00cd0056011801317d2004c00a85cf04a609a404780230f821dfc31580210c32040406380cd026e048427484f70292081c03584ab00ce38ec018823303124924021811b05f61642018c3c90255008e011801303be2042011c0131022004c01187c1026603140cb879f20f202f403383c907aa0582011c0130712173a00ac8110027004c03480c500da033c011801500c200443e0877f01fe00c459d805f0c72004c0338cd900f2019202fc013178500c600a806100221dfc07f803100260d3416283b914a100c6008877f01fe018400a802300be4804018806680bf00443bf87c100c200540118069018a032406780130c32019c75a807102ae0304292805e80cb019476183391e9901961a18ece80c301a406280cf002601845e1806c80c30054011806900da0314009805300c242fc59d4061802642fc00987d10efe03fc0338eb506da3362018cfff1d69005600a806100d2) (ReplayFast.packedGroup 6 0x53000203cc0a080031a8e00ca000c0030002009a001c0030101000600887c10001000e000801100061f0405d83d90105000e0018507000e00cc00b80f301ca001401f807101860c140a0400581e600cc001800500ea014c1118140800b03cc008875b000600cc003801f034e41bc12a8809013221f400480790c221f0405d91370a2e115c0024009806601cc1c780668007014c000800900ea001c04280f3006605040d3906f04aa202404c887d0a8a24a400886b50f8202ec079875b000e44dc28b80030ed90026008800900a600cc07981410b6e03840d3840503920954404809910fa0e3c03387c124f202ea004c5b7007e03cc3008053000e18cc4428feb21e201fa002c17300a1000e30780550e6e019a000c03f0022007c000800300ce0164040889f122e22142c58feb001e0232001c00100b226ec28b803f1f4622147f58033003e0e0c3b0400180b200fc003801f0066000402480051fb5000601f85b500660004034800300ea002418d8fa30a6a125c04b8018801300cc002c891109e42a2001c0330a7a017a000c0cd0002000c0b1800902b60004066800302c61a4400080308007000c0528009002e0942001c001019a05bc0048017000a041c005877f0005002e00080cd00da002400b879300c20984429811706920764060821d025e3fa402680210ad2162c33d8f7b051a3daa001c0a704a10006000800303e500060668001029a1a340ad80088007000c06680010012005c0028785001603a43468093001a004c00a827920ca130c31b4015837203a4049868d008206b412780770daa02ac05885f70b32165c2b1805d005200542ac807d00c1005634682150b2e00cc7eb87b50046015c01780ed19e1004e005868d001201040d680e9019a000403b8024801b0024005868d008206b4006809500e9003605b80010066033401f853d001a048c14a82851cf90036241800b0d1a002402081ad01d203340008077000a48e412284670049002e06680010179000e06680010012001401d400198ee002401e8017019a0014045800309e613dc274801d023207ac014800100ea0a142f785ed1b7a36fc2438128801302dc0058009002e003406480d8801b00343c28009002e0334002811100da201c00986df018e17da009c009019a01b44038111001a00143c2822a801b0024066804b0016002400b903100060362005c009019a001401b816280130044004800d002e0334002877f0f82002c3d380530086023c10c80648013003400b8033019a0014009868d247218dc1b482790da200543e0800900f602445ed4009802a1f04009800d019a48e41b48279000a1a3431b86d10da61e7410a80170aae192c01581b5226a026c0044015802a004c00680cd24720da413c80050d1a18dc36886d30f3a085400b802b036a006c2ab864b02b2026c016401b80260034066923900360052015c013001a033491c80170086006e31f811c802b004c00680cd24720da413c80050d1a18dc36886d3042a005c019807b01522f6c0e680430c7a091401590e50b26458c07c4013801a03340c1801301560112009c00d002e0334019807b011218fc0c180130be602bc0f3864a8027003400b8033019a01ec044863f0ab6004c23a8629006a060c00284bf010e003401980cd00f6022431f8060801b005c06c8047002e0334027801b012600e43ce84f30dba079408c80a3002a00a400682568073006c049804f002e0334002816f00621e6c089401b83f23c441068125045e193c00d402b807200aa027c0170dc901160668163000a060c13687a70dd61984122924c807707ac01b403980ea402c91c8062806300143d3877f002100b602d80a101f500ae34692390c6e1d1c065401b800a1e9c7de80ad0426031200acde70972295a006c0b700d5001600b87a30c2e186400690e5000a14a430985e10066036400a80750036060c2e1802b03d601ec2c981090952023c0698060805700cc00a807501b214a4872801b0b8612ac253809508ea00ac086401b82fe097412f84aa802b14f4037400d8f46184c30c801701b2014c01d4005806202cc00287a3001a033c0b1400d800a0054006813d008900363d0801501a2001400a87a30062006c150825b013200b40068e251e4a0904775402d8c32185c01887a3002a0a8412d90e5043a1e4c7948f211d760f8c787401b827609f200ac6170c32439401887a3000a00543d0801b027202cc08440158bc2178c30c86170c2600c400287a30f42005c0598295002a0a848728033013e013c5f280b9020a0f241db80bf145629247828ea9005a0d3a00dc0b3013e2f9405f8195021100163d180310166001400d803904ba05e201cc6170c3200c4059801b21ca059c1508f95013a12ac01c8f96813b00c4059801b01a20012018c0310c32022a018c0cd002e00cc04e86130c2e18643d187a102c6001401890e50ab602d414b8e8701ae036c06a81f081b70a5c74385c31afe035410d40d78b8602541318d7e816b185c30c87a302c643943d080310c263a3474880b50102007c01f85ad0ad2069206ac34906aa3a0c0938e54813b186400b80d90c26033401982f70f4617e42f185df002600fc3fb8e5f01be023c6b5809d03b9031e0da80c68117005c06c402581160092069c1d10e9a1efa067c0cf0089))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29612 : (runProg 6 (evenMask 217) (s29612,get4 s29612 0) p29612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h60 h64 h76 h78 h87 h92 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29612 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,(R Z5076 u78 78),Z883,Z883⟩,⟨(R u23 Z1587 23),Z5715,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u45 Z2333 45),Z6694,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u76 Z175 76),Z3735,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1094 u87 87),(R (R (R Z5189 u56 56) u78 78) u120 120),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1833,Z5970,Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z6967,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4172 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1241,Z5351,Z1241,Z1241⟩,⟨Z1993,Z6150,Z1993,Z1993⟩,⟨(R Z2783 u120 120),(R Z7335 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4708,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u92 Z1441 92),Z5587,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u43 Z2214 43),Z6370,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3137 109),Z7669,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,(R Z5096 u78 78),Z934,Z934⟩,⟨Z1621,Z5752,Z1621,Z1621⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6773 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1115 30),(R (R Z5218 u56 56) u120 120),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1879,Z6016,Z1879,Z1879⟩,⟨(R u113 Z2602 113),(R Z7066 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z382,Z4338,Z382,Z382⟩,⟨Z1286,Z5371,Z1286,Z1286⟩,⟨Z2044,Z6214,Z2044,Z2044⟩,⟨(R u49 Z2902 49),(R Z7379 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4771,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1506,(R (R Z5613 u56 56) u120 120),Z1506,Z1506⟩,⟨(R u107 Z2237 107),Z6424,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3603,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,(R (R (R Z5134 u56 56) u78 78) u120 120),Z999,Z999⟩,⟨(R u128 Z1671 128),Z5790,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨Z2483,Z6833,Z2483,Z2483⟩⟩,⟨⟨Z272,Z3862,Z272,Z272⟩,⟨(R Z1147 u94 94),(R (R Z5264 u56 56) u120 120),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 Z1931 109),Z6056,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7191,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z401,(R (R Z4500 u56 56) u120 120),Z401,Z401⟩,⟨Z1317,Z5402,Z1317,Z1317⟩,⟨Z2077,(R Z6274 u16 16),Z2077,Z2077⟩,⟨Z2978,Z7426,Z2978,Z2978⟩⟩,⟨⟨Z724,(R (R Z4809 u56 56) u120 120),Z724,Z724⟩,⟨(R u30 Z1526 30),Z5658,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6472,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3656,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u92 Z1029 92),(R Z5156 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1775,(R (R Z5843 u56 56) u120 120),Z1775,Z1775⟩,⟨(R u113 Z2515 113),(R Z6924 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u23 Z308 23),(R Z3980 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1164 23),Z5301,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1970,(R Z6106 u16 16),Z1970,Z1970⟩,⟨Z2731,(R Z7303 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z481 u12 12),Z4588,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1371,Z5444,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6322,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3041 107),Z7510,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u76 Z809 76),(R (R Z4894 u56 56) u120 120),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u30 Z1544 30),Z5692,(R u30 Z1544 30),(R u30 Z1544 30)⟩,⟨(R u109 Z2316 109),Z6610,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z906,(R Z5080 u78 78),Z906,Z906⟩,⟨Z1591,(R (R Z5721 u56 56) u120 120),Z1591,Z1591⟩,⟨(R u45 Z2337 45),(R Z6715 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z179,Z3760,Z179,Z179⟩,⟨(R u30 Z1100 30),Z5198,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1850,Z5978,Z1850,Z1850⟩,⟨(R u113 Z2553 113),Z6976,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z357,(R Z4184 u78 78),Z357,Z357⟩,⟨(R (R Z1250 u87 87) u120 120),Z5356,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2017,Z6160,Z2017,Z2017⟩,⟨Z2787,(R Z7341 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4718 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R (R Z5594 u56 56) u120 120),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u43 Z2224 43),Z6382,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3145 109),Z7683,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3553,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z970,(R Z5117 u78 78),Z970,Z970⟩,⟨Z1625,Z5762,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6781,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3823,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1127,Z5240,Z1127,Z1127⟩,⟨Z1885,Z6032,Z1885,Z1885⟩,⟨(R u113 Z2612 113),Z7114,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z387,Z4448,Z387,Z387⟩,⟨Z1299,Z5380,Z1299,Z1299⟩,⟨Z2049,Z6226,Z2049,Z2049⟩,⟨(R u113 Z2924 113),(R Z7393 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 Z628 45),Z4786,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1513 u94 94),Z5627,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2241 107),Z6434,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1008,(R Z5140 u78 78),Z1008,Z1008⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5807 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2499 49),Z6870,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z283,Z3875,Z283,Z283⟩,⟨(R u23 Z1152 23),Z5271,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1946,Z6074,Z1946,Z1946⟩,⟨(R (R Z2680 u120 120) u124 124),Z7215,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z405,Z4516,Z405,Z405⟩,⟨(R u92 Z1335 92),(R (R Z5408 u56 56) u120 120),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2084,(R Z6282 u16 16),Z2084,Z2084⟩,⟨Z2991,Z7430,Z2991,Z2991⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4845 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 Z1530 30),Z5663,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u45 Z2300 45),Z6480,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1033 92),(R Z5164 u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1780,Z5855,Z1780,Z1780⟩,⟨(R u113 Z2519 113),(R Z6930 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z328,(R (R Z4036 u56 56) u120 120),Z328,Z328⟩,⟨Z1201,(R (R Z5308 u56 56) u120 120),Z1201,Z1201⟩,⟨Z1979,Z6114,Z1979,Z1979⟩,⟨(R Z2757 u56 56),(R Z7312 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z485 u12 12),Z4620,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R Z1384 u28 28),Z5458,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2175,Z6334,Z2175,Z2175⟩,⟨(R Z3047 u124 124),Z7559,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u76 Z821 76),(R Z5057 u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1575,Z5697,Z1575,Z1575⟩,⟨(R u109 Z2321 109),Z6630,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,(R (R (R Z5084 u56 56) u78 78) u120 120),Z921,Z921⟩,⟨Z1602,(R (R Z5734 u56 56) u120 120),Z1602,Z1602⟩,⟨(R u109 Z2357 109),(R Z6732 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u76 Z185 76),Z3764,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u30 Z1106 30),Z5203,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1861,Z5986,Z1861,Z1861⟩,⟨(R u113 Z2557 113),Z7018,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z365,(R (R Z4239 u56 56) u120 120),Z365,Z365⟩,⟨Z1254,Z5361,Z1254,Z1254⟩,⟨Z2022,Z6176,Z2022,Z2022⟩,⟨Z2830,(R Z7351 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R Z4752 u78 78),(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨(R u92 (R u76 Z1456 76) 92),Z5600,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u107 Z2228 107),Z6392,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3153,Z7805,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3561,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,(R (R (R Z5123 u56 56) u78 78) u120 120),Z986,Z986⟩,⟨(R u92 Z1657 92),(R (R Z5770 u56 56) u120 120),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R Z2457 u16 16),Z6800,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z239 65),Z3845,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1134,Z5247,Z1134,Z1134⟩,⟨Z1889,(R Z6040 u16 16),Z1889,Z1889⟩,⟨(R u113 Z2617 113),(R Z7175 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z392,Z4464,Z392,Z392⟩,⟨Z1305,Z5388,Z1305,Z1305⟩,⟨Z2054,(R Z6240 u16 16),Z2054,Z2054⟩,⟨Z2946,Z7405,Z2946,Z2946⟩⟩,⟨⟨(R u109 Z657 109),Z4794,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1517 u94 94),Z5641,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6442,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z87,Z3620,Z87,Z87⟩,⟨Z1019,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1019,Z1019⟩,⟨Z1754,Z5823,Z1754,Z1754⟩,⟨(R u113 Z2507 113),Z6889,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z292,Z3882,Z292,Z292⟩,⟨(R u23 Z1156 23),Z5286,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1959,Z6084,Z1959,Z1959⟩,⟨(R u113 Z2712 113),Z7246,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4560,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1342,(R (R Z5414 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2093,Z6296,Z2093,Z2093⟩,⟨(R Z2996 u124 124),Z7474,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z758,Z4859,Z758,Z758⟩,⟨(R u30 Z1534 30),Z5667,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u45 Z2308 45),Z6506,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3707,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u23 Z1044 23),(R Z5171 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u43 Z1789 43),(R (R Z5871 u56 56) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),Z6941,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z335,(R Z4140 u78 78),Z335,Z335⟩,⟨(R u23 Z1209 23),Z5340,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1984,Z6122,Z1984,Z1984⟩,⟨Z2769,(R Z7321 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u76 Z500 76),Z4648,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u92 Z1390 92),Z5472,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2201,Z6342,Z2201,Z2201⟩,⟨(R u60 (R Z3076 u28 28) 60),Z7572,(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5063 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1579,(R (R Z5703 u56 56) u120 120),Z1579,Z1579⟩,⟨(R u109 Z2325 109),Z6642,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z930,(R Z5090 u78 78),Z930,Z930⟩,⟨Z1614,(R (R Z5743 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u109 Z2363 109),(R Z6764 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z194,Z3794,Z194,Z194⟩,⟨Z1111,Z5209,Z1111,Z1111⟩,⟨Z1869,Z6006,Z1869,Z1869⟩,⟨(R u49 Z2576 49),(R Z7055 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4274,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1278,Z5366,Z1278,Z1278⟩,⟨Z2034,Z6186,Z2034,Z2034⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7373 u16 16),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z4761 u78 78),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨(R u30 Z1468 30),Z5609,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2233 107),Z6406,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z992,(R Z5130 u78 78),Z992,Z992⟩,⟨(R u128 Z1661 128),Z5778,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u128 Z2477 128),Z6812,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z263,Z3858,Z263,Z263⟩,⟨(R Z1143 u94 94),Z5256,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1918 109),Z6048,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 Z2648 60),(R Z7183 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z397,Z4480,Z397,Z397⟩,⟨(R u30 Z1313 30),Z5396,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2062,(R Z6248 u16 16),Z2062,Z2062⟩,⟨(R u60 Z2960 60),Z7417,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u109 Z664 109),Z4800,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1522 30),(R (R Z5649 u56 56) u120 120),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2269 107),Z6462,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1025,(R Z5149 u78 78),Z1025,Z1025⟩,⟨Z1769,(R (R Z5833 u56 56) u120 120),Z1769,Z1769⟩,⟨(R u113 Z2511 113),(R Z6917 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3886,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1160 23),(R (R Z5294 u56 56) u120 120),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1966,Z6092,Z1966,Z1966⟩,⟨(R u113 Z2719 113),(R Z7296 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z455,(R (R Z4573 u56 56) u120 120),Z455,Z455⟩,⟨(R u92 Z1349 92),Z5438,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2100 u120 120),Z6304,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7493,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z774,Z4866,Z774,Z774⟩,⟨(R u30 Z1538 30),Z5681,(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u45 Z2312 45),Z6522,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3321⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3718,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1089 u87 87),(R Z5181 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1819 107),Z5958,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),Z6963,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z348,(R Z4152 u78 78),Z348,Z348⟩,⟨Z1218,Z5346,Z1218,Z1218⟩,⟨Z1989,Z6140,Z1989,Z1989⟩,⟨Z2779,(R Z7327 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z512,Z4688,Z512,Z512⟩,⟨(R u92 Z1395 92),(R (R Z5499 u56 56) u120 120),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2205,Z6354,Z2205,Z2205⟩,⟨(R u45 Z3108 45),Z7628,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5067 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1583 23),Z5710,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨Z2329,Z6676,Z2329,Z2329⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,(R Z5077 u78 78),Z894,Z894⟩,⟨Z1588,Z5716,Z1588,Z1588⟩,⟨(R u45 Z2334 45),Z6696,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u76 Z176 76),Z3756,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1095,Z5195,Z1095,Z1095⟩,⟨Z1837,Z5972,Z1837,Z1837⟩,⟨(R u113 Z2550 113),Z6971,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z353,(R (R (R Z4174 u56 56) u78 78) u120 120),Z353,Z353⟩,⟨Z1244,Z5352,Z1244,Z1244⟩,⟨Z1994,Z6154,Z1994,Z1994⟩,⟨(R Z2784 u120 120),(R Z7338 u16 16),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z4713 u56 56) u120 120),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u92 (R u76 Z1442 76) 92),Z5588,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u43 Z2218 43),Z6372,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u109 Z3139 109),Z7674,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,(R (R (R Z5098 u56 56) u78 78) u120 120),Z936,Z936⟩,⟨(R Z1622 u87 87),Z5753,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6774 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3814,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1122,Z5221,Z1122,Z1122⟩,⟨Z1880,Z6018,Z1880,Z1880⟩,⟨(R u113 Z2603 113),Z7070,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z383,(R (R Z4356 u56 56) u120 120),Z383,Z383⟩,⟨Z1287,Z5372,Z1287,Z1287⟩,⟨Z2046,Z6218,Z2046,Z2046⟩,⟨(R u49 Z2908 49),(R Z7383 u16 16),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u76 Z613 76),Z4774,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1507,Z5615,Z1507,Z1507⟩,⟨(R u107 Z2238 107),Z6426,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1001,(R Z5136 u78 78),Z1001,Z1001⟩,⟨Z1678,(R (R Z5792 u56 56) u120 120),Z1678,Z1678⟩,⟨(R u49 Z2491 49),Z6857,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z273,Z3863,Z273,Z273⟩,⟨(R u23 Z1149 23),Z5267,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 Z1936 109),Z6060,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7194,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z402,Z4508,Z402,Z402⟩,⟨(R u30 Z1324 30),(R (R Z5404 u56 56) u120 120),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2079,(R Z6276 u16 16),Z2079,Z2079⟩,⟨Z2979,Z7427,Z2979,Z2979⟩⟩,⟨⟨(R Z746 u16 16),Z4826,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 Z1527 30),(R (R Z5659 u56 56) u120 120),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6474,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3671,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1030 92),(R Z5159 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1777,(R (R Z5848 u56 56) u120 120),Z1777,Z1777⟩,⟨(R u113 Z2516 113),(R Z6925 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z309,Z4004,Z309,Z309⟩,⟨(R u23 Z1166 23),(R (R Z5303 u56 56) u120 120),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1972,(R Z6108 u16 16),Z1972,Z1972⟩,⟨Z2734,(R Z7305 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z482 u12 12),Z4604,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R Z1381 u28 28),Z5449,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6328,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3042 107),Z7514,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u76 Z810 76),(R (R Z4899 u56 56) u120 120),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u30 Z1545 30),Z5693,(R u30 Z1545 30),(R u30 Z1545 30)⟩,⟨(R u109 Z2317 109),Z6612,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3464,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z907,(R Z5081 u78 78),Z907,Z907⟩,⟨(R u23 Z1592 23),Z5726,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 Z2338 45),Z6718,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u76 Z181 76),Z3761,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u30 Z1103 30),Z5200,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1853,Z5980,Z1853,Z1853⟩,⟨(R u113 Z2554 113),Z6977,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z359,(R Z4188 u78 78),Z359,Z359⟩,⟨(R (R Z1251 u87 87) u120 120),Z5357,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2018,Z6162,Z2018,Z2018⟩,⟨(R u23 Z2805 23),(R Z7345 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4720 u56 56) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1450 92),Z5596,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u43 Z2225 43),Z6384,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3147 109),Z7797,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3557,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z983 u87 87),(R Z5119 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u30 Z1627 30),(R (R Z5764 u56 56) u120 120),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6787,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1128,Z5242,Z1128,Z1128⟩,⟨Z1886,Z6034,Z1886,Z1886⟩,⟨(R u113 Z2613 113),Z7160,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z388,Z4452,Z388,Z388⟩,⟨Z1301,Z5381,Z1301,Z1301⟩,⟨Z2050,(R Z6234 u16 16),Z2050,Z2050⟩,⟨(R u113 Z2928 113),(R Z7395 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z631 45),Z4787,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1514 u94 94),(R (R Z5628 u56 56) u120 120),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2242,Z6436,Z2242,Z2242⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3617,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1016,(R Z5141 u78 78),Z1016,Z1016⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5812 u56 56) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2502 49),Z6871,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z285,Z3878,Z285,Z285⟩,⟨(R u23 Z1153 23),(R (R Z5273 u56 56) u120 120),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1955,Z6076,Z1955,Z1955⟩,⟨(R u49 Z2682 49),Z7223,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z406,(R (R Z4538 u56 56) u120 120),Z406,Z406⟩,⟨(R u92 Z1336 92),Z5410,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2086,(R Z6284 u16 16),Z2086,Z2086⟩,⟨(R Z2993 u124 124),Z7432,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z750,Z4847,Z750,Z750⟩,⟨(R u30 Z1531 30),Z5664,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 Z2301 45),Z6484,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨Z139,Z3683,Z139,Z139⟩,⟨(R u92 Z1035 92),(R Z5166 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1781,Z5856,Z1781,Z1781⟩,⟨(R u113 Z2521 113),Z6933,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z330,Z4048,Z330,Z330⟩,⟨(R u23 Z1204 23),(R (R Z5309 u56 56) u120 120),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1981,Z6116,Z1981,Z1981⟩,⟨Z2759,(R Z7316 u16 16),Z2759,Z2759⟩⟩,⟨⟨(R u76 Z488 76),Z4628,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1385 u28 28),(R (R Z5460 u56 56) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2176,Z6336,Z2176,Z2176⟩,⟨(R (R u60 Z3073 60) u64 64),Z7567,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u76 Z822 76),(R Z5058 u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1576,(R (R Z5698 u56 56) u120 120),Z1576,Z1576⟩,⟨(R u109 Z2322 109),Z6634,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z924,(R Z5086 u78 78),Z924,Z924⟩,⟨Z1608,Z5738,Z1608,Z1608⟩,⟨(R u109 Z2358 109),Z6736,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z186,Z3765,Z186,Z186⟩,⟨Z1107,(R (R Z5204 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1862,Z5998,Z1862,Z1862⟩,⟨(R u113 Z2558 113),Z7023,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z366,(R (R Z4240 u56 56) u120 120),Z366,Z366⟩,⟨Z1255,Z5362,Z1255,Z1255⟩,⟨Z2026,Z6178,Z2026,Z2026⟩,⟨(R Z2834 u120 120),(R Z7370 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4753 u78 78),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨(R (R u92 Z1461 92) u124 124),Z5603,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u107 Z2229 107),Z6394,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3158,Z7810,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z988 u87 87),(R Z5125 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u128 (R u92 Z1658 92) 128),Z5774,(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6801,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z247,Z3847,Z247,Z247⟩,⟨Z1137,Z5248,Z1137,Z1137⟩,⟨Z1890,Z6042,Z1890,Z1890⟩,⟨Z2626,(R Z7176 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z393,Z4468,Z393,Z393⟩,⟨Z1306,Z5391,Z1306,Z1306⟩,⟨Z2056,(R Z6242 u16 16),Z2056,Z2056⟩,⟨(R u60 Z2949 60),Z7406,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4795 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1518,(R (R Z5643 u56 56) u120 120),Z1518,Z1518⟩,⟨(R u43 Z2247 43),Z6444,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1020 92),(R Z5146 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1755,(R (R Z5824 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z6895,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3883,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1157 23),Z5287,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1962,Z6086,Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R Z7293 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4568,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z5417,Z1343,Z1343⟩,⟨(R Z2096 u120 120),Z6298,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2997,Z7475,Z2997,Z2997⟩⟩,⟨⟨Z764,Z4860,Z764,Z764⟩,⟨(R u30 Z1535 30),(R (R Z5668 u56 56) u120 120),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u45 Z2309 45),Z6510,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨Z164,Z3708,Z164,Z164⟩,⟨Z1067,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1067,Z1067⟩,⟨(R u43 Z1792 43),Z5882,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2526 49),Z6942,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z341,(R Z4144 u78 78),Z341,Z341⟩,⟨Z1212,Z5341,Z1212,Z1212⟩,⟨Z1985,Z6124,Z1985,Z1985⟩,⟨Z2770,(R Z7324 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4660 u56 56) u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u92 Z1391 92),Z5475,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2202,Z6344,Z2202,Z2202⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7573,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5064 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1580 23),(R (R Z5704 u56 56) u120 120),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2326 109),Z6646,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z931,(R Z5091 u78 78),Z931,Z931⟩,⟨Z1617,Z5745,Z1617,Z1617⟩,⟨(R Z2381 u78 78),(R Z6766 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u1 Z195 1),Z3800,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1112 30),Z5210,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1870,Z6010,Z1870,Z1870⟩,⟨(R u49 Z2578 49),(R Z7056 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4298 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1279,Z5367,Z1279,Z1279⟩,⟨Z2035,Z6190,Z2035,Z2035⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7374 u16 16),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R u30 Z1471 30),Z5610,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2234 107),Z6418,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 Z3185 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3598,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z993,(R Z5131 u78 78),Z993,Z993⟩,⟨(R u92 Z1668 92),(R (R Z5779 u56 56) u120 120),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u128 Z2478 128),Z6823,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z267,Z3859,Z267,Z267⟩,⟨Z1144,Z5257,Z1144,Z1144⟩,⟨(R u109 Z1924 109),Z6050,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2651 u56 56),(R Z7184 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z398,Z4484,Z398,Z398⟩,⟨(R u30 Z1314 30),Z5398,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2064,(R Z6262 u16 16),Z2064,Z2064⟩,⟨(R u60 Z2962 60),Z7418,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z665 u78 78),Z4801,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 Z1523 30),Z5652,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u107 Z2270 107),Z6464,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 Z1026 92),(R Z5151 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1770,(R (R Z5834 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2512 113),(R Z6918 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3942,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1161 23),Z5296,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1967,Z6094,Z1967,Z1967⟩,⟨(R u113 Z2720 113),(R Z7299 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z459,(R (R Z4574 u56 56) u120 120),Z459,Z459⟩,⟨Z1353,(R (R Z5439 u56 56) u120 120),Z1353,Z1353⟩,⟨(R Z2101 u120 120),Z6306,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7504,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z775,(R (R Z4879 u56 56) u120 120),Z775,Z775⟩,⟨(R u30 Z1539 30),Z5682,(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u109 Z2313 109),Z6526,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3719,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1090 u87 87),(R (R (R Z5183 u56 56) u78 78) u120 120),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1827 107),Z5960,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),Z6964,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4160 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1227 u56 56),Z5347,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1990,Z6142,Z1990,Z1990⟩,⟨Z2780,(R Z7328 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R u43 Z531 43),Z4692,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,Z5502,Z1397,Z1397⟩,⟨Z2206,Z6356,Z2206,Z2206⟩,⟨(R u45 Z3119 45),Z7639,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1584,Z5711,Z1584,Z1584⟩,⟨(R u45 Z2330 45),Z6678,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z904,(R Z5078 u78 78),Z904,Z904⟩,⟨(R u23 Z1589 23),Z5719,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2335 45),Z6702,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z177,Z3758,Z177,Z177⟩,⟨(R u30 Z1097 30),Z5196,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1843,Z5974,Z1843,Z1843⟩,⟨(R u113 Z2551 113),Z6974,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z354,(R (R (R Z4176 u56 56) u78 78) u120 120),Z354,Z354⟩,⟨(R Z1248 u87 87),Z5353,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z1995,Z6156,Z1995,Z1995⟩,⟨Z2785,(R Z7339 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4715 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1444 92),Z5590,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u43 Z2222 43),Z6374,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3141 109),Z7678,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z941 23),(R Z5115 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R Z1623 u87 87),Z5756,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6775 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3816,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1124,Z5237,Z1124,Z1124⟩,⟨Z1882,Z6020,Z1882,Z1882⟩,⟨(R u113 Z2604 113),Z7110,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z384,Z4432,Z384,Z384⟩,⟨Z1292,Z5377,Z1292,Z1292⟩,⟨Z2047,Z6220,Z2047,Z2047⟩,⟨(R u49 Z2911 49),(R Z7388 u16 16),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z618,(R (R Z4780 u56 56) u120 120),Z618,Z618⟩,⟨Z1509,(R (R Z5621 u56 56) u120 120),Z1509,Z1509⟩,⟨(R u107 Z2239 107),Z6430,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1002,(R Z5137 u78 78),Z1002,Z1002⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5798 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2492 49),Z6863,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z276,Z3866,Z276,Z276⟩,⟨(R u23 Z1150 23),Z5268,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1939,Z6070,Z1939,Z1939⟩,⟨(R Z2678 u124 124),Z7200,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z403,Z4512,Z403,Z403⟩,⟨(R u30 Z1325 30),Z5406,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2080,(R Z6278 u16 16),Z2080,Z2080⟩,⟨Z2989,Z7428,Z2989,Z2989⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4834 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1528 30),Z5661,(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u45 Z2298 45),Z6476,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1031,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1031,Z1031⟩,⟨Z1778,(R (R Z5849 u56 56) u120 120),Z1778,Z1778⟩,⟨(R u113 Z2517 113),(R Z6927 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u23 Z310 23),Z4012,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1167 23),Z5305,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1973,Z6110,Z1973,Z1973⟩,⟨Z2754,(R Z7307 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4608 u56 56) u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1382 u28 28),(R (R Z5450 u56 56) u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6330,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3044 107),Z7544,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z812,(R (R Z4900 u56 56) u120 120),Z812,Z812⟩,⟨Z1572,(R (R Z5694 u56 56) u120 120),Z1572,Z1572⟩,⟨(R u109 Z2319 109),Z6618,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z908,(R Z5082 u78 78),Z908,Z908⟩,⟨Z1599,Z5727,Z1599,Z1599⟩,⟨(R u45 Z2339 45),Z6719,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u76 Z182 76),Z3762,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u30 Z1104 30),Z5201,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1856,Z5982,Z1856,Z1856⟩,⟨(R u113 Z2555 113),Z6978,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z360,(R (R Z4237 u56 56) u120 120),Z360,Z360⟩,⟨(R (R Z1252 u87 87) u120 120),Z5358,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2020,(R Z6170 u16 16),Z2020,Z2020⟩,⟨(R u23 Z2807 23),(R Z7348 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u76 Z592 76),Z4730,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u92 (R u76 Z1451 76) 92),Z5597,(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u107 Z2226 107),Z6386,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3150 109),Z7803,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3559,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z984 u87 87),(R Z5121 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5766,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6788,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3842,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1131,(R (R Z5243 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1887,Z6036,Z1887,Z1887⟩,⟨(R u113 Z2614 113),(R Z7173 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z390,(R (R Z4454 u56 56) u120 120),Z390,Z390⟩,⟨Z1302,Z5385,Z1302,Z1302⟩,⟨Z2051,(R Z6236 u16 16),Z2051,Z2051⟩,⟨(R u113 Z2937 113),Z7398,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z633 45),Z4788,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1515 u94 94),(R (R Z5634 u56 56) u120 120),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2243 43),Z6438,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1017 92),(R Z5142 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1731,(R (R Z5813 u56 56) u120 120),Z1731,Z1731⟩,⟨(R u49 Z2505 49),Z6872,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z286,Z3880,Z286,Z286⟩,⟨(R u23 Z1154 23),Z5276,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1956,Z6080,Z1956,Z1956⟩,⟨(R u49 Z2688 49),Z7234,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4540 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1337 92),Z5411,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2088,(R Z6286 u16 16),Z2088,Z2088⟩,⟨(R Z2994 u124 124),Z7436,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z752,(R (R Z4855 u56 56) u120 120),Z752,Z752⟩,⟨(R u30 Z1532 30),Z5665,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u45 Z2306 45),Z6486,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨Z141,Z3684,Z141,Z141⟩,⟨Z1038,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1038,Z1038⟩,⟨Z1782,(R (R Z5858 u56 56) u120 120),Z1782,Z1782⟩,⟨Z2522,Z6934,Z2522,Z2522⟩⟩,⟨⟨Z331,(R Z4124 u78 78),Z331,Z331⟩,⟨(R u23 Z1206 23),Z5312,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1982,Z6118,Z1982,Z1982⟩,⟨(R Z2760 u56 56),(R Z7317 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u76 Z489 76),Z4632,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u92 Z1387 92),Z5463,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2177,Z6338,Z2177,Z2177⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),Z7570,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z823,(R Z5060 u78 78),Z823,Z823⟩,⟨(R u23 Z1577 23),Z5700,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2323 109),Z6638,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R Z5087 u78 78),Z926,Z926⟩,⟨Z1610,(R (R Z5739 u56 56) u120 120),Z1610,Z1610⟩,⟨(R u109 Z2360 109),Z6742,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u76 Z187 76),Z3771,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u30 Z1109 30),Z5206,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1863,Z6000,Z1863,Z1863⟩,⟨Z2574,Z7032,Z2574,Z2574⟩⟩,⟨⟨Z369,Z4246,Z369,Z369⟩,⟨Z1275,Z5364,Z1275,Z1275⟩,⟨Z2028,Z6182,Z2028,Z2028⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7371 u16 16),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4755 u78 78),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1466,(R (R Z5604 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u107 Z2230 107),Z6402,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u30 Z3167 30),Z7819,(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,(R Z5127 u78 78),Z989,Z989⟩,⟨Z1659,(R (R Z5775 u56 56) u120 120),Z1659,Z1659⟩,⟨(R (R Z2459 u16 16) u64 64),Z6804,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z261,Z3848,Z261,Z261⟩,⟨Z1140,Z5253,Z1140,Z1140⟩,⟨(R u45 Z1892 45),Z6044,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2628,(R Z7177 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z394,Z4474,Z394,Z394⟩,⟨Z1307,Z5392,Z1307,Z1307⟩,⟨Z2058,(R Z6244 u16 16),Z2058,Z2058⟩,⟨(R u60 Z2958 60),Z7409,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u109 Z660 109),Z4797,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1520 30),Z5645,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6450,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u128 Z3238 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1022,(R Z5147 u78 78),Z1022,Z1022⟩,⟨Z1756,(R (R Z5828 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2509 113),Z6905,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3884,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1158 23),(R (R Z5288 u56 56) u120 120),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1964,Z6088,Z1964,Z1964⟩,⟨(R u113 Z2714 113),(R Z7294 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4570,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1347 92),Z5431,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2098 u120 120),Z6300,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z2998 u124 124),Z7479,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z772,Z4861,Z772,Z772⟩,⟨(R u30 Z1536 30),Z5671,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 Z2310 45),Z6514,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3317⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3713,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1076,(R Z5178 u78 78),Z1076,Z1076⟩,⟨(R u107 Z1815 107),Z5954,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),Z6947,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z344,(R Z4146 u78 78),Z344,Z344⟩,⟨Z1213,Z5342,Z1213,Z1213⟩,⟨Z1986,Z6126,Z1986,Z1986⟩,⟨Z2777,(R Z7325 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z505,Z4676,Z505,Z505⟩,⟨(R u92 Z1393 92),(R (R Z5477 u56 56) u120 120),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2203,Z6350,Z2203,Z2203⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z7574,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5065 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u23 Z1581 23),Z5707,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2327 109),Z6658,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z932,(R Z5092 u78 78),Z932,Z932⟩,⟨(R Z1619 u87 87),(R (R Z5748 u56 56) u120 120),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2382,(R Z6767 u16 16),Z2382,Z2382⟩⟩,⟨⟨(R u1 Z200 1),Z3810,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1113 30),Z5211,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1875,Z6012,Z1875,Z1875⟩,⟨(R u49 Z2579 49),(R Z7060 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z380,(R (R Z4300 u56 56) u120 120),Z380,Z380⟩,⟨Z1281,Z5368,Z1281,Z1281⟩,⟨Z2041,Z6202,Z2041,Z2041⟩,⟨(R Z2839 u87 87),(R Z7375 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R Z4766 u78 78),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨Z1503,Z5611,Z1503,Z1503⟩,⟨(R u107 Z2235 107),Z6420,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3601,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,(R Z5132 u78 78),Z995,Z995⟩,⟨(R u128 (R u92 Z1669 92) 128),(R (R Z5784 u56 56) u120 120),(R u128 (R u92 Z1669 92) 128),(R u128 (R u92 Z1669 92) 128)⟩,⟨(R u128 Z2480 128),Z6824,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z268,Z3860,Z268,Z268⟩,⟨(R Z1145 u94 94),Z5258,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 Z1925 109),Z6052,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2664,(R Z7186 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z399,Z4492,Z399,Z399⟩,⟨Z1315,(R (R Z5399 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2067,(R Z6264 u16 16),Z2067,Z2067⟩,⟨Z2965,Z7419,Z2965,Z2965⟩⟩,⟨⟨(R u30 Z688 30),Z4803,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1524 30),Z5653,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6466,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3653,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1027,(R Z5152 u78 78),Z1027,Z1027⟩,⟨Z1771,Z5838,Z1771,Z1771⟩,⟨(R u113 Z2513 113),(R Z6919 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3970,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1162 23),Z5298,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1968,Z6096,Z1968,Z1968⟩,⟨(R u113 Z2725 113),(R Z7301 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z478,(R (R Z4575 u56 56) u120 120),Z478,Z478⟩,⟨(R Z1358 u94 94),Z5442,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6318,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3018 43),Z7507,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z776,(R (R Z4885 u56 56) u120 120),Z776,Z776⟩,⟨(R u30 Z1540 30),(R (R Z5683 u56 56) u120 120),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u109 Z2314 109),Z6602,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3323⟩⟩,⟨⟨⟨Z173,Z3722,Z173,Z173⟩,⟨(R Z1091 u87 87),(R Z5185 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1828 107),Z5962,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),Z6965,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4166 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1238,(R (R Z5348 u56 56) u120 120),Z1238,Z1238⟩,⟨Z1991,Z6144,Z1991,Z1991⟩,⟨(R Z2781 u120 120),(R Z7330 u16 16),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4696 u56 56) u120 120),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1412,(R (R Z5504 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u43 Z2212 43),Z6358,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3121 45),Z7664,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5072 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1585,Z5712,Z1585,Z1585⟩,⟨(R u45 Z2331 45),Z6682,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3462,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z905,(R Z5079 u78 78),Z905,Z905⟩,⟨(R u23 Z1590 23),Z5720,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 Z2336 45),Z6713,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u76 Z178 76),Z3759,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1098,Z5197,Z1098,Z1098⟩,⟨Z1849,Z5976,Z1849,Z1849⟩,⟨(R u113 Z2552 113),Z6975,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z356,(R Z4183 u78 78),Z356,Z356⟩,⟨(R (R Z1249 u87 87) u120 120),Z5355,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z1996,Z6158,Z1996,Z1996⟩,⟨(R Z2786 u120 120),(R Z7340 u16 16),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4716 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 (R u76 Z1445 76) 92),Z5593,(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u43 Z2223 43),Z6378,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3143 109),Z7680,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z35,Z3547,Z35,Z35⟩,⟨Z960,(R Z5116 u78 78),Z960,Z960⟩,⟨(R Z1624 u87 87),(R (R Z5757 u56 56) u120 120),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6779,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3817,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1125,Z5239,Z1125,Z1125⟩,⟨Z1884,Z6022,Z1884,Z1884⟩,⟨(R u113 Z2605 113),Z7112,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z386,Z4440,Z386,Z386⟩,⟨Z1293,(R (R Z5378 u56 56) u120 120),Z1293,Z1293⟩,⟨Z2048,Z6222,Z2048,Z2048⟩,⟨(R u113 Z2921 113),(R Z7390 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 Z622 45),Z4782,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1510,Z5623,Z1510,Z1510⟩,⟨(R u107 Z2240 107),Z6432,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,(R Z5138 u78 78),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5803 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2496 49),Z6869,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z277,Z3868,Z277,Z277⟩,⟨(R u23 Z1151 23),Z5270,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1943,Z6072,Z1943,Z1943⟩,⟨(R (R Z2679 u120 120) u124 124),Z7203,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z404,Z4514,Z404,Z404⟩,⟨(R u30 Z1326 30),Z5407,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2082,(R Z6280 u16 16),Z2082,Z2082⟩,⟨Z2990,Z7429,Z2990,Z2990⟩⟩,⟨⟨(R Z748 u16 16),Z4836,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1529 30),Z5662,(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u45 Z2299 45),Z6478,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1032 92),(R Z5163 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1779,(R (R Z5853 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u113 Z2518 113),(R Z6928 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u23 Z320 23),Z4032,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1168 23),Z5306,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1976,Z6112,Z1976,Z1976⟩,⟨(R Z2756 u56 56),(R Z7308 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z484,Z4616,Z484,Z484⟩,⟨(R Z1383 u28 28),Z5453,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2155,Z6332,Z2155,Z2155⟩,⟨(R u107 Z3045 107),Z7552,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u76 Z820 76),Z4903,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R u23 Z1574 23),Z5696,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2320 109),Z6620,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z920,(R Z5083 u78 78),Z920,Z920⟩,⟨Z1601,Z5730,Z1601,Z1601⟩,⟨(R u109 Z2356 109),Z6725,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u76 Z184 76),Z3763,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1105,Z5202,Z1105,Z1105⟩,⟨Z1858,Z5984,Z1858,Z1858⟩,⟨(R u113 Z2556 113),Z6980,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z363,(R (R Z4238 u56 56) u120 120),Z363,Z363⟩,⟨(R Z1253 u120 120),(R (R Z5359 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2021,Z6174,Z2021,Z2021⟩,⟨Z2827,(R Z7349 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4732,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u92 (R u76 Z1453 76) 92),Z5598,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u107 Z2227 107),Z6390,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3151 109),Z7804,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3560,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z985 u87 87),(R Z5122 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u92 Z1656 92),Z5769,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨Z2435,Z6794,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z237 65),Z3843,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1133,Z5245,Z1133,Z1133⟩,⟨Z1888,(R Z6038 u16 16),Z1888,Z1888⟩,⟨(R u113 Z2616 113),(R Z7174 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z391,(R (R Z4456 u56 56) u120 120),Z391,Z391⟩,⟨Z1304,(R (R Z5386 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2053,(R Z6238 u16 16),Z2053,Z2053⟩,⟨Z2942,Z7399,Z2942,Z2942⟩⟩,⟨⟨(R u45 Z634 45),Z4791,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1516 u94 94),(R (R Z5639 u56 56) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2244 43),Z6440,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,(R Z5143 u78 78),Z1018,Z1018⟩,⟨Z1742,(R (R Z5819 u56 56) u120 120),Z1742,Z1742⟩,⟨(R u113 Z2506 113),(R Z6885 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,⟨(R u23 Z1155 23),(R (R Z5281 u56 56) u120 120),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1957,Z6082,Z1957,Z1957⟩,⟨(R u113 Z2708 113),Z7240,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4556,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1341,(R (R Z5413 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2090,Z6294,Z2090,Z2090⟩,⟨(R Z2995 u124 124),Z7442,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z753,Z4857,Z753,Z753⟩,⟨(R u30 Z1533 30),Z5666,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 Z2307 45),Z6502,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨⟨Z160,Z3688,Z160,Z160⟩,⟨Z1042,(R Z5170 u78 78),Z1042,Z1042⟩,⟨Z1784,(R (R Z5859 u56 56) u120 120),Z1784,Z1784⟩,⟨(R u49 Z2523 49),Z6940,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z333,(R Z4126 u78 78),Z333,Z333⟩,⟨(R u23 Z1207 23),(R (R Z5323 u56 56) u120 120),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1983,Z6120,Z1983,Z1983⟩,⟨Z2768,(R Z7320 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4636 u56 56) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u92 Z1388 92),(R (R Z5469 u56 56) u120 120),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2178,Z6340,Z2178,Z2178⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),Z7571,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z827 u78 78),(R Z5061 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1578,Z5701,Z1578,Z1578⟩,⟨(R u109 Z2324 109),Z6640,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,(R Z5089 u78 78),Z927,Z927⟩,⟨Z1611,Z5741,Z1611,Z1611⟩,⟨(R u109 Z2361 109),Z6758,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z190,Z3774,Z190,Z190⟩,⟨(R u30 Z1110 30),Z5207,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1864,Z6002,Z1864,Z1864⟩,⟨Z2575,(R Z7054 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z372,Z4248,Z372,Z372⟩,⟨Z1276,Z5365,Z1276,Z1276⟩,⟨Z2032,Z6184,Z2032,Z2032⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7372 u16 16),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R Z4758 u78 78),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨(R u30 Z1467 30),Z5606,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2232 107),Z6404,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u30 Z3176 30),Z7833,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z990,(R Z5128 u78 78),Z990,Z990⟩,⟨(R u128 Z1660 128),Z5777,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6806,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z262,Z3854,Z262,Z262⟩,⟨(R Z1142 u94 94),(R (R Z5254 u56 56) u120 120),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u45 Z1898 45),Z6046,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u60 Z2637 60),(R Z7180 u16 16),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z395,Z4476,Z395,Z395⟩,⟨(R u30 Z1312 30),(R (R Z5393 u56 56) u120 120),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2060,(R Z6246 u16 16),Z2060,Z2060⟩,⟨(R u60 Z2959 60),Z7411,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u109 Z663 109),Z4798,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1521 30),(R (R Z5648 u56 56) u120 120),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6452,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1024 92),(R Z5148 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1768,Z5830,Z1768,Z1768⟩,⟨(R u113 Z2510 113),Z6913,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z296,Z3885,Z296,Z296⟩,⟨(R u23 Z1159 23),Z5290,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1965,Z6090,Z1965,Z1965⟩,⟨(R u113 Z2718 113),(R Z7295 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4572,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1348 92),Z5432,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2099 u120 120),Z6302,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2999,Z7489,Z2999,Z2999⟩⟩,⟨⟨Z773,(R (R Z4864 u56 56) u120 120),Z773,Z773⟩,⟨(R u30 Z1537 30),(R (R Z5676 u56 56) u120 120),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u45 Z2311 45),Z6518,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3318⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3716,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1077,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1077,Z1077⟩,⟨(R u107 Z1818 107),Z5956,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),Z6959,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4148 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1215,Z5343,Z1215,Z1215⟩,⟨Z1988,Z6138,Z1988,Z1988⟩,⟨Z2778,(R Z7326 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4680 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1394 92),(R (R Z5490 u56 56) u120 120),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2204,Z6352,Z2204,Z2204⟩,⟨Z3105,Z7576,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5066 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1582,Z5708,Z1582,Z1582⟩,⟨(R u109 Z2328 109),Z6674,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3505,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z933,(R Z5094 u78 78),Z933,Z933⟩,⟨(R Z1620 u87 87),(R (R Z5749 u56 56) u120 120),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6771 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3811,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1114,Z5217,Z1114,Z1114⟩,⟨Z1876,Z6014,Z1876,Z1876⟩,⟨(R u49 Z2588 49),(R Z7065 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z381,Z4307,Z381,Z381⟩,⟨Z1284,(R (R Z5369 u56 56) u120 120),Z1284,Z1284⟩,⟨Z2043,Z6206,Z2043,Z2043⟩,⟨Z2893,(R Z7378 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4768,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨Z1504,Z5612,Z1504,Z1504⟩,⟨(R u107 Z2236 107),Z6422,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3602,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z996,(R Z5133 u78 78),Z996,Z996⟩,⟨(R u128 (R u92 Z1670 92) 128),(R (R Z5785 u56 56) u120 120),(R u128 (R u92 Z1670 92) 128),(R u128 (R u92 Z1670 92) 128)⟩,⟨(R u128 Z2481 128),Z6825,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z270,Z3861,Z270,Z270⟩,⟨(R Z1146 u94 94),Z5263,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z1930 109),Z6054,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2670,Z7190,Z2670,Z2670⟩⟩,⟨⟨Z400,(R (R Z4498 u56 56) u120 120),Z400,Z400⟩,⟨Z1316,Z5401,Z1316,Z1316⟩,⟨Z2076,(R Z6266 u16 16),Z2076,Z2076⟩,⟨Z2971,Z7423,Z2971,Z2971⟩⟩,⟨⟨(R Z693 u16 16),Z4808,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u30 Z1525 30),Z5655,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2273 107),Z6470,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1028,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1028,Z1028⟩,⟨Z1772,(R (R Z5839 u56 56) u120 120),Z1772,Z1772⟩,⟨(R u113 Z2514 113),(R Z6920 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,(R Z3978 u78 78),Z300,Z300⟩,⟨(R u23 Z1163 23),(R (R Z5299 u56 56) u120 120),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1969,Z6102,Z1969,Z1969⟩,⟨(R u113 Z2726 113),(R Z7302 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4576 u56 56) u120 120),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1360,Z5443,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6320,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3037 107),Z7509,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u76 Z808 76),(R (R Z4890 u56 56) u120 120),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R u30 Z1541 30),(R (R Z5689 u56 56) u120 120),(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u109 Z2315 109),Z6606,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3324⟩⟩,⟨⟨⟨Z174,Z3724,Z174,Z174⟩,⟨Z1093,(R (R (R Z5188 u56 56) u78 78) u120 120),Z1093,Z1093⟩,⟨(R u107 Z1830 107),(R Z5968 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2532 49),Z6966,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4168 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1239,Z5350,Z1239,Z1239⟩,⟨Z1992,Z6148,Z1992,Z1992⟩,⟨(R Z2782 u120 120),(R Z7332 u16 16),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4704,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u92 Z1440 92),(R (R Z5505 u56 56) u120 120),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u43 Z2213 43),Z6360,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3134 109),Z7665,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5075 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u23 Z1586 23),(R (R Z5713 u56 56) u120 120),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2332 45),Z6690,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3418⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29612 ok29612)
