import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s24915 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13423370312) (lf 57349) (lf 57349)) (node (lf 15772000427) (lf 131954818023496) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947140) (lf 6936804525309719674918) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129856946257)) (node (node (lf 7379454317793767399558) (lf 13422952520) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1387172460931514418) (lf 17181597744) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 8855446076609906966672) (lf 140750642249776) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 141304358887615)) (node (node (lf 3691192343) (lf 8264979101420431556638) (lf 3691192343) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 936842186350477324) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 104576584825608356753915930) (lf 1153052360450097232) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3359031)) (node (node (lf 86441664369572064459407374) (lf 8264979114614571089974) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197695649) (lf 6936741465019331723284) (lf 141300197695649) (lf 141300197695649)) (lf 1958119) (lf 3539327))) (node (node (node (lf 872488965) (lf 16107044931) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 139652204838996) (lf 59926672416781) (lf 59926672416781)) (node (lf 100948774286038799349235726) (lf 140748897255466) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1990771)) (node (node (lf 1171471) (lf 8264852997332330070040) (lf 1171471) (lf 1171471)) (node (lf 105015642841255) (lf 140753327874156) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406036) (lf 8781587025672157134898) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195139)) (node (node (lf 10330573028832560988180) (lf 116558836432926) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356244535) (lf 1098976173398310924) (lf 35738356244535) (lf 35738356244535)) (lf 6510321749) (lf 3227973)) (node (node (lf 12953329817) (lf 7527136375461634375738) (lf 12953329817) (lf 12953329817)) (node (lf 97926681115943859833552900) (lf 7231952420594004721684) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 131956832010408) (lf 927848735823216664))) (node (node (node (lf 9597689991) (lf 900806796556959774) (lf 9597689991) (lf 9597689991)) (node (lf 130854635782310) (lf 129756532932620) (lf 130854635782310) (lf 130854635782310)) (node (lf 53331750412365) (lf 1153024870108856362) (lf 53331750412365) (lf 53331750412365)) (lf 2023607)) (node (node (lf 10671480967) (lf 102264782405656) (lf 10671480967) (lf 10671480967)) (node (lf 4362543145) (lf 1153022668803866632) (lf 4362543145) (lf 4362543145)) (node (lf 1728663) (lf 1153029269094957112) (lf 1728663) (lf 1728663)) (lf 3326221)) (node (node (lf 7969822190145161560200) (lf 9371783751342576058408) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953575583) (lf 140750239547404) (lf 12953575583) (lf 12953575583)) (lf 1826975) (lf 3359063)) (node (node (lf 1409156) (lf 116560715481146) (lf 1409156) (lf 1409156)) (node (lf 44535120437257) (lf 1062942981286101034) (lf 44535120437257) (lf 44535120437257)) (lf 59930162339885) (lf 900827139132686376))) (node (node (node (lf 84122371432583) (lf 864791193677463606) (lf 84122371432583) (lf 84122371432583)) (node (lf 133602945163411) (lf 950357389318963242) (lf 133602945163411) (lf 133602945163411)) (node (lf 132506252353743) (lf 936849882931986480) (lf 132506252353743) (lf 132506252353743)) (lf 1153056760913395896)) (node (node (lf 10403111059) (lf 7084306415907579953182) (lf 10403111059) (lf 10403111059)) (node (lf 34638710399019) (lf 1098959680723648524) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777877) (lf 8781587031169715273788) (lf 1777877) (lf 1777877)) (lf 3162407)) (node (node (lf 12684845205) (lf 131952670539816) (lf 12684845205) (lf 12684845205)) (node (lf 35738356228145) (lf 1153029266276384782) (lf 35738356228145) (lf 35738356228145)) (lf 876645) (lf 3342703)) (node (node (lf 31338833174537) (lf 8855446067257749012544) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 855787294031331388) (lf 1663051) (lf 1663051)) (lf 140203907735787) (lf 1008913531397734458)))) (node (node (node (node (lf 1106053) (lf 1080976073842098252) (lf 1106053) (lf 1106053)) (node (lf 15772115115) (lf 113263388508236) (lf 15772115115) (lf 15772115115)) (node (lf 130306960662733) (lf 1153024869840420902) (lf 130306960662733) (lf 130306960662733)) (lf 1657386792662171728)) (node (node (lf 2885804043) (lf 13691387980) (lf 2885804043) (lf 2885804043)) (node (lf 34638441930791) (lf 1004407182856798264) (lf 34638441930791) (lf 34638441930791)) (node (lf 1745107) (lf 140753326932016) (lf 1745107) (lf 1745107)) (lf 9445881518900173848766)) (node (node (lf 10268893319) (lf 8855301933377975222302) (lf 10268893319) (lf 10268893319)) (node (lf 9224218816401005428890) (lf 97859890708492) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 2056413) (lf 3359035)) (node (node (lf 8191210140627843104910) (lf 105565330604086) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1153027620231119008) (lf 801722100888240148) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16040911047) (lf 107214867136570))) (node (node (node (lf 4630618117) (lf 711652313672171544) (lf 4630618117) (lf 4630618117)) (node (lf 15906349229) (lf 950352988990685192) (lf 15906349229) (lf 15906349229)) (node (lf 114912858267791) (lf 8707664936990316838954) (lf 114912858267791) (lf 114912858267791)) (lf 16577880243)) (node (node (lf 1216014781350232070) (lf 6862945483724127797272) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 7010591510958326464662) (lf 9002677715489687502856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729111) (lf 7010609525898806263864) (lf 729111) (lf 729111)) (lf 3293443)) (node (node (lf 84122774184073) (lf 9372026940224896368670) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956087) (lf 936849882931986444) (lf 69823350956087) (lf 69823350956087)) (lf 15101305037) (lf 3539273)) (node (node (lf 15101075617) (lf 105565599039546) (lf 15101075617) (lf 15101075617)) (node (lf 954875284611965122) (lf 1153024868632461332) (lf 954875284611965122) (lf 954875284611965122)) (lf 16040960235) (lf 1144021517937393688))) (node (node (node (lf 10134610055) (lf 1144001176435408926) (lf 10134610055) (lf 10134610055)) (node (lf 35737416605737) (lf 950352989795991572) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192783) (lf 9003074050948594499626) (lf 62128917192783) (lf 62128917192783)) (lf 17114783927)) (node (node (lf 88520417992841) (lf 9371810764144247308312) (lf 88520417992841) (lf 88520417992841)) (node (lf 106115288719513) (lf 1153025967338799112) (lf 106115288719513) (lf 106115288719513)) (node (lf 1630359) (lf 9003074058645175894072) (lf 1630359) (lf 1630359)) (lf 3375385)) (node (node (lf 3959676955) (lf 9371810772940340330536) (lf 3959676955) (lf 3959676955)) (node (lf 105015911309471) (lf 140751447654412) (lf 105015911309471) (lf 105015911309471)) (lf 1585320401457348696) (lf 3375457)) (node (node (lf 10847144904496058220550) (lf 131953878499386) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12101460473106039078920) (lf 104464342564912) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 130307900154029) (lf 1144021519011135528))) (node (node (node (lf 110511187370119) (lf 864793392700719162) (lf 110511187370119) (lf 110511187370119)) (node (lf 133053390676114) (lf 1004406082405629994) (lf 133053390676114) (lf 133053390676114)) (node (lf 132505178579145) (lf 855787287454646320) (lf 132505178579145) (lf 132505178579145)) (lf 17114816699)) (node (node (lf 1220629) (lf 8264916051025648255006) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 101165807632396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272217) (lf 1153051259596275772) (lf 15101272217) (lf 15101272217)) (lf 3326247)) (node (node (lf 14832607381) (lf 105564659515436) (lf 14832607381) (lf 14832607381)) (node (lf 1441187619047702584) (lf 801728704534691860) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1925351) (lf 3506545)) (node (node (lf 1384615) (lf 139650862661696) (lf 1384615) (lf 1384615)) (node (lf 13758980235) (lf 1062953976402378814) (lf 13758980235) (lf 13758980235)) (lf 16175194343) (lf 900827140743299136)))) (node (node (node (node (lf 1138823) (lf 13826023502) (lf 1138823) (lf 1138823)) (node (lf 33538393350187) (lf 131955086458956) (lf 33538393350187) (lf 33538393350187)) (node (lf 1062970472298815690) (lf 1153051258119880742) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16175194349)) (node (node (lf 13624500363) (lf 14228258900) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407757334) (lf 1062972119954849848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 7231952437086679138354) (lf 1744981) (lf 1744981)) (lf 17249067201)) (node (node (lf 10671546503) (lf 7600959365160463040542) (lf 10671546503) (lf 10671546503)) (node (lf 4094124077) (lf 114354578391052) (lf 4094124077) (lf 4094124077)) (lf 1728715) (lf 3375425)) (node (node (lf 10805829777) (lf 112162400469046) (lf 10805829777) (lf 10805829777)) (node (lf 1614019) (lf 1062930883168043028) (lf 1614019) (lf 1614019)) (lf 16175128777) (lf 1179683))) (node (node (node (lf 13221568645) (lf 900803498022076440) (lf 13221568645) (lf 13221568645)) (node (lf 16040419495) (lf 122606955347980) (lf 16040419495) (lf 16040419495)) (node (lf 131405532684431) (lf 7010591503803715354666) (lf 131405532684431) (lf 131405532684431)) (lf 16443662549)) (node (node (lf 87420906365063) (lf 92369177608216) (lf 87420906365063) (lf 87420906365063)) (node (lf 9076653869361651826838) (lf 1153014972222357512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974871) (lf 1153024871048380472) (lf 974871) (lf 974871)) (lf 3178761)) (node (node (lf 119307280490633) (lf 8264961092519480180776) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823216705567) (lf 140749836845068) (lf 69823216705567) (lf 69823216705567)) (lf 1810637) (lf 3457359)) (node (node (lf 319523) (lf 8265042167208377647162) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 1153029266679037972) (lf 1630279) (lf 1630279)) (lf 16846282987) (lf 878307491057238046))) (node (node (node (lf 13356032135) (lf 918826692624613416) (lf 13356032135) (lf 13356032135)) (node (lf 1369129474381414440) (lf 116010826072120) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 62128917192777) (lf 846774590507466800) (lf 62128917192777) (lf 62128917192777)) (lf 2105591)) (node (node (lf 87970662170760) (lf 9371864807339775852568) (lf 87970662170760) (lf 87970662170760)) (node (lf 12416639129) (lf 1153055654153191432) (lf 12416639129) (lf 12416639129)) (node (lf 6510288981) (lf 8707718990081450033212) (lf 6510288981) (lf 6510288981)) (lf 3490073)) (node (node (lf 1532059) (lf 112161460944936) (lf 1532059) (lf 1532059)) (node (lf 12819292319) (lf 140753863868428) (lf 12819292319) (lf 12819292319)) (lf 141302345441441) (lf 3490145)) (node (node (lf 100616656707719) (lf 8265042170506912530496) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490512009) (lf 846774597218435122) (lf 13490512009) (lf 13490512009)) (lf 1080994218401956012) (lf 878304194132918326))) (node (node (node (lf 92919001325701) (lf 900825488254632000) (lf 92919001325701) (lf 92919001325701)) (node (lf 7852204083) (lf 1098994318964588586) (lf 7852204083) (lf 7852204083)) (node (lf 132505178579089) (lf 1098981670956531760) (lf 132505178579089) (lf 132505178579089)) (lf 2089087)) (node (node (lf 14295408787) (lf 7527091324072197799966) (lf 14295408787) (lf 14295408787)) (node (lf 138001528627387) (lf 17181179916) (lf 138001528627387) (lf 138001528627387)) (node (lf 761931) (lf 1153035866567475262) (lf 761931) (lf 761931)) (lf 3178801)) (node (node (lf 120958896832666) (lf 116559775957036) (lf 120958896832666) (lf 120958896832666)) (node (lf 106115691421857) (lf 1062937482922655764) (lf 106115691421857) (lf 106115691421857)) (lf 1925315) (lf 3219847)) (node (node (lf 1384585) (lf 112163608428616) (lf 1384585) (lf 1384585)) (node (lf 8634004080183119200394) (lf 140750643003460) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203773485263) (lf 1080971125838446656)))) (node (node (node (node (lf 1597579) (lf 1080987068958376032) (lf 1597579) (lf 1597579)) (node (lf 59927477723179) (lf 123159127523406) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028331806791) (lf 882798990016774186) (lf 61028331806791) (lf 61028331806791)) (lf 16175177937)) (node (node (lf 9887797121270128132100) (lf 16107307120) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015777091751) (lf 140752455172156) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632852) (lf 1153024870645727282) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17248821441)) (node (node (lf 1253401) (lf 112160789856286) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 828760191729549324) (lf 12685107373) (lf 12685107373)) (lf 1663131) (lf 3506497)) (node (node (lf 123705863954585) (lf 123157516910646) (lf 123705863954585) (lf 123705863954585)) (node (lf 46734412161093) (lf 8707664924895688933396) (lf 46734412161093) (lf 46734412161093)) (lf 1974473) (lf 878304192119652376))) (node (node (node (lf 1105927) (lf 10201727000) (lf 1105927) (lf 1105927)) (node (lf 16040583335) (lf 116010825220108) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092566125265038) (lf 7231970447087142141994) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8523800631)) (node (node (lf 113810124972175) (lf 8264961083723387158552) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655849) (lf 140746615554056) (lf 3825655849) (lf 3825655849)) (node (lf 2023641) (lf 7674728341350577111096) (lf 2023641) (lf 2023641)) (lf 3178765)) (node (node (lf 7969714099905612644488) (lf 7600896320263237877800) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200686117051) (lf 1062952873400696844) (lf 140200686117051) (lf 140200686117051)) (lf 778271) (lf 3391829)) (node (node (lf 11544100996) (lf 112162668904506) (lf 11544100996) (lf 11544100996)) (node (lf 15503843527) (lf 9003083046053221351444) (lf 15503843527) (lf 15503843527)) (lf 15772246187) (lf 1080971123556745246))) (node (node (node (lf 40134926082057) (lf 11275468840) (lf 40134926082057) (lf 40134926082057)) (node (lf 3959873587) (lf 17181179987) (lf 3959873587) (lf 3959873587)) (node (lf 114912858316945) (lf 1098976173398310960) (lf 114912858316945) (lf 114912858316945)) (lf 2007225)) (node (node (lf 3422724115) (lf 9371954879332323426328) (lf 3422724115) (lf 3422724115)) (node (lf 12416524441) (lf 801722100888010764) (lf 12416524441) (lf 12416524441)) (node (lf 6510288921) (lf 8707746011679214305340) (lf 6510288921) (lf 6510288921)) (lf 3440927)) (node (node (lf 12550627475) (lf 116559507521576) (lf 12550627475) (lf 12550627475)) (node (lf 9371810785588751548574) (lf 1062927584633159694) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 9445746397716005191840) (lf 3342691)) (node (node (lf 1035927981128999046) (lf 8265069192104676802624) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13490495625) (lf 936849888300892216) (lf 13490495625) (lf 13490495625)) (lf 69826572574799) (lf 13087719478))) (node (node (node (lf 110512261243017) (lf 918844284810657864) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094107669) (lf 116011093688368) (lf 4094107669) (lf 4094107669)) (node (lf 132506252353681) (lf 140750239547440) (lf 132506252353681) (lf 132506252353681)) (lf 14093884494345342271550)) (node (node (lf 14295408773) (lf 7084387480700872769566) (lf 14295408773) (lf 14295408773)) (node (lf 138001394393259) (lf 801734195516096524) (lf 138001394393259) (lf 138001394393259)) (node (lf 679963) (lf 1153035866970128452) (lf 679963) (lf 679963)) (lf 3277107)) (node (node (lf 10551960965571011592206) (lf 139649520484396) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197744801) (lf 1153012774004375572) (lf 141300197744801) (lf 141300197744801)) (lf 7315693637) (lf 3408255)) (node (node (lf 10994736873683535806474) (lf 113263120072776) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535388872717) (lf 1099008062188847212) (lf 44535388872717) (lf 44535388872717)) (lf 17114718439) (lf 927851487487967304))))) (node (node (node (node (node (lf 90117) (lf 1144024269602144328) (lf 90117) (lf 90117)) (node (lf 102815948431499) (lf 139651399532616) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827939109294114947084) (lf 9002839861568947552294) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856946225)) (node (node (lf 7379454317793767399556) (lf 927853683088670796) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11363716799950966112276) (lf 17181696048) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 8855446076609906933904) (lf 1062963868517138480) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 9445881521099734106334)) (node (node (lf 3691241495) (lf 102265185058846) (lf 3691241495) (lf 3691241495)) (node (lf 9224227824150620029098) (lf 1062942977795899404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827037) (lf 1153052362329145452) (lf 1827037) (lf 1827037)) (lf 3408183)) (node (node (lf 105014166282383) (lf 102266795671606) (lf 105014166282383) (lf 105014166282383)) (node (lf 869299194305118368) (lf 8707628896098669903892) (lf 869299194305118368) (lf 869299194305118368)) (lf 2023655) (lf 107213658325027))) (node (node (node (lf 1409359877) (lf 16107724912) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723149) (lf 131956428636256) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644900102929465358) (lf 6789203553321033809962) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577896691)) (node (node (lf 43432789794827) (lf 86871619387416) (lf 43432789794827) (lf 43432789794827)) (node (lf 105015642841239) (lf 140753462091886) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002017000365523092) (lf 9002947954557074407474) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3252619)) (node (node (lf 10330573028832560988168) (lf 123155906297886) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356244511) (lf 140749434142732) (lf 35738356244511) (lf 35738356244511)) (lf 6510321741) (lf 3342661)) (node (node (lf 15100813465) (lf 7600923351756606799930) (lf 15100813465) (lf 15100813465)) (node (lf 117111747322053) (lf 8707691946493453205524) (lf 117111747322053) (lf 117111747322053)) (lf 7449976939) (lf 1008913529116033048))) (node (node (node (lf 10134560903) (lf 1008893187614048286) (lf 10134560903) (lf 10134560903)) (node (lf 130853293572238) (lf 134154579509260) (lf 130853293572238) (lf 130853293572238)) (node (lf 62127843434573) (lf 1153025969620500522) (lf 62127843434573) (lf 62127843434573)) (lf 17114783987)) (node (node (lf 13892706439) (lf 9371783742546483036184) (lf 13892706439) (lf 13892706439)) (node (lf 4362543129) (lf 7231970428395444469768) (lf 4362543129) (lf 4362543129)) (node (lf 1827015) (lf 8707800052675719594040) (lf 1827015) (lf 1827015)) (lf 3162383)) (node (node (lf 1269787) (lf 7822284270745919422504) (lf 1269787) (lf 1269787)) (node (lf 17114341567) (lf 1062957271447273484) (lf 17114341567) (lf 17114341567)) (lf 1843297) (lf 3424599)) (node (node (lf 1368103) (lf 8855446063959214129210) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039095364) (lf 140748898172970) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 110016382146554406048989228) (lf 918841537642201128))) (node (node (node (lf 92918464454791) (lf 900819990696493110) (lf 92918464454791) (lf 92918464454791)) (node (lf 102266796662930) (lf 950360687853895722) (lf 102266796662930) (lf 102266796662930)) (node (lf 123709085573265) (lf 1062950674377408560) (lf 123709085573265) (lf 123709085573265)) (lf 8523833403)) (node (node (lf 12013723795) (lf 8264898036627138740254) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 140747420631052) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368537) (lf 1153035866433257532) (lf 14564368537) (lf 14564368537)) (lf 3211559)) (node (node (lf 12684894357) (lf 139649252048936) (lf 12684894357) (lf 12684894357)) (node (lf 35738222010417) (lf 1153035863346249742) (lf 35738222010417) (lf 35738222010417)) (lf 876647) (lf 3375473)) (node (node (lf 31339370061833) (lf 123158187999296) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302231115) (lf 1062952876890751036) (lf 5302231115) (lf 5302231115)) (lf 16175194347) (lf 1080971125435793466)))) (node (node (node (node (lf 1138821) (lf 13691805772) (lf 1138821) (lf 1138821)) (node (lf 15771984011) (lf 116561923440716) (lf 15771984011) (lf 15771984011)) (node (lf 8707854109071898132676) (lf 1153025969352065062) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13577312605488510795824)) (node (node (lf 10403045515) (lf 1008919575893114958) (lf 10403045515) (lf 10403045515)) (node (lf 93694038668630720082395158) (lf 1004410481391730744) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728707) (lf 140753461166128) (lf 1728707) (lf 1728707)) (lf 9408965512754617893054)) (node (node (lf 12282175639) (lf 105563719991326) (lf 12282175639) (lf 12282175639)) (node (lf 9224227823600260169882) (lf 101158828245004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1810587) (lf 3391803)) (node (node (lf 8191210140627843072142) (lf 9371810780636921724982) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1153027620096901280) (lf 828743699055116308) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 16577781927) (lf 107215269789760))) (node (node (node (lf 4630683653) (lf 756688309945958424) (lf 4630683653) (lf 4630683653)) (node (lf 129754989961386) (lf 140752454746120) (lf 129754989961386) (lf 129754989961386)) (node (lf 131405666967695) (lf 9002812842170206535722) (lf 131405666967695) (lf 131405666967695)) (lf 16846315699)) (node (node (lf 87420906365067) (lf 7084306412609045069848) (lf 87420906365067) (lf 87420906365067)) (node (lf 9076653869361651925158) (lf 1153002877594271752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778263) (lf 7231970454783723536440) (lf 778263) (lf 778263)) (lf 3350935)) (node (node (lf 101715631349911) (lf 139648580960286) (lf 101715631349911) (lf 101715631349911)) (node (lf 69823350956063) (lf 1062950674377408524) (lf 69823350956063) (lf 69823350956063)) (lf 1843421) (lf 3391821)) (node (node (lf 106113677861009) (lf 9371810782835944980538) (lf 106113677861009) (lf 106113677861009)) (node (lf 918844288368394372) (lf 9002866873271107174420) (lf 918844288368394372) (lf 918844288368394372)) (lf 16846266603) (lf 878296495940796446))) (node (node (node (lf 11208351879) (lf 837761899331797032) (lf 11208351879) (lf 11208351879)) (node (lf 62125695672361) (lf 116008409235476) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750395977) (lf 1153051258388316202) (lf 53331750395977) (lf 53331750395977)) (lf 16577781943)) (node (node (lf 114908697059465) (lf 7527172385566955733016) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953526455) (lf 1153029265873731592) (lf 12953526455) (lf 12953526455)) (node (lf 2023575) (lf 1153051259327840312) (lf 2023575) (lf 2023575)) (lf 3408153)) (node (node (lf 1302683) (lf 7527172394363048755240) (lf 1302683) (lf 1302683)) (node (lf 140200551866551) (lf 1099008059235991564) (lf 140200551866551) (lf 140200551866551)) (lf 1585320401457348688) (lf 3408225)) (node (node (lf 88859811120682653817520134) (lf 139650460008506) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 129753110380592) (lf 13490512069) (lf 13490512069)) (lf 132507057627309) (lf 900827139401121836))) (node (node (node (lf 84122371432581) (lf 900822189719748666) (lf 84122371432581) (lf 84122371432581)) (node (lf 1089973376620322962) (lf 950367284923760682) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 114912724066449) (lf 882808885621522480) (lf 114912724066449) (lf 114912724066449)) (lf 16846315707)) (node (node (lf 1677893637) (lf 94568603549726) (lf 1677893637) (lf 1677893637)) (node (lf 94905178124558541550665754) (lf 103364830920716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777865) (lf 1153052359107919932) (lf 1777865) (lf 1777865)) (lf 3162411)) (node (node (lf 103364831690900) (lf 109962706092076) (lf 103364831690900) (lf 103364831690900)) (node (lf 1441187619047702576) (lf 828750302298963988) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1990887) (lf 3252619)) (node (node (lf 12416524455) (lf 7600977402648716738632) (lf 12416524455) (lf 12416524455)) (node (lf 15772278987) (lf 1071961175657136190) (lf 15772278987) (lf 15772278987)) (lf 140203907735759) (lf 918841539252813888)))) (node (node (node (node (lf 1204359) (lf 1008922877850550356) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 139651667968076) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464516) (lf 801734195516145706) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 17248952559)) (node (node (lf 909820593553129611) (lf 1080987065535823968) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 105015777091763) (lf 1071979319209607224) (lf 105015777091763) (lf 105015777091763)) (node (lf 64327135043605) (lf 8707691962986127622194) (lf 64327135043605) (lf 64327135043605)) (lf 141304358904033)) (node (node (lf 12282224791) (lf 8265042151815214858270) (lf 12282224791) (lf 12282224791)) (node (lf 4362575917) (lf 129749620228108) (lf 4362575917) (lf 4362575917)) (lf 2056403) (lf 3408193)) (node (node (lf 12953329823) (lf 9371864823832450269238) (lf 12953329823) (lf 12953329823)) (node (lf 1630403) (lf 1098959680723877908) (lf 1630403) (lf 1630403)) (lf 1892553) (lf 1179715))) (node (node (node (lf 1220741) (lf 918817896531591192) (lf 1220741) (lf 1220741)) (node (lf 12819193999) (lf 14160363532) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125297862) (lf 8707691958588081111082) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16443654356)) (node (node (lf 9731956871) (lf 94568200896536) (lf 9731956871) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 846751500763267080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038938879508502) (lf 7674701319752812838968) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3211529)) (node (node (lf 101715631349897) (lf 100066832859176) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823216672799) (lf 855787287454646284) (lf 69823216672799) (lf 69823216672799)) (lf 794719) (lf 3490127)) (node (node (lf 352291) (lf 8855337977568157040698) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 9002947938064399990804) (lf 5302198343) (lf 5302198343)) (lf 16040943819) (lf 900827138461597726))) (node (node (node (lf 7305658333200028598407) (lf 927833891879370792) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1369155862660481064) (lf 122607895838776) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 114912858317001) (lf 882803388063301680) (lf 114912858317001) (lf 114912858317001)) (lf 2105589)) (node (node (lf 114358941237384) (lf 113259898847256) (lf 114358941237384) (lf 114358941237384)) (node (lf 106115288604825) (lf 87970862497804) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973385289) (lf 9002866895261339729980) (lf 5973385289) (lf 5973385289)) (lf 3522841)) (node (node (lf 10671579283) (lf 8855364989270316662824) (lf 10671579283) (lf 10671579283)) (node (lf 17114325175) (lf 828750301896310798) (lf 17114325175) (lf 17114325175)) (lf 141302345375905) (lf 3514795)) (node (node (lf 12282290311) (lf 8855337980866691924032) (lf 12282290311) (lf 12282290311)) (node (lf 14027399365) (lf 846777895753318456) (lf 14027399365) (lf 14027399365)) (lf 130307833036972) (lf 878307492667850806))) (node (node (node (lf 92919001391241) (lf 1008911879311720512) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094058517) (lf 140752455024682) (lf 4094058517) (lf 4094058517)) (node (lf 132506252353737) (lf 140750105313328) (lf 132506252353737) (lf 132506252353737)) (lf 14093884496544902529118)) (node (node (lf 10268876933) (lf 8264961087021922041886) (lf 10268876933) (lf 10268876933)) (node (lf 103916399648939) (lf 846767993437601804) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007709) (lf 1153051259730493502) (lf 1007709) (lf 1007709)) (lf 3211569)) (node (node (lf 120958896783508) (lf 123156845821996) (lf 120958896783508) (lf 120958896783508)) (node (lf 141300197744829) (lf 1098966279941685268) (lf 141300197744829) (lf 141300197744829)) (lf 1990851) (lf 3416479)) (node (node (lf 1400875) (lf 9371864833728054919240) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1098992669026058320) (lf 1679437) (lf 1679437)) (lf 17114718443) (lf 13087801408)))) (node (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (node (lf 59926403964941) (lf 139651802185806) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806735) (lf 936842186350526506) (lf 61028331806735) (lf 61028331806735)) (lf 141303419347153)) (node (node (lf 1207006484530044938) (lf 17046831230) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 105015777091735) (lf 1098994320709419076) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470204565) (lf 1153025970157371442) (lf 134704470204565) (lf 134704470204565)) (lf 1157564758318907584)) (node (node (lf 31337759285257) (lf 8265069173412979130398) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559213) (lf 846774590507466764) (lf 12953559213) (lf 12953559213)) (lf 2056347) (lf 3522881)) (node (node (lf 106113677910161) (lf 9371954895824997842998) (lf 106113677910161) (lf 106113677910161)) (node (lf 55530505183301) (lf 1153019371074240532) (lf 55530505183301) (lf 55530505183301)) (lf 1974441) (lf 878307490654584856))) (node (node (node (lf 1006706695) (lf 1143997877900525592) (lf 1006706695) (lf 1006706695)) (node (lf 16040386703) (lf 122607894986764) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092016033906830) (lf 7674692304856976687146) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023667)) (node (node (lf 13892722831) (lf 100065759117336) (lf 13892722831) (lf 13892722831)) (node (lf 3825655833) (lf 1153019370268934152) (lf 3825655833) (lf 3825655833)) (node (lf 1777815) (lf 8707746009480191049784) (lf 1777815) (lf 1777815)) (lf 3195149)) (node (node (lf 7969822190145161576596) (lf 7822257249148155150376) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953575607) (lf 1071960072789655564) (lf 12953575607) (lf 12953575607)) (lf 1843423) (lf 3473749)) (node (node (lf 1409192) (lf 8265069188806141919290) (lf 1409192) (lf 1409192)) (node (lf 13893165191) (lf 1153055654958497812) (lf 13893165191) (lf 13893165191)) (lf 9224444023324234301610) (lf 13087522846))) (node (node (node (lf 9740061028098481635332) (lf 927836090902626348) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 92487031319406406267060242) (lf 950352991003951142) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 123709085573321) (lf 140749434142768) (lf 123709085573321) (lf 123709085573321)) (lf 2105561)) (node (node (lf 10134659219) (lf 131951596797976) (lf 10134659219) (lf 10134659219)) (node (lf 864792845495894168) (lf 828743699054886924) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973286937) (lf 8781532987974186729532) (lf 5973286937) (lf 5973286937)) (lf 3473695)) (node (node (lf 12550627467) (lf 9371900844932887904296) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 7231970431693979353102) (lf 1581121) (lf 1581121)) (lf 9445746397716005126304) (lf 3178861)) (node (node (lf 1384489) (lf 8855365002464456196160) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 1062950677867495480) (lf 14564335817) (lf 14564335817)) (lf 69826438324303) (lf 878307492936286266))) (node (node (node (lf 6198790635083801870468) (lf 927851484065415240) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7852236857) (lf 122608163455024) (lf 7852236857) (lf 7852236857)) (node (lf 8855446076609906966728) (lf 936856480001851440) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 115457101795695841518534718)) (node (node (lf 954846693886673028) (lf 7379535385880762466334) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276715) (lf 828755793682972684) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007691) (lf 1153051260133146692) (lf 1007691) (lf 1007691)) (lf 3375413)) (node (node (lf 10551960982613777399830) (lf 7084387493895012302902) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557171361) (lf 765693303735009300) (lf 106115557171361) (lf 106115557171361)) (lf 7852564549) (lf 3441023)) (node (node (lf 10994736881380117200906) (lf 116561655005256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928820162573) (lf 140753327358060) (lf 59928820162573) (lf 59928820162573)) (lf 17114718415) (lf 954873085252239432))))) (node (node (node (node (node (lf 90119) (lf 927853686511222860) (lf 90119) (lf 90119)) (node (lf 129205167038635) (lf 8265069198701746569292) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082885) (lf 7674692302657953431590) (lf 114912724082885) (lf 114912724082885)) (lf 62129856716849)) (node (node (lf 1006739467) (lf 1008918476381487180) (lf 1006739467) (lf 1006739467)) (node (lf 1387172460931514388) (lf 950367285460631602) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 8855446076609772716176) (lf 140751447654448) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 9445881521099733975230)) (node (node (lf 10268893331) (lf 9371783745845017919518) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 1098971775351734284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810643) (lf 1153055660864077932) (lf 1810643) (lf 1810643)) (lf 3424567)) (node (node (lf 8191075032088930599054) (lf 9371783759039157452854) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1153027620231151800) (lf 9002776801278559600660) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1892551) (lf 107212988088350))) (node (node (node (lf 4630585349) (lf 1144046259834699888) (lf 4630585349) (lf 4630585349)) (node (lf 12684992683) (lf 139653010145376) (lf 12684992683) (lf 12684992683)) (node (lf 100949364644900102929432590) (lf 6936777505910978658346) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846332147)) (node (node (lf 43432789794823) (lf 9371657641756916432920) (lf 43432789794823) (lf 43432789794823)) (node (lf 135802505322675) (lf 846751500762972168) (lf 135802505322675) (lf 135802505322675)) (node (lf 729159) (lf 9003074055346641010738) (lf 729159) (lf 729159)) (lf 3260675)) (node (node (lf 10330573028832560971784) (lf 9371954882630858309662) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823350956091) (lf 846777889042399244) (lf 69823350956091) (lf 69823350956091)) (lf 6241820749) (lf 3424585)) (node (node (lf 12953329809) (lf 7822284280641524072506) (lf 12953329809) (lf 12953329809)) (node (lf 117111478853765) (lf 1153022669609173012) (lf 117111478853765) (lf 117111478853765)) (lf 7315742763) (lf 1080971123154092056))) (node (node (node (lf 11208302727) (lf 1080950781652107294) (lf 11208302727) (lf 11208302727)) (node (lf 130854635782286) (lf 17181597708) (lf 130854635782286) (lf 130854635782286)) (node (lf 53331750412361) (lf 1153029268155433002) (lf 53331750412361) (lf 53331750412361)) (lf 16577880247)) (node (node (lf 13892837519) (lf 8265006119719660945432) (lf 13892837519) (lf 13892837519)) (node (lf 3825541145) (lf 8707709954294892953608) (lf 3825541145) (lf 3825541145)) (node (lf 1826967) (lf 9002947957855609290808) (lf 1826967) (lf 1826967)) (lf 3211535)) (node (node (lf 2080595987) (lf 8265006128515753967656) (lf 2080595987) (lf 2080595987)) (node (lf 140200686117023) (lf 140750642249740) (lf 140200686117023) (lf 140200686117023)) (lf 12986944728738600517712) (lf 3391835)) (node (node (lf 10846928731713944436742) (lf 123157785346106) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99135164195684672269221896) (lf 101165807632432) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 13429720636300764741676) (lf 1080971124227833896))) (node (node (node (lf 110510650499207) (lf 1008906381753581622) (lf 110510650499207) (lf 110510650499207)) (node (lf 133053390700723) (lf 1004403883382341674) (lf 133053390700723) (lf 133053390700723)) (node (lf 132505178595473) (lf 1098979471933243440) (lf 132505178595473) (lf 132505178595473)) (lf 17114816755)) (node (node (lf 12013756563) (lf 92369580261406) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115755) (lf 93469226123276) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272265) (lf 8781713131959281877052) (lf 15101272265) (lf 15101272265)) (lf 3227943)) (node (node (lf 14832378005) (lf 100067101294636) (lf 14832378005) (lf 14832378005)) (node (lf 11806208975238779568176) (lf 1153051256509267982) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 843843) (lf 3457393)) (node (node (lf 12416524455) (lf 9371954901322555981888) (lf 12416524455) (lf 12416524455)) (node (lf 13893214411) (lf 1098981673909780540) (lf 13893214411) (lf 13893214411)) (lf 140203907735783) (lf 13087752250)))) (node (node (node (node (lf 1204357) (lf 1144026468625399884) (lf 1204357) (lf 1204357)) (node (lf 1053944578930204810) (lf 8855446073854818779212) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 990906280989769924) (lf 1153029267886997542) (lf 990906280989769924) (lf 990906280989769924)) (lf 1657386792661942320)) (node (node (lf 11476787339) (lf 1080977169931173966) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855654) (lf 1004417078461595704) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990867) (lf 140753863868464) (lf 1990867) (lf 1990867)) (lf 17249067249)) (node (node (lf 10671546515) (lf 9371810767442782191646) (lf 10671546515) (lf 10671546515)) (node (lf 1548349) (lf 103358119936012) (lf 1548349) (lf 1548349)) (lf 1827019) (lf 3506491)) (node (node (lf 8191210140077751713934) (lf 7527172402059630149686) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1597507) (lf 846758097833033748) (lf 1597507) (lf 1597507)) (lf 15503777959) (lf 123158389719136))) (node (node (node (lf 10000343173) (lf 837753103238774808) (lf 10000343173) (lf 10000343173)) (node (lf 12819194023) (lf 116008409006092) (lf 12819194023) (lf 12819194023)) (node (lf 113813078204559) (lf 1153019372550635562) (lf 113813078204559) (lf 113813078204559)) (lf 9224480056519836713138)) (node (node (lf 9731956875) (lf 7527028270378879615000) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925142) (lf 1062937482117349384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974919) (lf 7674692312553558081592) (lf 974919) (lf 974919)) (lf 3514795)) (node (node (lf 88520954912905) (lf 94569274638376) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576148511) (lf 1071957873766367244) (lf 34638576148511) (lf 34638576148511)) (lf 14832804045) (lf 3457357)) (node (node (lf 123705863905425) (lf 7600959380553625829434) (lf 123705863905425) (lf 123705863905425)) (node (lf 954873085387358340) (lf 1153025968144105492) (lf 954873085387358340) (lf 954873085387358340)) (lf 15906726091) (lf 878301993499017246))) (node (node (node (lf 13355835527) (lf 864783497096069160) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446957) (lf 950367283447365652) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 1153055656434892842) (lf 62127843418185) (lf 62127843418185)) (lf 17249001717)) (node (node (lf 114909770817679) (lf 109961363914776) (lf 114909770817679) (lf 114909770817679)) (node (lf 101717107875993) (lf 1153035862943596552) (lf 101717107875993) (lf 101717107875993)) (node (lf 9076798002143725928598) (lf 1153055657374416952) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3424537)) (node (node (lf 1269907) (lf 109962437656616) (lf 1269907) (lf 1269907)) (node (lf 12819325087) (lf 140753326931980) (lf 12819325087) (lf 12819325087)) (lf 1585320401457315920) (lf 3440993)) (node (node (lf 12282306727) (lf 7527172407557188288576) (lf 12282306727) (lf 12282306727)) (node (lf 14027399367) (lf 17181179952) (lf 14027399367) (lf 14027399367)) (lf 131957302051020) (lf 1080971124496269356))) (node (node (node (lf 92918464454789) (lf 1008908580776837178) (lf 92918464454789) (lf 92918464454789)) (node (lf 4094107699) (lf 1062965521945559082) (lf 4094107699) (lf 4094107699)) (node (lf 132506252353741) (lf 936852081955274800) (lf 132506252353741) (lf 132506252353741)) (lf 16846250171)) (node (node (lf 5704458261) (lf 6863008537417445982238) (lf 5704458261) (lf 5704458261)) (node (lf 105016045559987) (lf 114359947362316) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564270233) (lf 1153055657642852412) (lf 14564270233) (lf 14564270233)) (lf 3195179)) (node (node (lf 120957017735316) (lf 112161729380396) (lf 120957017735316) (lf 120957017735316)) (node (lf 1441187619047669808) (lf 846764700808478740) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1892547) (lf 3449251)) (node (node (lf 12416524425) (lf 8265060189303468556360) (lf 12416524425) (lf 12416524425)) (node (lf 13893197963) (lf 140750240350270) (lf 13893197963) (lf 13893197963)) (lf 17114734831) (lf 954870336271843392)))) (node (node (node (node (lf 1597575) (lf 1080980471888609364) (lf 1597575) (lf 1597575)) (node (lf 59926672416811) (lf 116562057658446) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970472298815684) (lf 828755793683021866) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 16175194321)) (node (node (lf 1206988890263601156) (lf 15033565280) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 101717107957927) (lf 1062965523153518652) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632900) (lf 1153022671622438962) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17248952545)) (node (node (lf 12282159239) (lf 8855337962174994251806) (lf 12282159239) (lf 12282159239)) (node (lf 106115557187757) (lf 134148203610124) (lf 106115557187757) (lf 106115557187757)) (lf 1728667) (lf 3440961)) (node (node (lf 15100813471) (lf 113261912113206) (lf 15100813471) (lf 15100813471)) (node (lf 1663171) (lf 140747420860436) (lf 1663171) (lf 1663171)) (lf 1892521) (lf 1597584))) (node (node (node (lf 13221666949) (lf 1008889889079164952) (lf 13221666949) (lf 13221666949)) (node (lf 16040583339) (lf 14965669900) (lf 16040583339) (lf 16040583339)) (node (lf 8191291231262545068174) (lf 9002839863767970807850) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2023543)) (node (node (lf 113809185431687) (lf 6863008534118911098904) (lf 113809185431687) (lf 113809185431687)) (node (lf 1515577) (lf 882780298319101960) (lf 1515577) (lf 1515577)) (node (lf 1777875) (lf 9002866893062316474424) (lf 1777875) (lf 1777875)) (lf 3227913)) (node (node (lf 119309428072601) (lf 7084387486198430908456) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115691405495) (lf 882808885621522444) (lf 106115691405495) (lf 106115691405495)) (lf 778319) (lf 3539279)) (node (node (lf 417827) (lf 109963645616186) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 9003074038853966594068) (lf 13893181639) (lf 13893181639)) (lf 16040943787) (lf 918841536971112478))) (node (node (node (lf 1122313) (lf 1008898685172187176) (lf 1122313) (lf 1122313)) (node (lf 1369155863667154984) (lf 116011228725310) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 123709085573325) (lf 936846584397054000) (lf 123709085573325) (lf 123709085573325)) (lf 17248985273)) (node (node (lf 114359947894926) (lf 116558433779736) (lf 114359947894926) (lf 114359947894926)) (node (lf 12953526441) (lf 765693303332175884) (lf 12953526441) (lf 12953526441)) (node (lf 5973385241) (lf 1153025970828460092) (lf 5973385241) (lf 5973385241)) (lf 3359007)) (node (node (lf 10671579275) (lf 113260972589096) (lf 10671579275) (lf 10671579275)) (node (lf 140200551833759) (lf 846764700405825550) (lf 140200551833759) (lf 140200551833759)) (lf 9445746397716005191888) (lf 3539297)) (node (node (lf 15503646887) (lf 109964048269376) (lf 15503646887) (lf 15503646887)) (node (lf 114912455598217) (lf 855785095008075832) (lf 114912455598217) (lf 114912455598217)) (lf 131957301805228) (lf 900827140072210486))) (node (node (node (lf 110511187435657) (lf 12886081600) (lf 110511187435657) (lf 110511187435657)) (node (lf 7852236851) (lf 116010825220144) (lf 7852236851) (lf 7852236851)) (node (lf 123709085524113) (lf 936853181466918960) (lf 123709085524113) (lf 123709085524113)) (lf 14093884496544902398014)) (node (node (lf 14295441557) (lf 100066161770526) (lf 14295441557) (lf 14295441557)) (node (lf 103916399648923) (lf 140748628738060) (lf 103916399648923) (lf 103916399648923)) (node (lf 761883) (lf 1153052359242137662) (lf 761883) (lf 761883)) (lf 3244337)) (node (node (lf 120958896832660) (lf 9371954890327439704108) (lf 120958896832660) (lf 120958896832660)) (node (lf 106115691389089) (lf 140748226986004) (lf 106115691389089) (lf 106115691389089)) (lf 133056612319426) (lf 3359103)) (node (node (lf 10994520700901422022666) (lf 8265069196502723313736) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 42336231399437) (lf 140751448309840) (lf 42336231399437) (lf 42336231399437)) (lf 16040943823) (lf 1144021520621748288)))) (node (node (node (node (lf 873778601320824964) (lf 1144037463741677664) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 33538393350157) (lf 123159530176596) (lf 33538393350157) (lf 33538393350157)) (node (lf 61028197523471) (lf 1062942977795948586) (lf 61028197523471) (lf 61028197523471)) (lf 17248952529)) (node (node (lf 9887797121270128132100) (lf 6862900447727854010392) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101717107859607) (lf 140752455336016) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406084) (lf 8781532982476628590642) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162371)) (node (node (lf 10330428896601853558792) (lf 8855364983772758523934) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105565801365676) (lf 882803388063301644) (lf 105565801365676) (lf 105565801365676)) (lf 9224371956932425629850) (lf 3547567)) (node (node (lf 123705863954577) (lf 131953610063926) (lf 123705863954577) (lf 123705863954577)) (node (lf 97926681079912863791333380) (lf 6936804515414115024916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16174882985) (lf 900827138058944536))) (node (node (node (lf 2617319431) (lf 756691608480841758) (lf 2617319431) (lf 2617319431)) (node (lf 16040583311) (lf 116011093688332) (lf 16040583311) (lf 16040583311)) (node (lf 1712209) (lf 8707709972986590625834) (lf 1712209) (lf 1712209)) (lf 2089207)) (node (node (lf 10671480971) (lf 7084387477402337886232) (lf 10671480971) (lf 10671480971)) (node (lf 35737953558569) (lf 6936804508817045258248) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728711) (lf 8781532985775163473976) (lf 1728711) (lf 1728711)) (lf 3244301)) (node (node (lf 7969822186296669536392) (lf 8264979106917989695528) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115691372703) (lf 1098981670956531724) (lf 106115691372703) (lf 106115691372703)) (lf 1827023) (lf 3490133)) (node (node (lf 11544100996) (lf 8855364999165921312826) (lf 11544100996) (lf 11544100996)) (node (lf 8486430125394151096454) (lf 93469226172458) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941613) (lf 1144021518340046878))) (node (node (node (lf 9740205143286557491204) (lf 1008900884195442732) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 102816619585683) (lf 116009885630506) (lf 102816619585683) (lf 102816619585683)) (node (lf 132505178595529) (lf 846777889042399280) (lf 132505178595529) (lf 132505178595529)) (lf 2105529)) (node (node (lf 10403094675) (lf 139648178307096) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 846758097832804364) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 1153029269363392572) (lf 15101272277) (lf 15101272277)) (lf 3490079)) (node (node (lf 10805797013) (lf 123156577386536) (lf 10805797013) (lf 10805797013)) (node (lf 35738356260921) (lf 8707709957593427836942) (lf 35738356260921) (lf 35738356260921)) (lf 9445746397715736690848) (lf 3309933)) (node (node (lf 31339370061863) (lf 113262583201856) (lf 31339370061863) (lf 31339370061863)) (node (lf 14027399305) (lf 1098979474886524984) (lf 14027399305) (lf 14027399305)) (lf 69826438291535) (lf 900827140340645946))) (node (node (node (lf 7379454313395251101828) (lf 1008916277358231624) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7852204053) (lf 129756532932656) (lf 7852204053) (lf 7852204053)) (node (lf 8265082710607389065360) (lf 1062957271447273520) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 141304358985967)) (node (node (lf 1237015) (lf 7527109338470707314718) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 846770192460890124) (lf 105015911211163) (lf 105015911211163)) (node (lf 614427) (lf 1153052359644790852) (lf 614427) (lf 614427)) (lf 3391797)) (node (node (lf 10551960982613777399822) (lf 7379535399074901999670) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 141300197728441) (lf 6567806583544469602324) (lf 141300197728441) (lf 141300197728441)) (lf 1892455) (lf 3473791)) (node (node (lf 12550774955) (lf 8855446071655795523656) (lf 12550774955) (lf 12550774955)) (node (lf 51132458639373) (lf 140753864228980) (lf 51132458639373) (lf 51132458639373)) (lf 9372026984762366017742) (lf 1008916280780783688))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008918479804039244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 8855365009061525962828) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323589) (lf 8707709970787567370278) (lf 130306155323589) (lf 130306155323589)) (lf 62129722499121)) (node (node (lf 2885787659) (lf 1080976070419546188) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 1062965522482430002) (lf 1499191) (lf 1499191)) (node (lf 696403) (lf 1099008059235991600) (lf 696403) (lf 696403)) (lf 9445881521099197104318)) (node (node (lf 10671562903) (lf 8265006123018195828766) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150619963546) (lf 140748897206284) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1810635) (lf 3506487)) (node (node (lf 8191210140627843104918) (lf 8265006136212335362102) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1153027620231151776) (lf 1153014973027663892) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 1892519) (lf 107214598701110))) (node (node (node (lf 1409392645) (lf 17047249022) (lf 1409392645) (lf 1409392645)) (node (lf 15906218155) (lf 139654083887216) (lf 15906218155) (lf 15906218155)) (node (lf 131405666967755) (lf 7231925411090868355114) (lf 131405666967755) (lf 131405666967755)) (lf 16443662515)) (node (node (lf 1215988393071165446) (lf 6715371531134182948888) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 100617327796375) (lf 140746615259144) (lf 100617327796375) (lf 100617327796375)) (node (lf 974937) (lf 1153051258925187122) (lf 974937) (lf 974937)) (lf 3285391)) (node (node (lf 88520954929301) (lf 131951999451166) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356211743) (lf 882806686598234124) (lf 35738356211743) (lf 35738356211743)) (lf 15101305045) (lf 3457353)) (node (node (lf 15100813457) (lf 8265006138411358617658) (lf 15100813457) (lf 15100813457)) (node (lf 117111747289221) (lf 8707709960891962720276) (lf 117111747289221) (lf 117111747289221)) (lf 7449960491) (lf 13087473688))) (node (node (node (lf 13355786375) (lf 10604380190) (lf 13355786375) (lf 13355786375)) (node (lf 130854635749518) (lf 17181696012) (lf 130854635749518) (lf 130854635749518)) (node (lf 62127843434569) (lf 1153035865225297962) (lf 62127843434569) (lf 62127843434569)) (lf 17114783975)) (node (node (lf 7600770206283894702214) (lf 105563317338136) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737953443865) (lf 1153024867827154952) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023623) (lf 1153035866164822072) (lf 2023623) (lf 2023623)) (lf 3293455)) (node (node (lf 2080595979) (lf 105564391079976) (lf 2080595979) (lf 2080595979)) (node (lf 12819325111) (lf 1062963868517138444) (lf 12819325111) (lf 12819325111)) (lf 12986944728738600517712) (lf 3318163)) (node (node (lf 10847144912192706764834) (lf 9371954898024021098554) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12101460473106039095304) (lf 103364830920752) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 132507057873069) (lf 13087604776))) (node (node (node (lf 92919001325703) (lf 12214992950) (lf 92919001325703) (lf 92919001325703)) (node (lf 133053122240658) (lf 950362886877184042) (lf 133053122240658) (lf 133053122240658)) (node (lf 123709085556937) (lf 140749836845104) (lf 123709085556937) (lf 123709085556937)) (lf 17114816747)) (node (node (lf 7748434236364146507923) (lf 9371702681051725103134) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94902964506261946789871642) (lf 10737811468) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843417) (lf 9003074060844199149628) (lf 1843417) (lf 1843417)) (lf 3309863)) (node (node (lf 14832607393) (lf 102266124582956) (lf 14832607393) (lf 14832607393)) (node (lf 11806208975238779568176) (lf 765699907515662356) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 106994141370981130044981282) (lf 3482023)) (node (node (lf 11342766217) (lf 131954281152576) (lf 11342766217) (lf 11342766217)) (node (lf 15772262603) (lf 140750106132540) (lf 15772262603) (lf 15772262603)) (lf 132507192058063) (lf 1144021520219095098)))) (node (node (node (node (lf 1597573) (lf 1008919579315667022) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 123158993305676) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697860) (lf 1153035864956862502) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1657386792527724592)) (node (node (lf 13624270987) (lf 13825605710) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 1062965522885083192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 7010591508201761865778) (lf 1728659) (lf 1728659)) (lf 17249067233)) (node (node (lf 12282159251) (lf 7527172388865490616350) (lf 12282159251) (lf 12282159251)) (node (lf 4362575931) (lf 107756703318028) (lf 4362575931) (lf 4362575931)) (lf 1826971) (lf 3350935)) (node (node (lf 10805829785) (lf 109963377180726) (lf 10805829785) (lf 10805829785)) (node (lf 565315) (lf 936830091722620948) (lf 565315) (lf 565315)) (lf 1974503) (lf 131954482741360))) (node (node (node (lf 1122437) (lf 864774701003046936) (lf 1122437) (lf 1122437)) (node (lf 11476983951) (lf 116009885581324) (lf 11476983951) (lf 11476983951)) (node (lf 131405532717199) (lf 6936804527508742930474) (lf 131405532717199) (lf 131405532717199)) (lf 2007157)) (node (node (lf 113809185431691) (lf 8264898033328603856920) (lf 113809185431691) (lf 113809185431691)) (node (lf 9076626847213796245654) (lf 140748226887688) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 581655) (lf 8707709980683172020280) (lf 581655) (lf 581655)) (lf 3547567)) (node (node (lf 101715094446217) (lf 7084369471799921393704) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216705591) (lf 1098979471933243404) (lf 69823216705591) (lf 69823216705591)) (lf 1810645) (lf 3359055)) (node (node (lf 8265006124671624741008) (lf 7822320309438543102010) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 954875284410613892) (lf 8781532965983954173972) (lf 954875284410613892) (lf 954875284410613892)) (lf 15906726059) (lf 878304192522305566))) (node (node (node (lf 11208417415) (lf 900812294115098664) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446953) (lf 1062965520469164052) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192781) (lf 828760191729549360) (lf 62128917192781) (lf 62128917192781)) (lf 2023669)) (node (node (lf 114909770817673) (lf 112160387203096) (lf 114909770817673) (lf 114909770817673)) (node (lf 12416639145) (lf 1153051256106614792) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 7674701321951836094524) (lf 1777753) (lf 1777753)) (lf 3473689)) (node (node (lf 1269899) (lf 8855355982071061905448) (lf 1269899) (lf 1269899)) (node (lf 17114325179) (lf 140753461166092) (lf 17114325179) (lf 17114325179)) (lf 123709622460577) (lf 3473761)) (node (node (lf 11342766215) (lf 7600959383852160712768) (lf 11342766215) (lf 11342766215)) (node (lf 114912455614601) (lf 828760198708920370) (lf 114912455614601) (lf 114912455614601)) (lf 131957302050988) (lf 13087637548))) (node (node (node (lf 110510650499205) (lf 12483428410) (lf 110510650499205) (lf 110510650499205)) (node (lf 3825623061) (lf 1071972721200316458) (lf 3825623061) (lf 3825623061)) (node (lf 123709085556881) (lf 1062952873400696880) (lf 123709085556881) (lf 123709085556881)) (lf 1144052310303654074)) (node (node (lf 10268876947) (lf 7084369466302363254814) (lf 10268876947) (lf 10268876947)) (node (lf 105016045559979) (lf 129753110380556) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777817) (lf 8781587032269226901566) (lf 1777817) (lf 1777817)) (lf 3309867)) (node (node (lf 990895282853200020) (lf 113261241024556) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1441187618913452080) (lf 882793497827508244) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 1990891) (lf 3187075)) (node (node (lf 1515689) (lf 8855355999663247949896) (lf 1515689) (lf 1515689)) (node (lf 15772246155) (lf 936856485370658884) (lf 15772246155) (lf 15772246155)) (lf 16175194319) (lf 1008913531800387648)))) (node (node (node (node (lf 1204363) (lf 14228676692) (lf 1204363) (lf 1204363)) (node (lf 33538124898317) (lf 8855446074954330406990) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695823) (lf 846770192460939306) (lf 1695823) (lf 1695823)) (lf 17248952557)) (node (node (lf 1207006482449645572) (lf 1144037460319125600) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 101717107957911) (lf 140751649865788) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762089264516544363790356) (lf 8707709977384637136946) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17248952513)) (node (node (lf 6715326495144419672198) (lf 109961766567966) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559227) (lf 17180262412) (lf 12953559227) (lf 12953559227)) (lf 2056395) (lf 3473729)) (node (node (lf 106113677910169) (lf 116560447045686) (lf 106113677910169) (lf 106113677910169)) (node (lf 1613893) (lf 7674647256766074994708) (lf 1613893) (lf 1613893)) (lf 15503794345) (lf 878288798956634136))) (node (node (node (lf 1613957) (lf 1080947483117223960) (lf 1613957) (lf 1613957)) (node (lf 16040419471) (lf 116010422517772) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297806) (lf 1153022671085568042) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8523800691)) (node (node (lf 10671497359) (lf 7084369463003828371480) (lf 10671497359) (lf 10671497359)) (node (lf 4362543159) (lf 1062924286098276360) (lf 4362543159) (lf 4362543159)) (node (lf 1777863) (lf 1153025970560024632) (lf 1777863) (lf 1777863)) (lf 3293449)) (node (node (lf 6789122479188201341064) (lf 7379535391378320605224) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953575611) (lf 936852081955274764) (lf 12953575611) (lf 12953575611)) (lf 1040479) (lf 3375445)) (node (node (lf 11611218053) (lf 9371846811632964010042) (lf 11611218053) (lf 11611218053)) (node (lf 13490512007) (lf 1153051256911921172) (lf 13490512007) (lf 13490512007)) (lf 16846250155) (lf 1008913529518686238))) (node (node (node (lf 40133852209157) (lf 1080956279210246184) (lf 40133852209157) (lf 40133852209157)) (node (lf 1466419) (lf 122608298491966) (lf 1466419) (lf 1466419)) (node (lf 132505178595533) (lf 1062947375842476080) (lf 132505178595533) (lf 132505178595533)) (lf 2007257)) (node (node (lf 114359947894920) (lf 123155503644696) (lf 114359947894920) (lf 114359947894920)) (node (lf 12953526425) (lf 81367081844748) (lf 12953526425) (lf 12953526425)) (node (lf 6510288969) (lf 7674728343549600366652) (lf 6510288969) (lf 6510288969)) (lf 3408159)) (node (node (lf 12550660251) (lf 8855392010868080934952) (lf 12550660251) (lf 12550660251)) (node (lf 17114325151) (lf 882783596853985294) (lf 17114325151) (lf 17114325151)) (lf 8302034753247350751392) (lf 3309923)) (node (node (lf 127005875298439) (lf 112163071557696) (lf 127005875298439) (lf 127005875298439)) (node (lf 14564270277) (lf 882806692772347960) (lf 14564270277) (lf 14564270277)) (lf 1957999) (lf 1008913531129298998))) (node (node (node (lf 110512261177481) (lf 1144019868133081152) (lf 110512261177481) (lf 110512261177481)) (node (lf 7852154901) (lf 122607894986800) (lf 7852154901) (lf 7852154901)) (node (lf 132505178546321) (lf 1062953972912341040) (lf 132505178546321) (lf 132505178546321)) (lf 14093884496544365527102)) (node (node (lf 117108257235077) (lf 9371765731446508404766) (lf 117108257235077) (lf 117108257235077)) (node (lf 138001394393267) (lf 93461709930508) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007699) (lf 1153055657777070142) (lf 1007699) (lf 1007699)) (lf 3309873)) (node (node (lf 1302559) (lf 131952938975276) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 9002758786880050085908) (lf 141300197744825) (lf 141300197744825)) (lf 7852630117) (lf 3383707)) (node (node (lf 10994736881380184383522) (lf 8855365006862502707272) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 59928820162629) (lf 1071986464424575084) (lf 59928820162629) (lf 59928820162629)) (lf 140203773452495) (lf 918844288233209928)))) (node (node (node (node (lf 1089541) (lf 16107044899) (lf 1089541) (lf 1089541)) (node (lf 59927477755949) (lf 131955623329876) (lf 59927477755949) (lf 59927477755949)) (node (lf 100949364644900102929465414) (lf 1098971775351783466) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1153054011731837136)) (node (node (lf 1207006484530044932) (lf 7084261376612771282968) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 135802102669479) (lf 1099008065611399276) (lf 135802102669479) (lf 135802102669479)) (node (lf 8117540287063797563540) (lf 8707800049377184710706) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3187075)) (node (node (lf 10330573011789929414664) (lf 113260301500446) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564735) (lf 1062947375842476044) (lf 1564735) (lf 1564735)) (lf 1810525) (lf 3195205)) (node (node (lf 10805780625) (lf 139650191573046) (lf 10805780625) (lf 10805780625)) (node (lf 97926681115941660810297348) (lf 7010591491709087449108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1646761) (lf 918841536568459288))) (node (node (node (lf 2617368583) (lf 837756401773658142) (lf 2617368583) (lf 2617368583)) (node (lf 104465014505614) (lf 122608163454988) (lf 104465014505614) (lf 104465014505614)) (node (lf 44535523156041) (lf 9002857878166480322602) (lf 44535523156041) (lf 44535523156041)) (lf 2023655)) (node (node (lf 13892706443) (lf 8264979098121896673304) (lf 13892706443) (lf 13892706443)) (node (lf 35737953558553) (lf 9002839845076273135624) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023635) (lf 9002893914660080746552) (lf 2023635) (lf 2023635)) (lf 3293453)) (node (node (lf 7969822190145161576584) (lf 102265856147496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 140200686117047) (lf 140750105313292) (lf 140200686117047) (lf 140200686117047)) (lf 2089183) (lf 3539285)) (node (node (lf 1376388) (lf 113262180548666) (lf 1376388) (lf 1376388)) (node (lf 1646665) (lf 846770199171924010) (lf 1646665) (lf 1646665)) (lf 62129722466349) (lf 878304193193394216))) (node (node (node (lf 9740205152082650513412) (lf 11543904300) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 133603213631667) (lf 122606955397162) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858284177) (lf 882806686598234160) (lf 114912858284177) (lf 114912858284177)) (lf 1777849)) (node (node (lf 12013707411) (lf 6862945487022662680606) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399027) (lf 1062930883167813644) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564368585) (lf 8707800054874742849596) (lf 14564368585) (lf 14564368585)) (lf 3522847)) (node (node (lf 12684894363) (lf 9371954888128416448552) (lf 12684894363) (lf 12684894363)) (node (lf 35738356260913) (lf 1153024868229808142) (lf 35738356260913) (lf 35738356260913)) (lf 843877) (lf 3342701)) (node (node (lf 26940786663433) (lf 116561118134336) (lf 26940786663433) (lf 26940786663433)) (node (lf 7969930299079227113608) (lf 140749837697080) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13503521126143666995278) (lf 918841538850160698))) (node (node (node (lf 7379454317793297612932) (lf 1080973871396290632) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7852236821) (lf 134154579509296) (lf 7852236821) (lf 7852236821)) (node (lf 8855378520966094717072) (lf 1098986069003108400) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 141304358985919)) (node (node (lf 2080579607) (lf 7822257243650597011486) (lf 2080579607) (lf 2080579607)) (node (lf 138001528610987) (lf 882798990016725004) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007643) (lf 1153051260938453072) (lf 1007643) (lf 1007643)) (lf 3506485)) (node (node (lf 10551960982613777367054) (lf 7822257256844736544822) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 141300197728417) (lf 6789167512429386874900) (lf 141300197728417) (lf 141300197728417)) (lf 7449927719) (lf 3506559)) (node (node (lf 11611234443) (lf 123158724870216) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 1153014974235623462) (lf 59928551661581) (lf 59928551661581)) (lf 1974385) (lf 1080973874818842696))))))
set_option maxRecDepth 524288 in
private def p24915 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9428e42a98552132c1554303860605ea09dc0f50216138c09d4d198a8234626c8c34b1b2139260bd8d9d06d9391e03a8d2a9c8b34b40b64e4380d6018400e470382921c0a6a6c4891a991c0e14782eb0e061c2e3b9870a9c83121c1cc84948e031ddc3804e3f8be638f23a0c7770e8212ca71ec6430c8e15d271dcdd906d9352e2448d4a8e3b13fc6e544738a7611cc27285548e371c7438d4e398efa1cc63b387309c6f11e42ad4e2b8a7606547154e2f9a6638ba71ac53102e10cf60a5833c8a8b135c22885449c6702e42294e3185860da2717c347060a0c1c12f8dc89c5b00b40308d2d02e138ae08983511a1d37ce23284388ea31904330446d8a5211b42aa46d58e221c643bb87530daa1d446f9817a9b8f371c07f875502f61b7e38e86de9c531904713c34705593896294846f0aad388e14787058eda1c12710c1211c3f1d3470ec76d0d99386e31f863b0ae93866273852b1c1936ae3bb8daa9c13198c70481411b95367e6cf817a9c2f1c4438c87770ea61b543a8817b09ea15226e1c3291b8637426cdcd9b0ee9344e2a08107069a344a6cbc541069a365a70ac101065a38526f1cde30da9385626c8533029234740bd4e138cce19942ba4e11891a19943164e0f8dba1ce41b544a1891214b42504e0d8912128224ec3a30939382e298845907ca1032704c1031b6d381e5ea8363179138160898df89c07122424e4e018ea61d426ffc1a70ab137f606f82629a3b34740904dfb81fe36da6fcc1911a1d37de29f8357010717b43444081810200240414df58cd20c726bec5811af937ce25485489b330b441a98d989be318c46f7c5f30bf215d26f6c15102e537ae2f686829bd32f4c1b08bc69bcf13bc09d4de585760a3a6f0c5371bc1378e3bb87489b5714dc6d5433d8a820cf408981869bc315243a487771b571b543ba8daa9bbf01ac6964da589de3692058c111016102ae0aa80ab03091b2e16186ca9b5f13542438dae9bbb34446edc3691bb31d4439cc7530e311b2e24384d501fe03b409086c90d961ddc3b986d50e7205ec27a84989baf07546994db58a76139c6da4dd58e92374e3bb87749ba314dc31c83290ce9373e3a48d109b9b048c13c811e9b9714dc31c83330ce9372610485749a330d240898d189b6b06a46da4dc789b215226e2c6751b871dd43bb8dc18e220da26dfc34d063936f607980ef003936ee29d852b0ab136e6074816c9b63135424385211b6136de29c8323029205ea6d8c0ed1b6136d629586990ab136ce24384d11b6312646948d109b5f12640908dad8e721dcc3654dab82f612c433a4da9869e1a1219cc6690c7a14fc34883390d09369e083813a8bc318f429f858f0aea199c2f086829b4b042c09d4da3891234bc2ba4da18ea61b726cfc3691b3b1b546cdc7770e21366608586490559365e0838d1887df0fbc28e4d9589c219826c9c4df0a5e127a370c52d0746127a2c6c05f0dc21dbc358458b8b1a162c2664d918cd2192434240518b1a01426c7c56f01ca09a2368c7530da1363606f82691b1715bc2e74d89809213322a7c4b70972153a6c3c52f02e11afe37787470d7e02526c2c62704cd360e1db801c873f0e3c249839e9b03021404a4d7f89be13326bec6110b41014602881d89af716a42e7415982b6056400e46bb8ee21aea34ec69d000d35e6370876f1aef1bc412846a18d42001a369cd6704a90e861c7857b09260e82357c1230d5e1b4a6bac04d09990ebe1c883ae9ae70144266475f8b02168234fc5a503661a7a3adc6bb0ee21bca34fc08707fe1a7a375c0df1a8d1a7e2e1875b0d3e1bac0fc46ab8d561d7a6b8c76f0dc135be11381ba8dcb00dc0df45c58aee0ffc2e246a38d461b923acc5670d561d62218c393009a10c42c483bc83ef16940fb4d6d8b9a35ae2d585ad0a3935a60b4851c9acf1b843b786f083af15d400e81d70aea00743258d65822a0ac26b1c2690ade083237cc6270382003413341f5810e084c0fa46ed8ee21bb2353c6a70df135860a883049abf105435c4d5d872200dc1d54d5b872200dc1d64d598b5e08320e3c1b1038d10563b786ea881f1054283840e9aaf0e441d7801d0a6235561f484109aa734b40b94d518b8a02743aec75d1a9f1d1c35f4d4d89be352e29784a09a931af4390c76b0e41351e31382689a8b00dc0de4d438b720244106488d8c4e22341344d418d72027269fc263111b00340e048838eee1b5243dc87b1106113421f888c90f7220c43f844310f5220e4418887088e21e269ecd2d003a037c0b64d3b829e1546048851c8a9f14ec2a8854f0d06145c21947278ece1c9a69cc53b09ca11d42ab40b1816234de0a5818487af14f469343cb87ae0f2c2664d35861234ce336866b0ae934c60aa801c9a5f16cc2d8851c9a5b05340a7801c9a5713b409f4d298e961cce3b987388d5b1ab439944ab896212ac33a44538a7a0ed41f284530869349e1da84389a4b19a434344678a76119c29485549a4714fc32486690d1608dc1834d218cd2347e31582689a3b1b543bb86c89a370b44277813e860719d40a0c6dd0ea61dfa09bc141097604da180c3030a360c020a9c10d02a6063268cc157030d345e15b832104b20a3a68ac259061e0a0a689c18f1a1d344629984d10a421522687c14b030d3436081817a9a1713642a24d0980660702683c0df04cd) (q (ReplayFast.packedGroup 6 0x17b46924f39872e1032788c2cb1e213cde18b8f35866e0e12799c5210a8d3cc66f18d109e5f07340e882a904ba0072796c20703a60072795c6850d12199c3328f298b0215d2793cd11065a3c960a4874911063a226d7c0ff01da0aec0908daf0d9213d44418d0c8e0f1c1c3828da11e471dec38e4de182920cc43318de09e43165c2ba4f1f8b5215d278ec6911cb93c6e29881729e2f002c78b4f198cd20c1278bc5311aa53c5610483069e2714c428e4ecf82923b3a788c33b07093c3e0d2885e8bef17dc2f885749e1b0ef42664ebf82063afa0aac155017a0612785c68f1cb93c261f484129e0f38042a44f058cd21a2a781c10b027d3c061da84329dff042409c4efd85b224b277dc19f00ea04da77cc47108213bde31d862c9deb14642084ef3876637fa751c52109a2112c1cc8ea2816b02d400e4ef1806a0eb239dc73b09313bbe0c68eed817a030400e4eeb86961a2a0e7c1cf00a53ba616c80b180e604da055c107015602c46de4ee780e60342772c63d0d053b8e12f862c9dc312dc264813c9dbf13bc16c813c9dbb132c09f4edb8e621d3a76cc107027d3b5e2208dfe9dab0cb40a48e88820b04240824ed386aa061a768c7310efa19e2767c3311cdd3b362f784329d9714ac0b84ec98996061a763c14b02260d440c34ec58bf63a3a761c0a103193b062cf83aa9d7f05247494ebd86ae3aee33486849d730f9c2ba4eb786a2359275ac4fb0ce53ace27f86749d63220c6e9871d8e3a34323b7c4dd0edd3abe2fd8436885f34bc21783f09d5b0ed421a4eab87d21032754c3b308411db61f3851c8abb139c34a855c822b04543b64ea789ce349a752c4e70d2a1552694cd29092939162988e449bab37542a4473b8e661d2c2a4472b8732125c200872b0e753a8e24b87330e96151a750c6ad0ed13a7e086801c9d3b02dc0684e9b89b2153274cc3e508653a5e2738e958a56155a749c663065a0c0a354c5471a5212622b3c6a90acd3a462eb8e8f839a091a6b2c1cd056107460e88d649d1b00846c08d4f1d171bdc1284e2d806e070270bc8830e9215326ffc3e3083d37ce7018db3806a0eaa6d6c0b71c95368e6d684969aaf07341544d238bb2107a68ac0a101a51dde0168031093d1dce08a8771808e13323b7c5270aa91db6087801c8ed700d46ab47678c62368a0bcc53502f11d860cf8e2c8eaf14cc70b46d58a661b522f0c68d0bc11d1e2908db28d9714e4365469f84361a7a3a2c3471a451d0e15b8d148e5b14f46f941f58a7637fa0d9c1b303e907de0d981f682fb14e40be41c5836207122a6c5330a99096e0da825a839306c40e441f9836607e20fdc1b303f50e761c7839c884314d42104499890e126224ac4870929152e299854a8ceb14dc33a41818a7206020bfc53902fd19de29b86768ce714dc339467b8a6e19ea212c5350849107e29a841e884714d421146b58ed61ad2350c7710d411c7e3b8871e8e571d9c39644b38eda12ca280c7730a011c8e3b9872a8dfb1dcc37e47098eee1c22387c70f0ec11b1e38787228d871d1c36346b78e8e1ada34ec76f0d391a963b786c28acf1d5c2b345018e8a1402259c7430965001e3528006839706c40e545458a661512744c10302f714e40bd4e8789b2151e2998546893b137c296849c9c4b052c0c78107030d19e629b86789a4f14ec712445d88ba349a6d2c2d11b49364e2448d92874300ac1d040b18a8202c269bc5411a6d349629f8d2487530e441d443ad87220eb2316c48d0c59039e24780e68ab714ec2ad45598a7615622abc53b0aad155629d855489471224251449f8912127a1f8c39507e10eae1c883aa886b14f421a455d8a7615721dec393077910de29e8436886714f421944398a7a10e221dc53d08751a2e29f868a8d0714fc34146878a7e1a1a68dc10b1a35062e2a0818a9a1f150468741858a8206120c3c541030d06262a081888d0b14fc34246898a7e1a22725c3491c950cf60c9833c9c23190c708446789ca119a0a9c54102a5041600e8dbd020a04e271bc52b0a76069c71b4e8580621032741c11306a206362a0818c810714fc18f80829bf3150408983511bf13a0607f80ed024139fe298816c82f305e427e84209cfb004c07d4d0b89b214cc0918e1f1a1539ee26c8e771a2139e61f284109cef1abc3aa4e75816e055c1a6854103220622702c53f06aa38121e4c13700aa0f226d4c53f0c7a36a2055c54101550f461e884cc88db14ec2364e738c7a1a34738c53f1b5319a46d445498a661522737c53901fe05ea736c4451cc139ae388836a8e4b1db4392411d9c3e0472734c2db19611ce626d81228d9b1b343b6871506d11b7636e873906c9349e2f78d268eeb1ddc29b87750ce937ae29f8dea9ccf198c29b832f0c7219d26f0cde11ccb12a425383029a4f15040628d26892f121c24b4e639cb60dba724c5391c9139861d983c69cbf0af4127836c9cbb18f433046a9800e1d1c3544dc78a72371a6c8c0ff0241343629c83331a191d4e29f8d908e7b1d4c39e472f8eee1cba092c5810bf9047609284a90239396e0908e599c3a1c5224ec48909391b8624486e09caf1d5438d836e8ecb1d9c3b24e558976394e26586609ca313342cc83bc9c9f1c441b64d9f8a72367a726c32301fe36761b48d9d1b6d0c0e29b83029b8b14dc6e24e4b8a82044c0ab818c8557) (ReplayFast.packedGroup 6 0x186e26c84d5102511de1c8880f034a15cc2b68633205a11dc77d80b10c361682817c697071540b618b81a5066e0e0a729c7cf101616fc411461b89de1a5c72944778722203c30d820f1b6a3ffc3d080e9102e206c413902f08ee202a7ffc571206618d42e744778a423a8c400901f08ee117c411902d102118d61c883950a6211c4206461b8c360c6c3e7461b8342003c0e081bf1ffe0b4c039838b0706035c1a083430c36068408c85710b9a06b431a87ba9fff003c18d822b037e0b4c0398fff070540d62708f96a06714c481450318a62104a816c3e31f59203e297880e8a4f13742938e02a0570e541c98463017610d2729ce531bcd3c76237840c9b9719bc28e47a185ae13bc78e4635872215c42e68531072a173c206831b1c1611ac413817102a240bc287814302d6122c1c9902b0e92220c6e98dcb205a18d42589031066219dc0c080a101a21e84277812909991e863d285d90f4140c63cc90190fa140be33187e4a05b19d46e5831f06620e0c16587d0a0570e443d3880f1036204440088170a423eca814c391072a104a813c46b081911de23b901ea04b0524811c331204319d480bc4b102f50bf617e851c900b192480b47f9900a110422587f8900b201422287f6901f138c407501f87220e4c03a84ed07bd2bee5858b2b042a2bea80ec4e1093f14bc24f501b89c2127a80cc4ef09160e4c32090178216133280ac2d71bcd3d467a8817aa0271a3477250119f6e17342d58682a01f149c24f500d839a0d1c15842e989360eb2173c2e909fe0b9a805c5950ae916c62c085b10ae9402634790078c7a3caa146c52b0519371e27984ff1b8d40163c086768bd317a42f18574a00707341574fbf807e3efa0e7c4c3098a073a7acc6391eb140063ab836c9caf395c6884fff846603427fec23306113fee5418a47042629ca7fcc1491cdd3fde29f853b0b361a6a7fac16302793fce0f881bd805e06f2376c2130dd93fc61ee807c9fdf00a46c04fed8b0e07627f5c0450082090a7f4cfd512193f9e198897a8d3f15e434f4fe58b4a07e27f1c5a30b853afe31c8ebe9fc30efc1f9847a9fbf0efc23d4fdd86560ca419288ec9fb714846f0494986622522473c32511cd3f66199832f11f13f5e01e8fca9fab0cb44d54fd38512071a7e8c5a703f10bee17d83589f9f00fc7e54941865625027e6c03f03913f2e2bf81c89f9317fc7db4fc78b9215d27e2c54b0a9a13c425284209e6713447994de39bc605fa146c4e90ab10a2e14684b105153f0e014839d1a92025a7e0c2270ba51bb604386ec87ab0f546ae46ed8b4e094c37681f88eb7094c3ad80989f7f094c6b381c89f7b021c0fc4a078682281a7ddc1a102d506b627481ad1a4d3ee61d984450841281e0cd855a93ef031472549ef93ee27bc2228a0693d7113c4f549ed8886111c4f649eb889211444f549f78882112c4fb4fb78b5217327dac04302521ffa2f3c5e7077210ca7d9c4d7088a151a7d8c0dd011600727d7c4d70a993eb622485d91f5a19cc25384ad0a8e3b6c20f4fad8efa1dfc3988e01083e12942a34fab8bb2348c31c8ed081ef138c03580f702713ea607a8fa78a5e05b26edcddb0a91206626b84510ee90f6601883d9075517462d782270ba1203e07a849e90131d943a747ff805a01fa171c2e318851ff63fe88090ffe113c3fb480988a2112c40447fd90321ff4223880e8d5313443544197832e061a7a8c4d11ea13e961098b189f47316c633826f1a122e52038c07100ce007241bc52709ba1562419c837089e20ca7d0c19303153e7e27885469f3b148c2a34f9b8066128a7ccc033006e127a7cbc52f1c053d667ac8f439e86152239ec52f0e793e560a8817089f713ec20f4f938a12142c1834f9187da0072370c4df0dc105d629780f902e9361e0318d31816603420c5c14b02e106266968d86822304340c58189022234c27c7c0ad016600727c6c52f1f17052c0b64f89829e05340368063003905ae0b5850b02e938fe0d280d68d0f384c3428e3f0d0d3e1e26c85489f0b11243ba4ec983363b227c1c6630ee93e060ab81889e633cc4744473b8a421cea086c10d1a1d05be0a5816e9eff06941c34f7d83fa08aa7bdc8bb04b223027bcc3e308453dde0fe83009d3f044474f4d23889a0f8c1d98d228ab702dc0c445298a52156a7bac337070d3b261a080b703150d162858509068a3b241a286849eaf0c547ab455b88de156a7b9c05507bd3dc61f8851c9edf05341314e938c723a4a39ec151062e05ba24cc6670d150a0e24c873d05053db66388b15042e307a73ec0091cf93dae005801701f5347607f8d1d1cdd3da601a83ae9ecf13cc2a443db883a19ea1e6c3db079a13322c1c5850b0613327b2c52109313d8e11a843a9ec318e43bac7750a8d3d7e08081209ebb0e6424b4f5b88c2156a7acc4f509e60c0a0fac52b03e93d5e19b8f5583fa0c1a102c2050ae93d4e70e81208e7b1cf437f46d18da20482376c6ed0de53c6619381031a571d5c1b4407980f20b340858d2a9b27054478c43a5874a03e46c947758eea1d227a8cde31e653a460508e909e9f097c319475185961d42395c4d30e553d36046801c9e97031421d4f498b5e173a6e6c11f1b9a048c13782ea9e8f0aec0904f459a223d0e75887489e83115c21b4f3f9a0e05ca79ec3950a393cee2f686889a4b))) (q (ReplayFast.packedGroup 6 0x3d061f28f409e03122429e83e508ae179c78042ab8a7a0aaa8a2c6e11405450e29885190825014e26380529e7314c40748f39092d45060ea82469f3f1b6c44187310e923e7c210510f8a62443a89fc72f0e923a1a861d0c30819039e12e80e6a26f114489b49cf8892273a89ec51902d90ee61dc84cc9da317647688dfe9dbb03d409b44b989723b7289bc44513b53f567f38fd513152f7e89b8bde9dd7192477542e9806a0ba289dc8831b6e03f487f513988a2153289bcbcd06c62f9a89ac3131b8544ce3a48faea26334746c884f520f5359e1298d6703891c3e38786e8a25f042c1ac494186462502896c3b31f5e1d243978ed6a2570d1c84951299e0e1c62893c0330371413e82780af08a54496081832702fd448e86691219bb23442482c32b120926de191832b136d3f5e0ef8fd6a23f381c5f0511d852a091a185c2310615012e02581d8a237173c20849b38ad2173a4d6c9ad08a211144de49ad935a11244d9511782a2445a88cc07301ad445e18b8e349d0b14c428c8e851a593be628c8ef89f3b035c06a86351f39445628c8170a2273e3c0684c158b7a2bec10d822118294446235910f874610326c4c04d1b11443623880d6a21703fc08188baa213224444083991111441e1d6840ca0ef093446d4961a0ee25841248976a20b11c4207510388e20352877c66921dd383e1f090388bd7383c0bd454f8a9e17ac23085070a1210cc26386829de710fc77951019bde431a87fc1cd0c920d4c1584eff8746203a721d03d09c603d4407814f029a0e9c00e8e431dfd43f625e851ca1f70e8c26f90f99b0601941ef50f78d463f2a87ac3a30dc23aac85d50f3869e364a85dc3a5217641aa878c31d0b961042877c5ed218d43b62fd90c6a1d7419445946ad8d5a1c62874c24f06dd439e407905901ea00c409b4fe786663f9a2a8c5510a39439629780f502e53a3e1a38e8ea1c70fac24050e1863205ca86cc64906963c12034c4ed033e03d41d28069101e0e4486c50df84920d9a827c3b508be413a86ec34720c1436e1248854a1b334b481e50d78d461af286ac24d20b5434e186810320e515463348551060e16e62dc83f09e0334cc28e445b88b63c02829c43d20a5434629581a71309433e2df885e9a4b0d3c6924d838726360a866c24d06260dba865c6bb0d6543260d3816aa18f19241a9868a9eb719241a98f3a97df0ea45f7454f8d2617ac2308f5b0a9e1552280c5010dad42f628490bca18b09241b750c38a3205ca860c45f07ad1bfe0a7851c8da31b4437f49c7a182269c19589c6a1830c8c19889e4a17f035c21580d0a17b146c0b950bb822a0eda85cc5110875372e2b98571072a372a3b9c14f0a2a042c82e87731b7942de08582b0a16b00dc1d750b3806606fa383c70706660a3a858c0df04d135fe1d5900e876f0edc6bf41d784ba075a857c31b0ba942b68568331065a266a856c9c70666260264ac273192942ae62e8273189d42a60a88669060d2fe618d85d517f1429e2b485cca14b00cc07d4aad97b62dc408d8aaca1470aa4158810f04d10a9615282a3099942863248688a13f073411f509d8ade17327cec041015a41aa796c4411f3902d605780b48f8f1f1c796509b834a05444c285091ead421e2978d4d210d426618b83371efd3c8e36c8f22a12f0dd45f350958a5e1472849c1fd048942460d2831b02d5171e2e38574a11f0d0c79d508d86760e0a845c04500f934a622583991a52151a24ccfb709321732844c51d1a5e42222a8c53f0cd2154418350898bf60fc2843cd5d09454216225887ea08b138c8225083867606941c150819b8e19d283fc5231f0d41f61988f82a0f7387c7c35079849a419442f4fdd849e21624c2c151063205c2482c3270646261247bcfdd11ee2412659cbd50aa632ca837d06f191141de127824d125941d61878e4ca0e70cac6cf84ff1b8941c60a483231c9141be5e58553190541b68348be2a0d703c407c801ca0d333a42a98cdea0cf16fc4e44c7b87fe31ea832c34f0cd24182831c1cd022a07fc11f506182a20c647aa505f829e05c282ec3930916133282dc5bf0c1541661d5880e820b12ec0824cc19982332c1ff8b30a0af2c542498ad6a0ab142428d816ca0a7330459883f9198d41460a783ed012531c66358c7109262e3247bc32311ed413e1d783dea09b113c221888aa0971de438582ea81ef203c07b83aaa093042c03982cd027d35961a9864902160b346b247ad8f5a0072823c7bb003901a608480690271411607a8d4a9f030d347c04ead8176117c75650438c92190c13350418bb2110c305503f88c6155c25b84bb086a14640c24f5d8a4a3d7247bc321064a23da81ec19f1f5102ae0c880aa811f141c0474fd986523f6281dc2131f7927be4f589ee93db11244f646a98a421aa27e0c5af1f813be62988ef8a05b14fc8164197820e065a755c5311d553c2e2738f0a9da7044c7694d398a5634e2807c4dd201d0a360d1828c89f7176427d8676a04b0bac386870b1b421de48124f91887210dc1dd8f908a8b1514228874f0eca183a6bfc4891afd40e622283b3083d10be28e808f811e10ba69cc1a71a71369e0c78da6a06f0f8c7dc502d89160e4c277863d0999381e703835d06be2f1277dcccf06c232b2655ccaf164a0ffc655455b8322052c2ad4a078296281a409c0bb08f5) (q (ReplayFast.packedGroup 6 0x1d34688899683af03fc0eb4d8581fe054487081d7058644444cb8965224626720ebc4d913be45ac4c480ed0e9a0aec7a940f99e8a14c40a880350cd214fc79e84890a3a0f841f483e707ca03e46c2864906961d4c77585d703ae42ec46d88d3119a40e426b8edb2271361601a8f4501f20ce40bb8543035e231c2708d8511b622ec8858f59064e0adc26b8dd98eae43348754d8582a214c40b9915f061a22ec321c4d7076f0adc78c40f9806a19a429881510a7e122428e83e707d23d1479e80ff078a0edc161911121ea0c7c32186490ea63bac0eb816301f2364c08a825f09c213342c4857483af054429884a1203618c432a83a703ad190e16184d90cd214c40a8853f091214741f48f3d1bb203a40b180f901e204846c9801d1c3a341c6c2874d0c8612742a68f8f087a034c0318fb5008e388627084cc9bb314c487086e112ca263c4ce90cd1bb244e21dbc3c5034a136407f80350cd214c40a8853f091214741f283e91e8a3cf483b80e902c603e4078801d21f20454324834b1dd60edc1838231139e0ac42a682b51c4143e607484d913ce27744c484490576427e710854ca0ef19a429881510a7e122428e83e507c21b844f389dd13aa18f489c87490e5e40e42eb85f1869e3c12185c53108b20f942f8911a83af075c18582a89e8b39cc01a4f398bda404a1e2c0350a8605dc19c81ae806b150c0bb803506b606bc1e288dd1e7200d40bb854306b606bc1e2832b1e8a236c46a91591a221d2480bc8831ba619dc33c84ff202d3d1601a81770a860d6c0d783c509c23d1426b915f1eb303c407c87a7119a11ac1d18eab21f241aa7a2c03502ee150c1ad81af078a3ce4195914b1eb20dac46d824d1e893d661898f458a620cac8a58f4501e203e43d38f59213e22ca7a2c15102e6438418690769e7300d40bb854306b606bc1e288dd006a05dc2a1835b035e0f1488788d509a200d40bb854306b606bc1e2910f0a6245d407488d51a221d2c39987470c5e14847a286410c6a11c479c851707ce3b8c2c78574a2eb0cac0a88173061a2354268914b06d20b042cd88b0a2bb189c319510f806a05dc2a1835b035e443c23891750b96103c2cd86e4a2970cac38887190eae374c70091459ece12aa7acc8bb22163d62887c53121c245e222bc2b71b850f160a8853101fe1364161911121ea0cac1e2845701d2048470e87150e9a457407c80f1133e209c513909f219a25e222bc53121c225e451390cd0e32380489c914522b90f162988151058643d4195911109b203fc1e280e9024238743a6915d0c6a03e4078899f213e45d21e2c47109b203fc0a8853108ae286c1e2915d22fa28821e2c6e12036280c1cb8445078943d626c80ff229500d601a90f5118d3d1646a8f45117543d60d28035107112ee3a4854a84bb23747a188ba806b43d425d8035034a058c07484d90a8627a434d8303131209744ef916b0e961d343998e1d1eca364413d8271193240a606f90a484bb06943f980f901e2427c6844035913612ec87a90291a120c0c0bb8543035e058c07484d922b61d3470e8d91056a00d48c18866806b1364074915b0e9a38746c882b5060605dc2a181af02c60544298837910ce19047ab8517006a00cc11380fb04ba0c02814c1770a8606bc07484d901fe34248bf81211c3a1d342a6843d2052443c24e839507ce18c42c98574a2ff058c15a917f2302460e19a8384a3030c0c433517f81f20544329903507223d5c8bb81bea2eb03e40e04e1f9c3e047a25dc4bb22ea06944f4517d81da388225dd0f509b205442988543060645d40d290e102e61a6c4c4864122f2277c8b580ed0e961d343998e1d1eca36443178271056a0b143308b9b128e07a425d917b85da0ac28bcd01b074e0702814c88108a2226201acf6b2052104c01a80fb022a097415651778cd619b4805517582ee150c0d7831702a23c6a87ad1750c6a06940a8853121ea058c8bc8f0122ee27728bcc4d913be45ac076874d1c3a3644162859b128d45de23884d901fe1b8480d914713aa0e5c1e2c54d07661d243a688830e5e1c941e250f588e213640a8853102e603a487a89df22d614843a58733092e0e5c87ec40f0b96342287ac53102a205cc074863508e2136407f80f901e227a487e830300aa262408f86411c3a1d342a690f5228d45d60bb8543035e0c5c79a886722e70c0c44d516f8bf6453a888d1372292136415f8327226139763468e5d0b360b6a87ad1110a1a43d289bc4d9057e3c62103c2070125274e3648e1d11061d348b749cf939e44dc4e949cf88a2273a8b8ce011b4245be7c384f51cdd0c0e26c80ff066618e47a18dc709ea0c0a8b6c6390605128627084a0a2d734444ef50fd9f1e034a79ac69705963cd22f3c0ff02fd115e2f790fd0a2e115c74c85e7072634ca87ec53d07ca115c87e8e98a2d311248b3cdd90a99459605185dd0acd427e1a38f8f03fa427c0df507786d641dc45945918b2215d28b1c3e901253cf62458f3ca2c3085c610515f8dc223328aecd111441456e6888890a2b3175c2ec914f11a5455e209840f07ca120a8aac10b059a400a8a9c31113514546166900ca29f02ec22c8d1587ca10da1e2c3c502f2015468a50e182a2438224ac521092945361f290fd08753be62e58ef8a2971d5c8988369229303a41868172a28f2754780844513b9) (ReplayFast.packedGroup 6 0x26162988984a33714c488a84129e9f063c69b44c986ae031434585170a3610ec264818c8a8f190416884ef1e9d0f261cc84d30a4a151c751874d01d21c941e4411d823a15228ccc30f120507e62d28087013a357c0fc5197891a09a2769c14b1da546561f48dbc830b041c0c2519381e605b26a4cd490139201629f8804a323052c3d88d2ca31f04243b84fc387fe3f0a1e7c3cf008e0ef2844c53f0cfa42228c6c32b0d953fb60748dff89b63d7a0f5c1eb1fd904d609a812b099919ce3978dd31bfe12b4339518b8a56069c2ab5189859619041565187889e152a8c2ccb719aa09e48598baca3070d041c351818682064c1c150258cc6052419890249e571a44795504b8cc60cbc12c904b1ccd3c1e2538f06a2ff0c941b4517d859e43fa8bcc2c306dd3a962308ea4a2eb18f48b6c68f1ce11db63b68574a2d7065468c51678d2a456a8afc4e722b714ac0ca8558a2b317843329012a29713c430551338d1e0a3288fc30f1b39408e1ab8e249d2b13a474a4fe3835e2fb27d8c71122961b546e98eb3894e3aca744c3491c49399608990229c0f0d448994dc3857e370a6cdcd9b1ccd37a67328de30e912f9616184d922ce0da2093c12701b603ea5eec32b202e39aa36ec2b70dba3a225b9d11f1c0e37a2344c63d0d11295e52b8b6d17ca09f45e94a5794ae2dac13d8b7294af09e413f8bdc94ab295c52a84cc8ad315a42d04cf58b0e013a028c5cb081d013e02881d9009e1332677c6031fc52fae05486c30ddd154e6778beb0aa633d27afc2bf1ebd019606b80d502e205ac03780651f6143ee23583a50dc20e8c75580f121f641aa8a7c31b1f4145361998faaa2031ccc88051478cc60c9433b5135832234da899c113018a448e0a5818c9e8b118c7a240f780d2067c72180f6a2370d44712473d81ea068439e47078c721c1a88bc29304c544461f5843a9da3110c768510f84c637f40718138a0eb0cdc83a4c0b8bb2108a564cc791816077c83c8ac8a217189c13251019b723c02764c1071d91390e0cf8e42a1f300ec2a8c02100bd01ee099807a895f19a429f8550878f12a425783c69fa707747e94f3d8a82052c79e50f581e63eea806c641059e4032211c72f1ba6108a875c1a1059204ea2aac4e70a56155285dc4ef0cc1423e80d8632a0f300bc0df5077808a079c03f458b8b163c32148c639052141d618a838289e31d8c3b4872f1c02152c2a684f1094a107a75ac6490d15108e2128423095a3ad27a2c0b91e8a0674283850b086a40fe2648184a07317bc8a75023832a343a7fec6690d053e7e006800904ce15ac0ec4d63801a002c17982251ac535061ff8d408abb089c0e0447988f215727b9c4e70d1e15620bec149064605f27b2c32b09553d7615b83649eb3384c8804f538b26384a732c1490cc639942a644ab9ba6220c2554f4fa2ba198270bce171ff12416161907491ef241447b4f45833a40fa047c519011d3cbe2688f64892b134424a4f29834a445a771c6451dc53c062698f5c9ca3163c7284eff868e3cba6a0c0291a8106260ba81889b5f13546d74d838c7a1a4484744df87460e9437084df1d5603a40788d831ee6047a33dc4ad0cf53bae1f385ba9bc705246e988830cc6408a6c9c32b0bb2405a24bc10322d90e9e7fe8304806b00d40d0819f02a214c41d384970c7a21d46f185fb0cd20aac24488910a423bac6c9810310cd378e44c90790c7a0544334888f089217c477f87551bc61c6c433810b06960b441588231060e0c341b78d650582216277fcd111f5e224477f88809bc70c9c6f14d938cd214fc782831f1b253a66160892c9b270aac25e914d1d32028421e8d929c4f17ec2f84de38eaa1c6c7134d939bc6152a24bce73074f00d40d0819f092e226c2a1869b09de21d41d38d931e01389e15b836c9b2703d477f83c510ce217c79488808e77134413c827b0e7512ee75884ba892f00d427784970342067c6c983a7874e042c32082d10cc23d3c7134497806a06840cf8d93113600d40cf83a722b600d40cf83a70e961d54399871b1e8a0cac44884d10a42125c168864102160f1442f831306d20b0480688589e8b00d40d0819f10e936ae1958daa9b27364c780889a895705f40bf84ff09553c066ec874922b5364e0a88531101e03d477f8391078a3d146c98f01111d3d164f48a0312f2267c794c2b70626135c78c4d939b2637643a48f2909e6219c42f82b722693ca67d988809bb33ac44334d93931227548a38eb12265361612482c106dd125e0748497072e183630e8617081d0e9e1688641021613bc40780f51dfe0e9c09e8347201a0ac40e9807c878b054418c8f1a86170adc83941d785860aec4c440f98e923e7c3978178806b075c01a80f91b0a0d2c46a8d110e9e1d940bb8543067206bc1e28f450616058c8148d928617236c3348eeb0bae14c487088b30616093446984490c19361601a80f903ae3d141e288db2216235445d84d1064e0adc6ec43c58672231a0ebc0f91e8a14c40a880350cd214fc79e83c5034a075c1a58eeb1b0a058c6c9830704be16d47944d858cd23bac26c853102a214fc79e90e1061636147a98d110a9a287c2248a149ea70b0c26c874d0eaa387438d8d9101da287c86689709b0b192426c866913be03b439d862f1dc644020ebc4d901fe05446c280e903ae0b0c88881211c3a)))) (q (q (ReplayFast.packedGroup 6 0x12544b2833f05961a441c4455b892a259419e88eb029201a445980ff09b2378c767866306621b243a486d70a9a1c2c21e8dcd00aa38fc42f44958ab61a644b9849511d601a445982bb2381156e24a88eb00d222cc34c8973060625e4196832712ce0ce44b44495892a153e34c8972892b12544b48a0710bd125603488b3057612544bc8639065236ec2a7808312ed153e227844908a2217c4b6896f1c6625aa24ac495063e156c42f449580d222cc041897706b6052c24a8967063a0c3c5f2844f10be25b40c88e34892b01a445982bb22d911761ab855a87931a4c2a742c9820209646f2429f8c7a3c12034c06910bd05ee0c78f8c81ef14bc0b940ab8a5e03d414f4069815625a407b8965079201a431780f712ca042c055896905921a644b9819f08ba1d2c399817b1e5d117634c8d1112e501a6055896901ee25940cf810b059201a40bdc0e91bcd01a622e8971015625a40bd806912d61a644b98ea31e5225b222ec0ab12d21cf40bdc0ab12d203dc4b2817b079343ac4b8417b815625a407b896505921a644b9806912d6067c0bd83c912d905ee24880ab12d203dc4b28069033e1f3c298810b09de346c6d2875100c201ac72280ef0ec20dcc8ca8d8d231103de34c897300d225ac26b80f711d602ac4b4819f0f9e0b5c0bd89710a420f244b68f2912ce0cb422e87a112f218e4331881920fa25dc21e8e4501ad117605589690d3225cc0cf806912d60b5c3e7817b12e20f244b685210c5e117439b8749092a3ecc1cb8e0b12dd117605589690d3225cc0cf806912d60b5c3e7817b12e20f244b68f2912ce374c7338f2b12f10f2622583c882f7390c8734069815625a416b869912e6067c055896909da01d4402896502f603a403489710a42134422e80f711d61f3c082904f12de16644bb84491e661d2c3998f2f0c5e1e847a18978900b0b24781417b80ea02ac4b4819f02f5117603a80ab12d2067c079817b85ae04da07bc0ab1d9225a2055c19f015603dc22e897902f61a644b987cf0156054481e89710a4213440cf8f4312ca042c1688da51a36391c0748e4512d63a8c4b6445d88ba05ea1e7d1b31b9d05ee4bb869912e602ac0a8903d12e21484268835b033e468c4758d110eaa1c6c0bd89790d360cac7a18bed068e25920bdc4ef0d3225cc334834f0c7a1a2c2fc85fb12de11240bd896505a2474c68d8a5117b20f3c402417b864e0adc72f8efd17a903de8d188ea81570d6c07b8973063a02aa07bc19f02f502ae3e780f7015623aa07bc9670f9e0c8c75b8965021603dc18789711bba39c474c4eb792ce0524191835b0f9e3cc44b8819f20b20c740ba4e7189de067c824445d810622cc31e868d0b361174738896688bb24b4160835b05ba0c3c18e8cb105a2259412c8d3f1931020e34c89730586117431e868d010647046fb88ea9cd71a347ad445d92f21a644b982c30e6a259418188eb065218e46dd8e6b12de11742f780c512d63d04225896c9cd7110442f896d032202dc8814dbb820213642a68be50e921d343808e1d051e09cc7af473592f21cd44758ec70322217a39ac69912e60cac8e0469982f6069c42f44799bc639aa0bdc85f1d6e139c23c8d2712ee25b46da852b231625a47b9846312f225bc34c85d91a460ecc7d58ed10e6a1cc44b284b10dbe1df433b84ff0cc6259c68c817b11d51a6634c832512cd1a6618f8ebb12f236ec34c896906560ca4475916b12c936ee18f8ebb12f236ec8af88eb065647626ddc4e71b7547761658388a3b70c5c1659082a3af03fc26c87cf0c7a17c42f685fb12ee25bc224854d0e9a387409080ed23ae37c44b8516d8c7a45b44b9885f23b647740c888eaa3bb47044b951dba346470447551d9835225a28e0c4d9226203b48e08970a3af03a4076897123ab13846a551d3a3a6042c16188b2a3a7403474c51d1820e3d3a75bc96b1a72217a740c1130c823ada6b9c2c31d011bae7cc81c08b1735cc2c542af8dd60aba8e7c1a5071537266e482449a2f1c0468b4f8b84d20ab208bc0150036045c82e4f2b8c7a3caa39cc0590e7136861a9834305b50a7e0c78f8a853b368476a41d3853a0a7c0e951a989aa46a2381c2590e0544fe0748f5e97d744fc77941fb8c22173a044c08908362fac0fd439f841e06e2015c02b073d47361078e2ca39716f468f51c9841e06f28e3c49317e147161078d0902d5470e10791c189c207042978f98a37f0fe443c51bd9a12421a572c21115c946ee10781c0a373083c2ea859b037546de2b785d29a3f46e48db42f785ee347a8dcd1b90442086c5de51b99782084c5e551b795ce2bbc10a8ae4a36b01cc8d740ab833e02ac0b541d383a6162a8a8c10b22a146a61918149235146ce1959016a24b02848924e9583463a52727c32b202e393a8d8c4a7024546ae8d58f009f3700dc7cd51958a6200741d68f089c8b0184035819f0a6211c47229195220d46be27782d9027d46b631c8f8285e3052c2a0848b1e7a0bc46e551ab8e6e1cbc7794ebb8d1e18f475d419b83360e0a8bfc5830b413cae1a18f2aa26b02dc89a5121a2420c3c8bf51a9858603b468e51a7834e468a1f8c5b307e13ba60398ee9234b03cc0779112a34702dc7c051a18a56069c7b9519f863e156a8cec3691b8a1c5425884a71c3a36e4090514f8a62453a082c105027d4166721806920b1) (q (ReplayFast.packedGroup 6 0x166425290990fb9129634b85350766135c25287df0fce3cb43a488830e5e40dc05084770f3203fc3c7831f067639bc3e884f90c721d023c7c571003209143c78f7e802b16643eb87b90f661e9c00a912d1015005634b85990fee148c19b88010f3a3a1c3a4872f1ef2028400a47a78f561fdc40187e90a461e9c2a547aba25a1eac3f687ea8f6716643d943438b321fe413588110bae1f5c1a187b38f6a44b43d943438b320d0c3fb85d70ff209ac3d587ed094a1faa3f6cfaf0f4f46cc3a443438b321fe44088343094b1a5c84c43438bae16641a183910a46203c297901b01d212943f48beb0f35129629187a70e921d343978e1d1de63b5c3ce84a5058636423d3ce870f4d0d0e2eb85990bfe1fb43fd872f0e923cb479984d706851fee2eb85990bfe3bcc1a185ed079e200a3f6c7e90fda3bcc76d8f328faf1f7c3ee870b89ae3bcc397870a8f7318f43468ffc8f571f7c739880c802b091c34b856d002a0c5c79b8f3505aa076231ac6350f291e8634b91828c6b09ac31a87e489f70ca427d46358ff61e844088391072a15c42b68f290c6a40cc2a985310fae17f42de840d006a033421e87bd0f621ee43d985d907663ebc27887490c161cbc6e9824d09f61eac18f9092902b14b480d480183560b5c1c447fd8c7a1a3475e47fb83221f5e4c28ffe8f4319a429f839509160544789478f863608323c6c1ef21651e2e0c991828f0f0c844b24121864a04823c2c4491e661d3439284d707660e641e147818a560e441ca85711e3a1732368c1132245186e1098af088433104639821519d10146238805088173424807438789a234a21a1c8150b321fea135c795084209ac4138691034a003c1a1840b070d108621087f28aa70e441ca8531204d09ae135855308420b7433186d10fde1e6c3c584d90c361ec46fc87d30c720cbc3d887ef0ce22044007801523221e143f585231f0a1fc42cc87f90f011e162a0848b12e51c2e3a48f2c8c3709ac21086d10f36154c30d87ee8da3003c00d8019002a1c2c3688785140e411a3c2c787067a1e12368c33f0da11e0629187748e171b440a480ff0e163a4c2a9861b0fad1c2e16586d10aa6003c30d878d0816420a30dc3310292136473788830dbe1d243c0881112ce186c2a646d184d61e9a33dc343070909ae400800f04d6102e18d81c084d720040d082d7205e217c2b8856d1002154c33d86d112f21e842fe81a105ae0b7400d8573050e09ac2778ed904b2005400c80c7001e15cc0e081bf03d2167c1218483044e102c3fe878f0e1632843018c9e92f30e4440785730c6525de1ca848b10ff05846b448018cf610843c546d18cf61084368878a8db7112443f46d18cf60b74368878705ae15cc00d810b0c823e2a368c33b0f0d19ee21084770fe5065e1a08196833b06746934553884236d43f944258dbe1e0436d87310bb20cc433d8424884310843d385530da214ec80c87d88aa71b444008553084225dc8998ebf104d25de14384e70a76045c31e8ebf0f5125c66af8fe48da31b4440d48018da21084400897092e714c46e548019002041c7a780b70f19200616e880092e30b743d1880189ce1504245852b0296456c3478dca8f5b0af412783668aa7204436887b708421e5c40087b9002a0064007801b0a7640643d6832106b60b742b8856d1d2a44cc21e87bd0bfa0d642ec855290031a5414646d18da220043dd4817864a259a400c80112e2209c81680fd1b6e220c3a48d110722203c40b4971864620446f484490c37186c411496d85823772400c4210f4d1b4621088010da21e9a400c54108420b742b88573104e1e9c33790190fb2399c3bf8e011002147c79e480190223ecc400854b087a112430d901f11311b46083902c8c3720442228599100111b6273869508d912b60d38d268843204436882dd0ae215cc482896d0cc60c943dd866f02963cf428f852b0a5e14c430d881b102e202c688844107c61d247b087750e5e1f6425683510842044c761496f888a15324b6c6d1104d25ae1678e8092cf198c2ec867692cb052479846d18da224143dd46d18da21f64702879488170e441ca85310815258631e868d1bed1b4619082bf12c21b4440d830f1bb92586273868f22b51b46368881690330b1c87446d18da20b7400d85730c7a138440c826b0a7e0e441ad83950916052c81a852f0a3a195433f81d70fb224b612c8321191d1b4629f863d09c2417407e8819125a03a4270839106b6456c81a862f03ae206c3ec874309b21b42496c391093d23ae1619120916705441ac485f83e241e240cc5410226417223bc2d708ed201626b8e6c8ec30c5c18047599f3206fa3a8cccb04da329a39ec22503811cd62d2903a8e173184636826d04f231548588b8e8daf04047a3469989a246b2349c1b10afe1d622a7c4ef2091125615f8dba824313641b487110e2a1c646e98e1d1c024514090433f9cce1dec382832f0c720b22041c5d91c9d01a62a7833f12d201a44598693125a0b1c24a896501061cd44b0869911d603fc83891d712cd1a66349833f12d201a4459849512ca24b416387351c0a217a349c69312ce0cfc4b4849512ca01a445982cf1d0224144754693867e25a403488b3092a25941618735059e3a048eb88ea867f0cfc42f455b82a200d471a433f867e259c24a91db12c90cfe787855b12f2) (ReplayFast.packedGroup 6 0x42cc5b5480b979e2f4413c8b68900b42cc52b8d47001a06fa164c6d90e0a0b22401c06b026d200629684e11c051fee273855680e30b4c03881368ff3041c0c781388fe30adc496418d885e06323f4cb0904e22c5236ac14906461b541b447e582260d4477745278a4e36cc70c47e38af200a41ce44eb89d60f7a343c0150d0e17f23efc2291a110b9666a8c9905ca31023e8d0b30fa11f7687f88b081b7036c786407d801a01f23ecc26f175107562ba81d521451f5e6f88655214116262c483bc8fab041c0cc81868fa70c8c19389828fa31b9484747cd9fba22623e5c48f232d1f1e2c582b08d8f198c19283691b8a3c1c38c469d84422a522b2c6030b460ffc2e141b1807e06c46b8869d0aca3f3235fc5632075071e2bf81c68d531afc7e842679a920e82096c85f025901ee01781ed00f504b6096826714c619640f7857d14e206ec37290b3003e28bc107822914d6292453683ff0742157e36386c1013d099e514812d056a157c524811b096a130409e8a5d03c6099c0f48a2f025a144428281bb0dca08a4535841314da0ffc456455f8912123c26084b5006603ec0b1813e84cf0ad4096826704de2982133c48d091e12fc260826922f6099a245cd711fad072e7eb81df1af104b65338a5d0a2a144c2468489091e130425a855f060e0c24133828705420a4c19a8a5b14c60d8c51787cd01d204b401980fb145204fc0cf81a3112209ec245887314d61aa41e081ca825b1454244848f0a0a00bc07d812d02e115f60f781be8abf299c246848f04d2298413687d103de298a0e5ca5d0042077c01e805f0d621acc6b8871f03963f5c2be855f14de0e743e587c6891712342458489216a356c71686e51e42172411547d184e642cc52447cf8c3216823e6c5150a0a05ca3e5c48d09163c7a3e4c03b00bd1f1e1ff8a6c8f8b14c4208470f8a5a10422efc57f1f9e1c3c2ef47c3807e106c3e0cfcf0dce1b0c05447bf87820fe4428859d10f11eee1088b3884331eec3df8af704322c323dfc2230436305a3ddcb13183a085c63747b9982a2bec1098c328f67305463147ab89124252269c4d31c811e9e7b287488f371e6c5a28cf907f633ea3d2c3c1237d1e6e3cd8cff07f22d323cdc3f707fe2d223cccb2916560fdc59342ffa2ae121200cc0110032354a17ec2ff05f91e3e82b8b0e8f130cac7d84783864637a23c0c1ab1dcd1dce0cf91928e7b154c87d43878a460e1a395c0191e2d1c1e1138f488c6b358c39e457b8a46206a0fdc5a903f500ae2bd802a8c1700bc83b45b9a0560052047c511011d024604885b88bb7176c8b24609802a39422eec50f0ee515b60c880d48acf1364898453582061c1a27dc5250e5513c626b9138899313646c844ab86563f9a252c19102d511de0ea82b0888319ac77143af8a6214bc1d740e585ea03946a3441d8a5a3e621edc56f0c650f0e41988348737328c5d9826f19890d0e56d8ae104e22b6219cc6a50d7109ae1df83bc849717ec264417f841a472a00ac01504d605fc12587e70d1e139c0fa8788849705fc125882682ff00540bf882309ce1a540fa879482ff1e542b886710ada17fc2fe88110bb20054273826b0f02069c25687e521a205fa125d175002b005440d419d876613ea0bfce5317ed05e6273916680af139c0ce401584d61f943ca8e750c6a202c13587e50c6a1e5400a882300ae204431e85f10bae0ce422087f309e24354094d06500d1015e40887bb04d615c42b685fd00ae1f8c41281290fe205e423b87a482f304a43f884410a4614d426c80ff1d0e1d244418dd323b626741998d0d0c7205fc27c84ff07b61d02094c4410a460cac2a58fb10e923d9475880a1133a04a43d281791d1e1f120bcc2c706da092489587cc82530d1c320901905a2454454482c10f89015e2b8856d0bfa20443dd826b00ae05e422085230a961d240948d93104d04a622085230a961d243978f7901421f6c3fa8eb10fa604a42df912b12d105e640885d9104d015e3dd85710ada17f402b8826825313c4304405790221104291826b0bb2152c278874908463ac405087d90fca003c00d8337048a091c8958e8f0f8e394c3e7824b0c1500563dd881104d618d43ca85990ff20d0c00a84a502521ee402b88270c6a16643fc81790fee1f541c6c523097505e62cc87f91f5e1d2475887d880af1ee42cc84ab09b203fc3c7805702f215343a480a31ec905e640688031e5a0ecc3a488830e5e05e4051c0a11d1d015e07f8057101a200c3e4852300b20b1c685405781fe13641c685dd0bb60cac6e3854d0eae45c44e987490e9a1dfc7b28dab0e4a420405080a5014610740a286370f321f0c3e08783100a015c2b3839b07851e66163812306da0164124912b0f951e3e07f84d9001e1fa43f583b31e5a1d24441872f0f3205e2255c00f09561e6c085900d037d12ae3dc8599001e1e3c3ce87a91f5e0cac3a4879909551e3e3dc8599001e1e3c40688031f5e1d2439790370f33028474781be8f1f0cac08584ef0c820e4c1a3819f14a904a62cc857300361f7c3ee87db0a46135c79687490e9a1cbc3928e1d206e028409487e71e861f44320878f0f324064168826922aa1efc160819f14a51e3e40280590b361efa094c5990fba135c8098e6b0a12146c3e8878f0f32067c8169055025203423c7cf5f229244da252cd830d2e))) (q (q (ReplayFast.packedGroup 6 0x22fc46c8ebf10c9081e6da8901124a0e2c0d088a1040e0e1419d8de4840f0b2c103832f11e50e2e529838b11e60b5c19f88a09b07360c36f4ced83be33b24cdc87d00b221524c0c3591faa3352486c90d06b223bc7ec8cd4917f22fc15d898091b3236415d899a9bcb0cfc47946df8dbe0a3444a8d8d833e2f9a36fc6df1b1a2f9a6d5c5d515b633a26c6c1a9034a225236fcbe70dbe36ac0d389228dbf2f9c6c68dab0dbe069c46b89c50646393466a82bf06a626626c6cdab1b92278a23fc87b08fe338a36fc6df1b1a372e0d38be69b93139c0fa4d8d9b1a36aa6ddc9c9120a236a6d5c84710ea20e46cdc90510dd26de4238d8f13960c8c4f448a5845601a241fc8a5136e20fc1928848936f21c444f48a59b3625044db832b00b222926cdc87111920cc445e4c5198a223726c7c331065626a2305cac70c1630226c6c6df03522f9a36fc6df112a35e60d28be68a0305242804adb94462b6c5074d69835e2f9a36fc6df1ad22f9c54b8a9902ba05946b64d69967e2ea401386a98baa083c2e88c411f6e021c3548cea9abf357c7e846df99d2235c4918a2313c628944e289c71bf611e433186df0c0640126aac2f31f4506f65718221172906e60de81b9006604da6a0c5870b41192e27186ea88ef192c23b4d2991b616fc4674d2793ce16fc4eb44fb8b7e13ea1bbcd27040f081c1bb90969a4f2f4c65883791951125e19984969a2f348c71c87d89a1b26e44da914d137d21c6426805910e1081e1038cd483370d040cd4d0b8d2e0e12676c85f158d33161268e62831b15040c64ca384262baa593c00b164d29a62ec8a6899430ffc6744c3584ae3dda593c3e9220d107e22383b31d523a4420f4ac994b63e4200cc00b00311f8e1c98b268e570ffc3f145db80221caa047c50d011d029605285da8e070cb438144258cc610922eec1db159104c609885dc918717a48a08c34914b230c19188a4993f3144495440b9c5a102a64ccf991dfd05060a087d8991f198c33b81411bf5092e324824a98bb11c46aa43b98a7a192c1dc4b278ae62c9a62ac393072a29aa1d1c3a3081d314648289ca987f0b0c26445bb8b763bac2838df31c1930f626b8548986b17a46e449bb856e23d2453c0ff114d24c649889ba98570d6447b8cd49847095c8aa4c1f83d208fa60ec743218d26b634689ac95b32b640344c178c7a092a60acdc310c92fde6c78d2e97d738443a1476d891214b4699876c97a3114446647c78c82138424482cf0b3e1f1a5e0c2c3176737141b484b1094e396a5cdc2c721892e3e2448d6c970b077c6044b7f886a00525bec5bf229524c615f82c712612db66b585ce96d717648d54b69802a3e3a595c2c121bd2ca6168810b1c5111e61958478855b0d1c156463f8c7e18ec2e34b278bd20e547a5801492eb25d4124895e960b0424030813e925f0afc4974b039f8e3ae420847ad8c8245420abc157069a3d522a3cd9b0f590ab6320810b05a2151c156436584920d9257dccd506c232c257bc7bb18e5270e15b88ba937722e415e88ae8e8717ec00a8dee86cb0af41b246fb9c263b92141c2590e860a0c37d84a9094e345a4d8c903064223d236ec3270db926b629f901906a6401a394c9ad138626b44d889ad088e26ea366c2bf0d9a3d7a357c0ff20e506660cc80590d5e1ca21f5c3eb0b752b86084813e95b716fc0344ad98b7e287a54ac63d20212a265928381167d19ee348867a94f732c45d4826d04fa351c6764a7585a2190485d4a718062104a537c5090a2e1032103c38117c1056e1f4815b015a081a536c4151a8129ae21d801494d311242114a678b9208041154a638c7a1a2a530cc7307022f1a497c32909b20da44978dc292cf0694448492f89e644a2455c18f17cd229e1618d9e8fb30cc44b3419989b60164730413989d2066408381388173064405c472d8e5a0b0c15b88a68e5b24bc15d88aa88cb0fec3cc44379716319413b8c4e823b136408e40b98bde02e423284370e5a146481f42d38a160c22058c1ab05a602c2136ca6104da1f62530cc9904f22e6a52fc7bb18e6458458b40938a0e142c04947bb8f76310410e8b0694bb1b0c37b4a5b87260e54219801494af295c52d8b0b043e2caa52dc223043a318a52bcc5d164a08846574a3f87260e5400a84651d99134e29284d28b4f160430f40898b4e02220e3c6d3038d17a62f780150bd128d67b68a35167a084c61f4a35843a08445824a31946a28c45c54a35a15628c6518827904de3142518cb8d04da2e223ddc21304222cfa159c2b314f628d410b8a5e85670acc534821d14610ace1098211147d086610c82b314ae084c3dd4a57856630f410e8b028567087c110821515f9098613082b294ab06e401780d094a70cec8ee41119dda0442528d1cb178129261098b89172609c45c54a2f8442304a514ca2916fe30d413b8c22945328a45c2826f185528a613e827116f925e65bd822115a925ce60f8b0504423122496c27d166122b6456821304362e42456cad7042a2b7a3dccd6303811ece3dc87b290a3208c154888d1067190472a82b0904f088453a482581da3a8a411c1e9037513ee1f184fa81c3004c0708f0c90230a54180464782a20c1a2fcc5f90c8e17c2405cde10a422242311c6650c461a2a402c8051022208c859880a904709b413790b316d920465e98bcf04e6) (ReplayFast.packedGroup 6 0x2cfc01083f30c0a3f5c37186e71ae21aec35b86f1012e154412a808507822d7c66e8233079235120fbc20f0f7616bc30c85ce836300e40998c73158e06c459f802107e6027c35e86a30d7210540fb820718823ef42b18239181200f40ef81c8847318442c085a9047607a46be845304721a1a103c133007231cc56381b1167e00841f9809f0d7a1a8c35c841503ee184438341f7967e2b1c6398ceb1fae30241038ceb19c6089c1178b5f01a6345420d885a836300e41f9840719ba2cfc012809f0d7a1ae46a786a30e421ad420a86f703ee302401e81df1fae33ac0d88c411f7a158c0e441f7967e101c66e83f30b0e07a43e783bf073a15847de8d6f188104ce5638c7319d22cfc110802100720fcc04f86c10d561ae435e86a30d6a353c37b84150e6a31041f98221026633ac0d8c6a5004208dc5af803b010a08c460481df038a06c402d8251014e04040a282bf064e367a099ccef1fae15e46048cdd03d21b92040c61503ed00e623f8cdd07b211fc66e8039006e31cc2ae87bb026611fc66e85d108fe337401b85a3158e2cfc639847f19ba00dc0108133077e02042c886f70c161af435a8551007a06fc0f48c088c17027c22782528b2300842c845ed8042177e6c090cb0f9100e623f8cdd07b211fc66e8133007217461e98ce280732b1c59f813308fe33746748c73044217445af8037075e42d40108391077e0fec04f86bd0d6a06fc71681db04561544046803920d6354a2e8c47f19ba00dc59f802102660efc6c086bd0d6a43e42d1c1db037d16466a786b7012a001402f4565841e3fca2afc0291a920e7223fc133077e2cfc639842b19d2157c23f8af68abf2cfc0998c73077e157c2158ce900521864354455f877e10ac674802919c60fe404f86bd0d721c8420a839d0ac23ef4620847f8ba216746b7442b805208841ff855f0e55081e62080871fa107de2c081f68267217c09941f783e21682099c1f70266338c5638c73167e081c6748619167e31cc5638133040e33a467180210102150c23d84170ba231043dd8087012a1ae420a86a51fa233ac2158b5f053300ec054420799c600840408543044215e41ff809f0d721b0435286ab0aca33ac30a847b082e10ac5af803b010a02a2099c133167e2b1c040843d01a6035c0d28191033e081c0fb843d18e60f041fc89cd121e232c89b898d08fe1fdc308859b22b2252c4f982990656335223fcc730c3e166c11d8b851295081e05d89ee82672b1c04085430266081c67186190909081e59f87a503ed06ce0d9844f210904ce59f8ac718e633a40998ce303ee02045638207044200841ff8579013e1b0435586150aca33aa099cb3f19d20fec43c83c103ed04be099812f02d5108610785d4840f150c2428ce307f606ce443845110f1055e0d986b8810302046e58081040e055c2958151216605ca0abc59b02ad07de6ae8cdc82af0204103815703523dd20abc157084207f429582dd0b2231cc620820f03b607dc20a8d76884325a42ea8d2719d1055e6398157079307bc57d41578b3e31cc0ed852b08fe105c1e485d519d2055c210806882af08cc11a8b5f19d6180c0ab459199d2054454b8a991ad90f260fe8151152e2a641e48d6d19d10f262de822a82af08d41168ceb1812168c2ef40818bda182c1e485ed040e1d84744833d10e61e2c040815718e6436c42e41578fc6055c335866d0b211e2e4fb859d08fa20ac6714761879217b4103878b10e60d3466a8d25112e0ca443245ed840e0f243b08d2518e6278c2f6834719aa2bec1678811065620744af897519da41846eb8c0890230d1c57d88e3049233b44748c0903fa20422f6c9e30bda166c41a483f89aa35ca0d9c415036520d66c68834907b0da48d987108ec3081c1e48d790bdb054454c85ed1ad21d8480c858f1c5d1d862cd85ed10863494432889710e621540818639057a41ca36fc63920e50c2e0818639061517b6692833719aa210c79a88650666225a1e4c20702a20b7454c8dab041e2cfc63981fd1efa310404381b30dde353c04a801f004e00a45d48cdd1ed20ebc5c7433b8ec205447ab866b1f263cfa103c2070dbe081c305820706761e2c1e4835119aa21cc4368325112d0f2619d8207107a17b45f38193079120f64558206906b24c47344081906a02044cd8ac68677081c4b0833a90572214445843f10f920a666e8ca1167d0cee103833b0dbf06545f3437793da27d42268a0486770cec1bb860b040d0cee103833b0c1706445f34481889a221219dcc17067603148e88e07090217b641a886d112e198c60a4481818a474470383c9934e261c462833f13c90dde449848119c64134442433b83262f9a103c6df040e0cec295828d1c6e11cc2f683c90c160ddc2cd8081158e20fc66a8829120a21ac02c884a905320b441d882b053211e21bbc52b08e638dc14683768c1714ac2398e37051a166c0408ac71052210402c883c8bdb0f24615898112190f2619d838b879217b400a915886ef20bc2cd808110e22b1a19dcbe7112a067c49183770676271c66a8c7313c60a642cd893d120a22ba14cc299196216640f181dd0c150dde5f38895033e278c7ad863d12463cec18f838b06ee27121c5c59b12610dde0a48d9f1c9a040c45c433b985626044834299853233b460442079b06081c5f381a1034a3c446da90ad06ee)) (q (ReplayFast.packedGroup 6 0xa1444444558a4a03b41cc8da31ae51096161832b10790e765ba91c717f90dae3208c2286cf190408582d10f5a0d1c6a082b0850b001c1468007073a36d443a883906ce001c273915b01d6001c273915b08da0c3418c8669050a224426a806905861f8a1b3c00709ce456c075800708da155422a84e722b60c64423889b00d2223c44c85d9049a0b0c727431d908e46a44374285800e14ec3b7883709ba057c0b187ab080a127a0a3c8f7028d096e0ff9050800f217c00341818586270a003cdb5000e1a544f3825b1a72069c6da852b03020ad400383670d1e1fec231836b118e0a144ef80ed06390dae29581a70ff6118c69c8edd026e03a418e436784b6069c753431d93d2277c4ea89dd16d6275a0ebc1d7118d060634780071b6a1a540c089e685e3350c7788412830319740c041ad91c2252449a4181830206b46da80071b7e0c640ca84e71db206547158e9d10ee20bc434833f10c106066da800705e236d434a8181000e0c640d6836706320bbc18e43678a561fec2ea846f10e90c763d98968830306040038db513d106066da800703020bc60d38874830306b46da835900ae0c7c29580070ff626a448588c701fe10f40c042858ca6149a0c0c87508c603444ee80a1030106b66da8007035a0a140ca91a310e90a160d68db5000e27a40a58e650faa06545ea828513520cfc4c44285917a0cbc45b41ad835a069c12dcdb5000e21d20a3c1471fd2262a0cec19d13d106b60d68db5000e1a54273831912d221d425685d51a4e2f6a0c0c149084a06020d6cdb5000e27a45ea819d9b1e242a0a3c4ab028d044646488bd0662227a086c10d022105060a08ece828f3f64477413986a22672091c6fd0509015e0d18d1a800f001c295913300ae3894178813901de03cc77691d080af001c0d186951a3614ac899830d00ae048c495899f064e0adc0a38151063201a412683670e26226c0d68d39207a284c50191011441051e89981a31a36267c15b892b02060c9c6ce89ca8247068c68d8e95087a0c340918151063201a412d8147056a04dc07480f5137606740d68d3908c60adc4cb8991131e13ec4ca419d849a219c1b58eb10e21051e12d824d1d2a10f40d1852b028e0d9c0d68d3908c63ea40ce425b86520cac47a419d8e2606742ec8a0913f2440450a4147908e093419583671bb21c42091c1a31a3644cc274835b11ee0d64887814704b6048c15b886684b73a540d68d3908c6096c7048d0c84b7260c4ca89911a2e263a0a3c90311ea151c3f882d911c9048e1b487111bc63ac44c14057a266249c513830b1339001e3fb8695000e015c091868f028d067638887170e5e374c3b290d5141227c40ce8990828f0b0c8d3831900d20934186836f11361c4429581950ff610f47c080a1018a302c4474123a34e226202bc0070fee048c347852b0296065418681471a723d1402b919f04b6280c26d816d01d21b3418e425b861a096c2f587111c6117ae3978dd3102e26d469189b8828f0c340a3431d9c56267a140c20f0639096e4df86631b8638ac4ca4147913621bc3318dc30ee1048e00387f70d2a0c344e4868f144e198c6e18e2b1339001e34787f7000e1a542738123063201a41268147113612b48c58a130baa10f42df906e828f0c64034869509ce0c340a381a71a7212b48c584630baa096c48b8919123e0b0c86686ad1a45096e12680ff06562f742f585d909fe28246e185bf132a0d1c5f44147828e0544295830d108e0cac16188a709fe46720a3c30d02c6211c3dd88910ca63862091c7f7193e139c3fb80070a56048c3fd843d01d612b4231830d0586051c72683250cc6246448f83690bb219cc3884147920626fc1958d931b81048e3fb81a701d7366c42340078d2a0c3440f8821124e03fc3478a270656241416188a70f760da483984ff028a051c50f87110e261c5425386370c722ecc44186fd1c3a048c07480eb0bce386401d862f000e1a9c12d82808fef1a5434788dd0fee0c6446d8069049a139c40888cf1a5220e469c918b08c623344698d231d4241023fbc8dd09ce236c46087f7032a20ac46788350efa1cc441c8d391e8a233469188d2906b399c76388ba9057139c408c4ad10711fde45188391a7212b48c588cd119e118c68b88d28fc7211c448889901fe03b466247cf8142179a3ddc32b058603b445384ff17651e2e63f83ff16291dc67158866811300ec044443f93de27f4506843f142d1d86071826286ef27ac1bb472b84262cda381c53121851bc60a588b28da70e4c1ca8b7e8d53003413146a58b3635ba2c8c59102d5182e56e8b3509262cf22e8cadd04de2c6a2c8c173029606ba0f5c57d001207aa2b1c1e907ba00bc84540538996014a2b0c6d31fad010e02187708abf00f42a841e195e62c940f08aa48a53142c77a41f78ae60e543a181f68a27021c2af44bf8912388223fcad91415114e32b84cc87b317ec00a8235200d0f263188d948267167c241409f9d3e34da04dc0850265000e04d8003013d012606380491ae90e760d3852884ab12fc28986828473040c3814207829a03ea024c049018d060e0c181ae83ef0e4c5354133804204ca0d8c20f03f504ce7e790d7012d02760438d5f013900e642f803881030f740404039958e31cc09981b1041e07dc67187bb1046302401c81fb19d500e60ef803d0072) (ReplayFast.packedGroup 6 0x32d45d5827919a50c860cf91b485d70c8412c83690e221c643848e0105d6152207bc0f501ed05d60cf817520b114e607a816a823b03a408e40f782a203da296c32b09ad137e230832b06d1135e16185668883110480544d3868e11dc7174291858e134429085490eaa1c6c3a4870106520404148836d03be39ea254c4d10a4215243a68e1d107d12760d384818a56001c7ca44578646040c1e1c2b7223d0e16331830f08ad0e0e1978de086371d5c72f42eb89ea13cc175418b832a14ac003818a85971c4438c872f1c023f1207cc3b3088a135c07f80f91f5d0abe1088ad509262bfa0e1c21d042e2dec2498c1883530f9c208419b8c362f0a0c4c2231911047e10d8c20808f06a418d804703861a5c8e74117980631940ef885f157d011e18d804681e314b424e40dd8c82042c6a082af14e9011e0d481c3033606a40e191cf1b6a0694348804707860e1484682ca80cb141c88a40478352070c0d291cf21220e1402380dd0a5e05d427080f102e2143c846833700c9037602383c3070a06a40e181a507060c7c84880e9239e1a44197908d01ba136408f892b1232240c49388f5089e46b206ec32f119e230446e88db117623542278698808f0e14023406581aa03441ea90350c9a18c43e881171f11011e0d481a52122019471a82c90a1e03745338e1b090205d40c483371b0e03447da8047097d12060d49091034a38d406e90a4870b06a484890f501de0cdc1c243c3a13606a208fc4d913a63e1c07f811f0e92015444187cf01a10e363188440870b06a43c081be866f02ec5b440658aa60192164c3911c1600520d9c1b310fa1204449426d94f609b433d428b89e6125a0d4c1c305920a2c18d81a921190b26145833d108e0b2444a4335866a191a164c2c901fe1364254889b066e21bc6f081491bc60cc433185230a421b243a49171111222442a6870d087a137c6e6888100b2114442c859b11310cde145831b03860cd4339833685930a2c18d81c3059220e219bcd0b02a207f425585cd04550b260d0908c851736d443386cd070a12a45128923066618e418d828b11ae0aec1c68337138a0b247fc438d9d7e1bf461a853485170e142548a2512460ccc08186391036070c0d0828b20ea283c4e2814904b2399c82587790ef61ccc382828f057209ec4ae85dd0b3e287426989fe870b1b341c2884685170c6c2988e3514ce417c7dd85150a1e386c0e1828b09de36f48c78104870b0e142549172870b0e1425481770636070c29c81a10706177418f838d1d7e3ac46e789c0871b272c4b28a20870b12a40e1867320ea0e140d08697078623741c688ce89530c6c25446cd8636070c8c045dd863603d47dd45398bba22ea280c5390a023fe2314c265221618a4330467b992a2e92234c2791775019e0338ae0874711a41d1438583860e122eec8dd11823afc45144a9838619ea1e8c3d122fd0dd60f6834581a2444c05d8014865f148c2908a0a862b03b408e428b863643d20e1c31b0516070c0c987a0859727144cc8a25067e235a0e1c1c305950a2e14582cb8d9a0b5442c428b8386281c6da88950386281c1658867056a0c5418d82cb05ae36d40e18193229e281c437832f067e0a2c44d432f9176233c1e18f7b0a460a2c46e86391cce0cbc7c1877b0952388a145c14b0d220d140b841c385960c5436881a507020dd4433886f108e0ad476a832d0db2177438281c304b20a2a37ec903138a0c0c4e546cd8d9a4242368c31b02d61b3616a90b28d5b26444dc833f14250196298846b00c91aa635481be8473198c31c823885c70b8c64d431585960c5219dd0b321c10c5619b831503fa0cea353d07b099119ce01a89848cdb136407f8e771f0d19a626c80ff1c3e3e1a0fbc015017607da31dc4771eb118de1108c6c893b12742c9846b0c622c0a03ec01300f90e1619b838486730ce405445eb88f6035a1e8c65107a104361a0810c8bab223c222888082a7054c1344385862a0e1204ec2130139038628780e08b83001c836443f800e41a21bbc377087d15660108d80879318ec1e44547800e4322141c30f0505066626d81988a4f0b2c428452586a61f5a070c48f01c113ee3e58bf689bb0c4c59544ab8cda3c52230c32b08c1127e6ea8e6688db1a5c52944618e221e244418dd309ea13cc8104455818a223a212c44f119d1006440805910b10d565c88c7d0926321a18ec3551c490a161aa86d0814b2cc463382211995001e6da80071b9202942008874814b0a1418e84e7014a14ac7b98163084910060038dc9051a20e422a831d000e372414288810802222222ac00709ce456c6e48846863b001c6e488750a56001c0528f7302c6139c8ad8dc90aaa0a3441c8da9063a22441e9849e884b357424f4401828a22421cbcb17095632220facc8107f22c5a052cdb509ce001c0fa80a5000e0a3441c414589b61152052c46d09ce001c8ad80a501d621d2052c0a510ea226c14283190baa001c273915b061a226442382c3219e0cac07f907319e618e41a38866814b226c43a80070aaa1184295847309ce15640b1843d22b60a1418680a5063203aa052c4dd1122403c6bf8397003e01a43c98791108e223c1618425065603fc1f1836920e6229c38887130c6e13d40a288830e46179c20085c1014913763dd8846895b2b2c55383ff159d12ae1ff8c8088db))))) (q (q (q (ReplayFast.packedGroup 6 0x1a20ffc1ff00d106ee10781ba8b97172c03445b9841e174a106c20f0419127610785ce8407080c03440578b72288c02b89e711b6226424e818b124d14063318500893b241424e89c880af288c02b828c8b7336d4511452586a613846a585250c6218ea16bd0dd00d10376085832105a2369472380dc82630c4c7ae41098212279a02bc1090682279c0d1852b000e0b5c4ce864100ae3694098817085af44cc0d1852b000e0b5c1878f9513910b5e15b81030dbe289a084c5b90342405408482d7034204dc0b5807102fe14c40b6851914e20e221a0c7af1c4a0d043d787b120461a6a3d8c7b10f5f1ebc48480b110891ebe3d79023124d1ebe3da835b125247443d7869a8f6b0d6c338869b124e1ec68e887af82de02f406086d28f1f0d541398b7b042e2b5a305c27315a9124e573821f15dd0d561aa8b0904222be21aac21d042e304a157c7af055e087410f8b431696124c56f41c3946a070c638860b04262e042498c38855f0d54111878e8387070c157878e8f5f31c43058221174e33642498ce68f5316d40cb47a78c82045415845fd8b2a034c22c85fc8ecf06948868471220601043b38e7f01621cf40bac59b0ffd003e00781748883003c22044d3801e134a102c00f04091e8e0078b0281e3003c07841d5801e0752086c00f021918ee007863a8f43003c7ac409f801e027a37dc00f0df51e7e00788c28f3b003c64c463f801e18fa3cbc00f1f8d1db6007876c8f2b003c70d4791801e1f92292c00f0a49171e00785c68f13003c8034105801e041205ac00f01691e060078df08ef3003c7a94771801e45da3b7c00f1c851d9e0078e848e5b003c8354717801e418a08ac00f022916c600785b08e1b003c8054709801e40220acc00f02b117de00785f68da7003c6de45e1801e1d9a2bac00f0bc115ce0078e3c8ae3003c70944b5801e34f221dc00f1aa50e260078d2c8373003c69941ab801e34d20cbc00f0ae90076007801c81630b5c0d580b101e603bc0238337032e2952058c1ab0162011c0dc4373896a130409f42e7800e1a6a0fec1fd00d10ae639682b905820b1445b42bb877e168212cc313128d07ee4e789d113b2111c4f0417f808e09642e785af06e607ec0bf41f3945207cc0e04259808e01c438385cf0b5616b412c429d989a2e1c2498c4484b3011c034820b1ff614c428e815f0337066c5e6420b825a2a041098a4483e709f413b843a838329241a1417f90460902038c2bb00e2294c0bf804705aa06ea0bfc04700d21b4c18b85710af6096469f807102fe0aec857830d07120c7c0e081f305ce0d04386829d0a99070602380690f661c2410a821b0fd101c6369804700d20aec8e5800f06e60df40bf86d30576011c03481bb0f72355c2dc90870e2e082c0e0800d00e215cc6944717808e0c5c106800b03811c16382870904de25e2384ca2f15f11c164568215043609bc584417f85761b4c18b80471a120704716800b02fd06f60de811b0e0905fe02380690dfa05fa382caa704422ae2369c2bb215e2fec18b80471c5a42bc034837d0da634240e0888d00161bf410686cd8f661b3413786988dfb15bc368d01d0c6519ce33986d1192609dc66446d386fa0aec8578bdb0b720aec85786d304fa2dc2369c2bb17f11b46339827d04de3292366cc57163e084c61445b9808e3422293c5b9176d0aee85782bb06fe0dec6658047062e058c5db827d04de34144468ca686e3011c034821b0442355461042bb86fe0dec1b8804700d20c5c0d08d290d9a0aec293857a8d9b2cc41108c668d3322b45c14673976a2e641388ba28ae7011c034857b0ae60aec1a18221171519be68481c1176e358c2dcc26f194d15ee4ce85bf132115ce02380691a5203b423f4571a0ce26e22a6c92708f316fc48c443b9f4a313a1cec4d90586376a1cac30f08f10e4e830806882df14ac003819502dd0e4638a8e1d0e22374c4418e6f1d6636421bac19f0637003c7744319801e3d32164c00f09de2c1409b8ddf02d908ae081832709a20c6a0fbc31900d1065e00781a1016201cc8d2401b808e01a400d8143032d006e188904a801f19cc00787f2802b1954631400f801e1e540fb822b0ce60b242dc8699002a14f41c885710ae6006c2e6869b0cde25dc80e863317f62bc45f8839d07fe282a00dc00f0f2a07dc1158673059216e434c857106321734729869b17f5003e007879500360cdc369843d002a0e4c1ca843b0bae07dc756822b0322067c0b381630a9a43840e0422b8f2a0b2434c85710b9a19cc2dc8795002a003c1ca801b072608ac0c8819f06ea3ab40fb833708761b4c2eb843d0d9a15ec2a687ef0f621f6c6f087f48a9b16e4366857b0a9a1e8c3cb879d0fda1ea22a6c5b90a9a1edc3f0881d0656323a2a6ce870e92220c6e9854d0f5e451c3de454d8a9a37ec3f346cd8ce61e5416485b90fd6201c3cf880d0a9a1ed21bacf7d0d9908ae3ca86cd04560dd43688b73002a003c1ca801b07260cdc7b143758f2a05ac007801b06ea42ca368c6730fe51b363398795059216e434c806903ee394c34d8c8919d208745a645b98b721e5234cca3f0f29153626c832b22e2371c3bf86770bae296c62a843d01421e9c2a646978a563a9233dce07035d19ce023800f038119360038eca84330864452461b86b21a6c0a38bec8bbb2efc6518bc68aa7) (q (ReplayFast.packedGroup 6 0x28c18d886f0216067c29f89ad064203740cc8d988637272c437830d0636137c16080a307a208e44c143d189de067c824893e83331f2c277810b07a2346a051c239033210940518997061a129c22082c309be136405181f714421d4c324868d1c4e287c50a91692199110646a80a3894e08e425488bb094e07dc68887550e36107405184a9068e237445890d9039a17cc16782a922ba1102051cd110e9212a411c832b202e3d942eb88bb014622c2253c007143a07dc00388d7094e001c18680ff058620fc07684d51c3a398c38a824d06d2288c195800721de2892212c4250331129e11c8457800e2662212c4e103ee14bc375441d861a36120ccc4570636066420e88c104720c34161842509be0c7c4e589c9130626e4291907f0d4e1d54074871b10321384292893f1a96043c1678d471aad107618d88c1095227020ccc8c10636115c212831f061a0b0c26f84a901fe0d6c1408239000e272c4c189c110de14fc39e916f136a1ca44df84e1033203e420e893f01421c5c3e344a18cce199432487890cba075222bc31b076e115c243c32b139511b6100819688af2304212c30d09b203fc1618d2a876f1a3431e8deb0cca15d211cc457084a08e40fb82b702060c9c143830d226e0edc6ee8d9f06d2129c0a187110e020a3c7bd89c1207a21ba212c2b702060c9c88f823903ee0c6e00389c4859318f4822852f01ea0b2482a86550f021a0a11cc46d0472121c0cf831b056e0c9c6d4834f0cba2f5218dc46d0472121c0a8903d061a0adc18d84df064e37745104239861a0c6c89b831b056e0c9c18684251bba08e2212c30d056e0c6c26f88dc847314b446a848706b60544143852f04721a34250423986b611b418d82b702060c9c143830d11b6367c1b484f50e3208e4700873d084a152a296c31b061a44da250c4e10a7e1edc7728e5d0bca1782243c35b050111b61ad84a10f6e121c18d832708da04c438c8e01061a1b7427a8143056e0a041938ddd0a96224407a8fa7006a222479c844f1131128618d846d064e04c4230889a890f0c6c1869137107111b618d824d08da121c18682b702060c9c89b911f105a39cc46d4487856e0c3489b84df107511b6186831b056e0c9c6ee88910a5e192a20cc4e10bc2352a18dc419064e0d6c0038a2505020d3c2368a23049a0c6c21087db18ed0c6e003846d1446093419381311cb20d6c298800708322894140834f053e22540a8848711ae067c18d8773073d121e003883f143a1e04270873d1a963fb44ff446d86b610640038a250f6e3ce220cc639056e434a1d1c4ef1fea346a1b2c4d91c2d0cde37e820c86671b7c209430b8b6a0832141c797082505d622482ca82b725cc643821b1629048e05b856c81732c8c571827716a102c65ca8c5b04ee3232018c15b0a9e14c4091803102da02c42368471094203a405c81750e8e24820bac1750e8e23520bacdb113be14b451040b988e23e72058c15b0a9e14c405c803102da048c05881748473231c45d8643119905d62a7910d220601042cc8174806314c42388519029a1034886910300620cda058c53108e202c43b79119047203a40b6851902a243c211cc30d0472242c49588f51242239419482b70a423cbc141873f12061c6c1b281f6847314cc11c89e913ba26244ef86390666040c24384d11e5e1cdc3998dd30e821d2c33c84191e6508e63a3899706162882091c15b0a9e14c42388007061a289449183a3016244644f1895d06560b042508999047227140a881f702da0d9407481230e2512863b785310216346c1688da51c8e018459386d28747001c46b8007124628940ad854f074628746d7899908da46344f143a3800e289418683a30ece278a1d1c0ff06560b0c6cf836902860e440748fa682b702e4003830d033e06940b186ad02b6289446b89e312460cac16180ff120a1b2c8398369138a287431c8711094226644418631068e179c050879e82b706940cf815b13d2242c46389dd1b6200d426c89df13521cf46f189d50e9225ba0adc167034a067c18687eb114624ac48f892f11ea0e8c0fb8db112421cf448b84451f5e1d5438d815b1736239432084e1059e1e721d1c30d0502240c2e5832511d62f9449084450746245a3f5c1a5033e0c3401a82810b963144195846106d20b0c46988c11bc21e0c290844511aa0e8c46646ad800e0c345078a130d5a246205cc007061a40e405c8a0f142624642a7819f034a1ab646789d70586137a2a7c9191426001c507830d0a9e275c0588317119e11b4356454f88c20cac1b482c305820adc46789510a9e26423f4c313025111fe2988fa0841f083c23f466f841e19ba3f3c20f1af5096e10791b680d3096c0344205840a01a23d1c7a300d103c607880688dd7083c37547e59eee01a219dc33b00d1011e02380688fc73be403447e1841e26ca178c20f05e11f6e1078ada8faf083c6c5464b841e192a205c20f081518fe31f80688f2f1e5c03447d5841e2db23e8ca6700d11f3e10788228f7b083c6ac45c78b8e01a23ddc20f224d014602880688f73083c8de47b7841e37d21e2c3c500d11ed687080688f6344ac03447178e2e01a23d7c20f1f451be61078d448dbf083c6a1463b841e22322e9c20f0df117262e480688b9f083c6844229845201a20dbc1b700d1089e1138068844b089403442018402) (ReplayFast.packedGroup 6 0xc340bd886f0036052482588668037006c0bd88668037211c437833d067e20e400d8280867b21bc733877f1c020c3482584fd09ea198c18d833d23a211547d68fb31132123e2cc8880867b011c437833f070a20ba0bdc86f0aa200c44238551064a198c18d817b112223ac88d883882f70cf418d830d0a5e0a04114848f02f620e45f2839d087a148c44486e11cf21752247c0e901ea123c41c455190ea0cf618d886f067a211c40591c3008d123e1868bc080bb0174163855087a7122424790a4825b04b41e98489216a123428291cd0dca165c3d145b98b7228f4520821f146516e62dc869d14f116e610e822314f90d562f985b906aa28b413e8a428a2715e41ff8512825b04b42e9c59f037516e62f98a4f04fa2a7a1aac5bd044217cc525827d14fd04b62828515066a05cc1df848d0912123c3da8229044a09a4319812d06aa16e42bc85d3010e3f0a2e9ca2d148609dc51b45b9949e2a7c13b8a8686ab2a6c526827715090cd6019825b8b3e06fa0f9c12d03e628f41088a3283e7085c1098a788387070c2d785b9008d070e0f981c3008e173c85e83350ba60d5412d860b008e174c0e181f30b9e42f419a821d0f1d174e12d81f30386011c2e790bd066a05ac57e8c41184a1b641c0826f185d096e0f981c3008e173c85e833502d6096c2e986d104222b741378a888ba7096c0f981c3008e173c85e83350f1e2c3219ac0470c760cd42e9425b83e6011c0e185cf02d642f410b821314c231cc1bc86470c7628c20e1c0470b9e07cc02387b9216a070c4b3816a83e7011c18b825b0fbe028c0dd91bb001a0b5413481c183e628a40e086cf042631641378c648d9f07cc3678b2e8db32e041098b8c8da30d5458d46cf83e60d0c1378b208d9b30ec3958c6c8cdf079c121465f8cbe133414b87608bbb19bc2ee46c981be00721ddc6d309de019a061c3bb018610d2356c0f302d51a2e2d7849c8d0700cc0b5467982d638d401683888ceb14c427b466f8cde0874572466f977a085c573418998e6062458b435d86ba31d2325c32906da1c4438c8dd31c023d9c6e84643858e1ce230dc2bf1c75163629787b48a6f1a3c77244ff8a46461a27cc0ff06560db472487110e2a13fc6e98e1d236219d2169c10305a502fe3e989b080d302fc0344305893a08a2035c34703720c14255825f032d01860cf806b00c213de1c481708967189c0cb42f18f7a0bc2239c35f190905e62cd817885a70b4c27c84f7092d0b4e29b863909663c8a0bcc6951c6e0a3441c869505a638dc0bc884685a71a5c16986951c6e216434a8e370a5611cc195858d0bce0b1c07f888109b6016439c86c90d9e46cc393841b1cc1163616380ff0db2387439c888085a71a5471b888e830b1424169409f829606147b5809e82df03a40b743d79ab6014203ec3d700fa2b2218cc5af0b7109860468319022a09821b8ccdd19c62cfc3d28ac6866f1ef411341d7968e087c58840a5807a16347eb40a38b9e028c8e1915d0c6615bc05282b50a9a127436686530cdd028e1b880a50b9e18d419b87cf03ae028a19bc33705010dc62de80a50b9e1c142e78627239a1b420ebc653056a0dc40decb2304de2b8a051d1bb0c6a06ec01780a5056a16f48e680070b9e0a0417782a9037a04dc0cf818f02ce166c2cf9157014506f615a86530b3606f43d788db049a075a052c1bb03de02922bacb07042a2d3219bd1bb001647342e78317066d02963298575014917ce51c8827151d15d68e681bb0b9e166c2ba45e581da20e22bac4210a9f1f5c40a86328a9b166c0dd44278b021ea2175c30f05d50fc621383f08a9700fc3e04533a16641e409e452d8a5a18143038d028a5b33fc3018d008a4b326c5d6826f196d1356089876080ff0efc03f44a78ae21a2a250cc53193a2c743768c2688af13bc07d40b588f602d4068410581e61b4c8c78104888f058c5e142678052099a09ac13521750bd617a8f6e88830a541498240884b0bb41ac435b91ca00c44a342c9819a06ba11cc813090907ee2b985f0826b04d40d74199800e238c018894481e3001c0fd803101e2288c48a8445123903c6003819901e2111c489419988a2112448840f1800e246c01889d881bb001c421803110e5028e693854d0063037401880a305ba08e40bb835b000e241445d80f110ce067c164861a81e308e40188425061a03c44cf84df0582166c49940f181ba028c11c8031120a22ec82286310ae90376018842501460c8c11c830d132e377401882390146265c8d488bb05820662018c0a3083a241441c80a305ba00c406e842502920c8c18688dd1cd6236c22088cf22de03c446988d5089237747a882b5058203f43ee4441884a028c1868523089e1b542a582b505821d2489d88b081e3138429784891cd6236c1a9853f01e245bc25088cd11a6307486384f10c62175c3a48e0d0e5e383c43f403181ba10940518177061a19c46f0878309be1484291902504e22354467803101e22f4446d44258146241400388d7000e08e420e899885cf185c173441d90be0e8e168810b07450f4648288d68637001c44a40dd81460d6c16e82808147037418d80a302160b4427781f707a2058c2b2813c87a3159468d431b8472115c11c886701ba05440fb80a3047240f44cb82391a221d5438d8375083a24ca0ccc93306ea219a06ec2391306))) (q (ReplayFast.packedGroup 6 0x2ec04c4265809602740fb808f030e194432d853f0542057c0b381f70f960994315851d099a160c1518263002618d435482430b3e10b41de42a383d233d2150c04b0a7e02740fb87cb011e061c32d85830ae2012c04790c6830f038c3b082a31a423ad2047c04b0cfa1a0404e81f70f961974328853f0ca6217c04780df1bfa058c0b490b3006621fc1d181d101f612d481a83e91d81023e04e804b0cfa1a0411481f70d1a194432d865323aa066404781870a6244f420941878cba217c025865b0ca21a3404e81f704521a0433e865323aa06640478635000e061c1508485013306cc5f78aed17e62f640148098854342fc2f541878cba217c025865b0ca21a3404e81f704521a0433e865323aa066404781370a7e061c1df859f06b60a841528aad178a2f5c2158ae8854b231c01888a285430b1416088c6811f14fc0c3885f0f96059c0af84fb0a3a0a8404782a5037e1d7c00583f109450a9631a8c1e8543057c0b386350b021f2c00382ab081e0a842d0848303d20e6a150c7cb000e167c1e6846b0d52042c0d7419986f61b920c3c7cb0296135426681872246059c218842f079a0f2c207409d8096197414082f305da0a7c0d884ea8097001c02581f70a9a1a6a025c5750096109420e8635000e1a6c30985750096109415082430cba166c2c785990c3a17fc32d87cb05ce095c0df86e50012006c05d83bd054a16cc0cc857b14ca28ec548869f1515012e31a80070d36184c120865d0b1e166c122804b054e166430e86510cb61f2c2ba82e704ae217c0df83a3003e006c05d858b0b6606642bd8a3b152629dc5488a6507f602722d9c35b151a15ee18682c5058222f44649025113d06660cc8955088a25322bac57505e6135489a801a8aeb194432d8541000e15d40fb87cb09aa1a6c2c184cd0b3616640df86a90012381c1de45758cba0b9c275c5cf02b5130e083912e8417021c105409984fa2b4c5b38b7116de021c2d283ff01321b0435585c48983021c5368fe48947103c27584c3076a3dc2151c2a30ec110de010805a8737033411f4355843608a433982251452021c2d2834306aa0bec1bdc59f1ab50d0e014834286ab08a433982251452169410d80870dca06fc00f82fb068715e41ff8d5085f732fc5d0827719210bbe003859f0e1a3bac1f5847a84cf008404a421f8ce6086c1108215866610da0adc0a30f6608540ad421b84360d0a0bfc61702fd054e7258152827f184c3af8653056a04fc2e7821f04cd04fe309875f0b02196c329885f000e0ad40238ff70d3619f470881970bee16cc177887f02c6130409f83d285df08a400391d51ab640c423d837704e30ad41cd827d04e22e5a133c5cf23760704005830a843f194c3b881f71dee109c0e0420b87fe099a0f2c20b0aea2d3410f8b3f014607948dd420b844208741098ce91896028c68291bb0066358c21141e58066358c05c413385260bea038c20b026601c40f282ee86670ccc13e826f18b10cce5c98271171107961bd91cd0146058c0f287b30be6056e0ad827d115a2dea177c20b02660bbc1bf8575162d0bbe0998071239a082c0f2421b84362c841378b2e843709f413b8b1883cb0c5c0b383328267028c105828102c6086c17782f30266079414f82f301462faa0f2c0070d3602e2099c28102c6082c10d860104420bcc1778007026608c40dd829f03ca1a6c3d741338502058c0b3820b01464734251821b0c02088417982ef000e0c340dd81ef1aae04cc3ed820f1a4e15ec15b8e5682670a0410581630146059c8e6821b05de0bcc0dd81ef06aa217c10482f902a2001c20782ab026603341238beb0bf91806140820b02c6028c10d82f3037607bc339421b814608540ad860b04361a6413e85d518c5086e051821502b6086c3008b7a8c17028c10a815b0c022b5a10ac0a30be6182c45682150c022d2a305c0a30be625cc56a860184fa17543d945f3842608842f9420b82fe058c0b387070fce028c0dd820b03de0702105c28102a2001c176829f0d36082c7fd87d48be731242f98b8302c629422f9c27d186617560f781ba8a5b03340c144e9890a13a21d2c52d1912322c3008c8487170e2c1d244e983662fd2146c24d10e9068e0d18007051a0b640b580f3037d0a3629581a3051a13a4003853b02e205ac28a814f0ca204122cbc6ad0ce9006e00d889a8aa314ac6f64537869e42a227ec0591071132e85e8d6083f70d3c0a884ab03f512e6189915288cf132c7fa84b8862b148418a4423994e09dc5db43e1985a2e1c13b8c4c874b006c43b438b803600c4424431b8646447a0bdc00702f61994333870d216642f20bdc709063e1a3c6da91a102f618bc29b878106ae0a3418d434993aa0cfe18789b4863721d4448831b10710cf618788c086371b2c423417b9e1607bc899868f071605ec18d8da11e150c6e3af868882f70e2c2c9868f0f121bec11a8467152a001c10c41498a2a010c1c4401b82f620e400d831710ea006c19e8149063607dc18682c3067e224472b824912d6216219fc33d00360c6c0a48d1902c6054408980e71c9602841a4854103ee0c3422a8791074a220422282cb1f5e2e6c3a488590e5e108c0e68fb90bae09041f082f90f5505260a48846867b006c18b886710ea0c6c0bd830d125e20e20bdc01b0292344c423414980360c5c01888748037) (q (ReplayFast.packedGroup 6 0x2b04011815b01b630da013c0710502009a077c01301622e5410982088163056c0098c3704fa173c5c34027804e056c00980b1186e09f42238b868163009c42f801301622b0413e8aab02c62aba058c0270162058c1048013045202e413e809d199502e604e8bb6816308a400980b0804f217c0ad801303ee08a40138aaf178602c65fd809d15e1009e0fb82290c5e056c009816301de009c14a80b0813b021c4b88224804f058c0fb82290c5e217c0ad8013013a2ac45558aa7159e009c0fc83f3095a421c85a409d82c607dc114815b002602740ed86e50416077c6108b170382322204ec0ef02ce058c0fb862f00e2056c009857d03de00347cd8037041602741f0829d05260bdc0b4893b1286256c1928c42813b00f4077828702be059c0b181f7045218bc0388013038a1b8c37486bb0e3e089452280b915c62d345a2829705260bdc0b482690aee16941c783a116820274310869307e606345a7420b8452056c0098bff18222de457a820b18190896043826681df07bc11240b187c203bc05c80b1010e1cd43778d4f04ce217c0098aab04ee2aea0fbc0710501047e3ef811e8337217c0098ac104de2aea038c1f702b6004c0cd81f700e206ea0e0c3970381095619a82e8844b00c416d4209802624b457141e584fa319a08fc15b00260794644811f162d081e0898d0e82d3004c82191170d09056e11280a302b605a4140415b82b60c5c0ccc7bd001615720adc15b03130b540dd415b8b9e056a038c59b00e105a60fb82f305f23bdc104870d037504f65c68b9304f62e2a09bc51708b5037620581a701b904ae2a1805681e30abc44840dd800e068c295868302d6081c0b840b583ca0622047cccd04fe2e92025c01317f500c605a8659009600c404781be809703c409583a301ba02d4018804b037642cc0fb835904e103760098031061a1e2418f86e50096203c1ad887501ba25b4448412b806241e205ac0b501e3011c01881ba81df004c21140b5816a07dc2ea80ee816b00c485980b501df13bc00990bb10be119a05ac01314ea00c435484ef10be1fe405a853f1c221d0c0778ee4816b051c1ac80b481df1bec12a90550256160a05ac01319ee326c13b8bac806313bc00982d9016a00c472a81f1027900c605a80130b2a0b6427780071b4e217c76f8137074613140d0819f02be059c2cd859f00e208a407786fb0bc217ec24180f10332455c43a879b198e00c415b88f081df0b6405a885f026e166c03881f707463b7c0cf81a109860a2a05ac2d90026058c0b480ef01e603d41dd885f235e39542cd859f075a004c00383db060a3c2405a84e885170b647128013051609c42e780470f120e2a138c01309de18a4712827085170b642778013217607c423342718026028c02382710f12051a138c0130a490996463890b1312278c18189e8842f306c10b8b108473011c00985dd0026011c11c81c30a6205c47ca814f066d08e611c8be31796087457742398472088c2494239978e0884575421f9a2222520adc0a3043e18d40ad421b8c62475205ac007016a035a0d9c1b322b908561f981c1804207e20d9c0e51f4d061e11780d282ff1e641fc8465197505b626c909e82c30b0c433810710dd04fe1408228820f136417540fb80e6472204ec1ad0062026647388de809713bc0838532803712ec27a828a8027194c025809d003608a404c8013000e217c11280d70c3a1a6c70880fb0b2a15c45f582ee81f7027411286530cba08a400981bf2166007c339821b1452036e04380da8097197404e82290026058c3298673043608945148087009606fc00f80db92e20252025c65d02c6004c329809d044a28a48ea81990436085411486730132001c0ed859f036e16542cd869b1c2215c406d813f00960bbc303827081b7021c17d8029012a1ae420a8734809708a433982150436384451481970b4a1bb4775804b07560bec250826f175d023e0cf80f31005006e329865d0035012e2bc83ff0b861d74001401b8096006c1df859f2166353404e8229002619cc11281991452086c28982fa8037012c04e8013011e41141aa808f02da006a047c08f02d2058c0b0801b0d1a004c708853f00960274114822500660f4c0df870d0cce34bc17783eb1dd621ec5ec408f8096027411480130ce647541128d5b1452086c26082fa80970264003804b011e166434d408f8026384429f8099009604b442f80070cb61a342c987790b3e065c0df86e50066023c09b8ee102ce057c1ef851d07ce438a047c7a10571012e04e8013044a08a40bf801b0a7e384402583d3006606fc32d8651027e1c342ca86670b760fac73e80db01f5012e00d809d002608a4003868d23aa356c025808f0909012e003804b04e105fe00d8013013a41146ad885f0452001c0b6813702ce1a3417f9157036609c20b6c0131c22217c0b0816302d200cc1b981bf0a7e1c341dd866707dd027600985d50146173c10d81c1042a088433986170e0d02660bf837d06fe011c00980a30b9e19cc10d822106662f12009c635002605fc1bf8d1f008d023e29882fe8097103c0d94013813a07dc3e5804b0cb614fc04781870b06004c2b890c68027099404e81f70f96196c328804b0a7e023c0c384cd0b0608a4346865d0ca6001c17a8dfd04c64754009863503321aa40b681e90b3e14c412183bd0472) (ReplayFast.packedGroup 6 0x1045628561007e33441b080e4807f00fc03d407d800e086203dc007180e00f466f805116ba1f0c0428b3880831594000403f800e08cc10c401f86c202e2002c00700021be466c803d19be31bc0288565073e2b1400f83c1014900060038001007e301a000c007167200f466f805118de181412986f50de61a8c35d8fcb0002001404a403f800e01f40038b39007a337c02885d7004a2d74042841b0a96301c01f8ac518de18141298a5d053100fe01781e7007d00f60038051004a00f467480410c3a215a020c00700822b1459c8021043231bc04b8caf00a201ec012803d109a0d84668824d045a08cc6038b5d1fae435c6c0403d80f6009401e88748137009443a403d800e025c657813f00f601045628c6f087a01441b085c119a2026c12681e9180e3f5c01e86e30dce1aec35b8b39000e00942ac843716ba04640c1409b800e31bc04b8caf06c2334421e813f0b8233a403d8041158a0144012861d03d2301c7eb803d0dce1adc59c843702320afc09c81ae812f07bc028802510b101f6117821880f7001c6748071195e016c0238041158a009408d883880b7001c0d0823919d101060038219000e01442b28b39012e301c2bf807d00822d747e680850dc61aec03d4041800e0094020805a812f00942b1407d800e159459c807d0dc61aec04b8b5d010a01ea04bc02f004a01040f88ff080fb001c637857f195e01447e98fcf19a208cc5ae407b800e0254001802907e60f5466c4051800e014406d405b80f62f8a028c00700a22d746378b390432076c01d81e303be00846578c070b0e08b43c681bb000e2e9c0ed805116ba2ce404285d7008e07f4100819700b60a54354405b800e33440128793192e06d406c86a10d8a029c0bb89b70c463842028c00710be2b1463780e3043100fe03e8852804b001c63780a3180e00940ef80da804b001c0288b5d007e31bc02d8ce51f9e1b8c37386bb0d6e1b0c04d860519be047c0038ac519be01445ae802516720344042802121f210fc05483bf082e025c23d409b800e01445ae805b19ca15fc6378fbf000e01445ae805b19ca00fc7e786e70d862ce404280a90836337c20b86b7004a159456280d121f2026c21f8fe08147009405181e91a81028e051815f03d2001c028805b21820efc59c8b5d19ca00944a9841b19be02c40ad415f800e2ce40288b5d18de016c67280250c0a337c0f48d41077e0f740adcac5037617b2051c00700b63394637802503b6028c3028cdf19d2350432e83dd195e078c56240a383b600946a08007043208b4668805b18de014486080a319d202c456281e30cba32ba058c007023d028e003821900b63394637805116ba009466f80d5083606944ed824903fa15b44de83231239016e003805b0162301a02dc00717c6001c0288b5d18de00fc0ad80cf04322b140ef80a300b61ac46b881c5046a334414485d5195d016e00380a302b62ce40678ac5004231bc0ef805116ba00fc01287c900b60efc3af81ef195e046e08d85cf174d028e003815b1672033c562802118de077c0288b5d043200940af87c9077e1d7c0f78caf1d1a001c051415f8d661aec2ac415b80a2217c06940a386c208d4668409787e6025a028c00702be001c09f80c9158a2ce4010821919be31bc0288cd90782058a028c007027e03245628b39004208646378051077e058a028c0070432056c003813f043235741f98b3901922b1466f8c6f0146181401081df239a01420b1c22f046e301c67281df0149056e11b8ce481df001c174816a804b03bc42f815b0049057e0668be282b7001c0c38218823f033c5f14025800e301c01280db90be2b12028c75b04a6001487b86f4804b001c01281df18dd0096003811f00a2009406d83bf02b6357466c415b800e0f040778cde804b001c01286e519b1036e0038c6f014a036a09fc00717c5047e00381f1158a086459c8c6f03b601442ce81e91aba301c66c80ef19be034c1e082370abe339424586b081df001c30e8ce881cb07bc65740db99ca184c6744051800e039402887e3006e06fc2988f1b18ba036c03b80630e5a0f5a06dc00701ca31bc0288037037e33a406d8ac481cb473488240e3800e077c05140db800e076c2ff861303de07a46728caf180e072c01e82b71acd02e60ee8289038d02c61188218814708bc603409d908e21bc75f886680e30e0411c404b800e176a013c0070169008e3c58c86802717944484007800e011c0c48007008e028c0138007008e056c00985cf0096008c626404b804e001c0238013016203bc10981e4804f001c0238189004e004c5a88007008e047c1044027800e028c0234007800e058c0098af103ee012c0038163004e056c0098bfd1786095404385a506862fc2025c04b00e204fa025c00702c6012a018c03d0d7e0722003c027000e07dc32c809c800f01c414080068047084c64640078452008c0ad8013000e06f40af8167006209bc06d403182ce08a40ad801301722e1a003c027013a193c114807110be056c009800722ba06cc8858d4701ca189c018901d0cae14bc3ac800d01c6165438681e91d820f9c15884110a5a05a45398a471456085455041698a5e056c20c8242813b08a442f815b002631345688b51013a34120b3c85f0026066c555415f8026149a06dc09d1859008e0fb8013166208a46658ba510be)))) (q (q (ReplayFast.packedGroup 6 0x7f40d580a9057206fc8148f9f022e2e9202dc59b22ba016c0c2833a80b7166c859915d00b606fa012c59b004a075c10081fd0b1e196425981bf2166016e006826c804b009442f859b076e16642c7861503ae08040fe81ff0f2a065c246805b0266074c063814b018a11f485981f6818f166c0eb81ff04021e542c78197091a0edc42f80250c2a016c0fe813303a6031c29e842904b200e409a82c8818f031c00481be83a714ec273915b0d2e0122099c039091a16642cd81330a76068c27386970cc20b6c0e9824705361824004857c826700e42cd83b70266082c1318a7506b207ac12342638072082c0d78259853206fa105c03923a2052c74182da826742ec099814b1d061aa4859813d83f23bda099c039035e088a02dc03903ae07f46e481bf2166003414c828d03f2067c1648ef704c604cc129805b041608b408b813d174a09ec1b18aa91772072c5bb411784b209e413f811680b700e4146805b011d082e13b827b04fe2e7a099c03902664472012c85f0b360edc30f859903ae178c2f785e9046e1e5401280d303ae08d411b81fd046215541058039091a06fc85981f90012003477b858904c6197c16885030511082e85d88331caa448c19a40258072187c2cd81d7046a08dc0fe85e90462178c2d3885f076e196425986310552082c0a391d1024642cc42c8013004906160fe8184866b00e40a3835900723f8a054c03905720b6c054433391aa24846fd89c0862f00e443a431180722752186c03913bd0c260a8852f02e50c1e0ff81d6860b0cac230836c814b00e416d40a3814a028c00040b9861e0b0405c4301861e0c4c13f80e910de001444a83c505ee22244488387091d0bfe43385351135097607482f7062605ac0fc8547051a067c17d87b50a3e0bfc46a88a311ae134446b812905ae097217fc0e90f6a147c146854703f203b450e892109b204a416b8a211e86265a17dc30f138203b419e42f78a5e0bdc372901a85f30c3c43742f78a5e406c8ea86310b3e0c4c6ae82390e19096601c80e904b20bd4187893f11621ed4076852f12b10bd601c894685e7173c8e682f30e0e194c01342f38a9e01f2005c01100163dac0e342ef8a3205ca176ccb919860ffc3cc42eb8a12146c0b842e981d205aa173c38704fe3a8a003c0070e050b960038828827b001c09e42d5800e2f7a159c0070d9907ce00381f2855f001c1b842ab800e0aca153c0070a710a9600384f68547001c2a842a1800e14da0fdc00703f50a760038678825f001c097406b800e01aa14cc0070d0501860038060830b001c0c24297800e471214ac007055d0a4e003905e83c3001c0f0428d800e1292145c00721e50a26003859081ef001c07b400f800e003a140c00709a509f6003855a84ef001c2a9426d800e09b2032c00700c909c600390a884df001c3f24269800e12aa133c007095d09560038afa84a7001c53d4239800e1f42114c0071f29088e00388048433001c1724019800e006210ac007233508360038caa8417001c8c24209800e0e9a0fcc007217907de0038f1a83cb001c5b941dd800e43920ebc007114907260038efa838f001c21d41ab800e06aa0e2c0070e89070e0038b328383001c59a41bd800e2d6a0dac00719b906ce0038ac2835b001c63541a5800e335a0d0c00719b5066e0038ce08327001c59d418d800e31a20c4c007199d061e0038b9c8307001c5f04171800e05c20b9c00702e505ae003816a82d3001c1834167800e31b20b1c0071809057e0038b3682b7001c552413f800e300209cc0071959047e0038bd28237001c5864111800e2aca086c007061103c6003830081cb001c61740e3800e2d5206dc007164903660038abc8173001c65440b5800e2cfa058c00719c502a60038cb08133001c5634097800e2f9a023c21d0442000201cc007008e00e40a88099016a08e404b81a50b9e001c0a891cd02e6132c297915d01e1026600380470386173c78d4071800e297a01cc099007208e40d2886f0d2208e404b8071008e069418881771136409404e82571aae06ea01cc0070072001c023831103760b548e7886e8133001c054809903261a0c0864099808e240c188800100a201c404c40a9800e070c29880a91f42240a054c007008e0c4405480390472069442340a9800e11fc0e140a7800e127438385ab0b5a0acc0f9851c814b001c0528637166d029611181d68147320c10e8b468137001c2dc4099a376001c005800d0066086452b820d0ade09a451882210ba1025e1bc8238812b0fa437f407b800e191a02dc05705820b140884057835a250404c4051800e00e2020c14f22c500fe0038596807b001c8a18f1a804b2e5455581e3174900166da817b10ea05e444d4001800e00f4000869519d100060038025007a36d42a1805700020a346374001800e0094002803d02f636d401f8cd1136e1f941c9862b000e00042d88ce4807f001c000803f19c900160038005007b00f402391cd0b9e001c01e805b004a2e9c80e8012807f08d410c403d800e00046728ce90c26197404d869b000e32bc0008ce50d0233441b08c6e800b06545f14001800e000401f8c6e8003001c0028001007a337c02885d7004a187c2b281e9158a1be459c860d0f7e336201fc007007a337c302800500a200940f48856800b001c01e8cdf00a2301c6378605000a) (q (ReplayFast.packedGroup 6 0xd60338867062e408c4238327020600d41e1886e806b019c433831702f6408c1db88990c7a211c193889502520d3c2f8824d0bae2f2407780351111019e18b864902ea211c1a980671aca02e419182d110de42dc03cd0d904620a82033c175062e05ec4238839035e019c191886f052e04a2033c195017100fe27782cd00f204ec6d2806700322244074803f1d4622220cac17502f60c5c08c81af05860b3c5ea811f06960be20baced3032a225414280a1063a20e40a58317076e22644b581c508aa21643e68449058e0b2c17c836e81eb0ed400c40b982f6225442c831706a639ac44c87cd017220e41638bc906da06bc13b8285111e02840ba40b9862e39ac3e6835310b20b4405c8133025221ba062d1cd0b95027644d883903460c5c0bb832b018a22544378461013a0c3c1b482d10c82042c81282c104ae400c42c40c58a5e20e407a80c4851f139400c410182021d243a687011c3a0a3c13986d6851b387489f83c4851311245348288820f0afc08342898e923a6a13fd0b30079055e0ab822482ff05fc1764039807212e2132c03904c909de01c867a84db00e416441478072051a0cec0390339015e01c805684c700e4693425380723fda0d7c039035d092e01c8988848300e44d1422b80722692105c03913b9082601c89e6840f00e44f141eb8072275a0eec039118d076601c88c483af00e445b41d3807225ea0cbc039134105f601c869a82f300e44f4416f807223e20b4c039121504f601c889e826b00e44d5412d807226a2091c489025a356a08bc4fd003103ee03a801881df113c82d880909fd02f62e6807c803302f400c8a00817b02f41db8a028183186c74d40199102030400c89168183117406040e3861e45e200cc019131e0c440718543018217fc31e80ef022e17c40948e270bae09344fc837716fa27c2077c0e306222204077800f06ea03ec3c389fa81f7038c1888937045626ba077c8cd1102038c18882bf064e159c12e913681c703040bd89fe818302f45014019817a0064501408d86460d9200cc17b0032030448b8311011a24144da408d862227fc324834b095227ec024c4890a5e04f200cc6490a7e2334899810b00320284440819f011a141416884ef0642346c6f381050446024c07d820280330064466888113fe067c07180610a5e27ec168873b16a5006606088cd13fe0064688874911060124046c0611101012608586490a7e0c4428285090a16220448b819f02fa0b442778de7136a04141a5808d02d1006600c852f13f50066324853f026a122427180f5101e411409180190092067c077413580c22242091c10b09120ee42b890ec81830a140508ed3063a3814143831113fe17fc12581d913f20b2c41880c11032065a060c28502960714702886b061e0c4205ec0c1062202f40bc8134817b0c4406080bd02461204060415582861932060c311136a0c9433180c1034623340ee833f120a2ecc0b78916818300e41a48039018219c434d8123012d030601c8311067e048c33880c103a6075c0aa89fb0a5e060c378817083af0c44194832512f9074e060831102f227fc19f812303a60ad426f81d713f6055418f8325040e23ea0ebc2cf0246138404b86550dca3e5a0e9c0c106220cfc091811f058623320aac31102f227fc19f852106220e7446640c186220cfc09180c105a2166c11140c18622048c33880c11c4a23dc0c140c18072130c1ac8d3702aa0304369816a8247048c0eb8916832f00e40d7884f12d6218a091c123034e2202091c0390622048c1618119065605dc4ff81af09be09742b34123832e0c440e98363056e0b040da88cd0246067c4358863109e0dac81241d3862206d44ff84df061e2334091819f10d506d60d381a31071065e0da81eb119a074c1888197065606d40ee836d072203a41514197832e074a0f5c3110346048a0e9c1b5062204d64ff813503a50776161831083b327fc36d8e0713f106d60da81d7832222020dac917136a0e541884197832a245a0c2c07d046207fc0df82cf0f4d04f60a8827d1c4e099a079c0f302d5048e4ff81231a221d246e988831a2604f409a898e824705440da40bd93fe048c4c78185017a245a0c2c123131e05dc0cb83671199048e0918185122d048e19486391a26233424a843d024622020e9c98f030a245c73a8880830b05440bb8eb1030a1d2468881b583ba27ea09ac1b511020b440cf8134836b27fc46680bd032f065c29782c3122e0cac26f8567062606ce07487b4832f245c25489fa817b36b4440404d897e013418480bd0e59061648b8303119904f638e8916826b0d1c0f241338626063205ac0b1016a0fe40da411784fa27fa063c47319e101860cf80611a3503160a8817281530afc32540998206136415f9000811f1a54004405b8c2e186402d402582ce04441e081ac801b06cc1ff815a8013166c0dd80250b9616642c785c7001213843188d4b1b663e5a004c039004a163c2e386110b36002432c800d05b61a9485984410279016e0da8099078202c2006c0250b32172c42f859b0c320ea48598259033e0abc01c8875060244245d84009807200942c785c70c2218fc2cd83b7001a13bc85d915d0c4a1a940df85330012042c0ec824104861bc410484c2801b166c2c7805b1caa02a40df800d2166094c047827b08d102a601c81510502) (ReplayFast.packedGroup 6 0x33e067800480db01b4002413b834e0012031c063000902ce0598004815f02bc00240ad815a0012064c0c90009027e04f8004826f0ccc186405d80420172099c2d9077504ae2878148823f066411341178426055a018c1df006104463a88000821f084c11240958a620252086c3bf075900661ef801881e711ac00c409788be0062037c06f003101de2cc801880eb01dc00c40618c8a0982024c3310a01003e007899d124e0014087817b14460124298827d00c236ea024c927021e05ec511800f133a19240028a1101e6236c83f8749110637ec4e4834b0952012450f400f821e05ec493810f1446003c46d9137021a2414493400f924e288c002810f00ea067c0078097143e0c3c39d8110821f04ac0be8a23124e289c08788db022e124429084d11fb63d0c4e482ad1339045e08788db143e044e0078004821f08241958a230586241425489d30992137c4e48a1f01d20c4c2c64109857e0c9c0d9856681bb09c406e834b1a0d039e08780e680f312f485c407380e6001203ac109144601e415a8341056e26740858005033e01d413e8321044501e6511834100f2045c002827d022501e6168817d00f20c3c08f407982160b4431e89c9069601e4158411f823e04860cf8004822f0d044ce810306362722089ca2302fa0d0450880f3801e0cbc03a810101e60b444ce8a1f02230c9c6ee810d8fd22722079c19f01e6003c08f825d143e3a8c12d801880eb003c0cf84ef05820adc4ce816b1a3641240748075129e255c751801882030c3c36a40d5845e034e0698004816f0acc10b821d04222c0204fc191016e035404f804c81970c64013409f829606440b8852f02d600b4065809e81d7138422b40e189da006206fc5850b0210e206ec151021903462988299054902ee0038531081a0f9c0be857314de02a205cc03301be40a400e84e11b1102a6329870d206a40a4316408b803211d4002405b80b602a4013861d2386174c05c800500b6473401380bb0002173c329808a817701f417982150a6200f40cf8f09100205f41789029051502e606e80048153174c00c91cd00b6000405480a3004a0f0411081c081170a54107405b8ba602e430c805b03e60aac0028421036212743f0840908b215a46b5805103d2194432d80e1048603340458d890532007205cd1cd0172173c00340b980b6108430b807080b716bc24e805b003216740dd405ba39a16bc02d849c815719f40be40a9822208840ad40a58a5e1d6204ec0bb00090266531817c811334c40024067868a0012026c0d1000900fe3298050806b05f40284005806a226c18b800510ce00fc1c2886e807f00d444d800510ce18e418b832900ce00fc15a804d108e062c44a84d9125e0c4c080854909e6148c6e88889051a1dea026c03f000a019c08c80a5006a226c4338639062e0ad417f8f230d5e38741398dff0027167c00c400580ce046401f82b5006a226c18b8005112a02240268151108e06bc195856701d23e9c009404d8112019c0028895007e0b3c42c8119056a01344488d11062a1d2408b80ab0b322262026c0891c96044c2a08641009902260028895007e0b3c42c8067056a00d444d831710de0be4192866322421b1c09083691b8a224429180e90e2a12c44448e1d0dc2190c00c400583160c5c01f82cf000a1f34095885900ce046415a80351136211c075832b1c9e13e41a385d70bb2045c099888f026e0e4a033c8390346225401f82d100ce219a01fc03511360224437803f108e378c3a4809d107202640d1821f112102760758316807f00d444d8317011221bc192803f013a0e14433409d92d638ac1a887cd02fa31e2044c03f013a21640548867062e1f3444c803511360d1c16080890e2243341b682d704de0cac335884702a63a248b580a108aa20e4144889481130c5c04e8859007e02a443382c1068e1f3416e8899006a226c44180ab108e0cac7278305026632dc5ea889503fa06d46598c3109f202242f340ab806a226c725916b0142115453488948153226401a889b062e0ca415e8e5f0e223ac40548846813b0c5c04e8867056e00d444d86390652054401f80a9108e0bfc081907304ae0c4c0fe8771021902a61a6818b02fa32da04ec151068e09a46ab825f0e1900fe01a889b062e001444a809d10ce02a441c8099112234443a487550e3600fc423832b079e3f6c7b285d710de028405587ad10b102ae18b84dd0f6100fe0548839013a219c00288951d12063c01f82228153001444a80a911220c5c16183150b32166c20040a98232001444a803511360c5c29782c30152211c0d780eb0656159c0a88db88153052c18b82c3013a219c0028895006a226c054886f05f21b1c090852301d207dc44440a982260a0204ec005112a00d444d83170b36216403384d9125e0a440548891049214bc19d82f880cf00d444d88390132019c44884d11e86127c4238d1310dd026641c8035015602744234067806a226c27a84f30a42125c44880ab108d00d6033817b112a0c5c01a883902c202644238c17111e05ec1ab814b112a00d441c84d900ce219c18b81290172226414f8449049a175c74d80ef0e9a222470e913f03ed02e604c87fd108d026601a883900ce219c0bd8895062e0c9c05c886f1ce604a444c824d013102e60bd889500ce219c18b8177035e20e415f82e91c29))) (q (q (ReplayFast.packedGroup 6 0x3142d481550726002c38387950242011406980b9024a2fac3298016808b032411f81e7008a01fa0aac0b302de08f4069858103e20aea096c0b302de049c008404b9d56062c02541278fce03160bb840e81771f9c01340b3817603142e780bb018a049c059818b1d55049e2e5861e816704b405d800f074a004411380b31fd60552059c0050176031401981210e5a06fc81481270a6210341f2851114de02ec00780b30f2a165438680131dee09ac22940c58a6205cc0038529018a064400840bb8176069c8e68006834f173c05dc005027604840d3807d0b9600440038033017606fa0d4c0330cde06fa0cbc2dd032d069e00881ff03fa0cdc2074197a33205a2021c0431b12034a0c8c68b00e1014e101800a800b096400280530539062e2e7801082df056c0b78177a39a00420b7d0fd000d04b629885c9035101ee00581b900f5048e30b8008821b15cc25340378b524442008c03700223b0437240b3953a2a0c3028aa2812301d406940418a7e02440a882fd04cd0046372801100c601040fb8519006e1b9405981230f8a03cc086823904361c32091c40701a502ce059801080830044372804100c60222029c063000901060088041006e0ebc372815d0276018c0aa86e500c600dc0968e7d0936048c2038405019a073c031807d00a614742db816f0ad61c320b7c57102fa062a029c1e900a5010600880b30dca0044031815b01a5004601b83af038e05bc086872d02ee00441138040831715f46ca4177806e0ebc0e3816f021a1cb4203830682df004c372412d806e044c09090b5021a04b20aac0b301a5000e1f980f300060aec6a781db1d15020e117885f01a5005e10c808305c60b8416f8c2c8023103c008801707d21c3c3b54147869e002a0a1c129001504fe0fe800a825b03ec0964135813a3aba096c0f30009045e189820a822b0b740d340f1867a077206dc5810575035603a8004817f00140f88258812b0c3c17a408fa1b2002a041c0f1001704b404f800b120501862ec8ed68017018409d89c5001612a406a400b9382002c0ed84e101490186005805783b60962005c93f03e224fc04782cf0c82018406a8119034e06dc05f801100ae002c0e384890b2a020c1f480db1b2a166c0be82530ae2025206dc63109360a0a041c93f034e06dc05f801100ae071c0748061138a027c06a812d1206036c4dc4057927e01844e280d50026136c28f85490eaa1c6c2978531022a020c08c82fb22f2015c1ce4083927e01844e280d50026136c28f85490e9a38743a587330a5e14c408a8c3f0105045649f8061138a004c06a8197104a08aa05fc12d034e24fc0db808f022a01844e2809f01aa240c25489c1017e015c0a140bf81aa0b0c04f8903011e24fc03089c5060a45f44e5408f80c2271405f81348107027c47f8f0111f90186047800f035e027c06a812d022e240c4df82c300c2020a045c52b0276022a09ac1b103a501de03b800e825f141c177411782f6272a072c59b001d02fe04f80e5076e02fc0b780d5026a045c18189c4822f023c07240bf81ca023c05f40e581aa0644072809f02dd039607280bf025903960bb800f050e0354295817b028e06bc09d808b1d2e055c0c8813504823eac0cb40db8a460b0c35340d98bee10ca02cc05909e211443a687251c3a0f1c321408b851e022a06ac12f118102b607a809708710106056804080c3015c09d816b01d204bc48188c10586055202bc09f1206015c00783b7090d015e06a80bf1306093c02b82cf127d015e02b863d0a7e093c126812f01aa271403084e109120d7c18f81e50a5e062c0218777019e071c0e4872d08a2112403480751271015e127824d025e03544e28061063e051c02b8641059e07340c581e5056201b4064871681ab0c7c0bd8147011e003c127813b0366015a030c543017e0184476897f095222d2030c061059e06d4127800f0cba0022030c85f063e0d7c12a836101b2018406d811701ca06d412781df001e04fc30e80d4836b24ec45484a911bd0186320831f03a20d841af80d9034e036c0db81cd022e428c15880e500c21c5a0c5c35f06c2036c18f864109c214bc0c581d1036a3e640e3418b8316237a0dac36106be03640d3831f0c820744396811703fe03920d9c2cf03c9062e195831f034e24fc4e582cf22fa07340db87a7015a1c5a0a1c52f0316135c074817302860bdc45341b18a8602fc4c141af8276052629584e70292155a0bac5ff057504be09081af025e05d20d7c12d0242068c05f8d1b1305069e01c805a8333141428a8172817f06644e280bf118106661438199024205ac6fe80e90226271415b89c10e8e09d45e782d904b1066604f8199022627140d380bf1139069e4e291371181067e1db800e83330adc4e2809f1382134478c8902832b0b3c09084ef00e63c0a016c02d00c600720c8c2bf03160c9c0c8813b05d2055609d852b032a055468e4195899e136c045c08b0aad06464e280bf813e041c15f82870232062c05f91370ace03a417b82fa831f0274069418b813e240a007c09f001e08220bac0730445058607a843481af0d4c29784890c7a14fc71385f902a20e343b68266800b035c00240f381e6001204bc097000901be037800480eb01d400240fb81f600120adc4710009055e237800482a71164002414988c60012066c0cd0009) (ReplayFast.packedGroup 6 0x2fa028c043009214ac0b4820b031a1cc43be81b101e501260b4853d0292010c338803902322964175806502d62bc4025801117e20ffc1fe83f517f6012405580a7007a04b403f87ab2051012e0dc811f17f5010e041809f00a2010c0258123034601c2025c905038a048c021c04b00a2015c021832b0606371c8b8805b0efe19dc2eb817d0272027405680590142056c04680b280af241425481150a5e015c06b805a80af241489b83130211012e04280810922015c0258051038201dc0b9812105a20654068404b80ae0204028854300e2010c01c805b02420cac02540578102014402b807100b6042c09082d1032a379c3dd806c80af020402d832300e204841a98d650306015c04a4081810201443c38085822a044c03840818102014403880430242006c21e80be8103050c0c4805100e20c9c08180f7022a13443ab813080e704fc01a8127017901b631e853f02d613bc17580f30a0a041402980dd0ade02f2016c13b0c9a05ac12c814f029a00b202fc15d02ca0312020c0b90bae03ba014c02500fa00441cb879b00522d1467d816319fa08dc040805f16c212b420b808503921562014c02500220b943cd839700fa00a45a68163169e109c02f8097073201040f78cc107920d8c186405f8b0216d411a80e080530094008879b072e01f401483ff00da096406680cf16ca12b42ac803b0d7a1a8c35a809f00e63044118858702ea04fc11686fb00be33cc0c5812480e7077c7e5855f0082340a036c3ff004a00443cd82e5072e01f403984ad03de332c1b1806c80e710f401780cf03da0b52036c1ef03d2332c0888c1104f6072c6828d030c4e109a018cacd016e311c043810f0d7a1ae4351841500623f44607823b1a0100be0178055013e033c12c816b00e601b403180e9071219340b8851f03ba05a43348206805f00bc5b180c9017d00be5a48c85014600440178cf91fde353c37b85a304a1072601d8338838b14ac09d80f282cf18f40a8401798c20d740b34009802e0022013c02700110106020800880170e9400440038006002a0acc00900060562030c061001105d60ba800880b3016400440998132002205ec003017a00220e0c003070503be0778008837713fc00441b9800646e20dac00308f200220a0c1410011047e0048003023d06ce20f800881f7002400180fa83631f6400441afa29a0022070c0e1001103160048003018906ae3c28008834f000c844419f9b260022055c009000602aa054c009000602a2053c003014e00220cec5450011026e00480030135066e7d68008832300240018fc8831b348c004418b849e00220c4c24d001105f62ec800882e7000c4c9416f8b7e00220b1c6030011056e00189508273000c50441238006283a08ac003141503e6303800881cb181400440db8886002206ac44d0011032e2278008814311440044083800607aa03bc00311a101c600188ce807300e4004406b8c1e002202dc003132101460018918809700d45f640438006284a01fc2e711ad009600180cb00e1002600480e504b1007e06a8258801f04840ec4009801e217c08a813b0242027c004819f00a2034c050809d007e012c03b865d00fa00440418233003e036c07c8044803f010c09c80250336062400f816280a301440044043861e049400c400f8276048404f804310be00f4007805b0626067c0358264801f04fc007807c81f3000c22584451411036e10381dd02d203e410540b780063f02051c003016e3f04051401985ba0062020c5ff01b5003e091800e8017010400540f185ba03c20acc5ff1fbd035e06b800a8213042400540998bfe026206ec0dd001502f62ff80bc826f0b7409b40098012003a0abcb290015039e073800a80d701ac0054155853e002a0a9c2d7001503de07b800a82a3389c005412d840a002a094c2dd03a9049e134800a824b0b740ce411f8bfe098a07dc5ff171d03ce114800a81c317fc34340d185ba088a062c5ff1ad902ee6cb800a817317c400540b39d1e002a055c5ff214d02a62ff8498814f17fc84e409b8bfe4042048c159001501fe0d5800a80a31874007404b8c26003a021c58f001d00fe30b800e807b054400540398bfe05f201ac347001500ce16e8038802f009c01988e4800b0bd419188e4800700140a9815b02ae005c0088239008607a401a8121019a000c18f823f048e089c09283d9015600f42b980a8806b010c0f8808901a1000e00b804303d2027c11c800502ae054c0ad843d0242033401f80350032012c2ca818d0006070a01fc12903fa04941214035800a03340908017008607a411c801102b6055c005830f006a00fc025870d1002384411f9029044e00f2025c005019a048402181e9002e08e4008815b02ae014401a86510d0219fc121811f015200f2022c3d11245010e00b80050022056c07982590576036c06685870486089c13f403386ca2572013c8b1049e077200cc00b032e03c41878365040d005e002815702b603cc29880170fce036c05d807d0136094c0558d3b061605442e78172802f159402d803902a207ec053817d004d001e07080fb003100160968007006614c4096840d07ca14342888007009602cc0b780c50b5200140928573002e1e2411e80912165005e329865b17d6010c36440058a6204b420683e50a1a1444002800714de012c059816f024e)) (q (ReplayFast.packedGroup 6 0x2420b8159001a048405f400d80ee000461e87490e5e002404885d7010e027c44188a311ba18f405c8061010600bc05a80fd22fa22c2004c00911a6000400688d5010a03a404f88a300ee30f43a7876503f20044009805500be0192009c0010092050c0a988dd003622ea008c077000230f43a48de31e4e237487688ba801b14f404e852f001a13840bb80a50dd640d402885950c6211b403e400d8a5e0a4c0b5872d04b2018c026400982420a9c01f8121000205ac0748085142a0016034805304b1000604580008007011c50c88d301762652000c00100260962000c001016e000c03a806f037d000e000803f017a16a42d5800300ce048404f8017008e0014136800d007202640a18013063e0022006c03116910016000803f017a16a400180670242027c00b8047048609140f4831f004e0024472895d12aa050c03b8dc700fe066c4b140038242027c00080ab0b7a005c02380b700d61d8c3b488831c0201044918a1911ae0254049807b028e2892000c001002e011c01f809f00b6048401c80110006019c0b18019028601c406680cf001a001404080210bbe06f2002c1930d02004c00281c28007004401980cd019e000c08d86530cba2c5413d8b0a8007020455a8b570076156435e86b500ba197462f40018002005c023803f013e016c090807d0072004400c8a7d19062c4c63e80cd019e00a45ac8ab7000615640b286bd17221c840158279002a008a00cc06d0032050a01fc055037200fc0004047808e012c50c4017812e001a007c017001d0116022800e80c30404007404380c2010a02cc059001d0306083800e8177030400740b58302003a059c0e3001d0236046800e815f0e74007400d801a010a056c0c7001d008e011804280bb017400740a9835e010a053c6c7001d02863858042813706ac02140959bf6003a049c19f001d02467798042810f063402140859d46010a041cdb7001d02061ff804280ff0f8c02140778a46010a036c35f001d019e0c5800e80bf06240074057864e003a02ac16f0085012e06d80428093035402140478196010a01fc313001d00be160800e803f0b0c007401d8656003a003c043001e00bc04580f5013e00744918523019600fc008801f000e228c0c7805500ea03244728161058e0474097403f801e06e40c481b5190500be017809d03e2034a017c09d008d00760bb802f02d600bc097804b027600bc00e8043001e0354097803f073201240c5901d12b1012602180d51622015c0558174807f33e409a8038803b010c06a80a3036e010c007802f025e030c0e3852f0a3e0e2429e81f903320354051813b024200fc46a8a1d120a0b0c0dd866d003a039c3a48055132e220c89280d2807f003c02180d50732051401f81a4808f037c0ba402f817e003c021802f008e1e3402f80f901ca01241b1817f00ce0fe40c88cbc80cf0644596404982760124000405f808604ec017804700be2c3c1fd804918f9017e021802f02ca057429e83f707f228cc0628b12808f003c02180b50f1a011c1b181f4808f414c021402f805e02dc023809d0352034a024c53d00be029c01c84bd0091011e0c8802f8066003c021802f06c61e340bf403380ae2c42017c071000100a6187800f80ce01b40bd8207001e05c412c852f061a011c009400f813e010c036817b040e06ec3a48883019600cc0078169005e092c008807703ba03fc01482b50cb205b481a80ed026d00a6021803300da18f40bd8207001e05a4017824b06a602a403b807d03fe08040ee81bb0e92220c0338029025215ac246810d034e06142978165036e04dc03f82f501da0b140c3407789de0b440858d650a65019e036863d02f6003c0a58067040e05a4017824b06a602a2033c0330296003c0088077032e019c0ae8121203a03c403fc04300da05ec103830d0a4603b439d86a680cf0534036863d02d60a64075812b00cd01de0218033002201f4014806d02f6000410380cb00e201dc1ff81ad02c6068432e885f0bf608dc106800d02b206f40f185ec80ef010c0198011000201b40bd8207019601c403e80290236058c0c9865d10be17ec118815903c2004c17a40718086057c1ff81a48067003c0dc811f00660002014c04300da18f404d8028808306ec021400f8082003c103817b02f1010602081b9028601b60078178808f010c1748ea28083010c2a1805b007218f40368041008601b408f80010a86016c01c81bb0e961c8c0658523008e100c1f1863d02a2045a036c54300b6050c01c40658086032c035405b8052010a02bc04318f6320a029c13302d5012628880d8803b024400e80af07da014c049851c805f010c1968f250375003e03281210086027c338800f0cc601240ee812503460a9c01c8207061a148c06584d10eea00bc31c8d1b0495003e0078065017605a403281a3007a19c401c8057008601940d182070196016a032c04903b9003e09d8121001d016e00d824a80af042c01a82d102ae29d409384770965003e04f8049001e00f433881d9027a015c00d807303ad003e02180cb001d012602186710092015c04f811900b6148c0328de1007a01cc1324065813e05a202dc049040d015e01c8024809304ec0244051a03a057407d404b813a0582024c09f00a2022c02481190ce200e40b4820b04ca012c0a0803d00e50146024805102b2) (ReplayFast.packedGroup 4 0x852b027605c4016808905320e22000c00700ee0004001805500be0672001c005007a000c00081590a7a0274039813f00fa02f405585f5006e01e412184b7098e07a402740058002000c0ac809f0092001c002808d013a030447a805911ca01dc0cb801f014e02bc495831f1d89001e0028119013e0114000800302b2027c0b38a25007200f404e8923000a136c012813f00e6016c05e8999006e0ec416940038002012400380030146050a001c003013e001408c8044800f027c0018923000e28640028001009200e451280a9003a05044cc803519e1000e0038005013e00040248077187a1d243978003007202c4004808d0016286c18180ad006a2652005c0010092001404f800700ee30f43a4872f00060024046803d00722a741d980a10086026c2eb8a210a5e03ec00540098002247c49583b30085000e0038077000230f43a4872f000a027c02c80490006017c0a1808d0182247c47288f500fe0d4c0d94003800e027c00280010092002400180a10bae003404680c111e900360a381548007027c00281190006247c02b89948013001c002800100b201241a9800912aa0b3c007400980ee000461e87550e36001405085d70166023a002c00911ae000409080bf02b200fc00240098002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24915 : (runProg 6 (evenMask 217) (s24915,get4 s24915 0) p24915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h62 h64 h70 h78 h82 h87 h88 h90 h116 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := (R u82 Z883 82)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u116 (R u113 (R u82 Z2552 82) 113) 116)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s24915 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4616 u62 62) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1072 87),(R (R Z5812 u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1964,Z7522,Z1964,Z1964⟩,Z2843⟩,⟨⟨Z192,(R (R (R Z4874 u8 8) u62 62) u126 126),Z192,Z192⟩,⟨(R u26 (R Z1329 u18 18) 26),(R (R Z6490 u64 64) u88 88),(R u26 (R Z1329 u18 18) 26),(R u26 (R Z1329 u18 18) 26)⟩,⟨Z2099,(R (R Z7672 u64 64) u88 88),Z2099,Z2099⟩,Z3246⟩,⟨⟨(R u43 Z522 43),Z5263,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1513,(R Z6965 u70 70),Z1513,Z1513⟩,⟨(R u45 Z2312 45),(R Z7841 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3572⟩,⟨⟨Z750,Z5658,Z750,Z750⟩,⟨Z1670,Z7218,Z1670,Z1670⟩,(R u116 (R u113 Z2602 113) 116),Z3886⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4715 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,(R (R Z5862 u62 62) u126 126),Z1111,Z1111⟩,⟨Z2018,(R (R Z7577 u64 64) u88 88),Z2018,Z2018⟩,Z2893⟩,⟨⟨Z300,Z4932,Z300,Z300⟩,⟨Z1397,(R Z6700 u64 64),Z1397,Z1397⟩,⟨Z2204,Z7720,Z2204,Z2204⟩,Z3319⟩,⟨⟨(R Z588 u16 16),(R (R Z5301 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1573,(R Z6990 u70 70),Z1573,Z1573⟩,(R u45 Z2330 45),Z3635⟩,⟨⟨(R u78 Z815 78),Z5709,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1756,Z7250,Z1756,Z1756⟩,(R u116 (R Z2677 u114 114) 116),Z4096⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4775 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z6086 u70 70),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2051,(R Z7604 u64 64),Z2051,Z2051⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u87 Z343 87),(R (R Z5010 u62 62) u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1424 26),(R Z6847 u64 64),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2234 107),(R Z7753 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3380⟩,⟨⟨Z617,Z5372,Z617,Z617⟩,⟨(R u87 Z1606 87),(R (R Z7015 u64 64) u70 70),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u109 (R u107 Z2421 107) 109),Z3716⟩,⟨⟨(R (R (R u82 (R Z934 u81 81) 82) u90 90) u114 114),(R (R Z5741 u62 62) u126 126),(R (R (R u82 (R Z934 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z934 u81 81) 82) u90 90) u114 114)⟩,⟨Z1850,(R Z7328 u16 16),Z1850,Z1850⟩,Z2753,Z4280⟩⟩,⟨⟨⟨Z172,(R Z4839 u8 8),Z172,Z172⟩,⟨Z1296,Z6406,Z1296,Z1296⟩,⟨Z2083,(R Z7646 u88 88),Z2083,Z2083⟩,(R u124 Z3101 124)⟩,⟨⟨(R u65 Z443 65),Z5198,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1468,(R Z6915 u70 70),Z1468,Z1468⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7784,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3498⟩,⟨⟨(R u78 Z703 78),(R (R Z5413 u62 62) u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1630,(R Z7157 u64 64),Z1630,Z1630⟩,(R u49 Z2491 49),Z3825⟩,⟨⟨Z997,Z5779,Z997,Z997⟩,⟨Z1890,(R Z7362 u16 16),Z1890,Z1890⟩,Z2815,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4636,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1083 87),(R (R Z5821 u62 62) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1983,(R Z7538 u64 64),Z1983,Z1983⟩,(R (R Z2861 u52 52) u64 64)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4881 u8 8) u62 62) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1365,Z6540,Z1365,Z1365⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7684 u64 64) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3262⟩,⟨⟨(R u107 Z547 107),Z5273,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1517,(R (R Z6971 u70 70) u88 88),Z1517,Z1517⟩,(R u109 Z2316 109),Z3589⟩,⟨⟨Z774,(R (R Z5670 u62 62) u126 126),Z774,Z774⟩,⟨(R Z1676 u88 88),(R Z7227 u88 88),(R Z1676 u88 88),(R Z1676 u88 88)⟩,(R u113 Z2613 113),(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4734 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z1139 82),Z5978,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2029,Z7584,Z2029,Z2029⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4941,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1407,Z6762,Z1407,Z1407⟩,⟨(R u43 Z2214 43),Z7733,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3325⟩,⟨⟨Z593,Z5309,Z593,Z593⟩,⟨Z1579,(R Z6995 u70 70),Z1579,Z1579⟩,(R u109 Z2357 109),Z3660⟩,⟨⟨(R u78 Z819 78),(R (R Z5715 u62 62) u126 126),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R Z1778 u114 114),(R Z7264 u64 64),(R Z1778 u114 114),(R Z1778 u114 114)⟩,(R u113 Z2708 113),Z4120⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4783 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1212,Z6182,Z1212,Z1212⟩,⟨Z2057,Z7628,Z2057,Z2057⟩,(R u107 Z3044 107)⟩,⟨⟨Z384,Z5020,Z384,Z384⟩,⟨Z1445,(R Z6862 u64 64),Z1445,Z1445⟩,⟨(R u107 Z2239 107),Z7764,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3432⟩,⟨⟨(R u45 Z634 45),Z5381,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1610,(R (R Z7026 u64 64) u70 70),Z1610,Z1610⟩,(R (R Z2458 u16 16) u64 64),Z3758⟩,⟨⟨(R Z959 u23 23),(R (R Z5748 u62 62) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1863 u52 52),(R (R Z7335 u16 16) u88 88),(R Z1863 u52 52),(R Z1863 u52 52)⟩,Z2770,Z4312⟩⟩,⟨⟨⟨Z176,(R Z4849 u8 8),Z176,Z176⟩,⟨(R (R Z1305 u81 81) u90 90),Z6416,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2087,(R Z7652 u88 88),Z2087,Z2087⟩,(R u109 Z3147 109)⟩,⟨⟨Z459,Z5217,Z459,Z459⟩,⟨Z1488,(R (R Z6922 u16 16) u70 70),Z1488,Z1488⟩,⟨(R u107 Z2275 107),(R Z7793 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3506⟩,⟨⟨(R u78 Z716 78),(R (R Z5471 u62 62) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z7177 u16 16),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2511 113),Z3831⟩,⟨⟨(R u116 (R u82 Z1019 82) 116),(R (R Z5788 u62 62) u126 126),(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,⟨(R u109 Z1925 109),(R Z7373 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u87 Z2820 87),Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4668 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1097,(R (R Z5833 u62 62) u126 126),Z1097,Z1097⟩,⟨(R Z1993 u70 70),(R Z7563 u64 64),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R u116 Z2867 116)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4892 u8 8) u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1385,Z6556,Z1385,Z1385⟩,⟨Z2155,Z7690,Z2155,Z2155⟩,(R u124 Z3297 124)⟩,⟨⟨(R u107 Z556 107),Z5278,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1524 26),(R (R Z6976 u70 70) u88 88),(R u26 Z1524 26),(R u26 Z1524 26)⟩,(R u109 Z2322 109),Z3614⟩,⟨⟨(R u78 Z805 78),(R (R Z5685 u62 62) u126 126),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7234 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u116 Z2660 116),(R (R (R Z4041 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4742 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1187 87),(R Z6052 u70 70),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2041,Z7589,Z2041,Z2041⟩,(R u124 Z2975 124)⟩,⟨⟨Z331,(R (R Z4950 u62 62) u126 126),Z331,Z331⟩,⟨Z1411,(R Z6817 u64 64),Z1411,Z1411⟩,⟨(R u43 Z2224 43),(R Z7740 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3351⟩,⟨⟨Z606,Z5358,Z606,Z606⟩,⟨Z1588,(R (R Z7000 u64 64) u70 70),Z1588,Z1588⟩,(R u109 (R u78 Z2364 78) 109),Z3684⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5720,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,(R Z7277 u64 64),Z1784,Z1784⟩,(R u113 Z2718 113),Z4216⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4791 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1222 u8 8) u23 23),(R Z6254 u16 16),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨Z2066,(R Z7634 u88 88),Z2066,Z2066⟩,(R u124 (R u116 Z3083 116) 124)⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z5035,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u124 Z1449 124),(R Z6883 u64 64),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u43 Z2243 43),Z7772,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3437⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5395 u62 62) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u87 Z1615 87),(R (R Z7036 u64 64) u70 70),(R u87 Z1615 87),(R u87 Z1615 87)⟩,Z2480,Z3762⟩,⟨⟨Z970,Z5756,Z970,Z970⟩,⟨(R u116 Z1873 116),(R Z7344 u16 16),(R u116 Z1873 116),(R u116 Z1873 116)⟩,(R Z2783 u114 114),Z4472⟩⟩,⟨⟨⟨Z181,(R Z4859 u8 8),Z181,Z181⟩,⟨(R u26 Z1311 26),Z6442,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2091,(R Z7658 u88 88),Z2091,Z2091⟩,Z3211⟩,⟨⟨(R u78 Z492 78),Z5250,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1496,(R (R (R Z6931 u16 16) u64 64) u70 70),Z1496,Z1496⟩,⟨(R u45 Z2299 45),(R Z7807 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3545⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R (R Z5497 u62 62) u126 126),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1654,(R Z7184 u16 16),Z1654,Z1654⟩,(R u113 Z2516 113),Z3868⟩,⟨⟨(R u116 (R u82 Z1031 82) 116),(R (R Z5794 u62 62) u126 126),(R u116 (R u82 Z1031 82) 116),(R u116 (R u82 Z1031 82) 116)⟩,⟨Z1939,(R (R Z7382 u16 16) u64 64),Z1939,Z1939⟩,Z2827,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1104,(R (R Z5845 u62 62) u126 126),Z1104,Z1104⟩,⟨Z2002,(R Z7571 u88 88),Z2002,Z2002⟩,(R u116 Z2878 116)⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4899 u8 8) u62 62) u126 126),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1391,(R Z6600 u64 64),Z1391,Z1391⟩,⟨Z2178,(R Z7704 u64 64),Z2178,Z2178⟩,(R u124 Z3309 124)⟩,⟨⟨Z565,(R (R Z5290 u62 62) u126 126),Z565,Z565⟩,⟨(R u78 Z1553 78),(R Z6982 u70 70),(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u109 Z2326 109),Z3618⟩,⟨⟨Z810,(R (R Z5700 u62 62) u126 126),Z810,Z810⟩,⟨Z1742,Z7244,Z1742,Z1742⟩,(R u124 (R u116 Z2671 116) 124),Z4080⟩⟩,⟨⟨⟨Z88,(R (R (R Z4749 u8 8) u62 62) u126 126),Z88,Z88⟩,⟨(R u87 Z1192 87),(R Z6062 u70 70),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2047,Z7598,Z2047,Z2047⟩,(R u43 Z3018 43)⟩,⟨⟨Z335,Z4997,Z335,Z335⟩,⟨(R u26 Z1415 26),(R (R Z6828 u64 64) u88 88),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2229 107),Z7748,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3372⟩,⟨⟨Z613,Z5366,Z613,Z613⟩,⟨Z1602,(R Z7005 u70 70),Z1602,Z1602⟩,(R u45 (R u43 Z2395 43) 45),Z3708⟩,⟨⟨(R (R u82 (R Z930 u81 81) 82) u90 90),(R (R Z5730 u62 62) u126 126),(R (R u82 (R Z930 u81 81) 82) u90 90),(R (R u82 (R Z930 u81 81) 82) u90 90)⟩,⟨(R u107 Z1827 107),Z7290,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2726 113),Z4240⟩⟩,⟨⟨⟨Z161,(R (R (R Z4797 u8 8) u62 62) u126 126),Z161,Z161⟩,⟨(R u26 Z1255 26),(R (R Z6289 u16 16) u64 64),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2079,(R Z7641 u88 88),Z2079,Z2079⟩,(R u124 (R u116 Z3093 116) 124)⟩,⟨⟨(R u1 Z414 1),Z5050,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u124 Z1459 124),(R Z6906 u70 70),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u43 Z2249 43),Z7778,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3463⟩,⟨⟨(R u109 Z663 109),(R (R Z5406 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1621,(R Z7114 u88 88),Z1621,Z1621⟩,Z2484,Z3774⟩,⟨⟨(R Z986 u81 81),Z5769,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u116 Z1879 116),(R Z7356 u16 16),(R u116 Z1879 116),(R u116 Z1879 116)⟩,Z2795,(R (R Z4508 u62 62) u126 126)⟩⟩,⟨⟨⟨Z187,(R Z4868 u8 8),Z187,Z187⟩,⟨(R u26 Z1319 26),(R Z6458 u88 88),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2095,(R (R Z7666 u64 64) u88 88),Z2095,Z2095⟩,(R Z3236 u64 64)⟩,⟨⟨(R u78 Z503 78),Z5258,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1501,(R Z6960 u70 70),Z1501,Z1501⟩,⟨(R u45 Z2308 45),(R Z7822 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3559⟩,⟨⟨(R Z746 u16 16),(R (R Z5508 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1661,(R Z7214 u64 64),Z1661,Z1661⟩,(R u49 Z2528 49),Z3882⟩,⟨⟨(R Z1065 u23 23),(R (R Z5800 u62 62) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1956,(R Z7393 u16 16),Z1956,Z1956⟩,(R u87 Z2831 87),Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,(R (R Z5816 u62 62) u126 126),Z1076,Z1076⟩,⟨Z1967,Z7529,Z1967,Z1967⟩,Z2844⟩,⟨⟨Z193,(R Z4876 u8 8),Z193,Z193⟩,⟨(R u26 Z1330 26),(R (R Z6492 u64 64) u88 88),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2100,(R Z7674 u88 88),Z2100,Z2100⟩,Z3258⟩,⟨⟨(R u43 Z531 43),(R (R Z5266 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1514,(R Z6967 u70 70),Z1514,Z1514⟩,⟨(R u109 Z2313 109),(R Z7850 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3574⟩,⟨⟨Z758,(R (R Z5661 u62 62) u126 126),Z758,Z758⟩,⟨(R Z1672 u88 88),Z7223,(R Z1672 u88 88),(R Z1672 u88 88)⟩,(R u116 (R u113 Z2603 113) 116),Z3910⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4716 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1115,(R (R Z5864 u62 62) u126 126),Z1115,Z1115⟩,⟨Z2020,Z7578,Z2020,Z2020⟩,(R u113 Z2921 113)⟩,⟨⟨Z315,(R (R Z4935 u62 62) u126 126),Z315,Z315⟩,⟨Z1398,(R Z6708 u64 64),Z1398,Z1398⟩,⟨Z2206,Z7721,Z2206,Z2206⟩,Z3322⟩,⟨⟨(R Z590 u16 16),(R (R Z5305 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1575,(R (R Z6991 u64 64) u70 70),Z1575,Z1575⟩,(R u45 Z2331 45),Z3641⟩,⟨⟨(R u78 Z816 78),Z5710,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1768,Z7253,Z1768,Z1768⟩,(R u49 Z2682 49),Z4104⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4779 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z6094 u70 70),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2052,(R Z7611 u64 64),Z2052,Z2052⟩,(R u107 Z3037 107)⟩,⟨⟨(R u87 Z345 87),Z5011,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u26 Z1425 26),Z6849,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2235 107),Z7755,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3382⟩,⟨⟨Z618,Z5376,Z618,Z618⟩,⟨(R u87 Z1607 87),(R Z7018 u70 70),(R u87 Z1607 87),(R u87 Z1607 87)⟩,Z2435,Z3719⟩,⟨⟨Z936,Z5743,Z936,Z936⟩,⟨(R Z1858 u52 52),(R (R Z7331 u16 16) u64 64),(R Z1858 u52 52),(R Z1858 u52 52)⟩,Z2757,Z4284⟩⟩,⟨⟨⟨Z173,(R Z4840 u8 8),Z173,Z173⟩,⟨(R (R Z1301 u81 81) u90 90),Z6410,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2084,(R Z7648 u88 88),Z2084,Z2084⟩,(R u45 Z3121 45)⟩,⟨⟨(R u65 Z446 65),Z5203,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,(R (R Z6916 u64 64) u70 70),Z1471,Z1471⟩,⟨(R u107 Z2272 107),(R Z7786 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3500⟩,⟨⟨(R u78 Z709 78),(R (R Z5417 u62 62) u126 126),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1636,(R Z7162 u64 64),Z1636,Z1636⟩,(R u49 Z2495 49),Z3826⟩,⟨⟨Z1006,(R (R Z5781 u62 62) u126 126),Z1006,Z1006⟩,⟨(R u45 Z1892 45),(R Z7366 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u87 Z2817 87),Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4644 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1084 87),(R (R Z5826 u62 62) u126 126),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1990,(R Z7545 u64 64),Z1990,Z1990⟩,(R Z2864 u64 64)⟩,⟨⟨(R u65 Z231 65),(R Z4884 u8 8),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1381,Z6544,Z1381,Z1381⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7686 u64 64) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3263⟩,⟨⟨(R u107 Z548 107),(R (R Z5275 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1518,(R (R Z6972 u70 70) u88 88),Z1518,Z1518⟩,(R u109 Z2317 109),Z3591⟩,⟨⟨Z775,Z5671,Z775,Z775⟩,⟨(R Z1677 u88 88),(R Z7228 u88 88),(R Z1677 u88 88),(R Z1677 u88 88)⟩,(R u113 Z2616 113),(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4735 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z6028 u64 64),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2032,Z7586,Z2032,Z2032⟩,(R u113 Z2937 113)⟩,⟨⟨Z328,Z4942,Z328,Z328⟩,⟨Z1408,(R Z6763 u64 64),Z1408,Z1408⟩,⟨(R u43 Z2221 43),Z7734,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3328⟩,⟨⟨Z597,(R (R Z5312 u62 62) u126 126),Z597,Z597⟩,⟨Z1582,(R Z6997 u70 70),Z1582,Z1582⟩,(R u109 (R u78 Z2359 78) 109),Z3672⟩,⟨⟨Z820,Z5716,Z820,Z820⟩,⟨(R Z1780 u114 114),Z7270,(R Z1780 u114 114),(R Z1780 u114 114)⟩,(R u113 Z2712 113),Z4196⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4788 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1214,(R Z6186 u88 88),Z1214,Z1214⟩,⟨Z2060,(R Z7629 u64 64),Z2060,Z2060⟩,(R u107 Z3045 107)⟩,⟨⟨Z386,Z5021,Z386,Z386⟩,⟨(R u124 Z1446 124),(R Z6868 u64 64),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2240 107),(R Z7765 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3433⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5382,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1611,(R Z7032 u70 70),Z1611,Z1611⟩,(R (R Z2459 u16 16) u64 64),Z3759⟩,⟨⟨Z960,(R (R Z5752 u62 62) u126 126),Z960,Z960⟩,⟨(R u116 Z1866 116),(R (R Z7339 u16 16) u88 88),(R u116 Z1866 116),(R u116 Z1866 116)⟩,Z2776,Z4336⟩⟩,⟨⟨⟨Z178,(R Z4850 u8 8),Z178,Z178⟩,⟨(R Z1306 u81 81),Z6422,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2088,(R Z7653 u88 88),Z2088,Z2088⟩,(R u109 Z3150 109)⟩,⟨⟨(R u26 Z473 26),(R (R Z5220 u62 62) u126 126),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1489,(R (R Z6923 u16 16) u70 70),Z1489,Z1489⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7795 u64 64),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3517⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R (R Z5479 u62 62) u126 126),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z7178 u16 16),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u113 Z2512 113),Z3854⟩,⟨⟨(R u116 Z1024 116),Z5789,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u109 Z1930 109),(R Z7374 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2821,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4676,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,(R (R Z5837 u62 62) u126 126),Z1098,Z1098⟩,⟨(R Z1994 u70 70),(R Z7567 u88 88),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u116 Z2871 116)⟩,⟨⟨(R Z244 u70 70),(R Z4894 u8 8),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1387,Z6560,Z1387,Z1387⟩,⟨Z2175,Z7693,Z2175,Z2175⟩,Z3298⟩,⟨⟨(R u107 Z557 107),Z5280,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1530 26),(R (R Z6978 u70 70) u88 88),(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R u109 Z2323 109),Z3615⟩,⟨⟨(R u78 Z806 78),Z5686,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7236 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u124 (R u116 Z2662 116) 124),(R (R (R Z4043 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4743 u8 8),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u87 Z1188 87),(R (R Z6054 u70 70) u88 88),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2043,Z7593,Z2043,Z2043⟩,(R (R (R Z2997 u90 90) u114 114) u126 126)⟩,⟨⟨(R u87 Z332 87),(R (R Z4964 u62 62) u126 126),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1412,(R Z6820 u88 88),Z1412,Z1412⟩,⟨(R u43 Z2225 43),Z7742,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3352⟩,⟨⟨Z608,(R (R Z5361 u62 62) u126 126),Z608,Z608⟩,⟨Z1591,(R Z7001 u70 70),Z1591,Z1591⟩,(R u45 (R u43 Z2383 43) 45),Z3686⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5721,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),Z7281,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2719 113),Z4220⟩⟩,⟨⟨⟨Z139,(R Z4792 u8 8),Z139,Z139⟩,⟨(R (R Z1224 u8 8) u23 23),(R Z6256 u16 16),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2076,(R Z7636 u88 88),Z2076,Z2076⟩,(R u124 (R u116 Z3089 116) 124)⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z5040 u62 62) u126 126),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1456,(R (R Z6901 u16 16) u70 70),Z1456,Z1456⟩,⟨(R u43 Z2244 43),Z7774,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3439⟩,⟨⟨(R u109 Z657 109),Z5399,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1616 87),(R Z7058 u16 16),(R u87 Z1616 87),(R u87 Z1616 87)⟩,Z2481,Z3763⟩,⟨⟨(R u87 Z979 87),Z5757,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u116 Z1875 116),(R Z7353 u16 16),(R u116 Z1875 116),(R u116 Z1875 116)⟩,(R (R Z2785 u114 114) u126 126),Z4476⟩⟩,⟨⟨⟨Z184,(R Z4863 u8 8),Z184,Z184⟩,⟨(R u26 Z1313 26),(R Z6448 u64 64),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2092,(R (R Z7659 u64 64) u88 88),Z2092,Z2092⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z496 78),Z5253,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1497,(R Z6950 u70 70),Z1497,Z1497⟩,⟨(R u45 Z2300 45),(R Z7814 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3546⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z5501 u62 62) u126 126),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1655,(R Z7186 u16 16),Z1655,Z1655⟩,(R u113 Z2518 113),Z3875⟩,⟨⟨Z1042,Z5795,Z1042,Z1042⟩,⟨Z1943,(R Z7386 u16 16),Z1943,Z1943⟩,(R u87 Z2828 87),(R (R Z4584 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4704 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R (R Z5852 u62 62) u126 126),Z1105,Z1105⟩,⟨Z2006,(R Z7572 u88 88),Z2006,Z2006⟩,Z2880⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R (R Z4903 u8 8) u62 62) u126 126),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1392,Z6646,Z1392,Z1392⟩,⟨Z2201,(R Z7711 u64 64),Z2201,Z2201⟩,(R Z3314 u126 126)⟩,⟨⟨Z579,Z5293,Z579,Z579⟩,⟨(R u78 Z1559 78),(R Z6983 u70 70),(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u109 Z2327 109),Z3619⟩,⟨⟨Z811,Z5701,Z811,Z811⟩,⟨Z1743,(R Z7247 u64 64),Z1743,Z1743⟩,(R u124 (R u116 Z2672 116) 124),Z4084⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4750 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1193 87),(R Z6064 u70 70),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2048,Z7599,Z2048,Z2048⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u87 Z336 87),(R (R Z5000 u62 62) u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u26 Z1416 26),(R Z6838 u64 64),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2230 107),Z7750,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3373⟩,⟨⟨Z614,Z5367,Z614,Z614⟩,⟨(R u87 Z1603 87),(R Z7006 u70 70),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u109 (R u107 Z2409 107) 109),Z3712⟩,⟨⟨(R (R (R u82 (R Z931 u81 81) 82) u90 90) u114 114),Z5733,(R (R (R u82 (R Z931 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z931 u81 81) 82) u90 90) u114 114)⟩,⟨(R u107 Z1828 107),(R Z7292 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2731,(R (R Z4248 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4806 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1280,Z6350,Z1280,Z1280⟩,⟨Z2080,(R (R Z7642 u64 64) u88 88),Z2080,Z2080⟩,(R u124 (R u116 Z3095 116) 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z5052 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1460 u90 90),(R Z6907 u70 70),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2251 43),Z7779,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3464⟩,⟨⟨(R u109 Z664 109),Z5407,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1625,Z7138,Z1625,Z1625⟩,Z2485,Z3810⟩,⟨⟨Z989,Z5770,Z989,Z989⟩,⟨(R u116 Z1880 116),(R Z7358 u16 16),(R u116 Z1880 116),(R u116 Z1880 116)⟩,Z2801,Z4516⟩⟩,⟨⟨⟨Z188,(R Z4869 u8 8),Z188,Z188⟩,⟨(R u26 Z1320 26),(R Z6460 u88 88),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2096,(R Z7667 u88 88),Z2096,Z2096⟩,Z3237⟩,⟨⟨(R Z509 u90 90),Z5259,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1503,(R Z6961 u70 70),Z1503,Z1503⟩,⟨(R u45 Z2309 45),(R Z7829 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3563⟩,⟨⟨(R Z747 u16 16),Z5653,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1663,(R Z7215 u88 88),Z1663,Z1663⟩,(R u49 Z2530 49),Z3883⟩,⟨⟨(R Z1068 u23 23),(R (R Z5805 u62 62) u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1959,(R (R Z7394 u16 16) u64 64),Z1959,Z1959⟩,(R u87 Z2833 87),Z4600⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4624,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1077,Z5818,Z1077,Z1077⟩,⟨Z1970,Z7533,Z1970,Z1970⟩,Z2850⟩,⟨⟨(R u1 Z195 1),(R Z4878 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 (R Z1333 u18 18) 26),Z6506,(R u26 (R Z1333 u18 18) 26),(R u26 (R Z1333 u18 18) 26)⟩,⟨Z2101,(R (R Z7677 u64 64) u88 88),Z2101,Z2101⟩,Z3260⟩,⟨⟨(R u107 Z542 107),Z5267,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1515,(R Z6969 u70 70),Z1515,Z1515⟩,⟨(R u109 Z2314 109),(R Z7851 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3575⟩,⟨⟨Z772,Z5662,Z772,Z772⟩,⟨(R Z1673 u88 88),Z7225,(R Z1673 u88 88),(R Z1673 u88 88)⟩,(R u116 (R u113 Z2604 113) 116),(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4720,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1126 82),(R (R Z5868 u62 62) u126 126),(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z2021,Z7579,Z2021,Z2021⟩,(R u113 Z2924 113)⟩,⟨⟨Z318,Z4936,Z318,Z318⟩,⟨Z1399,(R Z6722 u70 70),Z1399,Z1399⟩,⟨(R u43 Z2212 43),Z7728,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3323⟩,⟨⟨(R Z591 u16 16),Z5306,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1576,(R Z6992 u70 70),Z1576,Z1576⟩,(R u45 Z2334 45),Z3654⟩,⟨⟨(R u78 Z817 78),Z5711,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1772,(R Z7256 u64 64),Z1772,Z1772⟩,(R u49 Z2688 49),Z4108⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4780 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z6098 u64 64) u70 70),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2054,(R Z7617 u64 64),Z2054,Z2054⟩,(R u107 Z3041 107)⟩,⟨⟨(R u87 Z346 87),Z5016,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1427 26),Z6852,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2237 107),Z7757,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3384⟩,⟨⟨(R u45 Z631 45),Z5377,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1608,(R (R Z7021 u64 64) u70 70),Z1608,Z1608⟩,(R Z2456 u64 64),Z3735⟩,⟨⟨(R Z957 u23 23),(R (R Z5745 u62 62) u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1859,(R (R Z7333 u16 16) u88 88),Z1859,Z1859⟩,(R Z2759 u62 62),Z4300⟩⟩,⟨⟨⟨Z174,(R Z4844 u8 8),Z174,Z174⟩,⟨(R (R Z1302 u81 81) u90 90),Z6412,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2085,(R Z7650 u88 88),Z2085,Z2085⟩,(R u109 Z3143 109)⟩,⟨⟨(R u65 Z449 65),(R (R Z5206 u62 62) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1477,(R (R Z6919 u16 16) u70 70),Z1477,Z1477⟩,⟨(R u107 Z2273 107),Z7791,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3501⟩,⟨⟨(R u78 Z710 78),(R (R Z5452 u62 62) u126 126),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R Z1646 u16 16),(R Z7169 u64 64),(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u49 Z2497 49),Z3829⟩,⟨⟨(R u82 Z1017 82),Z5782,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u109 Z1918 109),(R Z7368 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2818,(R (R Z4548 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4648,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1093 u81 81),Z5828,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1991 u70 70),(R Z7551 u64 64),(R Z1991 u70 70),(R Z1991 u70 70)⟩,(R (R Z2865 u52 52) u64 64)⟩,⟨⟨(R u65 Z232 65),(R Z4885 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1382,Z6548,Z1382,Z1382⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7687 u64 64) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u107 Z551 107),Z5276,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1519,(R (R Z6973 u70 70) u88 88),Z1519,Z1519⟩,(R u109 Z2319 109),Z3595⟩,⟨⟨Z776,Z5672,Z776,Z776⟩,⟨Z1678,(R Z7229 u88 88),Z1678,Z1678⟩,(R u113 Z2617 113),(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4740 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1185 87),(R Z6034 u70 70),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2035,(R Z7587 u64 64),Z2035,Z2035⟩,Z2942⟩,⟨⟨(R u87 Z329 87),Z4944,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1409,(R Z6775 u16 16),Z1409,Z1409⟩,⟨(R u43 Z2222 43),Z7735,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3337⟩,⟨⟨Z602,(R (R Z5325 u62 62) u126 126),Z602,Z602⟩,⟨Z1584,(R Z6998 u70 70),Z1584,Z1584⟩,(R u109 Z2360 109),Z3675⟩,⟨⟨Z821,Z5718,Z821,Z821⟩,⟨(R Z1781 u114 114),(R Z7271 u64 64),(R Z1781 u114 114),(R Z1781 u114 114)⟩,(R u113 Z2713 113),Z4208⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4789 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1216,Z6206,Z1216,Z1216⟩,⟨Z2061,(R Z7632 u64 64),Z2061,Z2061⟩,(R u124 Z3079 124)⟩,⟨⟨Z388,(R (R Z5027 u62 62) u126 126),Z388,Z388⟩,⟨Z1447,(R Z6873 u64 64),Z1447,Z1447⟩,⟨(R u107 Z2241 107),(R Z7768 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3434⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5388 u62 62) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1612 87),(R (R Z7033 u64 64) u70 70),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R (R Z2460 u16 16) u64 64),Z3760⟩,⟨⟨(R u87 Z967 87),Z5753,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u116 Z1869 116),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u116 Z1869 116),(R u116 Z1869 116)⟩,(R (R Z2781 u114 114) u126 126),Z4356⟩⟩,⟨⟨⟨Z179,(R Z4854 u8 8),Z179,Z179⟩,⟨(R u26 Z1308 26),Z6434,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2089,(R Z7654 u88 88),Z2089,Z2089⟩,(R u109 Z3151 109)⟩,⟨⟨(R u26 Z475 26),Z5247,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1493,(R (R Z6926 u16 16) u70 70),Z1493,Z1493⟩,⟨(R u107 Z2277 107),(R Z7796 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3519⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R (R Z5486 u62 62) u126 126),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7179 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2513 113),Z3861⟩,⟨⟨(R u82 Z1029 82),Z5791,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u109 Z1931 109),(R (R Z7376 u16 16) u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u87 Z2822 87),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1099,(R (R Z5841 u62 62) u126 126),Z1099,Z1099⟩,⟨(R Z1995 u70 70),(R Z7568 u88 88),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R u116 Z2872 116)⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R (R Z4896 u8 8) u62 62) u126 126),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1388,Z6586,Z1388,Z1388⟩,⟨Z2176,(R Z7696 u64 64),Z2176,Z2176⟩,(R u124 Z3307 124)⟩,⟨⟨(R u107 Z558 107),Z5281,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1547,(R (R Z6980 u70 70) u88 88),Z1547,Z1547⟩,(R u109 Z2324 109),Z3616⟩,⟨⟨(R u78 Z807 78),(R (R Z5691 u62 62) u126 126),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7237 u64 64) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u124 (R u116 Z2663 116) 124),(R (R (R Z4044 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4746 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1189 87),(R (R Z6056 u70 70) u88 88),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2044,Z7595,Z2044,Z2044⟩,Z2999⟩,⟨⟨Z333,Z4991,Z333,Z333⟩,⟨Z1413,(R Z6822 u88 88),Z1413,Z1413⟩,⟨(R u107 Z2226 107),Z7746,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3353⟩,⟨⟨Z610,Z5363,Z610,Z610⟩,⟨Z1599,(R Z7002 u70 70),Z1599,Z1599⟩,(R u45 (R u43 Z2393 43) 45),Z3688⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5723 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),Z7288,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2720 113),Z4224⟩⟩,⟨⟨⟨Z141,(R Z4794 u8 8),Z141,Z141⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z6262 u16 16),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2077,(R Z7637 u88 88),Z2077,Z2077⟩,(R u124 Z3091 124)⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z5045 u62 62) u126 126),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u124 Z1457 124),(R Z6904 u70 70),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u43 Z2246 43),(R Z7775 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3460⟩,⟨⟨(R u109 Z659 109),(R (R Z5401 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1617,(R Z7059 u16 16),Z1617,Z1617⟩,Z2482,Z3764⟩,⟨⟨(R u87 Z980 87),(R (R Z5759 u62 62) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1876,(R Z7354 u16 16),Z1876,Z1876⟩,(R (R Z2786 u114 114) u126 126),Z4480⟩⟩,⟨⟨⟨Z185,(R (R (R Z4866 u8 8) u62 62) u126 126),Z185,Z185⟩,⟨(R u26 Z1314 26),(R Z6454 u88 88),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2093,(R Z7661 u88 88),Z2093,Z2093⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z498 78),(R (R Z5256 u62 62) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1498,(R (R Z6958 u64 64) u70 70),Z1498,Z1498⟩,⟨(R u45 Z2301 45),(R Z7816 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3547⟩,⟨⟨(R u78 (R Z723 u70 70) 78),Z5502,(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨Z1657,(R (R Z7187 u16 16) u64 64),Z1657,Z1657⟩,(R (R u113 (R Z2521 u81 81) 113) u114 114),Z3880⟩,⟨⟨(R Z1063 u23 23),Z5797,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1950,(R (R Z7387 u16 16) u64 64),Z1950,Z1950⟩,(R u87 Z2829 87),Z4588⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4708,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1109,(R (R Z5855 u62 62) u126 126),Z1109,Z1109⟩,⟨Z2015,(R Z7574 u88 88),Z2015,Z2015⟩,(R u116 Z2883 116)⟩,⟨⟨(R Z272 u14 14),Z4926,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1394,(R Z6672 u64 64),Z1394,Z1394⟩,⟨Z2202,Z7715,Z2202,Z2202⟩,Z3317⟩,⟨⟨(R Z586 u16 16),Z5294,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z6985 u70 70),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,(R u109 Z2328 109),Z3620⟩,⟨⟨Z812,(R (R Z5703 u62 62) u126 126),Z812,Z812⟩,⟨Z1754,Z7248,Z1754,Z1754⟩,(R u116 Z2673 116),Z4088⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4768 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1194 87),(R Z6066 u70 70),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2049,Z7601,Z2049,Z2049⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u87 Z340 87),Z5002,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1418,Z6839,Z1418,Z1418⟩,⟨(R u107 Z2232 107),Z7751,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3375⟩,⟨⟨Z615,Z5368,Z615,Z615⟩,⟨Z1604,(R Z7007 u70 70),Z1604,Z1604⟩,(R u109 (R u107 Z2419 107) 109),Z3713⟩,⟨⟨(R (R u82 (R Z932 u81 81) 82) u114 114),Z5734,(R (R u82 (R Z932 u81 81) 82) u114 114),(R (R u82 (R Z932 u81 81) 82) u114 114)⟩,⟨Z1833,(R (R Z7320 u16 16) u88 88),Z1833,Z1833⟩,Z2734,Z4252⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4808 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1292,(R Z6402 u88 88),Z1292,Z1292⟩,⟨Z2081,(R Z7643 u88 88),Z2081,Z2081⟩,(R u124 (R u116 Z3096 116) 124)⟩,⟨⟨(R u65 Z437 65),(R (R Z5056 u62 62) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1466,(R Z6908 u70 70),Z1466,Z1466⟩,⟨(R u107 Z2269 107),(R Z7781 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3465⟩,⟨⟨(R u78 Z698 78),(R (R Z5410 u62 62) u126 126),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1626,Z7141,Z1626,Z1626⟩,Z2486,Z3816⟩,⟨⟨Z994,(R (R Z5772 u62 62) u126 126),Z994,Z994⟩,⟨(R u116 Z1882 116),(R Z7360 u16 16),(R u116 Z1882 116),(R u116 Z1882 116)⟩,Z2804,Z4520⟩⟩,⟨⟨⟨Z190,(R Z4871 u8 8),Z190,Z190⟩,⟨(R u26 Z1323 26),(R Z6478 u88 88),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2097,(R Z7669 u88 88),Z2097,Z2097⟩,Z3239⟩,⟨⟨Z512,Z5260,Z512,Z512⟩,⟨Z1506,(R Z6962 u70 70),Z1506,Z1506⟩,⟨(R u45 Z2310 45),(R Z7831 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3564⟩,⟨⟨(R Z748 u16 16),Z5654,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1664,Z7216,Z1664,Z1664⟩,Z2575,Z3884⟩,⟨⟨(R u87 Z1070 87),Z5807,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1961,(R (R Z7397 u16 16) u64 64),Z1961,Z1961⟩,Z2834,Z4604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1082 87),Z5819,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1981,Z7535,Z1981,Z1981⟩,Z2856⟩,⟨⟨(R u1 Z200 1),(R Z4879 u8 8),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1360,Z6518,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7683 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3261⟩,⟨⟨(R u107 Z545 107),Z5272,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1516,(R (R Z6970 u64 64) u70 70),Z1516,Z1516⟩,(R u109 Z2315 109),Z3578⟩,⟨⟨Z773,Z5667,Z773,Z773⟩,⟨(R Z1675 u88 88),(R Z7226 u64 64),(R Z1675 u88 88),(R Z1675 u88 88)⟩,(R u116 (R u113 Z2605 113) 116),(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4732 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1128 82),(R (R Z5871 u62 62) u126 126),(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z2025,Z7581,Z2025,Z2025⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4940,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1400,(R (R Z6730 u64 64) u70 70),Z1400,Z1400⟩,⟨(R u43 Z2213 43),(R Z7729 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3324⟩,⟨⟨Z592,(R (R Z5308 u62 62) u126 126),Z592,Z592⟩,⟨Z1578,(R Z6994 u70 70),Z1578,Z1578⟩,(R u109 Z2356 109),Z3656⟩,⟨⟨(R u78 Z818 78),Z5712,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1775,Z7261,Z1775,Z1775⟩,(R u49 Z2694 49),(R (R Z4116 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4782 u8 8) u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z6100 u64 64) u70 70),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2055,(R Z7622 u64 64),Z2055,Z2055⟩,(R u107 Z3042 107)⟩,⟨⟨Z348,(R (R Z5019 u62 62) u126 126),Z348,Z348⟩,⟨Z1430,(R Z6855 u64 64),Z1430,Z1430⟩,⟨(R u107 Z2238 107),(R Z7758 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3388⟩,⟨⟨(R u45 Z633 45),(R (R Z5380 u62 62) u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u87 Z1609 87),(R Z7023 u70 70),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R Z2457 u16 16),Z3756⟩,⟨⟨(R Z958 u23 23),Z5746,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1862 u52 52),(R (R Z7334 u16 16) u88 88),(R Z1862 u52 52),(R Z1862 u52 52)⟩,Z2764,(R (R Z4308 u62 62) u126 126)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4847 u8 8) u62 62) u126 126),Z175,Z175⟩,⟨(R (R Z1304 u81 81) u90 90),Z6414,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2086,(R (R Z7651 u64 64) u88 88),Z2086,Z2086⟩,(R u109 Z3145 109)⟩,⟨⟨Z455,Z5207,Z455,Z455⟩,⟨Z1487,(R (R (R Z6920 u16 16) u70 70) u88 88),Z1487,Z1487⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7792,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3505⟩,⟨⟨(R u78 Z713 78),(R (R Z5462 u62 62) u126 126),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R Z1647 u64 64),(R Z7175 u16 16),(R Z1647 u64 64),(R Z1647 u64 64)⟩,(R u49 Z2505 49),Z3830⟩,⟨⟨(R u82 Z1018 82),(R (R Z5784 u62 62) u126 126),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u109 Z1924 109),(R (R Z7369 u16 16) u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2819,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4656,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R (R Z5830 u62 62) u126 126),Z1095,Z1095⟩,⟨(R Z1992 u70 70),(R Z7556 u64 64),(R Z1992 u70 70),(R Z1992 u70 70)⟩,(R (R Z2866 u52 52) u64 64)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4887 u8 8) u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1383,Z6554,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7689,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u107 Z554 107),Z5277,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1520 26),(R (R Z6975 u70 70) u88 88),(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u109 Z2321 109),Z3613⟩,⟨⟨(R u78 Z804 78),(R (R Z5678 u62 62) u126 126),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7232 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u124 (R u116 Z2659 116) 124),(R Z4036 u8 8)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4741 u8 8),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u87 Z1186 87),(R Z6050 u70 70),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2038,Z7588,Z2038,Z2038⟩,Z2946⟩,⟨⟨Z330,Z4947,Z330,Z330⟩,⟨Z1410,(R (R Z6778 u16 16) u64 64),Z1410,Z1410⟩,⟨(R u43 Z2223 43),Z7737,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3339⟩,⟨⟨Z605,Z5353,Z605,Z605⟩,⟨Z1585,(R Z6999 u70 70),Z1585,Z1585⟩,(R u109 (R u78 Z2362 78) 109),Z3680⟩,⟨⟨Z828,Z5719,Z828,Z828⟩,⟨(R Z1782 u114 114),Z7275,(R Z1782 u114 114),(R Z1782 u114 114)⟩,(R u113 Z2714 113),Z4212⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4790 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1219,Z6218,Z1219,Z1219⟩,⟨Z2063,(R Z7633 u88 88),Z2063,Z2063⟩,(R u124 (R u116 Z3080 116) 124)⟩,⟨⟨Z397,(R (R Z5034 u62 62) u126 126),Z397,Z397⟩,⟨(R u124 Z1448 124),(R Z6880 u64 64),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2242,Z7770,Z2242,Z2242⟩,Z3436⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5393,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1613 87),(R (R Z7035 u64 64) u70 70),(R u87 Z1613 87),(R u87 Z1613 87)⟩,Z2479,Z3761⟩,⟨⟨(R u87 Z968 87),Z5754,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1870,(R Z7343 u16 16),Z1870,Z1870⟩,(R (R Z2782 u114 114) u126 126),(R (R Z4364 u62 62) u126 126)⟩⟩,⟨⟨⟨Z180,(R (R (R Z4857 u8 8) u62 62) u126 126),Z180,Z180⟩,⟨(R u26 Z1310 26),Z6438,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2090,(R Z7656 u88 88),Z2090,Z2090⟩,(R Z3153 u126 126)⟩,⟨⟨(R u78 Z486 78),Z5248,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1494,(R (R Z6928 u16 16) u70 70),Z1494,Z1494⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7805,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3524⟩,⟨⟨(R u78 Z720 78),(R (R Z5492 u62 62) u126 126),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z7181 u16 16),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R u113 Z2515 113),Z3866⟩,⟨⟨(R u116 (R u82 Z1030 82) 116),Z5792,(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨(R u109 Z1936 109),(R Z7377 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u87 Z2823 87),Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4688 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,Z5843,Z1103,Z1103⟩,⟨Z1996,(R Z7569 u88 88),Z1996,Z1996⟩,(R u116 Z2877 116)⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4897 u8 8),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1389,(R Z6598 u64 64),Z1389,Z1389⟩,⟨Z2177,Z7701,Z2177,Z2177⟩,(R u124 Z3308 124)⟩,⟨⟨Z559,(R (R Z5283 u62 62) u126 126),Z559,Z559⟩,⟨(R u78 Z1548 78),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u109 Z2325 109),Z3617⟩,⟨⟨Z809,(R (R Z5696 u62 62) u126 126),Z809,Z809⟩,⟨Z1731,Z7242,Z1731,Z1731⟩,(R u116 Z2664 116),Z4056⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4747 u8 8),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u87 Z1190 87),(R Z6058 u70 70),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2046,(R Z7596 u64 64),Z2046,Z2046⟩,(R u43 Z3011 43)⟩,⟨⟨(R u87 Z334 87),Z4992,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u26 Z1414 26),(R Z6825 u88 88),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2228 107),(R Z7747 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3357⟩,⟨⟨Z612,Z5364,Z612,Z612⟩,⟨(R u87 Z1600 87),(R Z7003 u70 70),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u45 (R u43 Z2394 43) 45),Z3707⟩,⟨⟨(R u82 Z921 82),Z5724,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u107 Z1819 107),(R Z7289 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2725 113),Z4236⟩⟩,⟨⟨⟨Z156,(R Z4795 u8 8),Z156,Z156⟩,⟨Z1254,(R Z6264 u16 16),Z1254,Z1254⟩,⟨Z2078,(R Z7639 u88 88),Z2078,Z2078⟩,(R u124 (R u116 Z3092 116) 124)⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z5049 u62 62) u126 126),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u124 Z1458 124),(R (R Z6905 u70 70) u88 88),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u43 Z2247 43),Z7776,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3462⟩,⟨⟨(R u109 Z660 109),Z5404,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u87 Z1618 87),(R Z7111 u88 88),(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z2483,Z3773⟩,⟨⟨Z982,(R (R Z5766 u62 62) u126 126),Z982,Z982⟩,⟨(R u116 Z1877 116),(R Z7355 u16 16),(R u116 Z1877 116),(R u116 Z1877 116)⟩,Z2787,Z4496⟩⟩,⟨⟨⟨Z186,(R Z4867 u8 8),Z186,Z186⟩,⟨(R u26 Z1317 26),(R Z6456 u88 88),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2094,(R Z7663 u88 88),Z2094,Z2094⟩,(R Z3235 u64 64)⟩,⟨⟨Z500,Z5257,Z500,Z500⟩,⟨Z1499,(R (R Z6959 u70 70) u88 88),Z1499,Z1499⟩,⟨(R u45 Z2307 45),(R Z7817 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3550⟩,⟨⟨Z724,(R (R Z5504 u62 62) u126 126),Z724,Z724⟩,⟨Z1658,Z7213,Z1658,Z1658⟩,(R u49 Z2527 49),Z3881⟩,⟨⟨(R Z1064 u23 23),Z5798,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1955,(R Z7392 u16 16),Z1955,Z1955⟩,Z2830,Z4592⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4713 u62 62) u126 126),Z35,Z35⟩,⟨Z1110,(R (R Z5858 u62 62) u126 126),Z1110,Z1110⟩,⟨Z2017,(R Z7576 u88 88),Z2017,Z2017⟩,(R Z2890 u88 88)⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4927,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1395,Z6694,Z1395,Z1395⟩,⟨Z2203,Z7719,Z2203,Z2203⟩,Z3318⟩,⟨⟨(R Z587 u16 16),(R (R Z5296 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1572,(R Z6988 u70 70),Z1572,Z1572⟩,Z2329,Z3633⟩,⟨⟨(R u78 Z814 78),(R (R Z5707 u62 62) u126 126),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1755,Z7249,Z1755,Z1755⟩,(R u124 (R u116 Z2674 116) 124),Z4092⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4773 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z6068 u70 70),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2050,Z7603,Z2050,Z2050⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u87 Z342 87),Z5007,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1419,Z6846,Z1419,Z1419⟩,⟨(R u107 Z2233 107),Z7752,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3378⟩,⟨⟨Z616,(R (R Z5371 u62 62) u126 126),Z616,Z616⟩,⟨Z1605,(R (R Z7008 u64 64) u70 70),Z1605,Z1605⟩,(R u109 (R u107 Z2420 107) 109),Z3715⟩,⟨⟨(R (R (R u82 (R Z933 u81 81) 82) u90 90) u114 114),(R (R Z5736 u62 62) u126 126),(R (R (R u82 (R Z933 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z933 u81 81) 82) u90 90) u114 114)⟩,⟨Z1837,(R Z7323 u16 16),Z1837,Z1837⟩,Z2750,Z4272⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z4811 u8 8) u62 62) u126 126),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1293,(R Z6404 u88 88),Z1293,Z1293⟩,⟨Z2082,(R Z7645 u88 88),Z2082,Z2082⟩,(R u124 (R u116 Z3098 116) 124)⟩,⟨⟨(R u65 Z440 65),Z5197,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1467,(R Z6913 u70 70),Z1467,Z1467⟩,⟨(R u107 Z2270 107),Z7783,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3467⟩,⟨⟨(R u78 Z700 78),Z5411,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1627,(R Z7144 u64 64),Z1627,Z1627⟩,(R u49 Z2490 49),Z3817⟩,⟨⟨Z995,(R (R Z5777 u62 62) u126 126),Z995,Z995⟩,⟨Z1885,(R (R Z7361 u16 16) u64 64),Z1885,Z1885⟩,(R Z2810 u23 23),Z4524⟩⟩,⟨⟨⟨Z191,(R Z4872 u8 8),Z191,Z191⟩,⟨(R u26 Z1326 26),(R Z6486 u88 88),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2098,(R Z7671 u88 88),Z2098,Z2098⟩,Z3241⟩,⟨⟨(R u43 Z519 43),Z5262,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1507,(R Z6964 u70 70),Z1507,Z1507⟩,⟨(R u45 Z2311 45),(R Z7839 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3569⟩,⟨⟨(R Z749 u16 16),Z5657,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1667,Z7217,Z1667,Z1667⟩,(R u49 Z2588 49),Z3885⟩,⟨⟨(R u87 Z1071 87),(R (R Z5809 u62 62) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1962,(R Z7500 u64 64),Z1962,Z1962⟩,Z2840,Z4608⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24915 ok24915)
