import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s22963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080947483117223960) (lf 57349) (lf 57349)) (node (lf 15906218149) (lf 1008911877701107776) (lf 15906218149) (lf 15906218149)) (node (lf 132506252353743) (lf 1062950678538584106) (lf 132506252353743) (lf 132506252353743)) (lf 135805928259766)) (node (node (lf 7379454317793767399556) (lf 116557896908876) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3422855189) (lf 1044951123436044330) (lf 3422855189) (lf 3422855189)) (node (lf 1007709) (lf 1098992670636671056) (lf 1007709) (lf 1007709)) (lf 3227943)) (node (node (lf 12282159251) (lf 6862945487022662680606) (lf 12282159251) (lf 12282159251)) (node (lf 4228309023) (lf 855785093397463048) (lf 4228309023) (lf 4228309023)) (lf 1892455) (lf 3309933)) (node (node (lf 127005875298439) (lf 7379535393577343860780) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147973) (lf 792723698397610020) (lf 128106595147973) (lf 128106595147973)) (lf 7584211023) (lf 878304192522305566))) (node (node (node (lf 7158066364012550996100) (lf 837761899331797032) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040583339) (lf 1080987063388209228) (lf 16040583339) (lf 16040583339)) (node (lf 1990867) (lf 101166881407024) (lf 1990867) (lf 1990867)) (lf 17248985325)) (node (node (lf 43432789794827) (lf 7379409281792660979736) (lf 43432789794827) (lf 43432789794827)) (node (lf 101717107859607) (lf 116010422599730) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 1062977062656868412) (lf 1843423) (lf 1843423)) (lf 3522871)) (node (node (lf 1288046537603203086) (lf 7379535385880762466334) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 106115691389105) (lf 1153035862943596552) (lf 106115691389105) (lf 106115691389105)) (lf 66528037642281) (lf 3219847)) (node (node (lf 128104447402149) (lf 1080958476085723180) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769480) (lf 1062950678135930916) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 62129722695761) (lf 1008906383028650038))) (node (node (node (lf 2617319431) (lf 1080958478233501740) (lf 2617319431) (lf 2617319431)) (node (lf 1369129474381414440) (lf 14160461844) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 974871) (lf 1153029268558086192) (lf 974871) (lf 974871)) (lf 141303352131776)) (node (node (lf 13892837519) (lf 6863008534118911098904) (lf 13892837519) (lf 13892837519)) (node (lf 105565532897432) (lf 140753059438696) (lf 105565532897432) (lf 105565532897432)) (lf 1925349) (lf 3359055)) (node (node (lf 1843393) (lf 8265096195010743402526) (lf 1843393) (lf 1843393)) (node (lf 1663171) (lf 96761050169364) (lf 1663171) (lf 1663171)) (lf 8855486620552901755048) (lf 100065222352950)) (node (node (lf 6789194545579406164104) (lf 954863182198439990) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 61028331806735) (lf 8560226089090658467876) (lf 61028331806735) (lf 61028331806735)) (lf 132507057856721) (lf 927848738507571264))) (node (node (node (lf 9740061028098481635332) (lf 1080966174814896186) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 132503030833321) (lf 140752454975524) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002143725928598) (lf 8707718984583891894322) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3293455)) (node (node (lf 11879456905) (lf 864774696439644184) (lf 11879456905) (lf 11879456905)) (node (lf 137451504287914) (lf 1153012773199069192) (lf 137451504287914) (lf 137451504287914)) (lf 7047258149) (lf 3408225)) (node (node (lf 8412490009117514285188) (lf 7822284270745919422504) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6912811079) (lf 6272640672762163413028) (lf 6912811079) (lf 6912811079)) (lf 9224444023324234301610) (lf 131952335257712)) (node (node (lf 33538393350187) (lf 8265096210403906191418) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712209) (lf 1044926379994873894) (lf 1712209) (lf 1712209)) (lf 16443662515) (lf 116561319755860)))) (node (node (node (node (lf 1106053) (lf 819742003264143390) (lf 1106053) (lf 1106053)) (node (lf 11879669903) (lf 1080973869248512072) (lf 11879669903) (lf 11879669903)) (node (lf 132505178546321) (lf 936842186350624810) (lf 132505178546321) (lf 132505178546321)) (lf 1693419988264484952)) (node (node (lf 1400971) (lf 954876380364570702) (lf 1400971) (lf 1400971)) (node (lf 7852236837) (lf 140751649718314) (lf 7852236837) (lf 7852236837)) (node (lf 614427) (lf 1099008063799459948) (lf 614427) (lf 614427)) (lf 3195179)) (node (node (lf 6715326495144419672198) (lf 6862963501421172195358) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819325111) (lf 140749837500424) (lf 12819325111) (lf 12819325111)) (lf 7047274535) (lf 3342703)) (node (node (lf 22542605918217) (lf 837764096744439852) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 8560081973902582349860) (lf 128107132035269) (lf 128107132035269)) (lf 16175194347) (lf 927848736225869854))) (node (node (node (lf 4630585349) (lf 927833891879370792) (lf 4630585349) (lf 4630585349)) (node (lf 16040583311) (lf 1080987063925211232) (lf 16040583311) (lf 16040583311)) (node (lf 102762974726248130400632900) (lf 1062950678941237296) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16779215084)) (node (node (lf 1216014782356905994) (lf 711652312061558808) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 135802505322675) (lf 122608297689148) (lf 135802505322675) (lf 135802505322675)) (node (lf 1585320401323098192) (lf 1099008059235991612) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3440961)) (node (node (lf 999903581552427150) (lf 7379562407478526738462) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197744817) (lf 1153018271159943182) (lf 141300197744817) (lf 141300197744817)) (lf 108807751456828358694338600) (lf 3408255)) (node (node (lf 128105521160359) (lf 1008900882584829996) (lf 128105521160359) (lf 128105521160359)) (node (lf 5167996939) (lf 882795691481989156) (lf 5167996939) (lf 5167996939)) (lf 13577312605488510795824) (lf 864793393975787578))) (node (node (node (lf 10134560903) (lf 900819990696493110) (lf 10134560903) (lf 10134560903)) (node (lf 11216124835161333661736) (lf 950356289404665892) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1777863) (lf 8707908134668730171440) (lf 1777863) (lf 1777863)) (lf 3252619)) (node (node (lf 11879456911) (lf 7822239225953552613400) (lf 11879456911) (lf 11879456911)) (node (lf 1531963) (lf 936823494652624904) (lf 1531963) (lf 1531963)) (lf 1925351) (lf 3342673)) (node (node (lf 319523) (lf 1008893186003435550) (lf 319523) (lf 319523)) (node (lf 42336097181701) (lf 97860561813524) (lf 42336097181701) (lf 42336097181701)) (lf 7449976939) (lf 107214867136570)) (node (node (lf 8560118009301034107016) (lf 8855392018564662329398) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12322920481182758518798) (lf 1153049058962374692) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 132507057660081) (lf 105564055994432))) (node (node (node (lf 9740205152083657170948) (lf 927847086018904128) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8855301943827363070096) (lf 1044957720237375526) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6510288969) (lf 107764488110140) (lf 6510288969) (lf 6510288969)) (lf 3490073)) (node (node (lf 115460667523219) (lf 8855301930079440338968) (lf 115460667523219) (lf 115460667523219)) (node (lf 4094124077) (lf 7674611221371986198536) (lf 4094124077) (lf 4094124077)) (lf 7852564517) (lf 3514795)) (node (node (lf 10846928731713944436742) (lf 900812292504485928) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13490512007) (lf 8707610890496253411364) (lf 13490512007) (lf 13490512007)) (lf 110016382146554406048989228) (lf 13087408248)) (node (node (lf 59927477723179) (lf 1008908579166224442) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750412361) (lf 8560226090190170095654) (lf 53331750412361) (lf 53331750412361)) (lf 8121131123) (lf 131954482544752)))) (node (node (node (node (lf 1597573) (lf 86871082893342) (lf 1597573) (lf 1597573)) (node (lf 16040468647) (lf 927851482454802504) (lf 16040468647) (lf 16040468647)) (node (lf 1080987069898670224) (lf 140748897353770) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1007675)) (node (node (lf 13624500363) (lf 1008922874427998292) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 122607358148656) (lf 1499191) (lf 1499191)) (node (lf 2056415) (lf 936856480001851452) (lf 2056415) (lf 2056415)) (lf 3178801)) (node (node (lf 101715094462601) (lf 8264916051025648255006) (lf 101715094462601) (lf 101715094462601)) (node (lf 864796144299327646) (lf 1062924286098374664) (lf 864796144299327646) (lf 864796144299327646)) (lf 15638257863) (lf 3252619)) (node (node (lf 57727112241161) (lf 7822284272944942678060) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668971721) (lf 828760198977306660) (lf 128107668971721) (lf 128107668971721)) (lf 1080995317913796814) (lf 1080971123556745246))) (node (node (node (lf 1122437) (lf 92368641392680) (lf 1122437) (lf 1122437)) (node (lf 1071961176731369614) (lf 1004399483054063624) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 118761551708356) (lf 936845484885508144) (lf 118761551708356) (lf 118761551708356)) (lf 210014909153390)) (node (node (lf 9731956871) (lf 756688305382555672) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651826838) (lf 129757338239036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556769360) (lf 1153029269497610302) (lf 193520556769360) (lf 193520556769360)) (lf 3195205)) (node (node (lf 1843359) (lf 900806791993557022) (lf 1843359) (lf 1843359)) (node (lf 17248559289) (lf 801730896981164052) (lf 17248559289) (lf 17248559289)) (lf 132506789404841) (lf 3539327)) (node (node (lf 128104984289445) (lf 7822257256844736544822) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928820162629) (lf 1098968476816998436) (lf 59928820162629) (lf 59928820162629)) (lf 132507192107185) (lf 954870335869190202))) (node (node (node (lf 11208351879) (lf 1080963975791640630) (lf 11208351879) (lf 11208351879)) (node (lf 16174686381) (lf 116009483075620) (lf 16174686381) (lf 16174686381)) (node (lf 2023635) (lf 1153052358302613552) (lf 2023635) (lf 2023635)) (lf 3178761)) (node (node (lf 14026940559) (lf 7084387477402337886232) (lf 14026940559) (lf 14026940559)) (node (lf 34638576115755) (lf 738665109706276872) (lf 34638576115755) (lf 34638576115755)) (lf 1990891) (lf 3359063)) (node (node (lf 1400995) (lf 7084324435803647606824) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 129754720993300) (lf 117111478853765) (lf 117111478853765)) (lf 16040960235) (lf 10939924556)) (node (node (lf 12550774955) (lf 7379562422871689527354) (lf 12550774955) (lf 12550774955)) (node (lf 131405666967695) (lf 1153052357497307172) (lf 131405666967695) (lf 131405666967695)) (lf 141303419117745) (lf 1008916280780783688))) (node (node (node (lf 110511187435657) (lf 105562780926016) (lf 110511187435657) (lf 110511187435657)) (node (lf 102816619585683) (lf 950357389318963242) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973286937) (lf 17181376572) (lf 5973286937) (lf 5973286937)) (lf 3522847)) (node (node (lf 2080579607) (lf 954846689524023320) (lf 2080579607) (lf 2080579607)) (node (lf 35738356244511) (lf 792708305234821128) (lf 35738356244511) (lf 35738356244511)) (lf 15638241477) (lf 3309923)) (node (node (lf 10847144912192639614982) (lf 8855392010868080934952) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 765702100633337892) (lf 40136939708425) (lf 40136939708425)) (lf 132507057873069) (lf 89620398833688)) (node (node (lf 59927477723173) (lf 900825486644019264) (lf 59927477723173) (lf 59927477723173)) (node (lf 62127843418185) (lf 7010555475006696325162) (lf 62127843418185) (lf 62127843418185)) (lf 134706416615636) (lf 819738704729260056)))) (node (node (node (node (lf 1335435) (lf 1080950781652107294) (lf 1335435) (lf 1335435)) (node (lf 12819194023) (lf 1008919572671742028) (lf 12819194023) (lf 12819194023)) (node (lf 696403) (lf 8707908131370195288106) (lf 696403) (lf 696403)) (lf 16846315707)) (node (node (lf 1417361) (lf 123154966970464) (lf 1417361) (lf 1417361)) (node (lf 101717107957911) (lf 1062965522348212272) (lf 101717107957911) (lf 101717107957911)) (node (lf 137453853360330) (lf 1044949469739221052) (lf 137453853360330) (lf 137453853360330)) (lf 3391797)) (node (node (lf 2080595987) (lf 7822239229252087496734) (lf 2080595987) (lf 2080595987)) (node (lf 175926223028284) (lf 8707745983091911983112) (lf 175926223028284) (lf 175926223028284)) (lf 15503777959) (lf 3449251)) (node (node (lf 57727649128457) (lf 900814488574951468) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769540) (lf 101166076100644) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129856946225) (lf 107213658980392))) (node (node (node (lf 1613957) (lf 94567664287788) (lf 1613957) (lf 1613957)) (node (lf 35737416605737) (lf 140752454795278) (lf 35737416605737) (lf 35737416605737)) (node (lf 974937) (lf 140749300006960) (lf 974937) (lf 974937)) (lf 17248952545)) (node (node (lf 10671480971) (lf 7084324427007554584600) (lf 10671480971) (lf 10671480971)) (node (lf 101717107875993) (lf 950373883335802942) (lf 101717107875993) (lf 101717107875993)) (node (lf 876645) (lf 1153051260133146692) (lf 876645) (lf 876645)) (lf 3342663)) (node (node (lf 1581209) (lf 8855337962174994251806) (lf 1581209) (lf 1581209)) (node (lf 565315) (lf 140748494503956) (lf 565315) (lf 565315)) (lf 128108474212521) (lf 107212585435160)) (node (node (lf 101716705222793) (lf 864791189114060854) (lf 101716705222793) (lf 101716705222793)) (node (lf 12249124504285802504266) (lf 7674728330355460833316) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 141303419363537) (lf 107214866939962))) (node (node (node (lf 7305658333200028598407) (lf 102264245682234) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953460881) (lf 1044957720103157796) (lf 12953460881) (lf 12953460881)) (node (lf 1826967) (lf 140749837844530) (lf 1826967) (lf 1826967)) (lf 3326217)) (node (node (lf 14026940553) (lf 8264979098121896673304) (lf 14026940553) (lf 14026940553)) (node (lf 138001260109995) (lf 8707601867903835865096) (lf 138001260109995) (lf 138001260109995)) (lf 1876069) (lf 3539287)) (node (node (lf 88255274378863047984037892) (lf 774711502937882664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 129749620326420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16846282987) (lf 116559172468820)) (node (node (lf 15772115115) (lf 8265006138411358617658) (lf 15772115115) (lf 15772115115)) (node (lf 8191291231262545068174) (lf 101166210318374) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9445818464107209818288) (lf 954876383787122766))) (node (node (node (lf 7379382255801213173892) (lf 1008916277358231624) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1089973376418857106) (lf 950363986388828202) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14564368537) (lf 1098982775032021054) (lf 14564368537) (lf 14564368537)) (lf 3309861)) (node (node (lf 10268893331) (lf 954846691940007960) (lf 10268893331) (lf 10268893331)) (node (lf 4362592287) (lf 8707655911099364409352) (lf 4362592287) (lf 4362592287)) (lf 15906676901) (lf 3309929)) (node (node (lf 100616656707719) (lf 1080956277599633448) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 8707628904894762926116) (lf 57729259970569) (lf 57729259970569)) (lf 16175177901) (lf 1008913529116033048)) (node (node (lf 15906218155) (lf 105561169952832) (lf 15906218155) (lf 15906218155)) (node (lf 12396716473473078755400) (lf 801734196187250730) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 8121147447) (lf 83572548010008))))) (node (node (node (node (node (lf 90117) (lf 83572548370456) (lf 90117) (lf 90117)) (node (lf 1062946280693907620) (lf 1080969471739166784) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178595473) (lf 140749837778986) (lf 132505178595473) (lf 132505178595473)) (lf 1693419988264583272)) (node (node (lf 1138699) (lf 123154966773836) (lf 1138699) (lf 1138699)) (node (lf 7852154917) (lf 1062965521945559082) (lf 7852154917) (lf 7852154917)) (node (lf 761883) (lf 140751448506448) (lf 761883) (lf 761883)) (lf 3309863)) (node (node (lf 10671546503) (lf 7084306415907579953182) (lf 10671546503) (lf 10671546503)) (node (lf 106115691405495) (lf 936849886690279432) (lf 106115691405495) (lf 106115691405495)) (lf 7449944167) (lf 3342701)) (node (node (lf 8486322021408760414342) (lf 7600896322462261133356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035271) (lf 7010555471708161441828) (lf 128107132035271) (lf 128107132035271)) (lf 7449960527) (lf 864780749256523806))) (node (node (node (lf 1089541) (lf 864783497096069160) (lf 1089541) (lf 1089541)) (node (lf 16040419471) (lf 8855446074954330406990) (lf 16040419471) (lf 16040419471)) (node (lf 1728659) (lf 855785096081817648) (lf 1728659) (lf 1728659)) (lf 140754267570412)) (node (node (lf 43432789794823) (lf 7822131139562495524888) (lf 43432789794823) (lf 43432789794823)) (node (lf 135802102669479) (lf 122608298688574) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827023) (lf 1071984262045827132) (lf 1827023) (lf 1827023)) (lf 3359035)) (node (node (lf 1288063580369010710) (lf 7822257243650597011486) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 12953575609) (lf 8707908112678497615880) (lf 12953575609) (lf 12953575609)) (lf 66527500509225) (lf 3416479)) (node (node (lf 101716705222823) (lf 8855364991469339918380) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560262142083443753096) (lf 1098979475154960420) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 62129722695729) (lf 1008913531129298998))) (node (node (node (lf 4764803079) (lf 94567664648236) (lf 4764803079) (lf 4764803079)) (node (lf 11216124835161333661736) (lf 1004393987374891044) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12618104419557378146326) (lf 8560226095687728234544) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3187075)) (node (node (lf 7600770206283894702214) (lf 7084369463003828371480) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101717040758936) (lf 140753462091886) (lf 101717040758936) (lf 101717040758936)) (lf 1990885) (lf 3440975)) (node (node (lf 15100747921) (lf 8855392005370522796062) (lf 15100747921) (lf 15100747921)) (node (lf 1613893) (lf 1062946276330831892) (lf 1613893) (lf 1613893)) (lf 1049465172316979368) (lf 102264245534755)) (node (node (lf 8560118009301034123428) (lf 1008906378532192310) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12322920481182758551622) (lf 8707800041680603316260) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 132507057856689) (lf 1008911880586788928))) (node (node (node (lf 9740205152082650513412) (lf 102264246042682) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 132504104607917) (lf 950352991003951142) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510288981) (lf 1153025970157371442) (lf 6510288981) (lf 6510288981)) (lf 3375385)) (node (node (lf 14026940553) (lf 7600923333064909127704) (lf 14026940553) (lf 14026940553)) (node (lf 1126004372998078634) (lf 828755799051681800) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 7315693637) (lf 3440993)) (node (node (lf 1026913085091496068) (lf 8265006128515753967656) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98531217785703672605851654) (lf 828753601907441700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1941613) (lf 131954482741360)) (node (node (lf 59926672416811) (lf 8855392020763685584954) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523156041) (lf 1062940778772791334) (lf 44535523156041) (lf 44535523156041)) (lf 16577880243) (lf 1080987068958376032)))) (node (node (node (node (lf 1138821) (lf 837756401773658142) (lf 1138821) (lf 1138821)) (node (lf 16040468651) (lf 109959216463944) (lf 16040468651) (lf 16040468651)) (node (lf 1080987069898670280) (lf 1044928579018129450) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1693419988130267224)) (node (node (lf 1663115) (lf 1008919575893114958) (lf 1663115) (lf 1663115)) (node (lf 7852236821) (lf 140752455024682) (lf 7852236821) (lf 7852236821)) (node (lf 1007643) (lf 140753327554668) (lf 1007643) (lf 1007643)) (lf 3244331)) (node (node (lf 1253401) (lf 7084324430306089467934) (lf 1253401) (lf 1253401)) (node (lf 105015911309471) (lf 882780298319200264) (lf 105015911309471) (lf 105015911309471)) (lf 7449927719) (lf 3408241)) (node (node (lf 57727112241189) (lf 7379562415175108132908) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 8707655926492527198244) (lf 114912455598217) (lf 114912455598217)) (lf 132507192058063) (lf 954870333990141982))) (node (node (node (lf 2483200005) (lf 954855489643642920) (lf 2483200005) (lf 2483200005)) (node (lf 855780697633505422) (lf 1004392885984198664) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 102762089264516544363790356) (lf 140749837828144) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17181868268)) (node (node (lf 1216014782356905990) (lf 6346436649659320827928) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7010591510958326464662) (lf 116012436029500) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401323098192) (lf 140753326932028) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3506497)) (node (node (lf 1302681) (lf 864777994974527518) (lf 1302681) (lf 1302681)) (node (lf 17248559295) (lf 1062927584633257998) (lf 17248559295) (lf 17248559295)) (lf 108807751488355205487591464) (lf 3441023)) (node (node (lf 128104447402121) (lf 1080958476622889004) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772278987) (lf 936838887815741476) (lf 15772278987) (lf 15772278987)) (lf 132507192107241) (lf 878307492936286266))) (node (node (node (lf 11208302727) (lf 100065222426678) (lf 11208302727) (lf 11208302727)) (node (lf 11879686313) (lf 1004399484933111844) (lf 11879686313) (lf 11879686313)) (node (lf 2023641) (lf 1153049059767681072) (lf 2023641) (lf 2023641)) (lf 3293443)) (node (node (lf 14026940559) (lf 8264961083723387158552) (lf 14026940559) (lf 14026940559)) (node (lf 34638710399027) (lf 6272631650169745866760) (lf 34638710399027) (lf 34638710399027)) (lf 1990887) (lf 3391829)) (node (node (lf 352291) (lf 1080950780041494558) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 1098976173398310932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315742763) (lf 105564056191040)) (node (node (lf 10994520700901422022666) (lf 954863184614424630) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12322920480632667160590) (lf 8781713118765142343716) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 141303419314385) (lf 107215269593152))) (node (node (node (lf 110511187370119) (lf 954868683783176256) (lf 110511187370119) (lf 110511187370119)) (node (lf 1466419) (lf 140752454991910) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 114361557975100) (lf 8120967257) (lf 8120967257)) (lf 3359007)) (node (node (lf 1677893651) (lf 864774699392434200) (lf 1677893651) (lf 1677893651)) (node (lf 4362575917) (lf 8560054936911655288840) (lf 4362575917) (lf 4362575917)) (lf 6778560549) (lf 3539297)) (node (node (lf 10847144912192706764834) (lf 1008898681950797864) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15503843527) (lf 1153012775078117412) (lf 15503843527) (lf 15503843527)) (lf 13429720636300764741676) (lf 878288798956634136)) (node (node (lf 33538393350181) (lf 900825483691229248) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843434569) (lf 1153051258119880742) (lf 62127843434569) (lf 62127843434569)) (lf 8121131093) (lf 711652313672171544)))) (node (node (node (node (lf 1138823) (lf 927828394321231902) (lf 1138823) (lf 1138823)) (node (lf 12819243151) (lf 8855446071655795523656) (lf 12819243151) (lf 12819243151)) (node (lf 8855446076609906933904) (lf 8707718980185845383210) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2056435)) (node (node (lf 1187979) (lf 1080980468466057300) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578646) (lf 950373882396278832) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728715) (lf 1044942872669356092) (lf 1728715) (lf 1728715)) (lf 3211569)) (node (node (lf 12416393353) (lf 774706005379743774) (lf 12416393353) (lf 12416393353)) (node (lf 1581121) (lf 1071931485487333384) (lf 1581121) (lf 1581121)) (lf 15638257831) (lf 3375481)) (node (node (lf 26940786647049) (lf 8265006130714777223212) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311039013001) (lf 801730897652367396) (lf 119311039013001) (lf 119311039013001)) (lf 1974385) (lf 89620801847326))) (node (node (node (lf 11074084997) (lf 837764098355052588) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176731336846) (lf 1044957718224109576) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 134154915848402) (lf 1044931877553012784) (lf 134154915848402) (lf 134154915848402)) (lf 210014909153342)) (node (node (lf 113809185431687) (lf 7822176175558769311768) (lf 113809185431687) (lf 113809185431687)) (node (lf 9076653868811560468630) (lf 17180549180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821457) (lf 1153051259730493502) (lf 17248821457) (lf 17248821457)) (lf 3227973)) (node (node (lf 15100797073) (lf 7600959365160463040542) (lf 15100797073) (lf 15100797073)) (node (lf 17248559281) (lf 101166075904020) (lf 17248559281) (lf 17248559281)) (lf 128108608430249) (lf 13087211555)) (node (node (lf 101716168319113) (lf 8264979114614571089974) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114947140) (lf 140748494700580) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 141303419363561) (lf 1008908582051905594))) (node (node (node (lf 13355835527) (lf 100065222787126) (lf 13355835527) (lf 13355835527)) (node (lf 12953460905) (lf 122606552842276) (lf 12953460905) (lf 12953460905)) (node (lf 1728663) (lf 101167015624754) (lf 1728663) (lf 1728663)) (lf 3211529)) (node (node (lf 114910844559503) (lf 7379535382582227583000) (lf 114910844559503) (lf 114910844559503)) (node (lf 94905178124558541550665754) (lf 7231862342004387381256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1925283) (lf 3408215)) (node (node (lf 1466531) (lf 774711499985092648) (lf 1466531) (lf 1466531)) (node (lf 1026937276696404162) (lf 134152767569940) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16846266603) (lf 9664299075)) (node (node (lf 15772000427) (lf 864793388137316410) (lf 15772000427) (lf 15772000427)) (node (lf 113813078204559) (lf 1153055656032239652) (lf 113813078204559) (lf 113813078204559)) (lf 9445818464107210014928) (lf 109964249989192))) (node (node (node (lf 110512261177481) (lf 109960827076680) (lf 110512261177481) (lf 110512261177481)) (node (lf 133603213631667) (lf 116010826154026) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901657) (lf 936853188446388286) (lf 8120901657) (lf 8120901657)) (lf 3178789)) (node (node (lf 1677910023) (lf 1008889885857775640) (lf 1677910023) (lf 1677910023)) (node (lf 4362592315) (lf 7231916385199915925512) (lf 4362592315) (lf 4362592315)) (lf 15638241445) (lf 3178857)) (node (node (lf 12282306727) (lf 954855488033030184) (lf 12282306727) (lf 12282306727)) (node (lf 57729259986953) (lf 7010528450110397169700) (lf 57729259986953) (lf 57729259986953)) (lf 15906726061) (lf 927848735823216664)) (node (node (lf 11879686315) (lf 954868679756578880) (lf 11879686315) (lf 11879686315)) (node (lf 62128917192781) (lf 8707655929791062081578) (lf 62128917192781) (lf 62128917192781)) (lf 2023543) (lf 837753103238774808)))) (node (node (node (node (lf 1597579) (lf 86871083253790) (lf 1597579) (lf 1597579)) (node (lf 11476983951) (lf 1080977167783411788) (lf 11476983951) (lf 11476983951)) (node (lf 680003) (lf 9003074050948594499626) (lf 680003) (lf 680003)) (lf 16846250171)) (node (node (lf 1417349) (lf 131951059992688) (lf 1417349) (lf 1417349)) (node (lf 135802102669491) (lf 1062972119417978928) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321749) (lf 1062963868517138492) (lf 6510321749) (lf 6510321749)) (lf 3359031)) (node (node (lf 2080595979) (lf 8264961087021922041886) (lf 2080595979) (lf 2080595979)) (node (lf 1441187619047702576) (lf 8560226073697495678984) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 9076870068535266164902) (lf 3506553)) (node (node (lf 97318121824421) (lf 8855337969871575646252) (lf 97318121824421) (lf 97318121824421)) (node (lf 7969930299079227113608) (lf 855785095276511268) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129856913489) (lf 864785690750451747))) (node (node (node (lf 13221798021) (lf 927836090902626348) (lf 13221798021) (lf 13221798021)) (node (lf 62125695672361) (lf 116009482878996) (lf 62125695672361) (lf 62125695672361)) (node (lf 729111) (lf 7674728336952530599984) (lf 729111) (lf 729111)) (lf 17248952513)) (node (node (lf 13892706443) (lf 774702703892070424) (lf 13892706443) (lf 13892706443)) (node (lf 106115288604825) (lf 1004417078864248894) (lf 106115288604825) (lf 106115288604825)) (node (lf 876647) (lf 8707908152260916215888) (lf 876647) (lf 876647)) (lf 3424585)) (node (node (lf 1843353) (lf 900806794946347038) (lf 1843353) (lf 1843353)) (node (lf 581699) (lf 792726996127137812) (lf 581699) (lf 581699)) (lf 132506789159081) (lf 86871082819614)) (node (node (lf 128105521225897) (lf 7822284278442500816950) (lf 128105521225897) (lf 128105521225897)) (node (lf 12249124504285601153092) (lf 8560172045895129923620) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 141303419363505) (lf 105564055633984))) (node (node (node (lf 1122313) (lf 927843787484020794) (lf 1122313) (lf 1122313)) (node (lf 16174817457) (lf 1062965521542905892) (lf 16174817457) (lf 16174817457)) (node (lf 2023623) (lf 1062947375842558002) (lf 2023623) (lf 2023623)) (lf 3162383)) (node (node (lf 1450129) (lf 8855274908481676066840) (lf 1450129) (lf 1450129)) (node (lf 104466155454634) (lf 1153011673687425032) (lf 104466155454634) (lf 104466155454634)) (lf 7315726437) (lf 3490139)) (node (node (lf 125905692598437) (lf 7084387486198430908456) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276495052932) (lf 134148203708436) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040943819) (lf 116561319952468)) (node (node (lf 8633913990596238000266) (lf 8855301948771138011194) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125297806) (lf 1044936279760633894) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9445818464106941382832) (lf 1008919579315667022))) (node (node (node (lf 7379454313395251101828) (lf 1080973871396290632) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4094058533) (lf 950367284923760682) (lf 4094058533) (lf 4094058533)) (node (lf 15101272265) (lf 140750240546878) (lf 15101272265) (lf 15101272265)) (lf 3326245)) (node (node (lf 10268893319) (lf 8855446045267516456984) (lf 10268893319) (lf 10268893319)) (node (lf 34638576148511) (lf 1153018270757289992) (lf 34638576148511) (lf 34638576148511)) (lf 16443547845) (lf 3342697)) (node (node (lf 127005875314855) (lf 6863008545114027376684) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874249) (lf 9002776810074652622884) (lf 57729796874249) (lf 57729796874249)) (lf 15906676909) (lf 89620399194136)) (node (node (lf 11879686309) (lf 8265069192104676802624) (lf 11879686309) (lf 11879686309)) (node (lf 123709085573321) (lf 8707664936990316838954) (lf 123709085573321) (lf 123709085573321)) (lf 974963) (lf 927825095786348568))))) (node (node (node (node (node (lf 90119) (lf 756691608480841758) (lf 90119) (lf 90119)) (node (lf 11879669927) (lf 927851479636213832) (lf 11879669927) (lf 11879669927)) (node (lf 132506252353737) (lf 855777391849996330) (lf 132506252353737) (lf 132506252353737)) (lf 1693419988264583256)) (node (node (lf 2885804043) (lf 131951059927116) (lf 2885804043) (lf 2885804043)) (node (lf 7852154901) (lf 1071972721200316458) (lf 7852154901) (lf 7852154901)) (node (lf 679963) (lf 1062977067757174888) (lf 679963) (lf 679963)) (lf 3326247)) (node (node (lf 12282224791) (lf 7379454321087469649950) (lf 12282224791) (lf 12282224791)) (node (lf 12953575611) (lf 1044936277747367944) (lf 12953575611) (lf 12953575611)) (lf 7986815079) (lf 3162479)) (node (node (lf 1384489) (lf 7822257251347178405932) (lf 1384489) (lf 1384489)) (node (lf 114912455614601) (lf 7231916400593078714404) (lf 114912455614601) (lf 114912455614601)) (lf 7449927759) (lf 878307491057238046))) (node (node (node (lf 1409359877) (lf 900812294115098664) (lf 1409359877) (lf 1409359877)) (node (lf 16040583335) (lf 8855446078252865290324) (lf 16040583335) (lf 16040583335)) (node (lf 1744981) (lf 936849889374634032) (lf 1744981) (lf 1744981)) (lf 17181917428)) (node (node (lf 1215988393071165446) (lf 8264852997332330070040) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 105015642841255) (lf 114361557999696) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826975) (lf 140753058463804) (lf 1826975) (lf 1826975)) (lf 3350935)) (node (node (lf 1288063580369010702) (lf 8264979101420431556638) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 141300197744825) (lf 1153051256106614792) (lf 141300197744825) (lf 141300197744825)) (lf 108807751488355205487820840) (lf 3359103)) (node (node (lf 97318121824393) (lf 8265096202707324796972) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663051) (lf 140749837729828) (lf 1663051) (lf 1663051)) (lf 62129722499121) (lf 100066497855542))) (node (node (node (lf 2617368583) (lf 837769595913191478) (lf 2617368583) (lf 2617368583)) (node (lf 1369155862660481064) (lf 950352990869733412) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1777875) (lf 8707800048277673082928) (lf 1777875) (lf 1777875)) (lf 3219847)) (node (node (lf 9731956873) (lf 7379517368183718068248) (lf 9731956873) (lf 9731956873)) (node (lf 864792845495894168) (lf 639585917903945736) (lf 864792845495894168) (lf 864792845495894168)) (lf 1876163) (lf 3457359)) (node (node (lf 1008911880251703440) (lf 954849990474891294) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 46734412161093) (lf 140749299908628) (lf 46734412161093) (lf 46734412161093)) (lf 1080992019110232232) (lf 102265521307706)) (node (node (lf 8560081976655523119240) (lf 100063611813942) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12322785372643846045710) (lf 1153035864822644772) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 141303419347153) (lf 1008913531800387648))) (node (node (node (lf 79791760605869319544422404) (lf 900825488254632000) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 132504104607913) (lf 1004399485067329574) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120901717) (lf 1153055656971763762) (lf 8120901717) (lf 8120901717)) (lf 3408153)) (node (node (lf 114910844559497) (lf 7822284261949826400280) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362575931) (lf 765686707470549000) (lf 4362575931) (lf 4362575931)) (lf 7315693605) (lf 3473761)) (node (node (lf 1026915284114751620) (lf 900812289551695912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893181639) (lf 747687702123823140) (lf 13893181639) (lf 13893181639)) (lf 62129722466349) (lf 10939924600)) (node (node (lf 33538124898341) (lf 954865383637680186) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412365) (lf 140748628918310) (lf 53331750412365) (lf 53331750412365)) (lf 16846315699) (lf 123156242038880)))) (node (node (node (node (lf 1204357) (lf 864777999537930270) (lf 1204357) (lf 1204357)) (node (lf 12819243175) (lf 8265069196502723313736) (lf 12819243175) (lf 12819243175)) (node (lf 1008921229322158224) (lf 1062942977796046890) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2056315)) (node (node (lf 11476787339) (lf 1080977169931173966) (lf 11476787339) (lf 11476787339)) (node (lf 7852040213) (lf 122607895969840) (lf 7852040213) (lf 7852040213)) (node (lf 12765696388744587329562) (lf 1062953972912341052) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 3309867)) (node (node (lf 1261056275853262868) (lf 774706002426953758) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12819325087) (lf 936823494652952584) (lf 12819325087) (lf 12819325087)) (lf 16040927463) (lf 3482023)) (node (node (lf 26940786663433) (lf 864785691555921964) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906181) (lf 9002803831672416895012) (lf 128107668906181) (lf 128107668906181)) (lf 16175194343) (lf 1008895937332641822))) (node (node (node (lf 4630683653) (lf 1008898685172187176) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176731369638) (lf 1004393985495842824) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 102762974726248130400632852) (lf 855780690384879664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8255365231)) (node (node (lf 9731956875) (lf 7084306412609045069848) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925158) (lf 122609505796156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556802136) (lf 140753461166140) (lf 193520556802136) (lf 193520556802136)) (lf 3522881)) (node (node (lf 1302673) (lf 8265006123018195828766) (lf 1302673) (lf 1302673)) (node (lf 12953526449) (lf 140747018305550) (lf 12953526449) (lf 12953526449)) (lf 108807751488355205353373736) (lf 3473791)) (node (node (lf 101716705222821) (lf 7084387493895012302902) (lf 101716705222821) (lf 101716705222821)) (node (lf 13893197963) (lf 1044925280483246116) (lf 13893197963) (lf 13893197963)) (lf 141303419363565) (lf 107214866579514))) (node (node (node (lf 13355786375) (lf 954863186225037366) (lf 13355786375) (lf 13355786375)) (node (lf 12953460909) (lf 950357388916310052) (lf 12953460909) (lf 12953460909)) (node (lf 1777815) (lf 9003074054247129382960) (lf 1777815) (lf 1777815)) (lf 3326211)) (node (node (lf 9731956873) (lf 8855256894083166552088) (lf 9731956873) (lf 9731956873)) (node (lf 34638710399019) (lf 6493992579054663139336) (lf 34638710399019) (lf 34638710399019)) (lf 1892547) (lf 3424597)) (node (node (lf 1351843) (lf 6715389554328785485864) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 140749434142740) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449960491) (lf 105562780491840)) (node (node (lf 10994736881380184383522) (lf 8855446061760190873654) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 131405666967755) (lf 9003074047650059616292) (lf 131405666967755) (lf 131405666967755)) (lf 141303419314353) (lf 109964249628744))) (node (node (node (lf 110512261111943) (lf 1008911879311720512) (lf 110512261111943) (lf 110512261111943)) (node (lf 3959873587) (lf 950356289807319082) (lf 3959873587) (lf 3959873587)) (node (lf 6510288921) (lf 129754720993340) (lf 6510288921) (lf 6510288921)) (lf 3440927)) (node (node (lf 1677893637) (lf 7822320290746845429784) (lf 1677893637) (lf 1677893637)) (node (lf 1564735) (lf 8707628889501600137224) (lf 1564735) (lf 1564735)) (lf 15906709733) (lf 3162467)) (node (node (lf 10847144904496058220550) (lf 1080956277062467624) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893165191) (lf 6494019616045590200356) (lf 13893165191) (lf 13893165191)) (lf 13429734148748914294828) (lf 837759151089598488)) (node (node (lf 59926672416805) (lf 7600959383852160712768) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192783) (lf 828759099868315690) (lf 62128917192783) (lf 62128917192783)) (lf 16443662549) (lf 756688309945958424)))) (node (node (node (node (lf 1204359) (lf 954849992085504030) (lf 1204359) (lf 1204359)) (node (lf 16040583345) (lf 1008916275747618888) (lf 16040583345) (lf 16040583345)) (node (lf 1080987069898621072) (lf 8560172049193664806954) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2056427)) (node (node (lf 1417355) (lf 116557897203796) (lf 1417355) (lf 1417355)) (node (lf 105015777091763) (lf 1004417077924724784) (lf 105015777091763) (lf 105015777091763)) (node (lf 2056403) (lf 1062957271447273532) (lf 2056403) (lf 2056403)) (lf 3244337)) (node (node (lf 119309428007049) (lf 6863008537417445982238) (lf 119309428007049) (lf 119309428007049)) (node (lf 35738356260913) (lf 140746615652360) (lf 35738356260913) (lf 35738356260913)) (lf 16040911015) (lf 3408249)) (node (node (lf 57727649128485) (lf 8855301941074556616748) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035209) (lf 9002812838871671652388) (lf 128107132035209) (lf 128107132035209)) (lf 62129856946281) (lf 107212987891742))) (node (node (node (lf 13221568645) (lf 864785696119324716) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176328683662) (lf 140752454746120) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 134154714497220) (lf 1062946276330930224) (lf 134154714497220) (lf 134154714497220)) (lf 210014909087806)) (node (node (lf 10671497359) (lf 6715389545532692463640) (lf 10671497359) (lf 10671497359)) (node (lf 106115288719529) (lf 17181597756) (lf 106115288719529) (lf 106115288719529)) (node (lf 1153045214564909264) (lf 8707800059272789360708) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3293509)) (node (node (lf 15101075615) (lf 7822320294045380313118) (lf 15101075615) (lf 15101075615)) (node (lf 1153027620231119024) (lf 90163980304404) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 132506789388489) (lf 89620399390744)) (node (node (lf 128105521160357) (lf 8855274924974350483510) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249052440094493458500) (lf 8707718976887310499876) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 132507192074449) (lf 1008913531397734458))) (node (node (node (lf 11208417415) (lf 864793392700719162) (lf 11208417415) (lf 11208417415)) (node (lf 11879653521) (lf 950373881590972452) (lf 11879653521) (lf 11879653521)) (node (lf 1827015) (lf 882806693980307506) (lf 1827015) (lf 1827015)) (lf 3227913)) (node (node (lf 1187977) (lf 837753098675372056) (lf 1187977) (lf 1187977)) (node (lf 105015911276715) (lf 7674584199774221926408) (lf 105015911276715) (lf 105015911276715)) (lf 1990851) (lf 3424599)) (node (node (lf 1351717) (lf 7822194198753371848744) (lf 1351717) (lf 1351717)) (node (lf 954873085387358340) (lf 17181376532) (lf 954873085387358340) (lf 954873085387358340)) (lf 15906726091) (lf 13087408204)) (node (node (lf 129205167038635) (lf 7600923351756606799930) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405532717199) (lf 828759099599880230) (lf 131405532717199) (lf 131405532717199)) (lf 9445818464107210014896) (lf 123158389325900))) (node (node (node (lf 110512261243017) (lf 927851484065415240) (lf 110512261243017) (lf 110512261243017)) (node (lf 1089973376620322978) (lf 116009885728810) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15101272277) (lf 1062953978012991550) (lf 15101272277) (lf 15101272277)) (lf 3195173)) (node (node (lf 3691192343) (lf 8265096191712208519192) (lf 3691192343) (lf 3691192343)) (node (lf 35738356211743) (lf 7674638242969750470664) (lf 35738356211743) (lf 35738356211743)) (lf 16443613413) (lf 3211625)) (node (node (lf 11342766215) (lf 8855446054063609479208) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874309) (lf 7674611236765148987428) (lf 57729796874309) (lf 57729796874309)) (lf 16175177957) (lf 954870333587488792)) (node (node (lf 11611234469) (lf 1008911876090331200) (lf 11611234469) (lf 11611234469)) (node (lf 62128917192777) (lf 9002803834970951778346) (lf 62128917192777) (lf 62128917192777)) (lf 8121147507) (lf 864774701003046936)))) (node (node (node (node (lf 1335443) (lf 774711504548495400) (lf 1335443) (lf 1335443)) (node (lf 16040419495) (lf 1008922871206674508) (lf 16040419495) (lf 16040419495)) (node (lf 1745107) (lf 1153051258388316202) (lf 1745107) (lf 1745107)) (lf 17249034485)) (node (node (lf 94567664795780) (lf 6346391613663047041048) (lf 94567664795780) (lf 94567664795780)) (node (lf 105015777091751) (lf 140751649767472) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321741) (lf 1071971067906097212) (lf 6510321741) (lf 6510321741)) (lf 3424567)) (node (node (lf 3959676955) (lf 819742001653530654) (lf 3959676955) (lf 3959676955)) (node (lf 175926223028272) (lf 8707800026287440527368) (lf 175926223028272) (lf 175926223028272)) (lf 1908841) (lf 3539321)) (node (node (lf 101716168335525) (lf 954857684640301100) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560226109437932765320) (lf 936849888569327652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129856913457) (lf 864785690951942188))) (node (node (node (lf 1006706695) (lf 954857688666898476) (lf 1006706695) (lf 1006706695)) (node (lf 62126769446957) (lf 116009885581332) (lf 62126769446957) (lf 62126769446957)) (node (lf 974919) (lf 8560172052492199690288) (lf 974919) (lf 974919)) (lf 17248821441)) (node (node (lf 10671480967) (lf 8264916047727113371672) (lf 10671480967) (lf 10671480967)) (node (lf 864792845495894168) (lf 140752455237700) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 106994141370981130044981282) (lf 1153051262549065832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391821)) (node (node (lf 1581201) (lf 954849988058906654) (lf 1581201) (lf 1581201)) (node (lf 1614019) (lf 93462515236884) (lf 1614019) (lf 1614019)) (lf 1080992019110461640) (lf 107212988088350)) (node (node (lf 128104984289417) (lf 8265006136212335362102) (lf 128104984289417) (lf 128104984289417)) (node (lf 12249124504285802504260) (lf 8707745998485074772004) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 132507191877809) (lf 107215269232704))) (node (node (node (lf 40133852209159) (lf 954865385248292922) (lf 40133852209159) (lf 40133852209159)) (node (lf 16174686353) (lf 1062972118612672548) (lf 16174686353) (lf 16174686353)) (node (lf 1630359) (lf 1098976173398392882) (lf 1630359) (lf 1630359)) (lf 3211535)) (node (node (lf 1712273) (lf 837753101628162072) (lf 1712273) (lf 1712273)) (node (lf 137451705688242) (lf 747672308961034248) (lf 137451705688242) (lf 137451705688242)) (lf 7852597349) (lf 3318163)) (node (node (lf 774711505958748292) (lf 7379562412976084877352) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1630279) (lf 17180360724) (lf 1630279) (lf 1630279)) (lf 16040943787) (lf 123154966773827)) (node (node (lf 1417261) (lf 900822188109135930) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125265038) (lf 1062950678270148646) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9445818463007429755056) (lf 113262784872526))) (node (node (node (lf 7379454317793297612932) (lf 109960827437128) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4094058517) (lf 950373881993625642) (lf 4094058517) (lf 4094058517)) (node (lf 14564270233) (lf 1044949475108126800) (lf 14564270233) (lf 14564270233)) (lf 3162407)) (node (node (lf 12282175639) (lf 1008889887468552216) (lf 12282175639) (lf 12282175639)) (node (lf 4228341815) (lf 7674647250169005228040) (lf 4228341815) (lf 4228341815)) (lf 16443547813) (lf 3178861)) (node (node (lf 12282290311) (lf 8264961094718503436332) (lf 12282290311) (lf 12282290311)) (node (lf 99135754527527676485877828) (lf 1153014974101405732) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1080994218402152620) (lf 107212585238552)) (node (node (lf 130304007577765) (lf 8265096213702441074752) (lf 130304007577765) (lf 130304007577765)) (node (lf 132505178595529) (lf 101166478753834) (lf 132505178595529) (lf 132505178595529)) (lf 974903) (lf 954846693550620696))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 774706006990356510) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819243179) (lf 1008916274136842312) (lf 12819243179) (lf 12819243179)) (node (lf 123709085524113) (lf 882798990016872490) (lf 123709085524113) (lf 123709085524113)) (lf 13872496543863466164312)) (node (node (lf 1171595) (lf 9664659532) (lf 1171595) (lf 1171595)) (node (lf 4093943829) (lf 1098994318964588586) (lf 4093943829) (lf 4093943829)) (node (lf 1007691) (lf 140753059119208) (lf 1007691) (lf 1007691)) (lf 3162411)) (node (node (lf 12282159239) (lf 8264898036627138740254) (lf 12282159239) (lf 12282159239)) (node (lf 12953575607) (lf 1062950676256882696) (lf 12953575607) (lf 12953575607)) (lf 7047274567) (lf 3244399)) (node (node (lf 26940786663461) (lf 8264979109117012951084) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147913) (lf 7674638258362913259556) (lf 128106595147913) (lf 128106595147913)) (lf 13503521126143666995278) (lf 107212987531294))) (node (node (node (lf 2483101701) (lf 92368641032232) (lf 2483101701) (lf 2483101701)) (node (lf 16040386703) (lf 1008922872817385556) (lf 16040386703) (lf 16040386703)) (node (lf 64327135043605) (lf 1044936280431722544) (lf 64327135043605) (lf 64327135043605)) (lf 17181917420)) (node (node (lf 1216014781350232070) (lf 8855148807692109463576) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 105015642841239) (lf 116011227922492) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 1071986461069115452) (lf 1843297) (lf 1843297)) (lf 3375425)) (node (node (lf 1288063580368977934) (lf 837756400163045406) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953575601) (lf 1153011674090078222) (lf 12953575601) (lf 12953575601)) (lf 108807456308923179341512744) (lf 3383707)) (node (node (lf 101716168335497) (lf 954857687056285740) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302231115) (lf 855774093315112996) (lf 5302231115) (lf 5302231115)) (lf 62129454063665) (lf 107214598504502))) (node (node (node (lf 9597689991) (lf 864791193677463606) (lf 9597689991) (lf 9597689991)) (node (lf 1369155863667154984) (lf 1004396186398179364) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1827033) (lf 1153035865627951152) (lf 1827033) (lf 1827033)) (lf 3227907)) (node (node (lf 1187983) (lf 819738700165857304) (lf 1187983) (lf 1187983)) (node (lf 105565532782744) (lf 74770817384456) (lf 105565532782744) (lf 105565532782744)) (lf 1876131) (lf 3293521)) (node (node (lf 303139) (lf 8855446048566051340318) (lf 303139) (lf 303139)) (node (lf 55530505183301) (lf 101167015542804) (lf 55530505183301) (lf 55530505183301)) (lf 1080992018976014504) (lf 102264245608506)) (node (node (lf 8560118009301034123400) (lf 8265096208204882935862) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12322920481182758551566) (lf 8707908128071660404772) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 141303419347121) (lf 1080971125838446656))) (node (node (node (lf 9740205152083657170950) (lf 105562780565568) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 132503030800529) (lf 122607895887910) (lf 132503030800529) (lf 132503030800529)) (node (lf 5973385241) (lf 104465953177660) (lf 5973385241) (lf 5973385241)) (lf 3424537)) (node (node (lf 12013723795) (lf 8265006119719660945432) (lf 12013723795) (lf 12013723795)) (node (lf 35738222026797) (lf 7231889363602151653384) (lf 35738222026797) (lf 35738222026797)) (lf 7852564549) (lf 3490145)) (node (node (lf 1368103) (lf 8855337967672552390696) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 7674593222366639472676) (lf 15503794375) (lf 15503794375)) (lf 13429734148749317144620) (lf 9664659523)) (node (node (lf 59926403964965) (lf 8855446063959214129210) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434573) (lf 7674728331454972461094) (lf 62127843434573) (lf 62127843434573)) (lf 2007157) (lf 123158389522528)))) (node (node (node (node (lf 1335429) (lf 900806796556959774) (lf 1335429) (lf 1335429)) (node (lf 11879637135) (lf 8855365006862502707272) (lf 11879637135) (lf 11879637135)) (node (lf 1080978823360086160) (lf 1098971775351881770) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1007731)) (node (node (lf 13624270987) (lf 113259362320462) (lf 13624270987) (lf 13624270987)) (node (lf 1387172460931465236) (lf 116010288382000) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1827019) (lf 140750239547452) (lf 1827019) (lf 1827019)) (lf 3326251)) (node (node (lf 1261056275853262856) (lf 7822194193255813709854) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12819292319) (lf 1044909887320457224) (lf 12819292319) (lf 12819292319)) (lf 16577798375) (lf 3391859)) (node (node (lf 57727649128487) (lf 7600923344060025405484) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 1153018272636338212) (lf 128106595131529) (lf 128106595131529)) (lf 16175194319) (lf 1008913529518686238))) (node (node (node (lf 4630814725) (lf 1080956279210246184) (lf 4630814725) (lf 4630814725)) (node (lf 1071953479747289230) (lf 950352988990685192) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1098997070630109380) (lf 882802288551755824) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 7986864191)) (node (node (lf 113809185431691) (lf 7379454317788934766616) (lf 113809185431691) (lf 113809185431691)) (node (lf 9076626847213796245654) (lf 129756532932668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556802128) (lf 140753863868476) (lf 193520556802128) (lf 193520556802128)) (lf 3547567)) (node (node (lf 1581215) (lf 8855301933377975222302) (lf 1581215) (lf 1581215)) (node (lf 141300197695665) (lf 1153051256509267982) (lf 141300197695665) (lf 141300197695665)) (lf 132506789404873) (lf 3506559)) (node (node (lf 97318121808009) (lf 837769591349788726) (lf 97318121808009) (lf 97318121808009)) (node (lf 1053955576127045770) (lf 1062939679261163556) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 132507192107217) (lf 927848738104918074))) (node (node (node (lf 10134610055) (lf 1008906381753581622) (lf 10134610055) (lf 10134610055)) (node (lf 11879686289) (lf 122607895871524) (lf 11879686289) (lf 11879686289)) (node (lf 1728711) (lf 1153051258790969392) (lf 1728711) (lf 1728711)) (lf 3350935)) (node (node (lf 114908697059465) (lf 819738703118647320) (lf 114908697059465) (lf 114908697059465)) (node (lf 33539064487979) (lf 828752500516749320) (lf 33539064487979) (lf 33539064487979)) (lf 1892515) (lf 3473749)) (node (node (lf 1368227) (lf 6862963506918730334248) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 12348522516) (lf 125908377215173) (lf 125908377215173)) (lf 7181262891) (lf 107215269789760)) (node (node (lf 10994736873683535806474) (lf 1008906380142968886) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912858300559) (lf 1153051257985663012) (lf 114912858300559) (lf 114912858300559)) (lf 132506789224625) (lf 1008916274136809507))) (node (node (node (lf 92919001391241) (lf 1080969473349779520) (lf 92919001391241) (lf 92919001391241)) (node (lf 7717969971) (lf 1004399485335765034) (lf 7717969971) (lf 7717969971)) (node (lf 8120901705) (lf 134152767569980) (lf 8120901705) (lf 8120901705)) (lf 3490079)) (node (node (lf 5704458261) (lf 900803496411463704) (lf 5704458261) (lf 5704458261)) (node (lf 35738356244535) (lf 828759097586614280) (lf 35738356244535) (lf 35738356244535)) (lf 16443580645) (lf 3195235)) (node (node (lf 88859811120682653817520134) (lf 8855364989270316662824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 828755800930730020) (lf 1646665) (lf 1646665)) (lf 16175177963) (lf 878307490654584856)) (node (node (lf 59927477755949) (lf 8265042170506912530496) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750395977) (lf 792726996932493354) (lf 53331750395977) (lf 53331750395977)) (lf 16443547861) (lf 774702708455473176)))) (node (node (node (node (lf 1204363) (lf 1008893187614048286) (lf 1204363) (lf 1204363)) (node (lf 16040468623) (lf 1080973869785677896) (lf 16040468623) (lf 16040468623)) (node (lf 1728595) (lf 8707800044979138199594) (lf 1728595) (lf 1728595)) (lf 2056379)) (node (node (lf 1187973) (lf 1080987065535823968) (lf 1187973) (lf 1187973)) (node (lf 101717107957927) (lf 1044957720908464176) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056395) (lf 140750642249788) (lf 2056395) (lf 2056395)) (lf 3309873)) (node (node (lf 972878684850667656) (lf 7084369466302363254814) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1441187619047702576) (lf 7674701293364533772296) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16577781927) (lf 3424633)) (node (node (lf 57727112224777) (lf 864785694508711980) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 1153019372147982372) (lf 128107668906121) (lf 128107668906121)) (lf 62129856946257) (lf 878296496611885096))) (node (node (node (lf 1351813) (lf 900814493138354220) (lf 1351813) (lf 1351813)) (node (lf 1450033) (lf 950352989393338382) (lf 1450033) (lf 1450033)) (node (lf 729159) (lf 1098975073886765104) (lf 729159) (lf 729159)) (lf 210014640652350)) (node (node (lf 13892722831) (lf 6862963498122637312024) (lf 13892722831) (lf 13892722831)) (node (lf 106115288719513) (lf 17181696060) (lf 106115288719513) (lf 106115288719513)) (node (lf 843877) (lf 8707908145663846449220) (lf 843877) (lf 843877)) (lf 3342661)) (node (node (lf 1253521) (lf 8265042151815214858270) (lf 1253521) (lf 1253521)) (node (lf 1597507) (lf 1098968476816801812) (lf 1597507) (lf 1597507)) (lf 132506789388457) (lf 83572547936280)) (node (node (lf 128104447385737) (lf 837769594302578742) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124497688531386436) (lf 1153025969217847332) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 132507192074417) (lf 102265521111098))) (node (node (node (lf 13356032135) (lf 900822189719748666) (lf 13356032135) (lf 13356032135)) (node (lf 16174686377) (lf 1004417077119418404) (lf 16174686377) (lf 16174686377)) (node (lf 2023647) (lf 1098979476094484530) (lf 2023647) (lf 2023647)) (lf 3293449)) (node (node (lf 11879456905) (lf 7822257240352062128152) (lf 11879456905) (lf 11879456905)) (node (lf 138001528610987) (lf 8560027915313891016712) (lf 138001528610987) (lf 138001528610987)) (lf 8929278100447367282850) (lf 3490135)) (node (node (lf 3020234789) (lf 8264916056523206393896) (lf 3020234789) (lf 3020234789)) (node (lf 1026930679425286276) (lf 104457765879828) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15906726059) (lf 113259361976387)) (node (node (lf 12550758539) (lf 7822284280641524072506) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297862) (lf 1153018272770555942) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8892402629997261095088) (lf 13087211596))) (node (node (node (lf 6198790635083801870468) (lf 954873081829687368) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1089971177395601554) (lf 122606955495466) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14564368585) (lf 1071961177267748926) (lf 14564368585) (lf 14564368585)) (lf 3227941)) (node (node (lf 3691241495) (lf 8855392002071987912728) (lf 3691241495) (lf 3691241495)) (node (lf 4362592311) (lf 8560081958509419560968) (lf 4362592311) (lf 4362592311)) (lf 15906676933) (lf 3228009)) (node (node (lf 15503532199) (lf 1008898683561574440) (lf 15503532199) (lf 15503532199)) (node (lf 44535120437257) (lf 8560054952304818077732) (lf 44535120437257) (lf 44535120437257)) (lf 132507057823917) (lf 1008895936929988632)) (node (node (lf 130303739125925) (lf 1080969471202000960) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396716473473078771784) (lf 1153018273038991402) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 991351) (lf 900803498022076440)))) (node (node (node (node (lf 1597587) (lf 819747500822282280) (lf 1597587) (lf 1597587)) (node (lf 12819193999) (lf 116556286296140) (lf 12819193999) (lf 12819193999)) (node (lf 1728707) (lf 801737494722134064) (lf 1728707) (lf 1728707)) (lf 16846332141)) (node (node (lf 1171471) (lf 6862900447727854010392) (lf 1171471) (lf 1171471)) (node (lf 135802505339063) (lf 140752455073840) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241820749) (lf 140751447654460) (lf 6241820749) (lf 6241820749)) (lf 3506487)) (node (node (lf 1302559) (lf 7084387480700872769566) (lf 1302559) (lf 1302559)) (node (lf 175926223011888) (lf 9002947931467330224136) (lf 175926223011888) (lf 175926223011888)) (lf 66528037642313) (lf 3187075)) (node (node (lf 92919941079177) (lf 1008900880974053420) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262138234951729288) (lf 1044936279626416164) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129856716849) (lf 878307492667850806))) (node (node (node (lf 1543577607) (lf 1008900884195442732) (lf 1543577607) (lf 1543577607)) (node (lf 62126769446953) (lf 116010422517780) (lf 62126769446953) (lf 62126769446953)) (node (lf 581655) (lf 8707746005082144538672) (lf 581655) (lf 581655)) (lf 141303419248833)) (node (node (lf 13892706439) (lf 774702706844860440) (lf 13892706439) (lf 13892706439)) (node (lf 105565532897448) (lf 140752455336016) (lf 105565532897448) (lf 105565532897448)) (lf 1892581) (lf 3457357)) (node (node (lf 1843345) (lf 1080950779504328734) (lf 1843345) (lf 1843345)) (node (lf 1630403) (lf 1062942977795899412) (lf 1630403) (lf 1630403)) (lf 1080992019110461608) (lf 107213659177000)) (node (node (lf 128105521160329) (lf 900819989085880374) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695823) (lf 1153029267752779812) (lf 1695823) (lf 1695823)) (lf 141303419347177) (lf 927847087293972544))) (node (node (node (lf 40134926082057) (lf 1008908580776837178) (lf 40134926082057) (lf 40134926082057)) (node (lf 106114751766697) (lf 140751649669156) (lf 106114751766697) (lf 106114751766697)) (node (lf 2023575) (lf 140749434224690) (lf 2023575) (lf 2023575)) (lf 3244303)) (node (node (lf 14027202705) (lf 7379562404179991855128) (lf 14027202705) (lf 14027202705)) (node (lf 137451705688234) (lf 7674593206973476683784) (lf 137451705688234) (lf 137451705688234)) (lf 7047258181) (lf 3375457)) (node (node (lf 1026915284316102818) (lf 864783492532666408) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5302198343) (lf 140750239547412) (lf 5302198343) (lf 5302198343)) (lf 15772246187) (lf 123158389719136)) (node (node (lf 26941055131685) (lf 1008908577555447866) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092016033906830) (lf 936839987327369254) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 111830139851395719213236274) (lf 1080980471888609364))) (node (node (node (lf 7379454317793767399558) (lf 113259361976396) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7852236851) (lf 1004417077522071594) (lf 7852236851) (lf 7852236851)) (node (lf 761931) (lf 1062963873617641552) (lf 761931) (lf 761931)) (lf 3211559)) (node (node (lf 10671546515) (lf 6346436652957855711262) (lf 10671546515) (lf 10671546515)) (node (lf 4228341791) (lf 101164197052424) (lf 4228341791) (lf 4228341791)) (lf 15369543845) (lf 3244397)) (node (node (lf 15503646887) (lf 819749698234925100) (lf 15503646887) (lf 15503646887)) (node (lf 99135164195684672269221896) (lf 828759099465662500) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1957999) (lf 837759151492251678)) (node (node (lf 15906250925) (lf 8855446067257749012544) (lf 15906250925) (lf 15906250925)) (node (lf 114912858284177) (lf 855785095679164458) (lf 114912858284177) (lf 114912858284177)) (lf 16577781943) (lf 1008889889079164952))))))
set_option maxRecDepth 524288 in
private def p22963 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x157c0488dd111fe03c433587271b5f1c4c3318dae9ba3041409480c1075d373e20e82df026e075c23c8431007202726e6c46b198e17ac6a94dc985da25644a885f71b92253c3088dcb9b8a18ca6e4c309129919ae33587250246371e2458632855b04346a3860485570aac22f82ac99bf337c0914dc58e4a1c9c6e1c6a719a937062fb82f31ac136fe0918d4d063936f62fb86110c6536ee29687149b7317ac3024d1d883a34726dbc03101391a6e393869a929b253440ec13d103936ae0868dab0cc536d63198db39ada1c4a368c7270da2110a4a6c94d12a704fc40e494d929a36b447f895105ea255c4a987270cd61c94662848b1ad5254e4ac846b0dbe12b424e89529b631b9c37186e90e321c6c3338daf999a0a2c0864dad825a20726d5c7270cd61c946628da98916359a6d3c41d08f210ca6d2c5e70c091abe38b849d0e321aba202c4a1080a11ec25a46af8dc612b2356c6af0d591b1638686c49b47021c04e4da18b020f0a668c5f919a1367e6b784ac9b3b09ac1494d9b88de366628f86089b2b185c6ca4d97884212626cac30905ba0b7c1398d649b27144c2a04d9188060f72311c56f0c2a188a66eccdd198935d635386ab0e4e1ba433586e71aea048a338cd6301e21bac09186af0ce1363e1448b969b1b0a4c34ec7190d39362e3718d898e32199a66eccdd1acd353e6a781229b0f185c3124d858d4e1aac39386e90cd61b9c0918d83890612b26c0c27f0e4e1a6c1494d5f85ee357c6b54d4b9a961c926bfc46d023a338c0914d7d883a10ca6bdc41d085d35e637486e699c7338c0864d7781e2356a040c287168901fe03f8009010135d621d84ac9ae712b436f87270cd61c946aa46cb88ce106436546a18d5e1a826b8c3190dce1ba43554d6f8dbe35b639387249ad717f417b86329ad31b7c6634d678bfa0c043194d6583b2135a6b1c46d095935863198d5f8e4a1c9c35383189abb0d941d04d5788ce106424d8d569ab70bc408e81229aaf03bc6ab46cd8e321b326acc41908c6355e2168cf3198d1b2e216810d0ccb1b2c39186649aab33bc091466f8dd219ba6a9c6051aa31b9c374871a9a9f0c646a6c66b1a971c9c3534159805e05626a4c477086119f603185198cfa1c7c32845178a32145c2304ae9829e14645744d478e3619a637486689a8b13bc29f4d4389da15f26a0c557011207e40ed4d3f8a9a34f604281ce9a77054c2f082769a73054c2f282768d6b1b7435a4d379a6619ca69ac1f303b51bf62ca86fc9a170da40104d018672109c1a64b1f8a92159a58bc1651a012c0e23b846095fb13b429f4ae980ae060a56fc6950def1c4437b4ac98d16192468347038e221bfa37ec5490a061bf20b1c14d02c51bf62b384bd0dfa1c7c376416389e6058a340c14d02c5014e029846086b70cf41ad416b89fa057e0a6815e82cb1c0c56f816b0592053468584fd02ca003468c86808e072b7c0b5814d03ea2ba43818afd16062c3416482cd162e0a5413a85e115922c7a381c1f515d22b7c0b582cf161915b62b6864f8c9e1c0a699c71f0cf92b7e0a48adf1a660674581415d829a07740ae416b82d634ce66d8d0b9a162c7a687c14d007613fc0b14d0d829a057601b815c9a172c34564c28b1591336e0a684fd006e058a590c50d0a7d190e33e86430dfa159a0b5c16b0d032bf4564827d16191926324868082d705ac5644af58a960732344c5530aaa1262121c2430c8b19f438f86908303135c010818109ae00842ff8107056105ae0b58ae903ea3434694416b82d60a443228d0b0d0f053427e85e102ca003413b46459a1e2bd40ee8b03036a2c6c3228b1d0a96136c2d181cd0d0e190c37e8cda8c8b2c341458b1f0c422c820b5c1851a660774581819d036a2b7c58d850902d619fc3228689039a152c1008b1c9a672c0c0c28d0f15ea05340ce81b515be2c6c284816b0cfe1914344803702ca13e458e854b03c60732698c67f1a5f1c843444d2d89fa34a60a68d289a5705340b24d29806e0592693c33d007613fc1ab4d25829205aa691c14d09e6057a690c71f0d0d343e0fd814d1a1d347e22682b09a3b11dc2194d1b8e221aca68cc5e104f1345e0a6815c9a2b053401d84ff02c1344e37f86778e2219da688c55f0122076a687cac9160606b40af8d0d89fa342e58f828b16193426343871f0df9341e0a5804502d93416393866a9a0717842f84d0195aa2c341438ac899ff340467f83f107c62232680ccff10f60f9c43a4cff90fe22141f58872958f0a241468ac699fb0104284816c99f7200c2f587fc99f3024424c4cf789ae162c2be45478bee182418e87170e321aa22a2c547097e1512673c4a319cd321667b85a70b4a321267bcc270b4230a267ac5590b210e8e30d861909ad0e761d184490739156e0a684ff02c915662ad8559093133ce370852d8e461b2a295c52d096e14aa678c3a7076933be220863299db185c675c1d105bd33a625083fb19cf0d941ee4ce58c2e18a2671c66b0e4e198a670c11d0c22049466fc63319bb19bc374872e99b7152c2b34cd98a0615342c34cd781fe04a229ec4ef0a793356172831899a715cc2bd84d699a309b41494ccf86720fd41f9834a999b11cc3024ccb85ea3312664c59b0b2e3282663c463093612b2662c0f70245330e23684b0895311b42544cc18116126265fc14702b1) (q (ReplayFast.packedGroup 6 0x263c45c846d073a0d0c6c584771322263424e84ad0dc214b438f49958bce18a24aaccf30851242e4c9895500b9191e24d8646891b123439740ff81fe00823cec4311afa1e6e27d83568e3336ec21446ff8c220bec66f46d7874e0f12325c4e1197d191e25586e10a5a1c8a303c64b0dad0f0e278835686c30e9c1d98595078509260b9823280bb22e44cb8473025a04fc485899301e233dc3718d89021e22e44cb813f1326092467b8361132204b448580f108e61e743cd86df0dc21b8c68286c10d4a3624086802501d6181c4ca84090806262c4c7898d00ba0d7c1d3849d09120f0c05086470dfe33c41dc8347163d181e239837315ea262a1b9c6bd1a6a38241a185e708690d8645c899708e604fc4c9849b09561b8c6c48dfa8493092445c812d121603c409f8993132e11cc5f3810e84930d8438c813f132622e44cb8473173a12c42f38aa5117204b448580f1027e265c2398ded030a1b7c37186bd1b1204340128ce10b26099c61282490d2a19542fb86070da2010c1b9806299c319046414b9d917204b448580f1027e264c4cb847317ce32040868435051a156c5ce4361917204b448580f1027e264c4cb847319c20d840874ce19172265c2398be79b12372a1b0c719027e264c1608deb06c119966a884b086c333f42f382911172016c670898b00ba04fc4c9899708e637b40c284ab0dc61af435d8e09132a099c69e8d590cca30ec5f382490d2a1924702816f06c20df26acc98b0686356428e8607087a0df2704c51f0c1533f6670813f132610d46f58cfc9b971b8c2584d918dbe12c267ec3431316016c45c813f1326265c2398ded09561b8c35e86bb1a6a265469e8d590a3a33f26acc2671a4e071269ec1731bd934d635d86bd0a3e33f61be843d0c1133de23984b099c304fc4c988b9132e11cc57ac47708651c9e1d383c28e3322e409f8993132e11cc4c8849b09561b8429687190e4717ac21647198e322642332c3790c1502d605a894e88571994215472189e20d4a38fc0ef08551c6607788b88e2f00d4218404d820e01342304711820200821a7c41d069d1c3e2a88cf6885f0474217470d893635622adc0370ab51c2617f8ce08e070a2c38147058472372a37dc4a31b21056627581588de3054469a46ef829234f2376c19119f91ba60a58af482d305240b4416d829205b20b8c14902e1073e0a581ce8397052c0e541cd829607321a5c33906950d3619c834c885b10642164429883210a2246c6e909191ae637486b88c8f1c4432346558e22195236ac7210da91ac639086b08ceb1c8433a46bf8e1a1afa369c7190da51af638c87168bbf1c8c2ef46a58e461af234cc7230d311a8e39386a286c71a941b146dd8d4a1c2236dc6a50df51b2635286c88d6f1a9435b46c78dba1b1a330c6dd0cc1195e36e8656897b1c7c25e46d98e3e1c1232dc71f0cb5177e38785de897b1bb425e46d78de212f236ac6ef0979123636d848c88871b6422146d38daa110a35cc6d708851936369844286c71ae41b140078c9a001a323c647000d381e2fb881c9c0b14240b7c14902dd380e00b82789a9317e46664d3f883a352268cc14b1a7d2b560a98d1886a70cf41a94359867a0d62074c42301d105860a681608307053c0c144b5894212d221ac41d086910c620e8430875f0d041d74355867a0d521abc33d06ad0f6625183d883b705440ed43db89460f6a1ebc4a307ad0f7625183dc87bf128c1ef416582ca2b5213cc15304f109de0a9827684eb054c13a494f8616253a6a0c1511a8134460a88d1099af129466b495592aa26526f6cdff1bd9380607885f71a8d37fe09f88349bfb04141878129894a04a26fdc12d121637e60788df781de04326fac36708c1122609084890789362e1b283ff074112a6236810f1b1612a26bfc0f11afd37ce6d986049be305fc28d4def806201da6f6cded1bde22e43cb898b132e17dc6a380f1121604b441a4def88ee37a66f489909bdb22e44c989971bd2264423684329bd712744c64de9932e17dc6e689929bcf132c29f4957883a17bc4ab44338bee107421985e7131a1abe35786049bab03bc6ea4de58bee37326e9c09300411c0e1468b988dcf0e1c23046b38e061aca333cd630dce1b8c37487190e36199c239805f0a46374a6a3c47300be148c0878d470c11378e07881229a97352c18e4de18a4618226efc6a70635377630a861309ad1aee38c86ba9bb715d46ed4dd39ba6043a6edc56f09ad37063088dc09b6b36d430447258e4e1c943194dd99aa218226ebc61105fa17f43194d739ae610ec21c8cde885f11ac30882ff1ae510ae20c842a869f10bc1a7857c9b5b36b418f4dd58bd61b2a6e9c4410c1125561f9898c8cd70be42fb80f108e62554335464b800e1b743254dd181e204326e7c30119891b0639386c09b9708fc4204dc98c7210126d6c10d1b121aa26adc6eb1a9b1ab418f495985ee0c624abc34f085d255639386a70e26198c18e86090332043a4a9c2f101e20c646a68d5a855b11cc156479792a61e5a4a8cdbb0c09207630882ff023a337a3cbc81d0f2d253e2528105025125362f38d8691ff18ec12d8334915717b426b479792b225442fb8797129e18441798dca8f2f37244ab89510f2e0be46d688fe8f2f25642fb846b129a1e5c30b82df1b9a255420e8dcf11560b1c6338aa30932) (ReplayFast.packedGroup 6 0x3a3e1f383eb140d3a361f683f51409283e1f283ef141d3a2e2c5836b07ad35c623483e909551bf626d86fc98ff35c42564c7d806a13c41c78356984b31fc61285a318f907de2ab84f903ee15f2744c1f70c0118c62fb86309d0f2e7c582818917b539ee0078019013939b60ee809c9cd313dc27d862a985b0dd45044bf188d60fcc7284bcd8b562bf25c1cbf1170607946164b8d893a3762161c2bb05852dee5bd8bcd03c62e326a8cd510c11376623585211bb212b2731c1af1a2d180627c815e8a1f143c3004e5f90020fcc3fc4e5b873206fc1cd4e5988d612b2720c53b1c81393624e84aa9c8f086c0e24e2d881a374e2ee83d10ba9373e01d84309b6703dc2fc846b060239346d8ce2d0959366606e8c468ccb11ac1fa86651b3136a672f86e09b4b14c42c685da9aff11cc0864ce38932075c0ec83ae99a3334c3134cc58a6205dc28d46318c0a36cc31843ad875a00825abc3dd08ba04a2513c555075d279623b83a09397147430449b1807210c24a2c4ed038902b605680b10041248e01b8e5a9233156c0e248f98a4e1b6c33d48358c2238e217dcd3702d90aee15d82fb1bca20d247ac4d10be123260398e7a85770ad417d82bb0282232441a47319bae1cc472348c9825e38642fb8e731192369447a48c98e261c6c6828d6d1af212b424188f9119226c467e891891f3375c6e7892291eb386419888a98c4a184c13a8bd3006e398a331cdb109590bee15d82b50cc623e44e580f51c3204bc4f2894504da0bea331ce190cc51b2e04b8dd28cc720d40a082bb056a198c46788dd04da04bc73488a905f70bec6d4866d0d3a17f4149466381de198c0978d7e8cc704bc07a80ef0936118c19186cb021a198c47a8e6d0d362d5c13f8292906b050415d82b5106a273c47e8a2701de119c09789491c3233144f44bf98d6e0d2a4f0cbf91283077c60f483582820aec15a8835119604bc4528ce31c32236241ac14105760ad44f08e19106a04bc4a0483581de39cc72c810d0cc61a6c097891b124a20d46684e5981ea04bc48d49e18576050473982b5023e03c470c89e10bd603bc365810d0906198c6828e591bc527864e38ce313c1386619183310c2e38626a9cd5309593a1629380631d07195c37c4e8187a210426c7c3e5074e0f1a6c0c5790c4d338e6c78ce31b51040e6c0866281ff040c07f4da187e20e9c1af8da09cff184c13a495192a210a273ec4d10af9338e337869e998b047417d80f719c6331273dc53b08120e7272cc83511ea35fc4e748f585fa0c044934835906a39cc47a48358bf20bf418088351b9a248a47ac5f711ea396273cc1df03da07ac6064e7783ca079c61a4e75899617c2737c4fd1a5535fe4db891d05fe35fa72cc5f71cdd363e07b8e4691eb0bfc72c48358bee23d44d988d913c224942f58d8f106939ce23588f49ce315e41014e599236396448c4e6f936639644d84e6d8bfa35fc4e74e6b890212b2734c0f701ea22a247ac46508e623d2733c39107061182288c5110a1e1182732c8f908da289a731ce5b0c4e18ac3098e6189fa17c272fc6a50771363e240842c9aff26dc48e8d7f119d052e0a581df02b131960f281eb17ed2f4e5e98c651b1e317a632c27f05062eca5e9cbd318ca32ba72cc5eb1cb139762bc809c9c7338e42554e5b89f208046954e59893610b272bc0f50219395630b82dc9ca717ac24f842c9ca318146a8cd510955393e04281ca9c9b120c2408cde98cb09ec6324e4b860a33aa724c1d105c11cc635087309c8f0bf46684e459a9236cc6eb4d8d9bae0bf407a826d0bfa36343954e439a5e1a4a720c36507fa0e8271fc2f501ee361418c4e3d9c2a12b21a8c3511a7d38ee1ee8449096938e639286de9c6f10bc45b406d80da008271ac0c107bd38ce2e484b49c6310042c785da9c3338646c348ff860e23fa6fbc0f11bee331a717c30505ba17847124e2d931e1b7a715c2930d36198a714c04b1bdd389e18282dc9c4b09dc00b800d0139099615a82650669388e24d84aa9bef1b8c6c48df69c431a7c34e866f131b1cac4c64e1f823a0bfc3088d729c3b17dc3024e1b82e6070a29cc5330a72135a0bac1750381386616e86270bc213d42f84e178aa2135a70acd511a91384e0ec82de99fb047467e4e11860e0cd2707c13d107d1ade35b867a9bff13dc1ab46ff81ee1bfa6f4c5fd0da61caa02ecdff00b9265e38d89939af212b2219c4790f3901764c98de9132e11ac02e84790865383635e86049c17116c1d04e0986ca0f5a702c03906a937ee27d83589bdb0d7c39340b38166008205ec129017202f40104deb8b1e1bea6e5c4ff06b536ee36286e49b530bec08e8cc49acf15442be4d598096070a69ec03913210ed61a183b49a6b1b143968636885b25442164cfd85fe378a67bc03906ad33ce2c783d699e30ff436b437f8d760dfa670c34308612f9e0bd85ff0a352c7e30b8b1e8dff047437f4b9d808e01e258fc6270c4a126427a85550af9191e236864695eb04342208604954b121c3184991998202724c7cd051ada26366d48dce931703c4485c5eb01de0ab245cc475096920d66b38db31a911c7e018809d002601e202ec05d10691c462fb863287ab15641ea83ae8daf0d941ec464781de191a1aec35d0dad041e083871080bb04fc02e8993131a0fbc4c583e11bda01cc485853b07ca))) (q (ReplayFast.packedGroup 6 0x349c21a47e382721f8a453c3ef10f5214635e860a8fc71f8c4a3849d114e11cc42884ad0dc61af42fb8de50c0a23ec4a147e38fc626d446649c9874a0f624dac7e310a226d430b80f10bee27244e68e2106020a4c1358e26939317dc2398f191b661b8c35e84410c0a23ec4e448f79e1a00dc01881c88fc721443f188f701e23c7c78c86e30d7a127423984410bee10bc30289e311f7179c68e48f79e361f8e42888f70c2e0c0c16e827304e20b7c47d8441144a0d444ab87e30c2e0b7c67581d90afa0cc431347e38fc605440ec81d7030123ee78c86e31b121af4239861706060b7c2fb8dd10c0a179c6c3862906623a5c38148f790a223ec24e85f708d6185c18182df095a1b8c35e8ceb03b218146e685e711ee0d3e3148477069d279e1bc83bc90a3214409e8818936b26d44f386ff139926d624e842f1b6626d2790c6710c653c6624e8d6290a33c64428813d112d214609e8db310a1233647d8db311993c7e70389e69e3b0fbc17f8834932b158c4ca4f1b91f6236c24e842e9e3304f443d813d082a3c641f788969e3311bc44b8801093a199c07885f7105e198c15a8c6a9e1f0b946e0481d81e220726eac5eb1e1d110672984411ba93c5e11f823d0f2d254e17289529b5f03c42fb82f91b5e352e6828d6d1a95392630b8e489a9f0be46a7848b1ac136ae07a8daa9b7f04741788dbe9b5f1a9c6d783189bab127c6ea4daf88e636ba78ac30919d91c962fb82f9063a36fc353848b0e4901b629c847b07f60d941cc83a1006a01b26a5c2f918c31c442458de297f7352c7824bf3995612cc64d45479a0a35b4092848b0e21147e2398608859f147c11e8546859b2e2c73b8bf285970b2c6098c61059e3232165c2cd181a0b2c5fd42cd85a20b3462d4f1383b61304695471988ca1c62625cf13189617046274f138b9617146244c3f840e08141584b7b96f630fc0f681df183530fe62681e717e903e607c80e8970b30bc5c281f1187d03ee07d805886d30da402c4f1187420e6c278835a9e1711e47854db9808e00c403d460b88ca36e2034c3f307ce222a033c067000201a2301c6030872182a787c49f08ca147c1a287198e32182a786c1d703a20272785cda91afa17bc67b495188de127c1a285eb12a123d626088f49ca711cc0778e529e13185c67682df03ae0272748c2f305ee21122c8c4cf029e05442698591045928ae5158a30990b063c7484c25990a309248fc2f7123d0a9e74682a69d1f0fb47474b2189de2c8274dc1931d3539de0ef8e769ccb39cc732436386760d8a714c1a51c512f362868bcc9cc700cc7314159828e0562783c4750861255e23b89569e0b18441798710875b0f741ed836d07592c0e20e8b029e0710741eac499011e0f52780c3a714351e8e3da86ff0f4532266448c6d05122e8277fc4751af5101e19e833f099a131423d840707320e6c039853e9dfb128c7784efb87e61d5277cc5f7106906be0d781608eeb1df42f5877497e312745f84071881201c2708c24d1c213bde17f8d549deb11040914ef38c2e189a4a0c94117253bc61a0841f1ddf185c24c4da988f210c2548c341083e126253bc49d07ca0e9c6d48e228dcb1afc3724071867a0cfc038847d073506c60d88d2294df112c2184a5385ba3bb417046f181121bc2525c4a3094220fc41d83e9106d19c6240848b0ce1291e5258a5314ee07ac5234a5383c2294a525ca91149607945374eed860a3502775c4a3094203642084ee989de150a770c0091537004c04e4a5d9dc229740f581f11535297652581ef14b93b9e01c8ee589ee0d6a534ca61156e07ac54f45898b1a162426b4a5994ae290e53f81e5155928ce25184a1082128b625184a108222afa376c15302a20b822b0c56109ad19160228644829305243764a2b945617345358a61031228d2515ca2d148629640c88a2a945b29a4516818b146529a60c4819714d138a606b8e289dc7012c03b4a5383be294a770cab1152207b45294edf893a387a76ec1a90bad356e6ad8cc69db734dc0b44ed989e606dc01981609a1306ac6844ed78b0e1b643794ed58cae19e2769c4c90af93b462898afc9d9f14540c14afd8b7e2bf2766c39500f53b2e2898182951b012c023822e935b0bfc4d64a678ce6348468c4a4f951a299c0c38a4e9a13144c025818294cb342468c4a319d962994518818914953b2e7658187031a28aa765ca2d0326290a764c5490ad13b1e1e08cd8952f2a5c7638a43032a29a2763c18f030e296254bca4b152e062c53246ff8bfa1bfa48ac2f905ee0bcc48a4ec58936387a481c4a51202129417982ff1205247e18082fd123d3b0e0208eb09d831a4c1224ebf810a073a0b7c04102dd3af61bd85269d3f128c25280871d3d3aee2a681ce9d3f031474f4eb98b3a3ade28185268c9b011475845df8bbe1932480c95b05f2240275ac04502d93ace28684a30aa216ac2c84eb18a1605b2757c0851d253ab604380c29d570114284816c9c47118c7114ea980c63a9e32a86949d4b05b4751c5271d431b6c3424e9f808e030a74ec82907ca209a74dc1df1d33009c65f4e978c7607da74ac38b1a4d3a4e2a682451c86073a748c0450a121916122864502d92d1e7488b47050e2e42748c27d04f62cca50dc35f07d20f12507c0c1129d0a9e5078a0907d2286a073c0e7054e09da746c3f31d19) (q (ReplayFast.packedGroup 6 0x34743348cf6877b18540ed40e78282039a1dbc4751afa1e6c78343239a760b72154c4c31cf909d60f58bce83a7155c0ed415f98ae31bc491812184f62e8a073c0e7027a0c4c08f80070242185c31486270bde17b4198832b06660b7416f817b02be074c0eac3511e11074e2c981d282bf02240a9859302be026c0fa81d504be34ec00a827500f234fc29c838b184909d60e485390a79097e0a98271030105ee19e8ef1088e10c20afce25016600dc018835102f5048609e85930cd2185c466857d03f20b7c191812082030edc23f83bc81cf039c1548313023e001c09e810102be0cc431585ef064632cc2b2898d04be026c3404101856a0f0c19886270c2609d4191810116bd0f0e17f830113650aa6073813d06620c8c0af892304bf323c5af8287176d057e17f885e8203323c13e8c6281cf0c4c08f8007027a039c12f89c70bde057c0808b5518e2026c34089e6820317bc2f6859306560ccc30e81011a1e34fc0e9c4150a8a3092080c41d040605441e681d3055204043e742a98b2614fc26b8c25067a34fc20a410182fe17fc080415f8626047c003815f131a15945a8425f9a3a19b2073c13d14a62b1c12f8313023e001c20e83c303ea0eec2f68457066a322c31384910b2630ac51685a50b4609d407382a91906321c733841488af0c4c08f8007065617b430e841d079a1f3c0b9822b045a040422b8f02879b164c63a8aa3184612642d2859918e60f3463b43c38136097c4ff87a3086a34741e188c48f4717b42f7825f04060cac0a881d314de1e8c26b81770386070429c850d00f2011c1194a6f82e6070c0e0810118fa29ba5a8cb5118da0a1c5d04ac794a604f4189811f000e164c4c6856519160ccc5638af5806e34ac2f784ff08692b1e20e8a5d158e00e401883510a7a10d2563c09d0166330430e8b7a94a704f44e3c121138d28b65aa8c7104fa3162090c923013604844ffcb5518e2279e1438ba4938f19a4189811f000e164c466857c931b261c47688bc919b155430a8593083a126422384a31afa01a43108a2c8a7b07240e085130a790486310866902410e261c483c28cdb164c20a866d190105ee0e0817b03911f3e17f830110891cc6023807689fb13f40fd815e82030aac158810104f11ae60f980b28cdb0fc443c466989ea13dc21a448587ca39321d2c5370a623652059c089013902be05780b285871b8c6c48dd08237163428d40eb89fa1a02003c2c301d6001c16187e3074a046a1ddcd1d11990e9607b85f9060218ec30b86271c420a4c1358a5286e319b44c6436398222fdc0f58b7c824334741ab8434823703dc08d873111b1046e07b85f908e618ec1808dab1c420a4c13e8c8f064631c2003c2c3000e03aa076c1d1046103ae09e8816800f0b0c0038009827a1ffa003c2c30fc6001c31d85f71ca6271c09e88ed13663c7c30b85ed0c4e15e47128a52800f279c181813d01e211cc2fb863b1e563c7c30b841d0e3e179c2f685ef0c4e0b7416f8605055a3ca42b1856f02a6075c38987150e3603b40758009002226c426b825b0b1205fc68286a50cd2111c2808233021e126404f80c3074a04841df8483090a046c1dd86b906720dc402183630f9e001a4f3c13d13c7217c476c5f7103923060bc844900b122a60e8822c9147394c448471f86a23ca2217c0bf00410b0e3f1849d08d610bc14885f911da0b0c38f88a107de235c25588a30dc61af430285e713c51c7e235849d132e181430585e711510b0e09e871f01ea17e4148846b11821b8c35e8d490bce0b0c4f1c4351a4e18ec3128f1f1cfe2f4a38fc0f50bf20a4423582c31a3a179c38f42c388d61274161863b0cc631c2476ce97085d230672683ef101d22a668e88a28e3f127471e46678b12175a217c42f0fc622a409e846b093a203c1f784ab0dc21b8c35286bd0bee181430485e70c7618ac2b185790e3e248c4f38ac715b510be3f188a90cce2304217863b13fe179c21a8e6919ed231646281c8885f127447688d71e5610ba476c8ed0bd627fa460c46b093a278c78f85f71181235e235849d15e9199e09e87e311ae3c6436f8d6d1a0a22a424e8f1d1e5e199c2fb8cfd1e423c9c4104f2f81e2381c42b4f2785da3c9a46bc13d1e3203c446b8e071089235e37186bd08d63c6c78f48a99152235c09e87ea90a311ac25588510dc5235e4548f2f027a110440a48a9827a22a2217c42f11ad22a64548f2f9a3a3cb62f389fe9e530c0c78448a991523ca4795849d0bee387c6e688d69e570c0c31d8f1f0c2e189c16e857504e617c2794cf190dbe341478e8cfd1bca2172793c63b04c93c762fb8f1d0bce3c7a78ecf190dc61af423586049ab30d9c28d48a9893a22a468e89e38bce278a454c63b13fe179c78f88a893c711ac4f145718ae2135a68fc44b1a3d23166ac8078918312744608f1d11893c9617f8dbc9e470f944444f1f8c76361a3f1c7e3025e04b44374af58bd62552474c46b095a1b8c35e8d8915e91f8e47487e3026e21ba4ffc46b129b12744f143cd879a1042474c7e313fe11ac24e892f11d23c6437186bd0c8217dc2178605129a276a78dc5e71c393a5e235849d1b61279e24e83ef13cd389e2fc86049aa70694512c04b00f525561f7834512aa12aa4f1c5f71aa5273616d8297045926d61ed83df06ca10520bdc17b0a79250e0fa8d28919b) (ReplayFast.packedGroup 6 0x309269ac13d01e223a469a4d839b6621226a6cdb3109910be6a6849d0ff102ee05d842e9ae3381c42c4d4d9c3e1fca6a5cdb30fe1352622d80589a6b381c42e4d0b82fe08ca67ec4a31d16338626b83a31b2d1efe24e85630ade1efc1d383e509561b843528ce1076533ee31386250aea17c21b5c36b0df52b1e1b28ac697d314bc1ce47bf8f7e1f0426b437f87d20dfc6b84b1b96362f040c48be881f705f407d416782ce15fc1174ce986d61182665cdcd13e5275670389d4996712b436f86c118c7099c63188e30b1e02dc4f34c639e021ca404f8c62996303c44e484411c0e275a4e8ce0713a123a624d80ef0bd623a2645c173038132061fa83f313d531de4f5895f1c022382461cdb3118531ce3f189f698c715fc4f3c17313cd318600488ba98b322d418c4c259e32002246dcf0f11b5308e1fa84b0976f181441fc713107e1c6a5d1c6dd0d0925ae004896a81db0c24076499393261aaa4cbc5f7174618242408996930b37944c24ba38bee36d25bdc53b0c812d7e0c68ec2916b11ac35386ab107f35b46bc883e8e131204388469f9b6622d21b4c6090b3a18da17ac46b05ea38fc384827f0d3d05e60bc836896ab054c0a882da96a300245034ac7816e37aa4fec4f10a7d0ed61d383b4939303c44d6ce0713a525460238020907f39ac38847fb8bce147430147058e0a3c5c417472987c637b2393c46b05f217dc0788d4b0ce21b3e36f8d8319bd0dfe1bf86e28d3f17e407b82930d3e35e433786ce8e13389c389871b1a0a35e4367cd8319951b3636e867a8d7f11ac72846a983761512334cd4d0e39182e2c785d480db0f9442d400980da04ec004448d860226b2214c465093e10a2237c30902e6095c119443f80ea390221dc5ff1be910661a883091e110f9e0fa80b286e31af41a9c5f70c15048e0ee8990816313dc1a94009801201b405885f702463c3c42f8617083222442f5860b07ce1af41758371107e213c21bc30919d51066787885f08fa17dc6be85e707ce0bac41f8f15109e03dc563853c87cf0be42fb8d4f063210ec70686a8824717dc43c89511e162242004c00910da02c609b806d801202c45a889c700da04fc3fd82f908321fdc6e4880102460f9c2c085f70c6e1cb43628727086e1cac35e8cfb0c09048e4e3806d027e1fec20c87f71b9220041f3858105f217dc31b872d0d8a1c9c21b843f0e5e19bc39586bd0e521a941d386050bce3bfc1a18f0f0fe6185c31485630246120c1d9441985f217dc3fd84191002160469a8da088331fec1f1846f06de0e9c31c83b70ffa106424f8345091a1fcc30b8d870bce10a431386cf0ac61afc1d9448d823a1232167c173038901b64e3813f0cd220042fb82f900da1ff46ea87f7059e1c4c30587fc859f17dc6b6854713fa18da036c2f90bee271c09f866910021b343f986170e72128420e8499059e1fdc1a8895700da1fc407b8e210526353c13582eb1c921fba167c2f90bee11bc6cd82cf0d7a1fbc1b88f150fe11b361788dc51e0919a609f89c71b9218e420087f7117212d423782f90ffa112420c849f068a1c243f98d870cd2179c65884290d9a0dc418487f08e1317dc08e8709091a027c4e44b51801202c44e3813f0fe90fee23d83fb0969294e2b183b886af349c5298356968f157c1d74ac784d63922036c6ed0612365416e82df0992075c03683ae95530cfc6854aa7847a0bac18f49c79b5e271a551c30905bd29be31c8d8094a713dc1014a2d8c2e0b7c67681d90af9271e4e3813f1459271e5378351027e294c30b89c705da3c22036c27304e2097c03682c694df29bc09f83b710ca37544354a6f94a604fc30b84a110de17dc31c8e530c4e21ac2b7841d11721264200847599820eba1dbc47513620eda529cdaf11da04fc42a4a2d888221aa4ffc1bb058d27f604f857f19d1228e0ef8bb28f47195c03147778126025c08340b18012228c058877711ce232c2fc80f71a9e14f4175826b1c9222f23bbcdaf114602c400489bd0bf2394c4fe86170602271a058c8a3001202c430b87770ef21e8c3208d870c4e13d478a8ed31b291e8e00480b111ce0be4451861706123c5416e82df117a075c0ec82eb154e2aa46338499058e0a5c1d782570b1e08cc05b87fe816336bc00488a30162185c18482df0f463c540ec86410c2e361c31385ef0af902c600488a30c2e17dc0588e53138e27f24f3c3090465271e2fb847311b21c4c302898d8bce0f0c31448d99a0a35b463048cd8bee185c2bf86370e561af430285e71b0e16b431440b18c2e0bb416e827104e60b7c00487c50f86047c2fb8e5313fa075c4628d950b1205fc0a2825d046602c404b8020918b17bc2ba8628821b17e423986a70d521a6c35e8d8905263524142810c9147002445189d91b5e23621ffc3ff19cd1236308848d1e09228e787800911da239a3d1c44113f91e6e6378287174519b65a38b9918a60a045a745178a2e060a004c139001110b6232842c8a4307ec73140098282002201dc03b1b95039e29080e68cd339a41a940e78bee184417f8db48013039c004453d9c420c0414940e781ce04f42fb88a288af0e542a240e78282039a1e6c33d1de2111c6bd40e781ce179c22b8333079a18aa22bc313023e001c07385e7079a18ac2f38331027a164c21a8d1d082a33dc2788c24879b039c2f383c3886a)))) (q (q (ReplayFast.packedGroup 6 0x342c6ca4059894e001c2358157093a12b437186bd00b2190478d8d8680b311ac0ab849d095a1b8c35e811f094e001c0a282990c2e2314376809902f6024c04b80c701b6035467b87771a561e7421a84490bce180c28e82cf058e097c33682a504e20164365429988d6127425681010c2e075637586ad0dc61af423587270bee0be430283190bce0bac31485790d3d055e080810f85ea231c39382f9116a0c641758f1511750406003846b021e04040ab8d35093a12b436f86e31ada1af414c81798bd638720abc46b1b4e179c4a6846b13a617dc6f98f248203043c09b8007094e185c0bc8c730c82361c313856309ea055c08081818be2178472482a8820311ac6d48343030212741f984ad0dca04020c0c4191371055e25386411b0e179c63981570bee2fc20bcc10f026e001c23581790302127425686e30d7a0d841dd85f70c2e04dc30285e71b0e18a42bc85c50c2e272c0ea809c877717dc6e689ba86c306047968da683ab02245514181937217dc20c8cca82f3043c09b80071e16055c43588d710c9055e7858de513e5043e003846b094e047c0a2815702f2272424e84ad0dbe1b8437186c10d4a1af46c481d501e232c40c08477021e31cc2188d7d00b60fcc1a185e71ca2180c21e851d1b160d843fb41d59c3e23420c0c40908d6127425686df1ada31ac21786e31b121af40788cb112ae11dc0878d7d00b6179c2f686030a3a362c1d083670f7e09743334179894e001c0bc864103020bb43678309118506066c386170c4e13d451641798c2e055c08f84a7000e0514235840902f22384461849d0bee12b436f8d6d0302151c31b809f0afe339c47183e5061209741188abb1572338a0c0c46b093a12b4370852d0d4a17dc3b786170dda0bb416e82df04e209cc56381d703b2238c1f283a703aa0b1c6e6818111c9075620486170dda2324039853b0686075421488e482f31b3c0ab811f094e001c0a284090c2e1bb417682dd02f20b1c1dd82710952024c04b80c701aa2aa478884471de232ca254c61705da0b741dd827105be03c4376846b09523c6437186bd1b12043c02d81d50ff63472254c61705da0b74139827105be1bb43de81d703b206021ddc0f10c2e11ac2fb89b91e321b8c35e8d890c121814087851d0bce016c314839d1a3a3b9a0bcc61705da0b740ab811f094e001c0a286ed119201cc133833d13ce09c4063877702f21b2a0eac41d06a211dc1d0845519f22aa20abc11f094e001c0a288ad13921ce424e8e1f13920fbc24e8c2508d623440ab85f701e23c640ea8d470dc61afc254895b0d7a179c02d826702e6182428e83bb038922b608f84a7000e05144568c730c82320430b86270132037406d892300ba366464f88c183d62f12456c11f094e001c0a2846b11821b3c47088c311be12742fb84ad0dbe1b8c36086bd1bc2318c45646cf8ce203c423585f711b21b3a4f3c46b13723c6437186bd1b123532460c11f094e001c0a2846b11820b1c63b849d095a1b8c35e8d8913ce237c45685f71bc1279e6e88099012e345c4f34cb38eee1b2c0be8d490561097e30b82dd04e60b7c462817b03b2097a4f3c5f70e061812460c11f094e001c0a2846b1182238446188df093a32ca460c11f094e001c0a282670c2e0bb416e846b01e2352c78c86e30d7a36246a68273118233ec087805b0132025c063861702e6279c2d685b30c5239bc0e248c18c2e0bb416e827101e21bb4087805b02f6025c06387770d9623043ce4d7188ba0ac26a6c0f10c2e0b042fb86050c12043c2f3851d00b618a449181c89a97099c30b82ed05ba1bb400387bd137209cc47489f3118a05cc2c480c704652656440849b1c3e2162214c429132a0eca463c727118d34d64e98ec513e531ae79287aa981f14d460749c993922382612c9b911863c6436f848d11b1308e01b83e6981f14bc26b49bb9b6626ea4dccdb31371272e01c803113960e725dbc3ed1111276e0788dbe93af369c4eac5e713a311ac4d7c5f705f22eda4c6c2f906311fde47180f113a91ce646f80f113a11cd655581e514f91c8e6548c0f03c630da331c3e910d110be79287a88607131426a85f085333c944eb4265884217c20fbc27101f1075616189da82af275c47488d0820f126c3914007894e047c189813d0272041c2c980070ff2129c09c8313023e041c2c98007027a03c46b8813d020e129c09c8313023e164c00385f71b6603c470381d50c76185c18186270dda099416e82df0af215d42b78e8904e633ec20e8755104e20e426b81571a8e17fc5d28a6110e60a6423b8df483ab26bc30b8f1f1c9638ba083c139020e04f42538313023e001c4424107827a04e40ea85f7020e19943fb4107827a04e40ea81f7085e352c4ab83510606185c16e827104e60b7c09e81390e6a1ce478a81d703b236543f78d2b1552041c0c085ff065a0cc45348b0283ef17dc6e687fc83ab04f40fb81d50cc523ee30b898c83ab0b0c6c188fb060a0752331c1f7027a198a38fc617124618a2331c8e91a9907de09e81f711f603c423584a70bee0b0c38f841510e612741f98663193e0cc4635418192ae0d440c048fb81e217dc70382c310ae35c41b9c8fb17e10b0e2358c2307ea0dcc37141f79a6a04f40fb88e90bee2fc444041f78606185c16f8e19027a11ac2f3862911d207dc44087030586) (q (ReplayFast.packedGroup 6 0x126024811100ed272e0c58509008a3a924e4c38b06aa01e24e0c1dd1a5926ee250864091a3170c6a1442f8dea1be4217865700c906be01981ae918700d46ff48958ca21cb669981488c2b15f430a8cc08bcb179413c410d81ea043214cc2f905310d5621983548d6f13ac1a686b702b11c2601880788d8b18ec6c0448788f2045a23fc46b07d211fc50d86c10d8a1b7c3968709095511fe23585f7090e11fc71c48939c2a3962392c0f10e492246285854d11a122066998d211a0e12ec377486b90d62d9c0c88b1a90d705540cb8b1a8c6f17dc31b485d80b20022216c5eb08590b8e0a9815105c5213621082788f7b1e1400487bc8e0b1c1402e8823047621ba40ac80d0012219a23ac47509311ff60a78151045d1e6e45a831a8e071c0c6648c990b2a326a381cc9d1946168465345ad8b5a39e473b8bee8b5b2e045d781e316e1106620c87030f3510e61448b9086bb09fc090431f97320a0c62941d583523b2a0b7c02702de34dc65f41c7912a071c435812f102a01640ea42f593760b820eac1411121071e0e389c1109a0bdc17a41c783aa224c46186e3062610e41ae831f0ff9060612b81731c3606040e341d5887222044e0889105e6075442e44399102270421c85ad10b9230e44089c1112212b4235889491032704448849d110122264c9831a907b03dc724826b0a791d6e1868cec8eb318446af4633835601ea0eac2f9102a253c507809f111207542c083ed078e1b7a2d6c891112a11ac6cf8f04887322442d687fd025618cc40a425f8d4e097c6ba8d6d0872371a319c059112916b617a88911102127423684ad0dd61ab42d68893154e3c5441e45ad9122220424e846d095a1b8c189831f863e225217ac8911102127442685fd05ea1ff423680f5020e12b440a86df0d3635b41498dd70c6609ac42e860d0b590bd6426812b102a0bd444a435d85f20d722d6c30d05b9147e18788c2879332ac5d981e718210d760958814863f1af423985f70a3e181428e85e7138221ac239810b112205143ad87591e1e217430b8d870c5215e42ba85ad110220f424e82eb095a1b7c37586c10d5a0c7c4ac83c9109a253c6ca8a0f013e2f9c4448f2306b9270644084a702622054004889486ff11a41af837e8e2f1c5c3ce49bb860a076a43bcac90ddd158620f8421092612542b0482b8ffa20ac02f8876937313c41ac49af8a963afa4cec3b106ee0d2a4cac1dd0af9060e22682a115d2060c02a8460918f0e3c46349858a16061c322495b8026002c03d494d930a25344ad828904f62d2a4c2c985132a2ec41428b92932b09f41458b94930b2cc459a827f166d256e4a68b4905062d6a4a6c28d050e0a0462e48e58026002c03b429f853e06fc19082be91c7165c76448db8546342246cc115072e01fa46bc3910a891dde014877700c51a360428d19014e198434648d58d0a1a3c468c16d000a073a466c0c116ad231e27885429187041406081288a7b17f429e48b78312064c5eb48ad915a22dc59c827d172d22de143827b169922b65d98b5d0502317a41fcb1506f2325a3fdc01b002202723fbc4fb19ed1efe2d3837b10f51dde76a81588eeb11ac6a8439f9a1e1a04279839e8e73072c6988d248dcb136c284837b0b42149a365c4df02920d2c358867e8d3f06e4337c11300ed10be27586b1085d048662b812118dd199e2528a908c0712a42a3cd6f1e0912a623584b0878f1b046b683c6891700cc0b1444796fe2e7c0c78b62879308e441543c787920f1c21e8aa4885f03bc1a6442989a209e220ccb4f16a60a2459943bb81ea043418c412585f235b4682812486c303146dc43438b662c82167c11d1ada34143088ef6854b0be42c0829883ab12bc6638bb6824f263c0ea4125824a049c2458cee853334146b686350c6e122c77a425f85f21a9c3558d851ada35e47358cee83ab1b7c2574181806639ba0bdcd790cde358c2418de2820f11b407883010bfa36c4338848319bd0406235810680b30164080800708d6129c2fb82f9116a043c0bd86050632179c6d38181093a12b470f86df1ada1c4430686250c5219042bc82eb13090606080805902f617dc23582f9021e04dc30285e71b4e26520bdc2f9021e22d42fb872708d605ec4cb8605063a0c6424e85e7095a387c36f8d6d05d61c4431b88b70c1a1674314857911b505ee66a88d480b30404003805908d6129c3208d870bce26ba02cc059026e185c080846b0bee0be445a810f13ae097a087c46b107d016630b8007094e01640c08059021e040202cc101094e001c02c864113aa361a02cc05912ae040408f84a7000e0514204817b08d6127425686eb0d5a1b8c35e86df1ada185c37685f705f2151c31b809f0afe0754302831d0bce08dc1e6815682f711ac39382f9119a22d44cb831d0632147411b82eb0bae15e445d40598c2e040400384a700b204dc785817b030319046c3862709ea06020bdcf0b0c2e05ec235849d095a1bac35686e30d7a17dc17c825f8c0a0c642f386290af23734175883c82f73c2c2fb82f91b6622d418c817b1b9a0bac78a899c82f737344e040598c2e001c253811f028a01640bd86411b0e189c27a85f101320aa20bdc10100b2043e087829908d6127425686eb0d5a1b8c35e86df0c2e1bb439385f705f223342a38605063a027c2f38775046e18a42ba81578612) (ReplayFast.packedGroup 6 0xaee51780270512077415d83eb09d332fc27484e1150e107c54043eb94fa124c22786730cf234cc32b873d146e0f6401e8829105e0fac031473d842e083c5428ec314c51cb61278288857728bc2278445032e06245408a630a8a144c4fe839a85130aec1448a748d6f107439e452586f2149215dca87057618845444583888a171c71942bb85761adc53a441f884210742c142bb950e0aec5398a89065e2a0c2728421083a17c427784fb1502107c53d802f15020aec5398797197e06e40d18673145e1cb4531441f94e606140cb82c7022628ba15dca6d14e6107453a81eb083e2a040ca87970576017418a8a7914e6108c13d828914e22a1c14a8d3a883f29d40f58a8914e6108420e841f14c6061c3cb81bf057628bc013876b150a2d7c33f8675197e0a2426c85f1150d1dae2d98b5b0c81107e53a81eb14e606a43cb8193145e342414b827b14e10e66210841f09da385a03ec031089e111403e807701b20e6239ec36f06f2381453d4733807a018a394c22715091b461bb88248d9700c420f8423010e254235dc6b714b607a452246b783e20794541469f8a1619345d18586814f19343418661014d191e2818027032e0dec316c8f9197d181e02c89308c07107424c458593de27c402c8928887311f403a8d5c87a7128c22783d309310d764a68419052a0afa090c35d063e04821aec35d0871160e27785f085af0b5c24c454786f22c7229ec3790699117e2de8e8084bf0be412f418388be060a292c0290d95139e235899686bf00bc1af448d88e6395a244c02f0d6d11a6271899c81c3038434f4447893a1eba21ec1e3135d10960df88d8805b139c01641b183f606c2203c2010c0102460488b4682af1ff40ab43cd861227321d9c0f70a790dfe17c848c86fb05fc158435f89d62fe40ac4349800a000c76d8cbe868f00e477389e51bfd0cde2728cbe860706445b1426f860609bc223430396662d8a137c1870316309a0afc3e51119047672f87fe8233139474c40a38986379a038c6171c95001e0388617084a001a00fc61714dd001e003801f0146180a038c0710146001c00f80090f59028e00f8059000d02862fc80f50da1001e003807102be04b43a44007814602843c7801f000e17dc19e8da9087a1e2c24d885081470284003801f00e21e043c7843d0ed61e3c2fb84a90dc61af466685e7079a191c3c540a180e20c0c3c0401f803e04dc3b4401f8fae001c03887b90ed20c0c3f383e50efa11b400f87d3027a04b424287cb0f2a1b7c778810705f20a943d387e90612102455d401f86be1f5c18187e707ca12743be846d0e660cdc09e812d090a1f2c3ca86df01e234143608d6d09121ca404f80a30142007c1a483470b06161417c8f210bf618b46b981190c0d007e3be846d090a1b7c36087290afe1b8c35d86e10d4a0d7c1f2849d074e1ccc19e833709aa007c1bf83b306fa017c26d85950a92140c3cc87e90a4a11bc16082770de61e9c62a826f097901c60388407023a04bc3ca411d880e01c408e81410fcd0476203811d0c220bfc6b9849d0fad101e234840700e200240a087d488d30164203443d87ca1e1a203c40700e204f439e4407825e01c60388f0f0f810f1623b8d7a80e3101c3f3800700e20f943eb40718f82101c3f3800708d201c43be87cd0fc2331c36f8d051aee1e546b686c10936118c30882f31c7235ac21e87a7020a0c3c094809f078a0e9c3eb40718f9a1f842a387e900e21da22a3c5470fcd101e2348dc9080e1da23e6c33d1a7d1d7e3c7860380121f522a3c3ed1c461b7c6b6866688d31f04234813f1e1e1da2234c7c1000e11a43e987d108d63c143978d79090a1f32234c75f0c06001c24e87c10a8e11a470f812d0f29151e3af8603000e1f043b4846988d2151c2424603800e1d7c30187c08fb7304461c81e31955180e1f486030fad1d7e3ea875f0fce0024096878e8fb301643c247c18e9e1f2c096878500b204fc3e247af88c625523c4c12f0e7910e60908439063d199e17986668ee703d46f48dd68ccf18442c08634884b1284548415f8c2e199a003c0070f82057c3d78f0f0fb9057e0af8773000e1f0430b86670f1236bc3ee415f800e1f040af87db09421f747878ef10f5d057e3ee812b00b21e22003c7dd02be0c0c00387da86071284778415f8f5e057c3ec833d17221f742fb812f103a1e220afc01f09aa09e43d7842506060044262815f05761a044a6415f884a0c0c3ee85eb025e057c3c4863d1d8a1f6a0afc15f0c55122e0db848a972336a43b94007800e04bc3c446238a9213942b38d131d3115de3118d7b067a135a2b8c5770ae12d9e6bc8e58821b0bdc0864b5b82762d9c45f813b16b62d9c2538c609313254c4c44b6796b6050402e813f1b5e210a5adc131027e201a5a9c2991ad12d3e1678dde86e30dc4782410d821a0c721b8c3710e552d366e78e6e969720e41f7883696930e5420a4b3985c22cde2f08cfa966b35941184b3397b606545ea4b31808a341c05286610d052c862a885b10af92c6e2788cf695d3118415185169573142455c4ac98a06149c39686f29573149c7508d0693a707744e94aa58db2161a551c4791af515960c8856493cf00c406b8da28acb14241bc802909c61b2c0a485651d45275e0ee8d16805b00b468049d583ba156a4e9c4f31a5104460ee80331a2d))) (q (ReplayFast.packedGroup 6 0xf946c78dbb095d22be0a78151045510fe23e843e91470be45a7485185ee0be448d484d8b120d0471a800680cf14ac7418066903b0c3467547fd9e2e25e23f4c7a704051f8666d82028fbb03c46a747d7936a10423eac49705b91f4e24b86248fa331b40f68b988f8318f470847af8bee37621efc3df000d0f1e1f683c682870bdc23683190286357a099c133143a1f044f9812f0f5e24f20a1c481132504ce099893d028605044f94133826a04cc4f947c18f8224f43e6c12d038d1f0650f814300b228723d7c059143d050e50f8daf0f5d04ce0e3814311e2287c0e38daf026624f23d7c13b11e1146628c88ae85af024416b458b812233821b5c58b06d51e9e01b81628f47054c0a6894c8f332c545d9819719491e1e186858f16ad1c5e23c87168ed701042848e848e7b1cf414089e08e7b2d040ef8b3c8e5b07940f5828716750b8630b82e08973162411644b7896e12e42c3436386c61cb44518c388e5b31940f08b8e8b5b0cfc1a083d7000d0b362d682cd0e5a07840f78b788e5b2e2c0f48b6c859b16b473c81f105991ca60da8d228e430cfc1a08007080633ca369c0890d9735041de86268d8f163429785da8d8702240ed46b78c2617b431246b3821e38722c4c58f000e1622317c4790ab618ba337c033033e345a317cb4d1af5150e28885428b07380c0ed456b89e614fa2b0c2db1a720b7a2a0c82f07e6209a28cc8b1068a22ca283cc2703262e7a282c28b1c4d12a61f084a8898f1acc2b54495847220c2249c0610a323b0a20fc4e1032e32fa20bc4bf1da50526020814906f6009433e43f983c610f41f5ce4304890fa67328e7308c6119c47e43d98a1221da1e8cc8f18be0b44608435986b22b721e5c00d00f50d661ac8be08737089c5f2439989f225121acc19716c90bee211884c85773bf40034279822601fa137c18f1d55070e0e1826f0f2d03ce20e844f088a3b9405880350741038601981b30cdd01f607781c680a31254210842300a20b7c1708277052a29ca028ca750842108c13c8a7100a2291420e827f1cc22a1a028ca3d00fa28dc01580f3150203840288a630316142402282fb07d501460288a73022638a2070ca7300a2044c03e8a37005603cc5408a6d032a00c406a83eb0ce634cc7558a63034e3b8a03ec02b01e62a04270805114e6113c2228047018a038408982bb14da06541f5867b0db600c4365807d173a053c1b78e5b14c63ae41448a850b26160c74042bb94e60144089804701e606e403e40e194e601441468a87008e00ac20e80351bf60dbc07080f315021384536819507d619ec15d86db14c63ae439442bb81e62a04284818b00a200d433d86db0ce634cc20e8a6d1d6a28dc15d835906de0e2c14485a714f90aee26386ca851313840c585090a4d03ce51e841f051a2a1a028c44f088a28bc15d83d114fa0fe402884ed09e22a0c53d839b07620ddc4394051857628bc079818914c6144c0a7805114da0a241cc824d07950e662e185b70ac103ce1fc83d114fa28bc1cc8a37007a113c24983d900a229b453982bb037603cc01383eb105220b433c83e90f450fe61448051049e29b21ccca2f00a229b41078a630312009c1cc43d180a229b4539832d0576014453685cf079703cc3208a8885770aec540439987d619cc699873c857728bc013819707d619e432b805114da0aec35b8a2e8577018c01e8041146e083c53141698b36149a028ca2f004e0a240ee819307d619d4349805114fa05a4542859f048905a6517805114fa009c0c983eb0cf61b6c33c865702d22a0427085a706f6149c3998509146e089c5314169945e014453e802703260fac33c8657083a14340b48399029e003c531804100c60dbc1bb89b914f505a6517805114fa009c0c983eb0cf21ad420e844f088a2a0c2348a7b09e200e4788835880a328bc013819307d619d434986790cae19cc699805106de1adc54082bb079628dc01e806102d20fe4531416982160a240ee8a7302d20904148831305810f2e51780510d6e2a0415d85b506de03cc1e880d108250aee51780510d6e2a041b783cb150901465178193004e0fac33c86570e6628dc3398d3301e629cc06582bb1502105c02884e98b6a3a02028ca8107c228bc013819307d619cc69980f314e610745428b5f14c62a240d4805103aa172c4b8829d12ea25e424d8a790c5e1dd220bc5931d022a145af859914c62a2454181a91da10aee0c9802707d619e432b8733146e19ec36d86731a66138475c8a85044e052453140f3857628bc536858301e50fe62da8a73035215121e5c02703260fac33a86930ce634cc14481dd14e62d7c53181a90a260f2c541859904890f2e27685c10a8103ce013819307d619ec36d86790d8e195c2538417083a111453e84b501e62a041e5836f06ee1c8453d43cb94e6009c0c983eb0cea1a4c33c8657051207743998063146e010453181a90a26089c57e8a851506165c12240f38326009c27085a706f61ccc293852b07ee018c03383f90a06141c2828473074e03cc36986c307950aee5178027051229cc27482bb030a06ec0d183eb1502298c33d86db0b0629f437281ff1505160e2598a8889d3009c2c98583150613942748a81032e0fac33d86db151216ec2e88a8514fa140c75e44e9888a17342e784b485771cb454484b305750fae14481dd09d1) (q (ReplayFast.packedGroup 6 0x6ec638404d992e327c06f84a7162a13940ac867b0db60f7c20a836f009a1dda1efc5930b9e16f46528cad06f23ada0fecbb3162a2ad455b83e1081e325c01c81fd030a1e640c48b1b09e20e341c08be518e23c44289818316060a8c29f851704ba094454d41fd89ca2c5401381190cf219ec32b86db08f613c4652837b0b420f7c2938be50a0607f223dcb1519ee0dbc031804d807a0104026440f9766139458a8377076211a41af86b503121c045f288e303fb084465641af89f207f40d743fb8b5e3a021fac0d304222cb45f2818b110219cc0ac43eb8db63ae465643bb844632b21cdcebb1821033e067807a866f00cc0238dd3036e01ea134c26907e6229a072c0e508290b2612b882484d322141fa88728397327c65585dd0762072a126c4f719ed09061bd8377194a072e58d8c9681c7031c59640b18afa155c1b1404d965a083c5f2401f81c604fc071813b0eb2007c0268593080a01fc58a81cb016230e412687970482101c1b1813b00fe2c541268f0d00720edc64b8269105509360c98199176631c43948ca4848332ac61c82c90f2e09041f540b18276101403f8b15046e096c77985c90b8622e464f8131194a02c41bd8c97049a101c3cc424d8a3225a4482872512b907361d88c96839704ec202807f162a0b2412881d11872304412681cb0326101c5d941cb83ba164c1dd8d331a42393c0e581cd165a001425d854d02da0af61cd8cac849b304461c81dd0276101403f8b150b260b2465586e91a421a44126824484d3209c1a28824809b01340a082690e0a30e2026cab5156e013477982bd07f61a2416bc61708e90af67798c39027601fc58a82bd032606340cc8bb317ca329427c8d92857b103c7798c3903a230440ee82c90e7e185c6c38e490dda17842038cd30ac2140416b8672849b06643f48ca4809b0744164824d03fe30440ee813b156a2adc65586e90d1619dc2a2847b03f62ecc04d8b5d00560cdc4568c7113fe0af43cc829b009915160ee807f162a07ec5d981190a8a1e622b0cbb302b21fdc64b42d7956a2adc24c83bf1a421b647278b2d07aa0f3c6568c9f0a9a167c2c3424183da2ecc01b8f0c803f1d640718241003e095c16b85610ae3185c16f456184ae0b5c2028f0d16ba0edc01c81c7192e109c6578617166e0b7216bcab5156e0c2416b85611b0e1a1c170456186c62d6a16bc21f04420b5c2008e3a87d732ac61c8c110fb60fac37443bb8d22091212ac08716590906071875904aa22cc0e882c9048232ac55a8ab70d12185c6c38e490af612642f08095075e0fec1db85f08483092c61c8c1103ba06143748d210d22090212acab5156e09541848ced163d0cfe1468b5c84ab04ec07b415b995a2f942a4869e81ef0c4c4e640e381c604b407b80e30eb20954095812f0776283c18582910b2606140b98be502b60cfc1b7853b194a142469286850db60a242938bb309be156e2ad8c96867f10344458c9e82b7095c5aa833f103a074445486190b1a16242b8815a87770b1c638425584aa038a1d2c21b06c50956095812f139903de071875901ee04b4507897681ef1d64071812d116625dc18680c103a2335c2b040e38eb2239c4ec89af04ba03dc1848c8f16aa31c44e1878f026e0b1c0b98099077624dc1d28ca501c6156c06a825481c7325c41f837501c6327a1ddc073119214ec48c40f791c20eec07b88ea877726bc4a4813707762292470c8e112590a6618c82990d4d276609e89ae81ef03dc2fe8d4e93870be447048e78eb222cc04c89ae91672ad455b8b1e8eb322cc09888b3025a22cc0978759061e323c43682f310bd1d6645989c311ce217c3ac884e91cf04bc47349c3825622ca4dec0310e61056e0ad82029117220c44583e310f126e60ee8268935b20fc65243f19d1e28341f88a1893270fc444148e793b226f46c688e692ef225c2088c9f00d2220a4b5c85700be2082492c96b12ed23ae4e18009139d23864fa8009140122ce4dc899311662494470813f135a23ac47949ad8bee1f7447948e191c203c409f8871001226b2492c925027e206c6e0880a924b04fc40648eb92a6218a470c8e1001223aa479c80300121fe2459c92511e622ca492c92d124a37044a448b3916628024e6c2c118e1264e0a089b91325272e1088be4932704f440b88f313d21bfc17f899291e721744ef88ed11e526e609d8137135f205c4d5c899133b217444149978d1215f24c9cc8f060e273a207ccff081e327a4bcc2f3101525d60048a2892e307746728629077a0b324aac18d16d50df62ff837c86030c0466e491b9046017c4324851864a0ca461043bb923621441dd49519e1e217a2c0c4030a790f1e2c083c6897305dc25c46698cd218124a2c2f7077524f601c835491fb142c2c3416f831205ba1d6c5ad07591e1e25f8e748a7b03043c3445f89be14f2069c0d308bd1b962cd8ec68307114c0c143df83221b9219fc33f07bd107e013841e88d300a4234438980720e2230ac0950c2910be015842e91f3064456440a188e60282478c0851661236627089ca885b03bc216486b95520e82171c5891a160b8a426c3c10d3d09560b9825503891ff64358b1689ab3c5c3fe82391355131625185ff19d10f7e26284d510990d0619f834107bd22ce47e894912a627a2171c589166901360268076817b0c3417180bc9163) (ReplayFast.packedGroup 6 0xdbc051841f03ba0d8c73d80b30ff602242ab81d3001a2d74456828d18e232bc69d84f50bc20a5c14d857d1b2a16246ac40a389c2064c01386790cf6195c36d87331d722cb41fd8cac80e72ecc2708b151872064c01384150b5e32b41268c97107e3ae437986f50df234cc33a865702b21ccc1b180a3165901365d98c3909da170402681dd016101361c48c9709d6129c2e0841506de0f840c980270ac63a64244835f0ce619e424d8e231a66348432b86e10e661a9459683b907f60ea46568ebb16be0134608403f803e00fc03985210062035c6558ab5156e2ecc070818503fa32940c58c7117ca0124714804b022a058c28b41fd894e2ecc0e68c9f030a00c406b86b91822079c272854b18fa325c01783b103fa0dbc263834a83fb31f464b83b10062035c35c8c110a9609a41b085930b6e2cb42b48a65195907360c280d700622ad455b80d3194a062c6388be5009238a4025811500f6145c1c281cb85461182070ccab0062035c35c8c1103ce129c0708c9f03961e5c1288540839706e463840e18062035c35c8c1103ce13942a580d3194a03841b7838b192e0fd40ac8cad0cf61b6c23d40e181a6329401880d70d72304407285bd195a140c070836100f62cb4025887717c9038601880d70d7230440d2826117ca027443b825481a7173c1ca80e480e700fc018801f1872034c0398185091632940c78be518e2012c07080991a2d056e024807b070a0e4c5744073987232ac253815b193e16940e580991db232942ee81fd00e634540e6896c83fb349c64b83b11859072e6558c39094e056c64f85a500620f9c60887db0a96072c1b781fd194a177426d82bd0a82067c5f241fd993e32ac63e81b7192e0ec441341cb894e056c64f82690bba072c0db882682b730e40188cab01b23a5464b84e307ce30443ed815b06de0e541c18ca5165a168c55c8be500960384638415b81b232ac20a840d077e0cdc596860b0b2606dc08c85b50096056a069cc39007e2ecc0698195030e31c46528be51a12058e14b88ac823300c406c8ecc81a700fc06a8cab18722ecc0f6803f003e034c1b78119193e16940b18c9718fa17744208cab176630e40f680d306de327c0b18c9718fa177465285a5040607f45968c8502be2f9410e8ce683fb30e40f68c9f02c6325c63e8ca50b4a22141f283bb09ca15242818ed71d71058e1d8835e82330dbc0f684e507160e5464b8ca502b2168c33d864f0db6149c25d856681a732ac61c8bb303da034c64f85a502321774134411989ca31f464b8159076215b433d40d3995630e45d98031094e105420683bf0c16164c0f68c7d0b6a325c65681590a9219cc36c88fd17ca012c319403f807e00dc06981fb0232061468b4119962a036c65581b1194a07ec01b86b9013a3044043854b165a04640b18be50aca156a0b1c1fb006e066c68b41198f2e066c1ec8be481a700fc01b8b15003e30e406981850332058c65240d381a607743ed8ef30da5034e61c8b151956129c0698ca50b4607f464f85dd02320e7401d84771aba057c04c839193420f944d1415f82be22120feccab194a136c61c85a303fa0dbc1c18b2d190a0fe45f28c11043a32b475c8adf04890e0e6558ca509b630e42d18037010e032c04e81f51822152c15e8be5044e32b42ea8eb90a06104437983bf15490af628485270db623520fecc39195632942d18d27107e0af45968c8503fa0fe45f28099182208742ea899a857b032c716841481a730e458a8cab09e6034c64f85a502320af459683f91286304215ec0c7193e0af42a081b518e10af664f85d90a76209c1f2858f105104666938241192e0ec44cc809910e5034e61c8037162a129c1c48c9700520374069836f057a2cb439986511a4210f408c42bd894e2c54069839107060e2464b84e3006e13a465682bd17ca06841cf42bd8a9216643218b5e81a7034c59681fd806e10542c983f902330f9c60840d389e600dc0658415081a13a42c983bf195a15240218be503421a02021cb5f174623f201fcb151956007c5d9802709ca00fc61c819303da046433c867b0cae1b6c021836f0e662cb40698ca50b463ae414482bc81a707b40c981190cea1a4c0698c9f0b4a0912069c02703da064c08c86790cae0dbc3998b2d094e032c2748cad0b32188a051cb5f009b086c5f24043962a007c01f8bb3004e30e40c98cab03da046433c86b50cae010c06e8c3903da064c08c86750d26007c25384150b260912021cc391956327c12084690e66325c5968b1b194a177406387be807f2ecc58a8cab009a079c608803f0312010a01fccab176601340f38c11162a00fc1b781e71822082c656802704122cb401e80630ca234cc3268043840a2f9201fccab041632b42a484e5004e051c2538ab30146327c06f86b9082a00e42e78b5d192e329419c83df06f2140c37986f5085e12f4358803f00860a341a685fb0c1e0a0423185de8147082c0518c970072036c35c40a3848232b4655859707c20ec44b28a09081e174a026cbb309ca2c5425381fd193e037c0518119009a19cc33d838900721b6436d8ca50d723044278836f08f632b40698b2d1102272a278cc9f094e105420685930b7a0efc66c8cac81472ecc58a8ab5156e06143cc81890b9e2f946388411082a144c46b818306ca118415180a30a1d11ee2ca8eb6881f))))) (q (q (q (ReplayFast.packedGroup 6 0x90e4fa824307de0f944f642c98052117a153c1f904a90a8e1538a1314420f8c511429b99322c341bc8c9084df3a341f84261879e024212ac0891b6d090e4f783e313f509060d08395006628920fec24304dd073621280490a2106c65fe8c6d03ce2e620d7c1af19260dec58541af86ea0ddc587416382c632820d5cad11622079c572416982d22f620a5c14b193505b66028ba703ce32320b4c18b1731056e0ad835882c72eb40f38c0a82b7056c0c5819115a1056e5d68b0f03122f820a5cc0903ce2eaa080c37911b103fe2ac8474818703fc094402d9a3600b2029c0331dc5013e061804f00a503de2a4884c809f013c06140e5900a20b402c883081c7348444840e183da328206fc04b006203640ad40b186f202c2069c36f06ee2c6c64a40cf81221262065c15107460ef2064c03101ae0122045c37b11f1020e02380ce809b012c0d58118807f06843d3401f803e00fc0268083011606bc5d9408b956e2ad404181ff009a00c406b809d0196329404580870d7230440648c9f01a616c413484170dae33d2069c4e1193e2cb4656859b0782153466c87070dee034c0c288e5022631c2069c5030d3e149c5f2836f034a256a065c5c309da1852064c08303fe013401880d7013a021c596808b0d72304411b8563094e2ad455b83e10b92034c0e680cb01ca104465284d909ea39a41b789b5195e325c2bf8211005e2f942848ab91a0e16a433f86850e161ac436d852d051a0d3408085288107248c02680d5009a020c64f8031019202cc04e8363010e022c5a5883907ca0fcc41d8cf1108103260268083193e2ecc61c81dd03f230440648ca50b4e0654070855101c60dbc06f8c97067a3b9c27b80f717ca053c28a88ab1a3903de0ca800189c2142414486f30dea34cc33a816d000232fa06fc0df1871038e0ca85a71186037c64b40e1994a138461c8195193e32b42ed826906de3ae437986f51a4219d475d8003197d03260fc8c1103ba31f464b80c9195a16ac070818517990386134836f18fa325c1af83f301bd03260188ab5156e167c0648387072e037c0c2818718e22f9446d804908c1037e0a586751d81032601880c9030a061c03d804b17c903260a586731a6634844488d1917ca2cb40d5836081072ecc61c80310ac6129c1f080d9019232940ca80e30166027460883630106037c65685af1ace1054734836f01c1038e25380d9019232940ca83e10ac607740fc8c1101be32b42d78e81082a2cb41b7838b010a038664b814b09120d7c339849b1c46348437081cf0d4a153c1dc40df81923294270819501be0dbc1c58eb9192e1bd433a814a81bf0324652859d032a103446183bf192e3364366814a819317045a4404d956a2adc02681ff019200dc20381b109f206140cd8ca5164232b40658c9f0b36036c6568be5006e0f9c04e8c11010e15344268b2c819707fc06f85c90c2a0272064c04d03fe2c545d9802701c2327c0658ca50f320dec27080e301922cb401e80630ca6196435886db01ee325c27b8b21195a140c0b440f786f6117c66785270a56140c2f58cad195e13d459040e3819632943cc80e1193e2c5402681ff156a2adc3fd8e7b01c60e7401c84f7068e26441b38ddc81c70dec16482688197032c02640e1976601342e480e109ea0cfc65740e183fe2ad455b8996819707fc55a8ab70d122342026c923009902c601484df00e71ccc7418eb8809b30e458a8ab5156e2ecc0138193009a025c049809900e6327c0588ca50b4e0dec270876b17ca053c065839d067a3b9c27b834708ba0d9c5548d1d0d1203a42f084d6819702c4652804d162a2ecc0138097013201cc64f837b1872064c27085a70ed62f941268c9701c2032c1d28b2c8163013404b809900e6024c5d98c39162a2adc27680e301620d8c0a8855703a615f42978721158e162a058c4ed193e02c42be8d670aaa32b4704859f0721038e276804d012e02640398c9f01262ecc58a84a7156a2adc58d8241192e032c1b1855703a615f42d587210c2e04f424c8091025a02dc0ab813701ee1612065cc9f048230e40c98777007a038a039cb1518722ecc0c9802701962cb40398ca509c2038427b8dff06de10243998d6707d61962070cbb309c22c5401e8c390326009c64b883f0e661ddc328865906c634cc36d826f1d722f9410e8cac80e72ecc61c84ed0b820e242be8d67192e155c65684eb18220d8c5338e9a809b2c5461c8bb30326009c55a8ab7009a327c0398ca50b4e0dec270876b17ca053c070839d067a3b9c27b834706ce1a2435b84d681c3329458a8c9f06f609a443985db07ca163c43a407398722ecc276807301c207741b18e7b0ff602242ab81d30afa361c2978ddb0bc222b2070c36f09da327c0c980b10a8214cc0708d670136058c64b833d06b61adc669875107e61d820b1cab5156e0d7c3bb83f3007a1d843b18b2d1bba0f52070cc9f032602c42a0836f0a3a32b42d6859f0ec2057c44288411136382424e81f9092e0eac60885391d26189435b80050bce071c3bb871881630dbc0c980270b2616ac29d8cad0f2e07e46088e93048a001475440739872327c5d98269163609042d58c9710e632b41f2887d10ea01cc0ee83630112074c29e80a380b2203a039c4eb03263a643bb88370ce600140fc8d210735013658a8c391766129c0268ca500e6) (q (ReplayFast.packedGroup 6 0xc6466685e71e1e02b44bd81050a3e0c3c4c18129013e11fc68e898083ff185c25281c30236107418683ab05be075c69e8431089a04a406081f8839f11ac77c41c38206070c09b81ce83fb0c241be8d9483ef040c02c88428387070c0968103039f379442141c38206070c02c88bf0206118c6fb41c3922617dc6e6810396b6383c02e8103039e261a0bfc2f3059e370a081c9a902fe040c09588bc820726a40e18103122105fe0bf8910820707dc085812f00ba0c34160861705ba11cc4be85f905ee25140568c7902060a1c3438b9a83ef04bc02e89a90a3e073c4c38105061e04a405c812b117a0eac0fc81f7023507e630b84a5075e180a0fbc5f71ca6267a0e7cf0f1351070e4d4817f8012267a0b7c48309020b4a08dc11b16b6269208dc11b0f9a243a08dc059134d045e0f781e317f903ee3ed81e103de3072056c0f5051609fc7158e5680df0f240378bcf03d22df2037c1e503e23072035c06b00de0adc07e832706f901be056806f1e160d9c26584cd0992133c607806b0bfe12fc08b80fb0b7a37c208bc5ff0b6237c207dc5890ba502b6265806b1e160d9c03784cd0992133c60785ff0b7637c2037c06f00d607fc20b406f883a11e407e8f0b087626ec248862680d717fc26584c901fa11e420e806b0c5e02b40bf82b1055e01bc21d8511038603ec16a858281f711e4166824d086101be2ff80fd083a11e40bf82af056213142508a4f01f61e5c0e181c10a6214cc0378a4b08262afc183864081f7297452382d51a8102b60bf82b9056e01ac3178479039e03ec08b80ad14622a5c1c78430815b132c26684cf00d618bc15b82b9039e03ec25084bf07ce1e5c5238a691a82022432081f706120b8c0568e5c822f18bc08b879714d2093413141178e2e28c207dc4910942297431387970c82044c515406b9b4e05bc03885ff099e132c25f83e7039e115424886271376045c035829703f201c44dd8479099e133426584c907ce303c3ce406b85721f8407e85ff02fe0acc07484cf011213340108455043e03ec0358455099e1334010871701f5045e2ff80fd022e05fc157411782fe073c038816f0922189c4dd85ff099e133426584c901fa11e4158811b0a62303c3f482d50796035408b411b8bfe073c038816f0922189c4dd8455023507e62c4851a839f11e420e80fd07ce073a0b7c2010af201c41f380fd08f210740fc816f1546108c1ab416f8af20f9c07e847902161074310816f039f10ec219416f83f207742808291156e298454f8a8b02de2b0c2a681fd0a2629ac0c38d2510ee19fc3418a390cea34bc32b8e9f02b2073c51a8abd000600141ab836f00c907f622a85ff1be105be54f8a610a023acc28a8ac1152e29ac270816f069228d439c8e9f1dd628e455f82e50b4e07f2211c43b092226ec31243e788f226c2121c3e70485103e495805913f10fc62358668873f11ac1f683c71b210e6e1f8889c84d31f4461042638c422a8a038c09900e1039e13488791326225a038c0e704c61f04097807086e73774668407186e622641b9881b00e204cc1b9c13900e20e6c09c805901ce098c47f839f0bee20644748665038e203c1b9881087371ffc4f1881684c7103c038839b025e098a207c13907360e7e09787ea873704e41cf840f00e2050408f89b3073623b4465440f873e01c40a086ff10bd0e7e08f813900b2103c467846d138a1274038839e881f04e408f80710dfe041c207430189020c021cdc9e9073625221b0c3610465039e04c812f01cd098e211880a81cf050421e88170272039c0a0843d0d8a18ec2bc862b04c6206c2f387eb08da18342fb86050c621c6c2bf8d790952176222cc49d0d7d10f64d5807100b204ce22f8862823b127424d813281cf04e403880e7056a050408e880b0fd6108e6c68808823b047443186ff10a504764d787cf0bee10f423586cf023a108c3fc40e78282039c22c44618fc624fa22cc817100a206c40c88110bee2e32073c141027201c418980e6887b218c6d9884481cf26bc21e845f08b2039c47687ec88bf3b7c44340e788d6039a22cc7e3110910f643188611042217c3d7849d10b110ae4ce88168847127441a440f91ba016444f43fb881e0fec45b8954881f0fec56d818715c10fee57d88b7171d0fe6492890687eb2024004884a855b1414081c0f5091a040c15643cb95aa0f2c08b439f895a1b7c1cf82cf131e26da1cfc927073e24721f8ce37117d0f2e00a83ca87d7214463843e78cc621921f1c6d306c50d361a6834a8117166c04541fd831e07f206fc1a701bd00060c58000854700d44e4426f84de0a8a1efc423093102c60cc80b080a7067c02940c5818a26f2064c1b90191060e22c818285c722bc17141578682055a1ecc72d0e790eee0c8876a876312744584149832205221d5c61b1c250c6e17c831a87530fbc43243a58a3e21a212fc2f904bd0a166c4869d05260a146bf439f9b3e375a1cdc6ff139d0e4e28a85da86370c6c12fc6a704be34146b68483090235521c8c2ef06310e16238849f01de0d142158df885330be414c43839e1e202a1bfc257058d0d6e48a835a86bf2054438434b869620321adc37f123e245a1acc441038d0d3617c897886970bfc42a433f9e1e1fca02fc87d00be200a19bc8f30fd50a6e0d7829a8543291c34441cb8542072a0afc15f112d) (ReplayFast.packedGroup 6 0x1802193c1dd1a290c960ee8d1084bf077412f432199da017218fc57300b907d60fa805c83f707ec02e409b813601720f9c1f300b905860ee816084a3094402e41db83ba076a158c2b100b902be05783ac85770adc15d886f11360bc4098813b103236bc40042bb827e0bc215bc14105e10aa63698ef31b0e105c154855709ea0922129c2530575045e15b811718d90c5e21084d10c2611d2183c43700b90bfe3ad805c85f720f402e42f59e2a0172178c2f1128e04b444b42f192ea288204ec12b05e224bc04e863d128d027617884a701390bc6189813b0c810ba617388a283bf014417481e103be2942174ca8f03ca2922171c97101120062169c1dd15e90b4602c8804859f144c2b5405f80be20c2166c61700e20bd472a42bb80e2343215bcc2917da07a461040e39a66038a159cc9b175607b461841fd8aba0922003c00703f90ac600383728177001c05d40cb800e032a061c00701850abe00382e28523001c6ed40af800e02ba141c00719c109fe0038cfc84db001c29c4263800e377212fc0070e1d096600383a28493001c26b4021800e0082115c1f1160e06245ee420184022f1c0f28c18840307c40f48b7683a3321c5d28197161103860e88bad01c230ca0e8c1d103d607c462441d1978e07bc5c441c383a201720afccd7129e34ea0a7c2fb0931048652a8a5709310276230894a80d3057c034809d07da220a04ec06910fd00762bc805c8023027400887c9013a004400e80590f0604b43a540bd88da31fa04ec09d017a08dc09040bd829e1edc2fb8011003a070c05e822b00ba0bac085814d02a60fc42f3831f06fe08020a7c01d017a11b4172816f0492254c0a781531e1e184417987931ac204142f9830f0565092678787a48457070c0a8814d0af208aa05ec249017a1e4c095877a817b092478780bc8497369c0e340bd813a02f43bf42498492007404e80590f6d0926178801d0386097c0a8814d06320c7417382371ce20172115c2510031070e00e8011094e05340a98641115902f6095876c803b004405e801d02621e0c0e187ba817b048400e80bd026208dc1158793013a2fec3bf422b824208dc115809d13b636bc3db422b803a04ec3bd80090ee1080e125805c817b05440a9801d05da0b6c00880bd0f520bfc0988782817b05440a982ed05b60be417981310efd00760038011003a003c3e1820305f20bdc179878d0f421ecc08286170179080e00887c3024208dc10182e5013a1eca101c22b062e1a9c6b682028457183430886ed0f65080e38887e4840305340a98c1f17020a0c61b41c380121f22090c14d02a2006409086210f4504860a681531159006610182cd00b9004600c8151029a048411b832906420042090c07100ba05440a682cd06c605340a983250241027630b86ec803302740a8807100ba053400c825b0599006609e800f0032397204ec09d02a2054c16d814f0386164411580b70e89070e0a8815305b609643a2409d80e201740a8814d02a60ba404e81c304022e4c0f382cb07a20cbc090c621024108060e1807100ba0ba41688c67065e323a0e1c07100ba0ba40a8815317fa0cbc1e8409d80e201741748151029a054c04e83d916e102760a8814d013a0b445c181df174d02760a681531281025604a805c813333ac02e401b81320172008c07100ba2e941f581e51805001e003813d0022001e003824903861f6404e40078386006c19e8da90576001c09787ab0ede3634100424983860924098812f0f89092600d833d1b520aec04e82490ef21ed4476878e8493070c04e81410f79070e15d809d038609243da81310f5a00243c042499e1e02720e1c09d1e1e0aec04e874900b204b43c0409d80360cf404e87e702821f2c15d8da902621ee43be89530f29027600d833d057636a43dc877d013a1f2c4a98795025a1da204ec01b067a36a43be846d05761ee4308812f0f2a0bfc167817b0dbe1cbc258863507c215fc2d6401b8036070c04e84a70ed200243aa401b84da0aec00d87950f0a1e2c1b88780839f0be412f831c838709b404e801b000e098c0e18efb07c216b42bf858f0f8e1e445a987de8387006c13181cf023a09b415d8e1f0f561ec40e18b530dbe15fc1248124839f09b415d801b0f0a1e0417981ce84db027400841cf80361e543c587810f1e126c0e7409d827a0aec00d813f026e098c1f4811d095a1b7c04e87b900b21e0204ecd6d059e1e547828784803704b415d811f0ed2071c3a4846504da36f439586bd02f10046008801b00e20272136c2f30f121d3a131c75f0fcd093e127805c8493027c1a042018a3e1e7a0ffc51f028907de0f88b8e81f703ec3ed8bf703d2313a0e1c11d095d05be177839104da1a9c35586a31af205bc256411b86a2368a056c25f1319017602e80ad100e01740fb41038c2e34f202ec103049211b409e805d040202b40e1811b12263c3c48481ff0dc61af447d8e1c849302b41008137113908061248201020604f402e80591311092610080ad020604dc1cd849d117508060818059040204dc45f42018386046c09e805d05f2040c12f8059020e19c40bd872f0c6a15fc30b897f018e036c18e83090492055c46284d483ff02b408184ad093a2432056c12d015a04ac3f740ad825e01740ff80ad05e620ca056c84300ba07fc2fb810308da070c08d88b5021e))) (q (ReplayFast.packedGroup 6 0x97430b8251002e0c8c1038d3b05c10ece1ad831118ce0ecc63a85c718f50ece0f881e91736308c5ff439188c22c221abc07f08c22c5a19fc38f04690a1e5b48bc703222b6213ecca10a4a325213dcbdf1922159464c425f84be09ec51f8287149909ee13e827b14750cde4b587f2865b05e407880f510110ad62ae85510031097e5508a5105022902100c95302f305e43f5820100b2200a100c33702f30cb43f982010ae2075c1d5812f0fea097c40185f702f20bdc3f88a0f03f237340e34179825e1fd412f82b5116a043c0bc87f105d625620bcc32d0fe6097c23582010ae2075c1d58a0f03f205e219dc2eb0f350806100832d865a04bc3fa432d9e1e200a15ac80300ba1fd415a87f105ea0cfa15ac2b504be1fac37f83b308261fca15ac80300ba1fd46d987eb05fe0cfa157c70d038d097e09887fe84030c343f9413580163bca050c0a1026a01643b340a18ece04d41578737014223a40e340a1826a1cec12f8747055e1cdc236820108360cec15a84ad0dbe02843a0830b129e0eac05c81f8856b04d424e875284bf097c787874c855f04ac39d425f825e1cea0bcc179038d080639d8201025e1d32100c3bf0e76080412f812b0e6d097e09a846d08360cec28f87410bfa1dcc07a84430e8e1a8421b420185e60bdc24441358ece1d7409a813b0e6d04d63ae81350e9a36bc098873a826b1d743b381350e7600243a940818842113c22885b10a360a42038c1a1065d002e100832d0402248c02e825f02a23bb46a08089025e395430b813d06620f647368255003e07746c38039001615d42f082b5052e0abc67d80711d5a1074251849904c20fec0408bc5177e1b4456d408183d6020219aca5f03d62a7212fc92300ba080419883628403248c20c805d09ea188430f848f027a0cd40a0812f1dda08041c88357080e097a1abc3570842162212fc39100ba13d4310861f091e04f419a8eed06ae03fc091825f001a00dc2f082e109b10e46310848f066a3bb402e812f027a0d5c27a861f028208041c88407024600dc1b144079246291a1c8c451089e10840ef8291198a101a100c3d90722265410084bd1d5a0fac251803703be126225ec2010fae12f464f84d70d122a540f08a7e89af01440f08a92891f187c310805d01b60d5c12d81dd12460804247849909ae2ad226ccad50cd9135e02881e514bd13562ff8d710a35123e251848f094201a45198aad0242079453f44c7898e188426644cf8d122652266c3310831131e1998018895f1044257446588ca2bfa262cb23161e07a457544bd87c201a467380e68973150441642b7894e0ada1f1c371093105b61f1816c895f01a40a5c14b095e07a40f88b74895f305c0f28bc2859b2b2c0f48ad8840315543e984f51329058e100816280170034005856f1e3e34ec1664017802e003473644a983d22d8207dc0fb06c50f8e1f181e903ca2ed21f1cb7303e2304a00ecd870c5600742ba83e281f7248c07d431d85ee0c7435386ab1ada35e47358d6a8923087400c44379b3a10da246ceef012215c21f1c37307c5093e2ab899481db093c07644898e8e1cec3a08a0f0ead12061ec8dee88f7133c23d44178052105a0fec15103f909661848b5504b20b741d582730491054e0a985e104910af60c782bc839b06fc0e642af86120aba23fcf0f1241110625a84451172128477780910c2e2ce46c343858c72101409f8131094e0e144078873001221f21c2c639027e0e140e38405076d0e1609f847f088236bc1c28886888311fc09f81311022110440d447f827e04c409d84a7066d09c613882c088f7132c25f8257097111c62388af28727144c1c94465960e07a4571446192361fd20d8c1b108c22dbc0f88c0088c307940f48ba0880309fc524830394b607bc528427f84fe07ac0f88a9884ff2abc0f68a8e83cf1aec0288aaf03ce2942115c32509310236200858f011a18e471d41d383a631120b4ce8702d209fc115830284ff08ac567421f843e118413f8acc88c307b40f78ad0843f2be456c81eb1621074e0f88b86811b082423d84610802087c046815103a6119213fc1f115e1074e2ab81d30b7e13b445c827f092e1f54681862488f718e4718447983d62eea238c1eb15a511a60f58bb888c3070c104858f1a821182232c58f0412118620086390bb110c627c8430887b010433e8b5e83fb14340fe416f85ca05ba053c045014d0d160e38865068a219a1d4c3ef07ca24ca118c5070752065c5bf422f845e08c21d4c1990a0d0a761d4886c845f0a74117424b84961fca21bc30d1ca910c627985d68847146c124441789be0de41dd441384d60d22154c1390276190409d801f05e20aa42098d87082e11ac09585e713a2387449f871b093a2d9a20bc1371135104e09b82e510c10aa64fb87e3140507760ee82a887e30774365411b83ba1b0a081c1dd020501c60ee811a80bb01c402e43eb83ba368a1f1c1dd07c50f660ee8ee084ab077412a43d183ba18ba065c1dd01950f2e40e805c87931fa402e43bd83ba1ca21d7c1dd0da50e8e0ee866e8737077438241d383ba074a1c8c1dd1acd0e3e0ee89e686ff077469e416b83ba05aa1b9c1dd1a5106060ee818086e307741de435783ba39ea1a7c1dd069d03b6076805c8167077405943499c9201721a0c1dd1e250cf60ee8ed8865f0774691432983ba) (q (ReplayFast.packedGroup 6 0x10a40ed412383420b3a084c5cd0d5100360ee800d027a074444d400d83ba003419881ae801b077409e812f047607c410382370356006452e81e7060a3bbc24b87d504aa04bc09c8141027a08dc0d5801914ba079c0ec814d02ea322c0e081c9043a05b40ad8123001a1054084826d0bc6399a103c2d1106107c60ee812f028227620eec1dd094e04fc0b182ba83bb08dc0a680190c8207720f3c08903a70c941f141d1828204bc1788059103105b62d2859f02d906c616e822a835f007c0f78274835709fc181416d994e07ac5e54169801e26e20b1c23d017505360a681510031056e15981d303de07ac5e1414b8c52189414886408177056c05d4105894e052a05dc0bb02c6071a05dc0bb042621b4438817910ce041424e88471b1a215447d8892829706ac43640bb90ce21c40a580bb026205b2082c15b10e205a410983a510da219c24e8e590dc21a9436f8d6d0d82058c0e3841d020a12941df81af061612320d7c86d07ca0e9c24e88551b7a0bb4094809f143621941da8d3e835704c41af416d90da21bc0bc85f70c8205b442a81ab035e20341a586ce835f21b43a584a5020a058c0e3841d0d6e1994432895708ee10ec13182490c4e155430141ab8bee211c07a8dd705fa3914142872a82db17dc4368d870bce2fc44334169842605120b1c8710bee05e40b1898b1019058e4388179026223a4436415b90e2052e095813b101a01644364101904a0fbc4164077951a01da05dc80d10ba21c2007c25704a20574007408181760eb2027c03707d5003e0b485c70102094412d8257001e0afc0d8400f82d2171c12880810ba2173400781f104ba096c12b82370256013c176835d0c3a040408981b08203058c0f3814b03560dec080858510f20cec43e410188fa0e741d0845506fd013e007812b035e02040b485c704a217340b181e70ba2052c2dd81f104ba096c12b816d046a021c1c7835b06f615c4080815b08fa35741d0845b009d056e2c282eb05f2056c48241af84ba094400b800f04b602040b485c7041e0834095816d0b7606bc13d82db069906be20c866d0ae22b520b4c169040e003c07e82870b92170c040825d04a2095c00b8295090e3b9c1ce81d11906209417082eb035d0a5614e88ad15aa0a542b8429d9b0e2f4c2f28624850f05a4103800f01fa0a1c12e82510022106427a866d002e001c56a42878226003a13dc295052e08d2103c35701030944044830f0102173412141019456240a040c30f050e0814104825d04a2164c04083b3020102060448169001e0c3c1438205040e097412882570ba20b343148311010213ec1ce829d05d6056c13d81af104909ee64d827b162d0a7614385d104a202240f8800f02d20b341878629040e095c12d825d02560c4404084fb073a23142f38585053a0c8c4b08963088e257a14ec25b04ba0a741f843118112046c47a83e71cd90c3e007825104ba02cc1f3808902d235042ba85c704a2096426582cd19f50a1e10282070416097419f825081030b7412c85e100d701ac2f8400f83e2097412d814502d209440828311050e01bc2528105061e096c1888129001e095c10b820f058e0202155c68908e902062e1841909aa0aac27a80810d12054a007c087050e0974128800f1cba01ba143c25b050e095c12885c7058e06c2143c2870072096c12e81f102a2081c104808901860512166c61706e10a1e166805b0ba217341ce825704a209742e383b70412083c0a5816306f620940cb828702b50ede12d825d03e205a46fe814486b708241ad42cd82d2171c12882cd020a37f4188835b871e06aa166c1f104ba096c0a241f18c7207c2109c131094e101a0f8c25704ba094409d83d91bde096c20282130b920d6c20981ab83560b340f881e515d90d6e10985cf0b92094412e8405076e381412b813b07b237bc12d820506b6103c209c38508c1103e58a81f11649084e0b4813b04b6095c25a844b089a084c1638c3e84270944037813b04b6095c16384a1096a111434485b102d2106430f84751c76083c1098d1e880f0e141af43f1881e27d21c8c2bf08310cfe12a833e82030d6c1c881f1164a2cbc5f58cbd020232e21d9c0390d710e466558ca5192e2f942b28b1486b72f245df8b6b15b615945e7416984b6095c15f816886af01bc12842878412083c0b18287032212a2191c14b040a1ff2188c207041204a2170c25d04b6095c4114169802205a2121cef307e105a60b485c7048609441758c7082d3090c128825702ba097412881b10416081c10482550d720b8420c816906221294094844d08a626c419186171de607642e88b5708e90c8e47a86f086230c8c48a416984a206c410382e1040a097412b812b122a3bcc2e6816905ee207a170cc6718ea07c45cd424385c20c4409882430aea17242e185c7094a0974128825b04ae12041c8839d01e60d1c773837f08920d9c35b861f0aed090e12e825104ae12041ad82430c563bcc27e83af0361090e12e825104b6095c2dd85d10b9a0e741ab84610486119410388cc86b70c9c01c80b303610c46170825d04b6095c191835b06220ecc6e48144876701fc2308b008647097412d83230b8e16c42e481450882023471d82130ae10c8e779863902890b8612e825104b6095c09583b305c23bcc67285cd09fa06c4102825502d2208a170c5c71b0e) (ReplayFast.packedGroup 6 0x31b4064842502120a7c37340a9814e2c440558029035631b2053c05b01562c445d78027165600f40148cab02da07c40b48185014e064401e8029040a2f8c32686830cae198403080a90216047c0a2419180520642053cb2b181a02140c2820d014e068e5f181a318d9083601483bf078212bc2e88c9a83e300a40f98c0d0d1a06461df83c119361744208416d807a00a40b6816903e6303434683c117e505b65f98b5918da06ec0d18ca102922f8a094c16901570ccc655402981b600a2039c64d17c500a60558ca7186a0644014807302da04a4014807301ba326c5d780d51622009c0c280ab194e30d45f181e581a610f20b6c1a918d901ce0948baf005203545888027030a02ac6538c35018e2cac65084e1050e01ca014c129175e02ac6538c35018e2cac014816d1942065406e8c9b078225bc1ff896706f609b20b6c0ab02da035458880dd194e031c595802919360f044b783ff01a6259a0b6c129175e30d40c9826c825330d40b68be3025206340c78b1109163282094cc350156329c09481918b3e0a120c1c32f03e904a60638b2b0156329c326850b186a1914699869101aa04a41de8c6c825304a4588416d986a05b46508183033209b20c1c0ab02da072465080c7165630d465381830322079458880b1192a099419341e5805203640cf8c9b12ce0c9c1ba8c94832302ac0b681c9030632846538c35018e2cac01483ff04ca0c9c4b78c95078202c464d80d91621060e0558ca7186a031c59581f51d5e30320b6c1a1065e006a055c0ab17c605b401f8ca1186a02ac5f1816d01aa2c440cc802901ba326c2d3837b18da06744b38231003505b6055849117c502ae00d80ab0a1a05b400c82b502360224110822b195207045ac417d89de054a0b6c9d3015504a661a8ca1031e034612f82448157328413680dd193605245ac4057831a00ee02084928053083406a8b110076325402b8c9b06ee00a40c880c7165603440558caa81a32c4401e8237192a326c1bb80290b2632842eb81990e66089410e8651191a303432d808503ca0be405240ab807a164c2d98ca70782096c39986510cb2195c32d86c90d2e02ac1fb80ad048d015e01d8c9501aa2c441378cab194217442dc8c35194e02c40688b2a80ab06640c98ca1065e2eba01dc00f02fa328406a8b110322097461a819918da00ec06e85dd0bae0cc411385151d9e089410e8183052e323409482db0596240201dc0d502fa064402b805501ba2c44558803b175e05b400c403b9a4e00ec0f88b0282fb2abc558819116360e041c6825d02fa3b2c0e58c6c82fb32ac0c8825d02fa31b419881370589096e0c98c6d175e0ef40fa868d181906465f1826d04b606340c88c3504ce328212dc25d04e2096c1b7827f192a2c6c650828786f60a1606e8c9a84ff164c20b8377194209bc64d42718052009c138425b808209742c980630cb21b6c12d8ca1082e0a24138cc951a1e2eba12dc25b04cf1734655425b986a10f412d425d830a099c61a825d175e09c465085370a7609bc67b8c9b192a00bc06a8b1106ee031c59587330ca234cc63681a917c62d7c12d427181aa09c213dc1a717c509c628e826704ba00645d78b1101ba05b2137c5cb1955097600d825d04db0354588425d84ba164c12f8be304cb0674636425f9942105c4ea8c9484bb099c61a81850a760cf40d08b1b16222f8c64a8041005232ac2d985cb194e326c5af83770cf9096e65385b3195507961238ea70e6505b60138c9b0b2632842eb837b09c20eec0b641af84362f8a0b6c21d17c5033602380cd0e1101460288994829f02cc523412188a206ba057cc9718722cb46528cad01622c52028c051001615bc2a984d109a6132426080dd14661a240b686250966052a028c923015e01442a985510aaa0974250825f055502be2a9855500a212841ef84d1099213040a7825904ed01462aa831f0aa215bc26080511c120dcc2ab80af00d2036c0ef82a0815f15542ab855302421cd4521868880a3248c13284d30ade15442a9855509820c7c2ab825b07be02bc267812103ca0142132c4d30ade15442a9855509820c7c2ab825b07be02bc5558498815f02bc04b80e684bb0f6c1e983d6815f09bc05780e684b71284251840b04de0dcc52c4243801e096c049801b0aea090a12dc0fb00350406080882684af09c420c4251806e0d044e08ce484630c9c1ce422b89de032c0a982dc841b003c61a41fd801e0b8a0f8c44b1c15078601c80b280df01bc02e40a98152001405541dd8c7e0ada0edc5ed0bde092209ec1ef03d22cea09cc13d0271074659f81e11685072661a8ca10b3a329a09cc7230272313209ec72303de078460d413983d22fd2097c5a10b4e30d202fc4cd0c4201741998401027a297426381e705b20dfc24c81d902820cac26685e100be13bc0a981fd0a2608cc130815b025e34fc31d80e6825f133408ec4ef1a05017e2668141027a0174199840114ba131c0f382d906fe095410f8139025e0cc42f088f70462017c69f833300ba087c09e8139025e050419885e70be20fa431d84ef04620fe425c811d09561b8c35e81791aae38744b9405f80be0b441fc41c185160a345d741af889e1084211416f88da05ba0d5c1b902d105d60208379005222540314127824e120c180416d883a099200ac5cd037626e2009c013002a)))) (q (q (ReplayFast.packedGroup 6 0x3abc5954003800207ec0158c9b006e004c2bf802900062c4400285d7005a1cc409d84b8800b00040db800c800700040fd8c3503ea30340158c9b0b3e004c74982450006001434a86910caa038c0318be306f600fc650402b98da00ac5888027186a004c000857f006606d40ce81c917c62d7c699869101a100ce1f08bf3002600a40178823004e0f84000857f105a00cc0a2817908da12c437586ad06320bb41628dfd006a08b41798821038605ac6724035852e086c1e682cb104100ce00980290256081a017ccab066231b2015c001005a00d45f1802f008e009c61a802b181a153400080330afe00a4041811906de0e2c65081c9192a137c02782bc806b2abc5588190805f009c0158c0d000200cc61a801300522cac042816717c6067c512824106de0e2c6508c9509be3ae43798d2107463aea015c00103ea0004015802d836631b2015c1110001009e0008027035a31b2013c0ab000200a40b481fa802700040098185005200aa009c185000230d40098b110332015465081f50791004e0008037186a06142bf80290026014c5f1818f1942060c03b401380020614009815d03e9004e6368115030a00a40008037009230d4009857f155e2ac460680271942063c5f1804b045e145a013cc6d16b204540c28029000200dc02480eb1952004c5958aaf156213cc19781cd1a32231c2a1868b192a0dbc01640138002004c58881850052009c61a802b825207ea013c18503321e9c6504013800200a40c2803300421cc2006c7a700032ebc00680010026009c5888047030a2abc55881191942062c0d24027832606240264021822631b2009c029001a0004013801900262c4412a8047186a2ebc1518c9509d6056433d86db18da044c066836f072a3ae4650401380562f8c0068027003200045d78aaf156200845ac828118b6004c01a80c1005e079a01ac01900522abc5588ead079e00c624c82d903cd004e05f8013005f0b64067402b801a009c10d80188043009c61a8001175e2d7c69b8020804f31b45d7802b162200341078be31d8619fc33a802900020824010802f0d0a1b6c3418657181a15342858cab192a0ce43588041004e051c0148333002a3284270827d06f20b2424f86d500ca14a42fa842c805f00e41f5402b98da02ac000800d175e00a40dc81ab16b200ac0178593041e08245f18c0d01c6115c339864b194100be5d78b59005600a405581ab000200bc1b7839519421384281862c805f06e40148278800300345d7857f0052326c0178b11008e31b401d8001015606e402b81ab16b23284381802b09c2140c325867b0db6149c1b7837500f600d464a4001801a00bc5888c6d00b609ec0068c9b005e2c446368c350b3e01845d78ca10062021c0148113173a0dbc736800080c306fc02dc113018900ee5d7803b186a00640c381ae807706145d780571942062c01d405796b200a45578ab10062073465585cd1a8a0704654404d986a00ee1078be2805f2ebc026803b005e31b201dcc9b0afe328438184e10c8d00be026802f186a00345d7820f17c6062402e80270076042c4ff404d805e30d4026802918da06ec094404d805e30d45d78c9b0052328427080ab02d2022c0d1402f80b6326c0068baf0afe00a411b859f0326006401785d71c8e20ba017c00d046e00640d78baf0326326c01381e4801b2ebc5958073186a00640068b11004e064c0178c9b0782167c02682450d2a1a4433b86d9096e3a62026cc35193631b40268be3087a0dec0698ca0809b30d464d859f16560f042bf8029155e2ac402683dd07b60db424b821903620dfc14b8c9503aa02c4650404d911a3b74414402f965601cc61a800d16222ebc0c98027007a00bc085805700c22f8c329867500420134636402f965601cc61a800d16222ebc0c98027003200a40bc802f03c232540588ca118da01345f1843d06de00a45ac80ef038e3c1c65585cb082901360398c351656003458880290032078464a80b119422ebc0c981a9009a09bc417404d8052164c1cd8331195500be1f08c350326009c01480210cf219d432b86930e6609141b78593005d008620f815919420e2464a400d804200340398b2b04de32842818031186a2ebc0ca8019011200a45ac802b009a39b4325404d955e2ac43398d331d6a0692010c00d00e6006461a814d16562ebc2bf85d70b260224014825518fa0084025898517c5008664a8031005200840268da9038e2d6407c8427023a32a2026c03100f214ec6f7400d806201cc61a8b2b0afe00a40068c9b0782167c4468ce707ba039c1b6813b00f10036006804d034e31b2026c00d030a00c4039801901122cac5d7802917c60114758867f0cea39b41f0802902b232541c5802f97e61052006c03100e630d45958baf005200345f18045030e3ac433f8675005e056464a838b127a01fa017c073003202240148e6c801b00c40398c35175e00a40268a2519420dbc1c584e1032a3ae464a86f5005e19d40068cbe80e72cac5d78aaf1562029c58880a903e6303468c868b0c92032464d810900e605b40d2cbe30323037c6364073830a0694039416d8c9a062c22b8ca08213174465540c9801e029c58880a903e630345958d190d1e1b743728ca1037a00c40148aaf156232ac06485131a12354c1c383970396351464440c98afe00a45578ab1046a) (q (ReplayFast.packedGroup 6 0xaa019ca11006600d44998009140900ce0198933006b04b443a403380b22842018c30b05bd00be2df85c1005100b66188af106ee30ba015c13f1416181c5034029992e2c541bb8c9e804f0bac18d402380260082005c0270016017c198866c801704d40054021805200840118bb28043008413a4029987200846274027801601744e0871e804707b4000400b80ba008c1d78023004e002c037402784a6008c02e80fb00460ebc02e402380ba0ccc01184c71a820092011c3310666017449183731382130408d813900460a2c08b40258032100452e81e68047008c0008b3d03c62d02011c13d03a100860f781f6802f0c3416f4015897e132c0354013801a0d8c6a08a69002a004c2ed858f002d0076018894c8027004c00a83631a8229a4201801781223bba009c3631a82003400e801714d2002c15383fb004213d44a682d505b2004c2d7823304c2005424c401386c602cc01c8013073a208c1c2810080430d8c6a085571b0e0084110858d02a63952010c3630aae350430b800d003a054453485db004219b416a823304c2048424c402186c6350430b800d0bb6008400b800b000a29a400a840d1dde0f3c0ab82be804329a41fe80150555003600e801706c635042ab800b0b8216ac27680130042361c01282a707f6008c297817d00190096063813702ae0b12011c101011a1102009c013193d00861b18d410aae185c2d585c1003a005c53488ad19060b54119841902fa1e1c3638021083a22e423a83fb016e040200ec01706c635042ab81510016007427685130492003413985e1072100761b1821b043a176c00e8025004602ba012c24d08120782011c363043a176c00e821b004630ac1b1821b043a29a42c985631882312c54e8b8f1652314427580df0a062bec0cb8379007a149c2178b44804707ac5df8adb17922f440588b26802f0d8c01185c1002e071400ec0d904a9005e1b18557115a05cc0bb801d098609dc121801680470d8c2ab88ad1b4a008c10e85db035205f420c40239b4a22b41b18557004600760a9801c80470e64121825480431634363839306c1005619a8ab480272304623400d865222b2002c1410425000e64e8549161a32745ef8043186100060028003062600040148212800700042c98005005204140ee8caa800300046538013044230341128be304522cac1768005000600a4655863d027604140bc800d002a0a6440d401588e617dc31b87dd0e5623c435e85090c11004e6468005094e00046538029057600bc098834d0ae20c84105816318690036098800480070014001805d027606141638c6c80070004653800d0026000c61a4013800a00a411c81410175003600284a7057606140028029047630d40a08168800b00bc01480bb002600046538029000a205c44c8dc110be0c346728e550ae2088c0af4005800a003461a823d002632ac0008ca7005200540bc809d0b72163c64d812b004d00560008ca7155e2ac42ac8005001a30d40a68cab0c8208e40008ca7005216e42d9858f0b1a326c650801503fa18a413184ff192a3a74636819d03662f8c0ba8b10802b179c0ed8023055d004e014811f028a00140068c3502c60aa40008ca7002a32340148cab044a2f8c08f8b59028a16e42d98c9b19420524009401580520be405d400d800a32ac0008ca700520854646820b002a047c00640158002329c01482171656082c606821117c605a40c288f10a12328400a8c6c800b00046538029004a047c0028c35042a085c108820b191a2cac5f18c0d008a0214052865f0cba192469786ef1c9e12ec0b882ef01750016012812b000a061465580210002329c0158ca1068600b4588818d03262f8c0918bae805b32a4014807f18fa32541e281c7084e2d62015c029032a06640c7802a8043000465380290b7616cc61a8ca10332063c0ca802100572c445f18053175d00960028cab0002329c0148145004a16ec2d98c3500423282012c029028a00140008ca701760aa411f8c35042a082c646800d8ae20d32002c001194e32ac0128029000a051465583e1001a039c25c806916f610e2006c029000a05146558001194e16cc650800d01360d542198c95038e0d141ba880f16a621e2006c001194e32ac2d98ca10b2600a40a2810b06de0034015882d085601d40338b1080570dbc08580291d3a01d4588806700b2009e40983e5102100360a2843f01c900160958cab0002329c002800d004b326c2dc8640801b2cac0008ca7012a026c0148cab001a053461a80c30c82164c2d98ca1190a08945f1402383b601f2006c5bb040612e2002c001194e001410b8c34800b00046538cab0c8200142d98ca0800b2abc0148cab0002329c55883d5001a326c6368b59046e00145888025025e0dec0008ca70c3a32a426e83bb0045001606281b30009008e1138be280430664009c021162100362dc8e80800b088c00c40038b7632aa000c00500060004014800d033604a2006c013001a30d2009c005000600ac000857f00e2175a006c02b1936167c0028013000200a4132882e800b000c0158c9b00022f8c0138c350b3e00140068b1118da06d412f400d97c600140168000800b00040018327192a00ac64d8027186a167c009857f005220bc2eb8431067a0584588802306ee10f2001c02b1936004c00081fb03ea30d4606859f0006) (ReplayFast.packedGroup 6 0x56028801a801f00bc01a4007873a0a6c0044005800e0054007813b02f2009c0228473094e001415d81310c2e17dc00b809905ea0d24176832d07ea09ac149869b0d3a1c4c3958368802f009c30b8725021a0c1c4044015801e04ec0bc84a7000a04c400a8009002e0aec022823d004e185c392810d1022202418483ab069e0d6200bc00f094e001415d8045047a04ec0bc84730bce17dc1758668802b17dc00784a7000a0aec0228d9b002e1c72007c0270c2e00ac252812b02f2011401980370bee00c40e3841d007a0bac638803b118a003c0818373002a10d201ec02b05fe009a019c179004e0c2c72a826b00a6011401386170bd603bc1a987150d320a3c17583ca806323a448580f5109d00ae215804100b217dc2358dcd038e369c2f386af1021009e003802b004e00c402c803280630114015802708d617dc0bc80311d22211445a810f055a0c62018c02b004e01140bc8727101600c43a1846b0bee02846fe851f013e216c42c849d090a01b41d383b10dc21dd435f86a50bd21bf41dc403180561d140138031008a0bac056880b094a00f40bc88e9028631640e3884505da10746fe851f013e02e442d81d3009e2184169800f08f6009418b8290807b00ac013804505d602b4019c12b1015009e0138951008900c60138045000e254401981c7007e0d444ab8681000e0114018812b02f23c3c01e84730bee216424e84ad0dc61af430285e7083100fe0038045006200cc0e3812b1e1e208401e800900fe0cdc161852316122bfc43084e7160a0c542e68aee8067001c2fb8027008a3c3c6e6885e8063001c0138045008e00c4405885f104219ac23586b3021e179c1a9824a8063001c015cf0f0089009e022813b02f2009c6d78006804f001c0988383008900563108268800f001c002889b007e005411e813b02f204c440d802701e2071c23380ef05d636b2013c41d000e001444d803f002a08f425081311e0e206c174810310c5005600380150262206a00ac015004e214a00ac0150055009e00a82fb10c5005601f800702760802003c899002a206c09980151036001c01382fb10a5009e00382f4802b00fc0188015004d00c6018812b02f100c600a8863007e0bcc0218898802b0bfc003c01511361d9401f8033092a0154431861700ae214c18482dd04e600c40bc82b901fa001c1be853703020122018c05510c6185c01f805710a60bac44c80ad1036147c018888f038e355c2f386290ac629dc4434057807e226402b817905d6050a02bc05510c600cc11b88990256206c4c786df198e071c20e8da907a2040c01c814e80ab226402a81790256117c40d4055913200fc17982e70087221c24e80bc806700fc02a886305e6226401f804302f211b40198889093a221a02ac04302f200cc44c803f0636050c40d88531ab6014e01881c6808700cc44c803f02560c6c40d403385d600fa00ac593002900ae17a8862804f0b9443140158076226444d8765007e00cc0bc812b1036010c0e386b71b4e17bc01382b1002a221c01588528087226401981790256206c01d849b1d8a118c6d8886310a6361c779801509ea0962019c03b1132226c01f810b00a6010c44783ed0066013c6618863013e1b7c4a782a51035010e085803b0086014a027c3ed078e013a029c85300a600fc17b803718f5014e0bc885311320104029830d10c5014e0b7803e809f1b7c661404d980e30241bb837515ca302c19e85bf01ae0062005c00b04ad012e0058b7a8093002c0a5404780160d32022c00b0175010e00581fe8083002c0a2403f801621c201ec00b058d00ee0058640806f002c160400d8b7e003201ac9ad0b8a0a6a019c3ed0cce35bc6614027847a009a015c3f3024d005e3568aa6801300dc004801712762774019802b1c3e127450540338076005e00480370066005c09d847f006636bc0bf88d2801300cc0048017027604fc01a80331b5e05e2004c009005600ee09f887c801300dc01984a7001100de0198131002e04b443e4035827e04c44074033801600cc09688648067002c4948033005601644f84033801627ac09889290276237c4e389f0801300d400b80091275005e00b81370066028c01540178016005c0a28033802e3c3c015803b10ae00dc4a7809f141e0e7c019403788d6212418e823d05fd005e01580591e1e04b400585f70056248400b80370c2e190431285e717e224c201dc11f006e04b47878856806f005c49c8017025a21ea004c00b0c82361c2f3802b0012274450b4009801600ac3208d871de613d401b800914160fcc09389bf061228b201bc5e713a221f201ac017006900c630b84a50c0600c42af894f011e147c0fc4017805600ec01b803d0c2e0c341d5801703ae37940fc81c6807b17dc2358873093a04ac0bc84ad0dc61af466685e719ca361c2e2853c807700dc407803500b200aa01bc02b006a00dc2c085f700b224c424e81371142396437186bd199a179c6728dcd078624d201bc035025a00ac2fb803308d60164498849d075212141d384590dc2179c3528a5319c900d601a8037026e21f201bc93b11de0be4015867102f61cbc31a857f020e26fc0e7887d14163c6436f8125013e03b4237823912d100d60158035025623bc0a189bf016a21f201ac2eb05fd00ae015812d10f100ae49b8b511429002608f80590012))) (q (ReplayFast.packedGroup 4 0x32ec2a38cb480272c8c1bb8cb6801f0dec1ba8b1903d22b9a003cc3b06f2310a001c0db0009000600280db0002000c27b8051049a3b9c49180130c423472001c001000a000c00a84ed0065000e0028001001e00242048be9000623240038afd004500060028001003e04fc01d400181ba000400b85d90bae14ec0134017802e00640448a5d0802000406e814d056a046c563858d012200740038535019603fa00ec01d09f60a0a00bc00101ba2754001c00711920cba000c0dd00120004693800300510006004821f02b600041bd8b1b01c1000610f8001002e00b2001c5930012009c000814d0066172c2d985370a6200b413181ed03c60134017800317520ef4634400380020ddc5568aab02b6068400183bf019d00be0f6818515a206840638add16262c3407b8ac4804f035406d8027003600bc01a8019148e077c3448011006100d6193803381ba001a017c0db004e006c04b803313ae00ba019c1510aae00c606e8007068e0934773836703b60f0a017c01b004a04fc06e802b8076076452e84010bae163c16b402780360cbc013802b004a002e00d832f005629742008151012e04fc09b80c701ba076401d85b305ae0ffc37d836b01023ba422e800b01d100ae2df84ed049d009e00c8a4703be16fc27684ce802f056c0f683771751) (q (ReplayFast.packedGroup 3 0x3cc22a836506ce004423b8263198221ac51383de8003035406e800b0006248c1ce80090002001c009800f06ee2bdc0f58ad6801f11e461e4007873a0024000800f002e0dec2348006802f11c4000400f86ea0de458b400b8032002c004800301ba03540498001003a05544ea800f02ca001c0f78016801f000c004801d13aa0944007401d82b6087c1bd80e08033002c004800301ba03540008b1b13a6056c00e821e8017007c00189d3027e006401280210096002a00fc13f0006037406a839d13aa0064012802b0041004e5e081eb1885003e000800f098a004c1bb81e9182900761bb8b8503de2e140f58bbc802f) (ReplayFast.packedGroup 1 0x801b00090006002800b12460004005800309da003400a40018016037406a8001049a3b9c01c84f7068e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22963 : (runProg 6 (evenMask 217) (s22963,get4 s22963 0) p22963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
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
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h63 h64 h70 h78 h80 h87 h90 h94 h102 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s22963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4747 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u70 Z1140 70),(R Z5780 u124 124),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2083,(R Z7593 u28 28),Z2083,Z2083⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z193,(R (R Z4877 u8 8) u102 102),Z193,Z193⟩,⟨(R u26 Z1315 26),Z6430,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2300 45),(R Z7757 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3501⟩,⟨⟨(R u107 Z554 107),Z5197,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u63 Z1591 63),(R Z6840 u28 28),(R u63 Z1591 63),(R u63 Z1591 63)⟩,Z2575,Z3816⟩,⟨⟨Z982,Z5455,Z982,Z982⟩,⟨Z1866,(R Z7425 u94 94),Z1866,Z1866⟩,(R u63 Z2795 63),Z4212⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4788 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1189 87),(R Z5828 u102 102),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7643 u28 28) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u126 Z3195 126)⟩,⟨⟨Z315,Z4928,Z315,Z315⟩,⟨Z1394,(R Z6498 u94 94),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7787 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3579⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5259,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1656,(R Z6873 u64 64),Z1656,Z1656⟩,Z2646,Z3868⟩,⟨⟨Z1019,(R Z5484 u102 102),Z1019,Z1019⟩,⟨Z1888,(R Z7449 u28 28),Z1888,Z1888⟩,Z2852,Z4494⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4809 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1222 u8 8) u23 23),(R (R Z6198 u74 74) u94 94),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R u43 Z2224 43),(R Z7672 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u87 Z346 87),Z4991,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z6688 u64 64),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R u113 Z2507 113),Z3680⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5298,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7229 u74 74) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2677,(R Z4003 u8 8)⟩,⟨⟨Z1036,(R Z5681 u102 102),Z1036,Z1036⟩,⟨Z2006,Z7474,Z2006,Z2006⟩,Z2878,Z4564⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4855 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1240,(R Z6348 u64 64),Z1240,Z1240⟩,⟨(R u107 Z2241 107),Z7708,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3388⟩,⟨⟨(R u80 Z396 80),(R Z5013 u102 102),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R (R Z1517 u77 77) u94 94),(R Z6805 u64 64),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,(R u49 Z2526 49),Z3759⟩,⟨⟨Z932,Z5376,Z932,Z932⟩,⟨(R u43 Z1792 43),Z7398,(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2731,(R Z4034 u8 8)⟩,⟨⟨Z1097,Z5738,Z1097,Z1097⟩,⟨Z2049,(R Z7534 u94 94),Z2049,Z2049⟩,(R u113 Z2928 113),(R Z4684 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4772 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1177 87),(R Z5792 u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2094,(R Z7599 u94 94),Z2094,Z2094⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4883 u8 8),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u26 Z1325 26),(R Z6446 u64 64),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u45 Z2310 45),(R Z7764 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3519⟩,⟨⟨Z559,Z5211,Z559,Z559⟩,⟨(R u87 Z1609 87),(R (R Z6847 u28 28) u64 64),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u49 Z2579 49),Z3825⟩,⟨⟨Z992,(R Z5461 u124 124),Z992,Z992⟩,⟨Z1875,Z7429,Z1875,Z1875⟩,(R u87 Z2817 87),Z4228⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4792 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1194 87),(R Z5863 u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2176,(R Z7648 u28 28),Z2176,Z2176⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨(R (R Z324 u8 8) u23 23),(R Z4934 u124 124),(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨Z1399,(R Z6572 u94 94),Z1399,Z1399⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z7792 u94 94),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3616⟩,⟨⟨(R Z776 u77 77),Z5268,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1660,(R Z7117 u64 64),Z1660,Z1660⟩,Z2652,Z3882⟩,⟨⟨Z1024,(R Z5500 u124 124),Z1024,Z1024⟩,⟨(R u45 Z1899 45),(R Z7454 u94 94),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R Z2864 u64 64),Z4514⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4840 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1227 u8 8),Z6302,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u107 Z2228 107),Z7678,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3322⟩,⟨⟨(R u70 Z382 70),Z4996,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1466,(R Z6758 u74 74),Z1466,Z1466⟩,(R u113 Z2511 113),Z3696⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5304 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1744,(R (R Z7239 u74 74) u94 94),Z1744,Z1744⟩,(R u49 Z2682 49),(R Z4008 u8 8)⟩,⟨⟨Z1041,Z5694,Z1041,Z1041⟩,⟨(R Z2021 u47 47),(R Z7482 u64 64),(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z2882,(R Z4578 u124 124)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4861 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1253,Z6384,Z1253,Z1253⟩,⟨(R u43 Z2247 43),(R (R Z7734 u28 28) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3437⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z5017,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u26 Z1524 26),Z6812,(R u26 Z1524 26),(R u26 Z1524 26)⟩,(R u49 Z2531 49),Z3763⟩,⟨⟨(R Z957 u23 23),(R Z5387 u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1819 107),Z7407,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2757,(R (R Z4040 u8 8) u124 124)⟩,⟨⟨Z1104,(R Z5744 u124 124),Z1104,Z1104⟩,⟨Z2054,Z7552,Z2054,Z2054⟩,(R u26 Z2950 26),(R Z4712 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4776 u8 8) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1181 87),(R Z5799 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2099 u102 102),(R (R Z7604 u64 64) u94 94),(R Z2099 u102 102),(R Z2099 u102 102)⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R u65 Z239 65),(R Z4889 u8 8),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1360,(R Z6460 u94 94),Z1360,Z1360⟩,⟨(R u109 Z2320 109),(R Z7776 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3545⟩,⟨⟨Z599,Z5217,Z599,Z599⟩,⟨(R Z1621 u127 127),(R Z6852 u94 94),(R Z1621 u127 127),(R Z1621 u127 127)⟩,(R u113 Z2604 113),Z3854⟩,⟨⟨Z999,Z5467,Z999,Z999⟩,⟨Z1880,(R Z7434 u28 28),Z1880,Z1880⟩,(R Z2834 u127 127),Z4240⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4796 u8 8) u124 124),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u87 Z1198 87),Z5984,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R (R Z2203 u74 74) u110 110),(R Z7654 u94 94),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩,⟨⟨(R u87 Z332 87),(R Z4944 u102 102),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1411,(R Z6588 u94 94),Z1411,Z1411⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7802 u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3633⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z5277 u102 102),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u80 Z1670 80),(R Z7191 u74 74),(R u80 Z1670 80),(R u80 Z1670 80)⟩,Z2661,Z3886⟩,⟨⟨Z1028,Z5657,Z1028,Z1028⟩,⟨Z1955,(R Z7459 u94 94),Z1955,Z1955⟩,Z2870,Z4532⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4845 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1231 87),(R Z6314 u94 94),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2233 107),(R Z7686 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3351⟩,⟨⟨(R u80 Z388 80),Z5002,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1477,(R Z6784 u94 94),Z1477,Z1477⟩,(R u113 Z2515 113),Z3716⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5317,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1772,(R (R Z7253 u28 28) u74 74),Z1772,Z1772⟩,(R u113 Z2708 113),(R (R Z4018 u8 8) u102 102)⟩,⟨⟨(R u87 Z1070 87),Z5708,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2032,(R Z7487 u64 64),Z2032,Z2032⟩,Z2886,Z4604⟩⟩,⟨⟨⟨Z185,(R (R Z4865 u8 8) u124 124),Z185,Z185⟩,⟨Z1292,Z6406,Z1292,Z1292⟩,⟨(R u43 Z2251 43),(R (R (R Z7740 u28 28) u64 64) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3467⟩,⟨⟨(R u43 Z519 43),(R Z5030 u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1575,(R Z6820 u94 94),Z1575,Z1575⟩,(R u113 Z2551 113),Z3773⟩,⟨⟨(R Z962 u23 23),Z5404,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1841,(R Z7414 u94 94),Z1841,Z1841⟩,Z2764,(R Z4090 u102 102)⟩,⟨⟨Z1113,(R Z5758 u124 124),Z1113,Z1113⟩,⟨Z2061,Z7570,Z2061,Z2061⟩,(R (R Z2996 u90 90) u124 124),(R Z4739 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4780 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1185 87),(R Z5818 u102 102),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7623,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R (R Z4895 u8 8) u124 124),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1389,Z6478,Z1389,Z1389⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z7782 u94 94),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3564⟩,⟨⟨(R u45 Z631 45),Z5252,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z6865,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,(R u113 Z2617 113),Z3861⟩,⟨⟨Z1008,(R Z5473 u102 102),Z1008,Z1008⟩,⟨Z1884,(R (R Z7444 u28 28) u94 94),Z1884,Z1884⟩,Z2844,(R Z4304 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4805 u8 8) u102 102),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1212,(R Z6168 u64 64),Z1212,Z1212⟩,⟨(R u43 Z2213 43),(R (R Z7659 u64 64) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u87 Z340 87),Z4956,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1447,Z6606,Z1447,Z1447⟩,⟨(R u49 Z2491 49),(R Z7829 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3651⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z5281,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7201 u64 64) u74 74),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2670,(R Z3976 u8 8)⟩,⟨⟨Z1032,(R Z5664 u102 102),Z1032,Z1032⟩,⟨(R Z1967 u6 6),Z7468,(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2874,(R Z4544 u124 124)⟩⟩,⟨⟨⟨Z139,(R (R Z4851 u8 8) u102 102),Z139,Z139⟩,⟨(R u87 Z1235 87),Z6332,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u107 Z2237 107),(R (R Z7696 u28 28) u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3359⟩,⟨⟨(R u70 Z392 70),Z5007,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1510,Z6789,Z1510,Z1510⟩,Z2522,Z3724⟩,⟨⟨Z906,(R Z5324 u124 124),Z906,Z906⟩,⟨Z1781,(R (R Z7261 u74 74) u94 94),Z1781,Z1781⟩,(R u113 Z2718 113),(R Z4026 u8 8)⟩,⟨⟨(R u87 Z1083 87),Z5712,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2044,(R (R Z7522 u28 28) u94 94),Z2044,Z2044⟩,Z2890,Z4652⟩⟩,⟨⟨⟨Z189,(R Z4871 u8 8),Z189,Z189⟩,⟨(R Z1305 u90 90),Z6418,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2272 107),(R Z7746 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3495⟩,⟨⟨(R u107 Z542 107),(R Z5044 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u63 Z1582 63),Z6825,(R u63 Z1582 63),(R u63 Z1582 63)⟩,(R u113 Z2555 113),Z3799⟩,⟨⟨Z970,(R Z5412 u124 124),Z970,Z970⟩,⟨Z1853,Z7419,Z1853,Z1853⟩,(R u126 Z2775 126),Z4104⟩,⟨⟨(R u70 Z1131 70),(R (R Z5765 u102 102) u124 124),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z2075 u8 8),(R Z7579 u94 94),(R Z2075 u8 8),(R Z2075 u8 8)⟩,(R u43 Z3009 43),(R (R Z4743 u8 8) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4748 u8 8) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1143 u94 94),(R Z5783 u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2085,(R (R Z7596 u28 28) u64 64),Z2085,Z2085⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z194,(R (R Z4878 u8 8) u102 102),Z194,Z194⟩,⟨(R u26 Z1316 26),Z6434,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 Z2301 45),(R (R Z7758 u28 28) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3505⟩,⟨⟨(R u107 Z556 107),Z5198,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1599,(R Z6842 u28 28),Z1599,Z1599⟩,(R u49 Z2576 49),Z3817⟩,⟨⟨Z986,Z5457,Z986,Z986⟩,⟨Z1869,Z7426,Z1869,Z1869⟩,(R u63 Z2801 63),Z4214⟩⟩,⟨⟨⟨Z35,(R Z4789 u8 8),Z35,Z35⟩,⟨(R u87 Z1190 87),Z5843,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7644 u28 28),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨Z318,Z4931,Z318,Z318⟩,⟨Z1395,(R Z6540 u28 28),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7788 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3589⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5262,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u80 Z1657 80),Z6874,(R u80 Z1657 80),(R u80 Z1657 80)⟩,Z2648,Z3875⟩,⟨⟨Z1020,Z5490,Z1020,Z1020⟩,⟨Z1889,(R Z7451 u28 28),Z1889,Z1889⟩,Z2853,Z4496⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4810 u8 8) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1223 u23 23),Z6296,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R (R u43 Z2225 43) u47 47),Z7673,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z3318⟩,⟨⟨Z348,Z4992,Z348,Z348⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z6708 u64 64),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,(R u113 Z2508 113),Z3683⟩,⟨⟨(R u80 Z821 80),Z5299,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1731,(R Z7234 u74 74),Z1731,Z1731⟩,(R Z2678 u124 124),(R Z4005 u8 8)⟩,⟨⟨Z1037,(R Z5682 u102 102),Z1037,Z1037⟩,⟨(R Z2017 u47 47),Z7475,(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z2879,Z4570⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4856 u8 8) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1242,Z6350,Z1242,Z1242⟩,⟨(R u43 Z2243 43),(R Z7711 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3432⟩,⟨⟨(R u80 Z397 80),Z5014,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1518 u77 77),(R Z6808 u28 28),(R Z1518 u77 77),(R Z1518 u77 77)⟩,(R u49 Z2528 49),Z3760⟩,⟨⟨(R Z933 u90 90),Z5377,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1807,(R Z7401 u28 28),Z1807,Z1807⟩,Z2734,(R Z4036 u8 8)⟩,⟨⟨Z1099,Z5739,Z1099,Z1099⟩,⟨Z2050,(R Z7535 u94 94),Z2050,Z2050⟩,(R u113 Z2934 113),Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4773 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1178 87),(R (R Z5793 u102 102) u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2096 u102 102),(R Z7600 u94 94),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4884 u8 8),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u26 Z1326 26),(R Z6448 u64 64),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u45 Z2311 45),(R (R Z7765 u28 28) u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3521⟩,⟨⟨Z565,Z5212,Z565,Z565⟩,⟨Z1610,(R Z6849 u94 94),Z1610,Z1610⟩,(R u49 Z2588 49),Z3827⟩,⟨⟨Z993,Z5464,Z993,Z993⟩,⟨Z1876,Z7430,Z1876,Z1876⟩,Z2819,Z4232⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4793 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1195 87),Z5972,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2177,(R (R Z7651 u28 28) u64 64),Z2177,Z2177⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z4937,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1407,(R Z6578 u94 94),Z1407,Z1407⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7793 u64 64) u94 94),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3618⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z5269 u102 102),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u80 Z1661 80),(R Z7141 u94 94),(R u80 Z1661 80),(R u80 Z1661 80)⟩,Z2653,Z3883⟩,⟨⟨Z1025,(R Z5503 u124 124),Z1025,Z1025⟩,⟨(R u109 Z1930 109),(R Z7455 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2867,Z4516⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4841 u8 8) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1228 87),Z6304,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u107 Z2229 107),(R Z7681 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3325⟩,⟨⟨(R u70 Z383 70),Z4997,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1467,Z6780,Z1467,Z1467⟩,(R u113 Z2512 113),Z3708⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5307 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,(R Z7246 u74 74),Z1754,Z1754⟩,(R u49 Z2688 49),(R Z4010 u8 8)⟩,⟨⟨(R Z1063 u23 23),(R Z5695 u124 124),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z2022 u47 47),Z7483,(R Z2022 u47 47),(R Z2022 u47 47)⟩,Z2883,(R Z4580 u124 124)⟩⟩,⟨⟨⟨Z176,(R Z4862 u8 8),Z176,Z176⟩,⟨Z1254,(R Z6400 u64 64),Z1254,Z1254⟩,⟨(R u43 Z2248 43),(R (R Z7735 u28 28) u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3460⟩,⟨⟨(R u26 Z462 26),(R Z5018 u124 124),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 Z1530 26),Z6813,(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R u49 Z2532 49),Z3764⟩,⟨⟨(R Z958 u23 23),(R Z5392 u102 102),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1827 107),(R Z7410 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2759 u62 62),Z4056⟩,⟨⟨Z1106,(R Z5753 u102 102),Z1106,Z1106⟩,⟨Z2055,(R Z7563 u64 64),Z2055,Z2055⟩,(R u26 Z2962 26),(R Z4734 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4777 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1182 87),Z5807,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2100,Z7608,Z2100,Z2100⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R Z4890 u8 8),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R Z1383 u28 28),Z6470,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2322 109),(R Z7777 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3546⟩,⟨⟨(R u80 Z608 80),(R Z5219 u124 124),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1625,(R Z6853 u94 94),Z1625,Z1625⟩,(R u113 Z2605 113),Z3858⟩,⟨⟨Z1001,Z5468,Z1001,Z1001⟩,⟨Z1881,(R Z7435 u94 94),Z1881,Z1881⟩,Z2840,(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4802 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1199 87),Z6012,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R (R Z2204 u74 74) u110 110),(R Z7655 u94 94),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩,⟨⟨Z333,Z4946,Z333,Z333⟩,⟨Z1412,(R (R Z6597 u64 64) u94 94),Z1412,Z1412⟩,⟨(R u80 Z2481 80),(R Z7814 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3635⟩,⟨⟨(R u80 Z812 80),Z5278,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u80 Z1671 80),(R (R Z7192 u28 28) u74 74),(R u80 Z1671 80),(R u80 Z1671 80)⟩,Z2664,(R Z3962 u124 124)⟩,⟨⟨Z1029,Z5658,Z1029,Z1029⟩,⟨Z1964,(R (R Z7460 u64 64) u94 94),Z1964,Z1964⟩,Z2871,Z4534⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4846 u8 8) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1232 87),(R Z6316 u94 94),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2234 107),(R (R Z7688 u28 28) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3352⟩,⟨⟨Z389,Z5003,Z389,Z389⟩,⟨Z1489,Z6786,Z1489,Z1489⟩,(R u113 Z2517 113),Z3718⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5319 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1778 u102 102),(R (R Z7255 u28 28) u74 74),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R u113 Z2712 113),(R (R Z4019 u8 8) u102 102)⟩,⟨⟨(R u87 Z1072 87),(R Z5709 u102 102),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2035,(R Z7488 u64 64),Z2035,Z2035⟩,Z2887,(R Z4612 u124 124)⟩⟩,⟨⟨⟨Z186,(R (R Z4868 u8 8) u102 102),Z186,Z186⟩,⟨Z1293,(R Z6410 u28 28),Z1293,Z1293⟩,⟨(R u43 Z2252 43),(R Z7742 u28 28),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3488⟩,⟨⟨(R u43 Z521 43),(R Z5031 u102 102),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u63 Z1576 63),Z6822,(R u63 Z1576 63),(R u63 Z1576 63)⟩,(R u113 Z2552 113),Z3793⟩,⟨⟨(R u87 Z967 87),(R Z5405 u124 124),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1847,Z7415,Z1847,Z1847⟩,(R u126 Z2769 126),Z4096⟩,⟨⟨(R u70 Z1124 70),(R Z5762 u102 102),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2063,Z7574,Z2063,Z2063⟩,Z2999,(R Z4740 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4781 u8 8) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1186 87),(R Z5819 u102 102),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z7628,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z4898 u8 8) u124 124),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1390,Z6480,Z1390,Z1390⟩,⟨(R u45 Z2330 45),(R Z7783 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3572⟩,⟨⟨(R u45 Z633 45),Z5253,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6869,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,Z2626,Z3863⟩,⟨⟨Z1016,Z5477,Z1016,Z1016⟩,⟨Z1885,(R Z7445 u28 28),Z1885,Z1885⟩,Z2846,Z4329⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4806 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1214,(R Z6174 u74 74),Z1214,Z1214⟩,⟨(R u43 Z2214 43),Z7667,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u87 Z342 87),(R Z4958 u102 102),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1456,Z6608,Z1456,Z1456⟩,⟨(R u49 Z2495 49),Z7833,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3654⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z5282 u124 124),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7215 u74 74),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2673,(R Z3983 u8 8)⟩,⟨⟨Z1033,Z5666,Z1033,Z1033⟩,⟨(R Z1968 u6 6),Z7469,(R Z1968 u6 6),(R Z1968 u6 6)⟩,Z2875,(R Z4558 u102 102)⟩⟩,⟨⟨⟨Z141,(R Z4852 u8 8),Z141,Z141⟩,⟨(R u87 Z1236 87),Z6334,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2238 107),(R Z7701 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3382⟩,⟨⟨(R u80 (R u70 Z393 70) 80),Z5008,(R u80 (R u70 Z393 70) 80),(R u80 (R u70 Z393 70) 80)⟩,⟨(R (R Z1513 u77 77) u94 94),(R Z6792 u64 64),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,(R u49 Z2523 49),Z3739⟩,⟨⟨Z922,Z5363,Z922,Z922⟩,⟨(R Z1782 u102 102),(R (R Z7263 u74 74) u94 94),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u113 Z2719 113),(R Z4028 u8 8)⟩,⟨⟨Z1093,Z5713,Z1093,Z1093⟩,⟨Z2046,(R Z7526 u28 28),Z2046,Z2046⟩,Z2891,Z4656⟩⟩,⟨⟨⟨Z190,(R Z4872 u8 8),Z190,Z190⟩,⟨(R u26 Z1312 26),Z6422,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2273 107),(R (R Z7747 u28 28) u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3496⟩,⟨⟨(R u107 Z547 107),Z5047,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1584,(R Z6828 u64 64),Z1584,Z1584⟩,(R u113 Z2556 113),Z3800⟩,⟨⟨Z971,Z5443,Z971,Z971⟩,⟨Z1856,Z7421,Z1856,Z1856⟩,(R u126 Z2778 126),(R Z4110 u124 124)⟩,⟨⟨(R u70 Z1133 70),Z5769,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2080,Z7584,Z2080,Z2080⟩,(R u63 (R u43 Z3011 43) 63),(R Z4744 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4768 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1175 87),(R Z5789 u102 102),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2092,(R Z7597 u94 94),Z2092,Z2092⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u1 Z206 1),(R (R Z4879 u8 8) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1317 26),Z6438,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 Z2308 45),(R Z7759 u28 28),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3506⟩,⟨⟨(R u107 Z557 107),Z5199,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u87 Z1600 87),(R Z6843 u28 28),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u49 Z2577 49),Z3818⟩,⟨⟨Z989,Z5458,Z989,Z989⟩,⟨Z1870,Z7427,Z1870,Z1870⟩,(R u63 Z2804 63),Z4216⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4790 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1192 87),Z5853,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2155,(R Z7646 u28 28),Z2155,Z2155⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4932,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1397,(R Z6545 u28 28),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7790 u64 64) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3613⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5263,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1658,(R Z6880 u64 64),Z1658,Z1658⟩,Z2650,Z3880⟩,⟨⟨Z1021,Z5494,Z1021,Z1021⟩,⟨Z1890,(R (R Z7452 u28 28) u64 64),Z1890,Z1890⟩,Z2856,(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4838 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1224 u8 8) u23 23),Z6298,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨(R u107 Z2226 107),Z7674,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3320⟩,⟨⟨(R u70 Z380 70),Z4993,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1464 u124 124),(R Z6739 u94 94),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u113 Z2509 113),Z3684⟩,⟨⟨(R u80 Z828 80),(R Z5300 u124 124),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1742,(R (R Z7237 u64 64) u74 74),Z1742,Z1742⟩,(R Z2679 u124 124),(R Z4006 u8 8)⟩,⟨⟨Z1038,(R (R Z5684 u102 102) u124 124),Z1038,Z1038⟩,⟨(R Z2018 u47 47),(R Z7478 u64 64),(R Z2018 u47 47),(R Z2018 u47 47)⟩,Z2880,Z4572⟩⟩,⟨⟨⟨Z165,(R Z4859 u8 8),Z165,Z165⟩,⟨Z1245,Z6356,Z1245,Z1245⟩,⟨(R u43 Z2245 43),(R Z7732 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3433⟩,⟨⟨Z398,Z5015,Z398,Z398⟩,⟨(R u26 Z1520 26),(R Z6809 u94 94),(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u49 Z2529 49),Z3761⟩,⟨⟨(R Z934 u90 90),(R Z5382 u102 102),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1815 107),(R Z7402 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2750,(R (R Z4038 u8 8) u124 124)⟩,⟨⟨Z1100,(R Z5740 u124 124),Z1100,Z1100⟩,⟨Z2051,(R (R Z7538 u64 64) u94 94),Z2051,Z2051⟩,(R u113 Z2937 113),(R Z4698 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4774 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1179 87),Z5797,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2097 u102 102),(R Z7601 u94 94),(R Z2097 u102 102),(R Z2097 u102 102)⟩,Z3105⟩,⟨⟨(R u65 Z232 65),(R Z4885 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1327 26),(R Z6456 u28 28),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z7772 u94 94),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3524⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5214 u102 102),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u87 Z1612 87),(R Z6850 u94 94),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2602 113),Z3830⟩,⟨⟨Z995,(R Z5465 u102 102),Z995,Z995⟩,⟨Z1877,Z7432,Z1877,Z1877⟩,(R u87 Z2820 87),Z4234⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4794 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1196 87),Z5976,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2178,(R Z7652 u94 94),Z2178,Z2178⟩,(R u63 Z3222 63)⟩,⟨⟨(R u87 Z329 87),Z4942,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1408,(R Z6580 u94 94),Z1408,Z1408⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7795 u64 64) u94 94),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3619⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z5272,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u80 Z1668 80),(R (R Z7144 u64 64) u94 94),(R u80 Z1668 80),(R u80 Z1668 80)⟩,Z2654,Z3884⟩,⟨⟨Z1026,Z5653,Z1026,Z1026⟩,⟨(R u109 Z1931 109),(R Z7456 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2868,(R Z4524 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4843 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1229 87),Z6306,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u107 Z2230 107),Z7683,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3327⟩,⟨⟨(R u80 Z384 80),Z4998,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1468,Z6781,Z1468,Z1468⟩,(R u113 Z2513 113),Z3710⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5315,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,(R (R Z7247 u64 64) u74 74),Z1755,Z1755⟩,(R u49 Z2694 49),(R Z4011 u8 8)⟩,⟨⟨(R Z1064 u23 23),Z5698,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2025,Z7484,Z2025,Z2025⟩,Z2884,(R Z4592 u102 102)⟩⟩,⟨⟨⟨Z177,(R Z4863 u8 8),Z177,Z177⟩,⟨(R u26 Z1255 26),Z6402,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2249 43),(R (R Z7737 u28 28) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3463⟩,⟨⟨(R u26 Z473 26),Z5023,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1572,Z6814,Z1572,Z1572⟩,(R u113 Z2549 113),Z3765⟩,⟨⟨(R Z959 u23 23),(R Z5393 u102 102),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1828 107),Z7411,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2760 u62 62),Z4078⟩,⟨⟨Z1108,Z5754,Z1108,Z1108⟩,⟨Z2057,(R Z7568 u28 28),Z2057,Z2057⟩,(R u126 Z2978 126),(R Z4735 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4778 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1183 87),(R Z5808 u124 124),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z2101 u102 102),Z7613,(R Z2101 u102 102),(R Z2101 u102 102)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z4891 u8 8) u124 124),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1387,Z6472,Z1387,Z1387⟩,⟨(R u109 Z2323 109),(R Z7778 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3547⟩,⟨⟨Z611,Z5247,Z611,Z611⟩,⟨Z1627,(R (R Z6855 u64 64) u94 94),Z1627,Z1627⟩,(R u113 Z2614 113),Z3859⟩,⟨⟨Z1002,Z5469,Z1002,Z1002⟩,⟨Z1882,Z7442,Z1882,Z1882⟩,Z2841,(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4803 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1200 87),(R Z6028 u64 64),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R (R Z2206 u74 74) u110 110),(R Z7656 u94 94),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩,⟨⟨(R u87 Z334 87),Z4954,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1444,(R (R Z6598 u64 64) u94 94),Z1444,Z1444⟩,⟨(R Z2482 u110 110),Z7819,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3639⟩,⟨⟨(R u80 Z813 80),Z5279,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1673 u94 94),(R (R Z7193 u74 74) u94 94),(R Z1673 u94 94),(R Z1673 u94 94)⟩,Z2666,(R Z3974 u8 8)⟩,⟨⟨Z1030,Z5659,Z1030,Z1030⟩,⟨(R Z1965 u6 6),Z7464,(R Z1965 u6 6),(R Z1965 u6 6)⟩,Z2872,Z4536⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4849 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1233 87),Z6326,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u107 Z2235 107),(R Z7690 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3353⟩,⟨⟨(R u80 (R u70 Z390 70) 80),(R Z5004 u102 102),(R u80 (R u70 Z390 70) 80),(R u80 (R u70 Z390 70) 80)⟩,⟨Z1503,Z6787,Z1503,Z1503⟩,(R u113 Z2518 113),Z3719⟩,⟨⟨Z883,Z5321,Z883,Z883⟩,⟨(R Z1779 u102 102),(R (R (R Z7256 u28 28) u64 64) u74 74),(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R u113 Z2713 113),(R (R Z4020 u8 8) u102 102)⟩,⟨⟨Z1077,Z5710,Z1077,Z1077⟩,⟨Z2038,(R Z7502 u28 28),Z2038,Z2038⟩,Z2888,(R Z4632 u102 102)⟩⟩,⟨⟨⟨Z187,(R Z4869 u8 8),Z187,Z187⟩,⟨(R Z1302 u90 90),(R Z6414 u94 94),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2269 107),(R Z7744 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3489⟩,⟨⟨(R u43 Z522 43),Z5042,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1578,Z6823,Z1578,Z1578⟩,(R u113 Z2553 113),Z3794⟩,⟨⟨(R u87 Z968 87),Z5408,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1849,Z7417,Z1849,Z1849⟩,(R u126 Z2771 126),Z4100⟩,⟨⟨(R u70 Z1127 70),(R Z5763 u102 102),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2066,Z7576,Z2066,Z2066⟩,(R u43 Z3002 43),(R Z4741 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4784 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1187 87),(R Z5823 u102 102),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7629 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u126 Z3185 126)⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z4922,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1391,(R Z6490 u64 64),Z1391,Z1391⟩,⟨(R u45 Z2331 45),(R Z7784 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3575⟩,⟨⟨(R u45 Z634 45),(R Z5255 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6870,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,Z2628,Z3864⟩,⟨⟨Z1017,(R Z5482 u102 102),Z1017,Z1017⟩,⟨Z1886,(R Z7447 u28 28),Z1886,Z1886⟩,Z2847,Z4331⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4807 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1216,(R Z6182 u74 74),Z1216,Z1216⟩,⟨(R u43 Z2222 43),Z7668,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u87 Z343 87),Z4961,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1460 u90 90),(R Z6652 u64 64),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u49 Z2505 49),(R Z7845 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3672⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z5286 u102 102),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7218 u74 74) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2675 u124 124),(R Z3984 u8 8)⟩,⟨⟨Z1034,Z5667,Z1034,Z1034⟩,⟨(R Z1969 u6 6),Z7470,(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2876,(R Z4560 u102 102)⟩⟩,⟨⟨⟨Z150,(R Z4853 u8 8),Z150,Z150⟩,⟨(R u87 Z1237 87),Z6336,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u107 Z2239 107),(R Z7703 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3384⟩,⟨⟨(R u80 (R u70 Z394 70) 80),(R Z5009 u124 124),(R u80 (R u70 Z394 70) 80),(R u80 (R u70 Z394 70) 80)⟩,⟨(R (R Z1515 u77 77) u94 94),(R Z6797 u94 94),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,(R u49 Z2524 49),Z3756⟩,⟨⟨(R Z930 u90 90),Z5373,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1784,(R (R (R Z7264 u64 64) u74 74) u94 94),Z1784,Z1784⟩,(R u113 Z2720 113),(R Z4031 u8 8)⟩,⟨⟨Z1095,(R Z5722 u124 124),Z1095,Z1095⟩,⟨Z2047,(R Z7527 u28 28),Z2047,Z2047⟩,Z2892,(R Z4664 u124 124)⟩⟩,⟨⟨⟨Z191,(R (R Z4873 u8 8) u124 124),Z191,Z191⟩,⟨(R u26 Z1313 26),Z6426,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2277 107),(R Z7754 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3498⟩,⟨⟨(R u107 Z548 107),(R Z5048 u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u63 Z1585 63),Z6833,(R u63 Z1585 63),(R u63 Z1585 63)⟩,(R u113 Z2557 113),Z3810⟩,⟨⟨(R u87 Z979 87),Z5449,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1858,(R Z7422 u64 64),Z1858,Z1858⟩,(R Z2783 u102 102),(R Z4112 u124 124)⟩,⟨⟨Z1134,Z5774,Z1134,Z1134⟩,⟨Z2081,(R (R Z7588 u28 28) u94 94),Z2081,Z2081⟩,(R u63 (R u43 Z3018 43) 63),(R Z4745 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4769 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1176 87),(R Z5791 u102 102),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2093,(R Z7598 u94 94),Z2093,Z2093⟩,(R Z3076 u28 28)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z4880 u8 8) u102 102) u124 124),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u26 Z1324 26),Z6442,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u45 Z2309 45),(R (R Z7762 u28 28) u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3517⟩,⟨⟨(R u107 Z558 107),Z5203,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1603 87),(R Z6844 u28 28),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u49 Z2578 49),Z3821⟩,⟨⟨Z990,Z5459,Z990,Z990⟩,⟨Z1873,Z7428,Z1873,Z1873⟩,(R Z2810 u23 23),(R Z4224 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4791 u8 8) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1193 87),(R Z5854 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2175,(R Z7647 u28 28),Z2175,Z2175⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4933,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1398,(R Z6570 u94 94),Z1398,Z1398⟩,⟨Z2435,(R Z7791 u94 94),Z2435,Z2435⟩,Z3614⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z5265 u124 124),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u80 Z1659 80),(R Z7081 u64 64),(R u80 Z1659 80),(R u80 Z1659 80)⟩,Z2651,Z3881⟩,⟨⟨Z1023,(R Z5496 u124 124),Z1023,Z1023⟩,⟨(R u45 Z1892 45),(R Z7453 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2859,(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4839 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1226 u8 8) u23 23),Z6300,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u107 Z2227 107),(R Z7677 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3321⟩,⟨⟨(R u80 (R u70 Z381 70) 80),(R Z4994 u102 102),(R u80 (R u70 Z381 70) 80),(R u80 (R u70 Z381 70) 80)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z6755 u74 74) u94 94),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u113 Z2510 113),Z3694⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5303,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1743,(R (R Z7238 u28 28) u74 74),Z1743,Z1743⟩,(R Z2680 u124 124),(R Z4007 u8 8)⟩,⟨⟨Z1040,Z5693,Z1040,Z1040⟩,⟨(R Z2020 u47 47),Z7479,(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2881,Z4576⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4860 u8 8) u102 102),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1246,(R Z6364 u28 28),Z1246,Z1246⟩,⟨(R u43 Z2246 43),(R (R Z7733 u28 28) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3434⟩,⟨⟨(R u65 Z446 65),Z5016,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1521,Z6811,Z1521,Z1521⟩,(R u49 Z2530 49),Z3762⟩,⟨⟨Z936,Z5386,Z936,Z936⟩,⟨(R u107 Z1818 107),Z7405,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2756 u62 62),(R (R Z4039 u8 8) u124 124)⟩,⟨⟨Z1102,Z5743,Z1102,Z1102⟩,⟨Z2052,Z7546,Z2052,Z2052⟩,Z2946,(R Z4700 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4775 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1180 87),Z5798,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2098 u102 102),(R Z7603 u94 94),(R Z2098 u102 102),(R Z2098 u102 102)⟩,(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨(R u65 Z233 65),(R (R Z4886 u8 8) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u26 Z1330 26) u28 28),(R Z6458 u94 94),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u109 Z2319 109),(R (R Z7775 u64 64) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3525⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5216,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u87 Z1615 87),(R Z6851 u94 94),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u113 Z2603 113),Z3835⟩,⟨⟨Z996,Z5466,Z996,Z996⟩,⟨Z1879,(R Z7433 u64 64),Z1879,Z1879⟩,(R u87 Z2823 87),Z4236⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4795 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1197 87),Z5978,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2202 u110 110),(R Z7653 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u63 Z3229 63)⟩,⟨⟨Z330,Z4943,Z330,Z330⟩,⟨Z1410,(R Z6586 u94 94),Z1410,Z1410⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7796 u64 64) u94 94),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3620⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z5273,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1669,(R Z7169 u64 64),Z1669,Z1669⟩,Z2660,Z3885⟩,⟨⟨Z1027,(R Z5655 u102 102),Z1027,Z1027⟩,⟨(R Z1939 u102 102),(R Z7457 u94 94),(R Z1939 u102 102),(R Z1939 u102 102)⟩,Z2869,Z4528⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4844 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1230 87),(R Z6312 u28 28),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u107 Z2232 107),(R Z7684 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3328⟩,⟨⟨Z386,(R Z4999 u124 124),Z386,Z386⟩,⟨Z1471,(R Z6783 u28 28),Z1471,Z1471⟩,(R u113 Z2514 113),Z3712⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5316,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1771,(R (R (R Z7248 u28 28) u74 74) u94 94),Z1771,Z1771⟩,(R u49 Z2700 49),(R Z4012 u8 8)⟩,⟨⟨(R Z1065 u23 23),(R Z5699 u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2026,(R Z7485 u64 64),Z2026,Z2026⟩,Z2885,Z4601⟩⟩,⟨⟨⟨Z184,(R Z4864 u8 8),Z184,Z184⟩,⟨(R u26 Z1258 26),Z6404,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u43 Z2250 43),(R (R Z7739 u28 28) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3465⟩,⟨⟨(R u26 Z475 26),(R Z5026 u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1573,(R Z6819 u28 28),Z1573,Z1573⟩,(R u113 Z2550 113),Z3767⟩,⟨⟨Z960,Z5399,Z960,Z960⟩,⟨Z1837,(R Z7413 u28 28),Z1837,Z1837⟩,(R u126 Z2762 126),Z4084⟩,⟨⟨Z1110,Z5756,Z1110,Z1110⟩,⟨Z2060,(R Z7569 u94 94),Z2060,Z2060⟩,(R u126 Z2989 126),(R Z4736 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4779 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1184 87),(R Z5811 u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2102,Z7619,Z2102,Z2102⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R Z4894 u8 8),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1388,Z6476,Z1388,Z1388⟩,⟨(R u109 Z2325 109),(R (R Z7781 u64 64) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3550⟩,⟨⟨(R Z615 u74 74),Z5248,(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R (R Z1647 u28 28) u64 64),Z6857,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,(R u113 Z2616 113),Z3860⟩,⟨⟨Z1005,(R Z5470 u124 124),Z1005,Z1005⟩,⟨Z1883,(R Z7443 u64 64),Z1883,Z1883⟩,Z2843,Z4256⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4804 u8 8),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1201,Z6118,Z1201,Z1201⟩,⟨(R u43 Z2212 43),(R Z7658 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩,⟨⟨(R u87 Z336 87),Z4955,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1445,(R (R Z6600 u64 64) u94 94),Z1445,Z1445⟩,⟨(R u49 Z2490 49),Z7823,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3641⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z5280,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1678,(R Z7200 u74 74),Z1678,Z1678⟩,Z2667,(R Z3975 u8 8)⟩,⟨⟨Z1031,(R Z5660 u124 124),Z1031,Z1031⟩,⟨(R Z1966 u6 6),(R Z7467 u64 64),(R Z1966 u6 6),(R Z1966 u6 6)⟩,Z2873,(R Z4542 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4850 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1234 87),Z6328,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2236 107),(R Z7695 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3357⟩,⟨⟨(R u70 Z391 70),Z5006,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1507,Z6788,Z1507,Z1507⟩,(R u113 Z2521 113),Z3722⟩,⟨⟨(R u26 Z894 26),Z5322,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R Z1780 u102 102),(R (R Z7257 u74 74) u94 94),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u113 Z2714 113),(R Z4023 u8 8)⟩,⟨⟨(R u87 Z1082 87),Z5711,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2043,(R Z7511 u64 64),Z2043,Z2043⟩,Z2889,(R (R Z4640 u102 102) u124 124)⟩⟩,⟨⟨⟨Z188,(R Z4870 u8 8),Z188,Z188⟩,⟨(R Z1304 u90 90),(R Z6416 u94 94),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2270 107),(R Z7745 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3491⟩,⟨⟨(R u43 Z531 43),Z5043,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u63 Z1579 63),Z6824,(R u63 Z1579 63),(R u63 Z1579 63)⟩,(R u113 Z2554 113),Z3795⟩,⟨⟨(R u87 Z969 87),(R Z5409 u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1850,Z7418,Z1850,Z1850⟩,Z2773,Z4102⟩,⟨⟨Z1128,(R Z5764 u102 102),Z1128,Z1128⟩,⟨(R Z2074 u8 8),(R Z7577 u64 64),(R Z2074 u8 8),(R Z2074 u8 8)⟩,(R u63 (R u43 Z3005 43) 63),(R Z4742 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4787 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1188 87),(R (R Z5825 u102 102) u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7634 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u126 Z3189 126)⟩,⟨⟨Z300,Z4926,Z300,Z300⟩,⟨Z1393,(R Z6492 u64 64),Z1393,Z1393⟩,⟨(R u45 Z2334 45),(R (R Z7786 u64 64) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3578⟩,⟨⟨Z724,Z5258,Z724,Z724⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z6872,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,Z2645,Z3866⟩,⟨⟨Z1018,(R Z5483 u102 102),Z1018,Z1018⟩,⟨Z1887,(R Z7448 u28 28),Z1887,Z1887⟩,Z2850,Z4476⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4808 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1219,(R Z6190 u74 74),Z1219,Z1219⟩,⟨(R u43 Z2223 43),Z7669,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3310⟩,⟨⟨(R u87 Z345 87),(R Z4963 u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z6672 u64 64),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R u113 Z2506 113),Z3675⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z5288 u102 102),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7223 u74 74),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2676 u124 124),(R Z3988 u8 8)⟩,⟨⟨Z1035,(R Z5677 u124 124),Z1035,Z1035⟩,⟨Z1996,(R Z7473 u64 64),Z1996,Z1996⟩,Z2877,Z4562⟩⟩,⟨⟨⟨Z161,(R Z4854 u8 8),Z161,Z161⟩,⟨Z1238,(R Z6346 u64 64),Z1238,Z1238⟩,⟨(R u107 Z2240 107),(R (R Z7704 u64 64) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3385⟩,⟨⟨(R u70 Z395 70),Z5012,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R (R Z1516 u77 77) u94 94),Z6800,(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,(R u49 Z2525 49),Z3758⟩,⟨⟨(R Z931 u90 90),(R Z5374 u102 102),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u43 Z1789 43),(R (R Z7271 u64 64) u74 74),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2726 113),(R Z4032 u8 8)⟩,⟨⟨Z1096,(R Z5727 u102 102),Z1096,Z1096⟩,⟨Z2048,(R Z7533 u94 94),Z2048,Z2048⟩,Z2916,Z4680⟩⟩,⟨⟨⟨Z192,(R (R Z4876 u8 8) u102 102),Z192,Z192⟩,⟨(R u26 Z1314 26),Z6428,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 Z2299 45),(R Z7755 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3500⟩,⟨⟨(R u107 Z551 107),Z5193,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u63 Z1588 63),(R (R Z6839 u28 28) u94 94),(R u63 Z1588 63),(R u63 Z1588 63)⟩,(R u113 Z2558 113),Z3813⟩,⟨⟨(R u87 Z980 87),(R Z5451 u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1859,(R Z7424 u28 28),Z1859,Z1859⟩,Z2787,Z4210⟩,⟨⟨(R u70 Z1137 70),Z5779,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2082,(R Z7589 u28 28),Z2082,Z2082⟩,(R u107 Z3045 107),(R Z4746 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22963 ok22963)
