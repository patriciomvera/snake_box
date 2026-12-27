import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s13017 : Store4 := (node (node (node (node (node (lf 57349) (lf 61028197556239) (lf 141304157634800) (lf 102265856147496)) (node (lf 88858040197222780681601030) (lf 761931) (lf 3424599) (lf 14228111444)) (node (lf 8929061901273685835922) (lf 16577781927) (lf 131954482479134) (lf 1044957720237375526)) (node (lf 34638576148527) (lf 68727597867123) (lf 11274616856) (lf 34638576148527))) (node (node (lf 2617434119) (lf 696403) (lf 3473689) (lf 12482723886)) (node (lf 31339370061861) (lf 8389369941) (lf 3211625) (lf 6442975278)) (node (lf 105015777091751) (lf 7449976939) (lf 13423108168) (lf 1044957721847988286)) (node (lf 35738222010417) (lf 16712130743) (lf 837769590141796376) (lf 35738222010417))) (node (node (lf 1243039678052057092) (lf 729111) (lf 3162411) (lf 136351656640566)) (node (lf 10994736881380117200906) (lf 106994141370981130044981282) (lf 3375485) (lf 102263037886522)) (node (lf 11511308769138242404392) (lf 1135039063399416036) (lf 13086851118) (lf 104458973855752)) (node (lf 125357748953282) (lf 9445854496202495295672) (lf 113258154016792) (lf 125357748953282))) (node (node (lf 10551960982613777399822) (lf 1630359) (lf 3391803) (lf 16912449600)) (node (lf 61027123585039) (lf 16443613413) (lf 13086752792) (lf 14965932040)) (node (lf 137451705688234) (lf 131407344877774) (lf 113262784528460) (lf 828752496758816804)) (node (lf 99135164195684672269221896) (lf 14020088513050138345532) (lf 16107044894) (lf 99135164195684672269221896)))) (node (node (node (lf 77978150488493595035746308) (lf 100949364644900102929465358) (lf 3219847) (lf 113260972589096)) (node (lf 100616656707719) (lf 1007691) (lf 3375457) (lf 1032288)) (node (lf 16443187365) (lf 66527500509225) (lf 13087260702) (lf 14965768240)) (node (lf 69823216705583) (lf 16712114419) (lf 12214255640) (lf 69823216705583))) (node (node (lf 40133852209157) (lf 1728659) (lf 3408159) (lf 786478)) (node (lf 57728186064937) (lf 778271) (lf 3482023) (lf 837769594705231926)) (node (lf 9076653869361651925142) (lf 16040960235) (lf 786467) (lf 116011630723140)) (node (lf 1597507) (lf 66528306077753) (lf 1135007169977434136) (lf 1597507))) (node (node (lf 2080563207) (lf 581655) (lf 3178801) (lf 113262180548666)) (node (lf 128655344099490) (lf 1892547) (lf 3383707) (lf 1080980466318344268)) (node (lf 16711622825) (lf 1957999) (lf 13087260718) (lf 130849266335752)) (node (lf 5302198343) (lf 8523833459) (lf 837761893560287262) (lf 5302198343))) (node (node (lf 352291) (lf 6510288981) (lf 3326269) (lf 13422805064)) (node (lf 62126769446953) (lf 16443547813) (lf 138549404860440) (lf 14965669902)) (node (lf 1423205656265465914) (lf 62129722695729) (lf 136352529055820) (lf 1098979471933440056)) (node (lf 118760746303684) (lf 140754468946156) (lf 100059182383134) (lf 118760746303684)))) (node (node (node (lf 106663500726406) (lf 130856783569094) (lf 3350935) (lf 136350717116456)) (node (lf 1035920284480454790) (lf 2056415) (lf 3490145) (lf 16912466044)) (node (lf 16376070308) (lf 136905372803301) (lf 107213659029544) (lf 129757338239024)) (node (lf 69823216672799) (lf 16712114389) (lf 622616) (lf 69823216672799))) (node (node (lf 5033517067) (lf 102762089264516544363790356) (lf 3522847) (lf 1032238)) (node (lf 128105521160359) (lf 1585320401457348696) (lf 3252619) (lf 100064014467126)) (node (lf 66524816023607) (lf 16040943787) (lf 16107044931) (lf 5368872968)) (node (lf 1663171) (lf 13872496543862660726840) (lf 927843783054671896) (lf 1663171))) (node (node (lf 31337759285257) (lf 1827033) (lf 3162419) (lf 12483280954)) (node (lf 61026184060971) (lf 7315726437) (lf 3506559) (lf 138546921832544)) (node (lf 34638710399019) (lf 69826438324303) (lf 13087014976) (lf 5369102356)) (node (lf 15503843527) (lf 16980599019) (lf 12214255646) (lf 15503843527))) (node (node (lf 1400995) (lf 6510288969) (lf 3547567) (lf 13825212494)) (node (lf 1369155863667154984) (lf 7047274567) (lf 1335326) (lf 1004393987374891044)) (node (lf 35738356244527) (lf 141303419363565) (lf 1117009268907638868) (lf 35738356244527)) (node (lf 127557845983428) (lf 14093884496544902398014) (lf 837769590141796382) (lf 127557845983428)))) (node (node (node (lf 1006706695) (lf 53331750412361) (lf 3178773) (lf 837761896110571560)) (node (lf 57727112241189) (lf 6510321749) (lf 3195235) (lf 100064014286894)) (node (lf 93696104730989123407757334) (lf 132506789159081) (lf 524323) (lf 950363987328352312)) (node (lf 1564854) (lf 8121147447) (lf 16912449560) (lf 1564854))) (node (node (lf 3422724115) (lf 134154915848402) (lf 3162407) (lf 113261912113206)) (node (lf 1400875) (lf 876645) (lf 3473785) (lf 900822188511789114)) (node (lf 66524816023593) (lf 68727060930637) (lf 1335422) (lf 5369102344)) (node (lf 55531042086981) (lf 9445854497302812360888) (lf 116553870311448) (lf 55531042086981))) (node (node (lf 2080595979) (lf 1728711) (lf 3424567) (lf 14227767360)) (node (lf 61027123601455) (lf 7852564517) (lf 13086474264) (lf 122608297689096)) (node (lf 94905178124558541550600218) (lf 132507192058063) (lf 927851487487967304) (lf 129749620490260)) (node (lf 57729796874311) (lf 2072701) (lf 622622) (lf 57729796874311))) (node (node (lf 10773348921001831055364) (lf 14564368585) (lf 3359055) (lf 13825458254)) (node (lf 12550856883) (lf 6912794663) (lf 109964249595934) (lf 1044957720103157796)) (node (lf 69823350956087) (lf 140753663525096) (lf 13087260768) (lf 69823350956087)) (node (lf 12249052440094493458500) (lf 141304224751857) (lf 8456241182) (lf 12249052440094493458500))))) (node (node (node (node (lf 90119) (lf 61028197523471) (lf 3162371) (lf 11274813480)) (node (lf 88859811120685952419553314) (lf 1007709) (lf 3359067) (lf 16107044960)) (node (lf 12416606373) (lf 15503777959) (lf 136352529055774) (lf 140752454991910)) (node (lf 34638576148511) (lf 68727597867109) (lf 819747494782369816) (lf 34638576148511))) (node (node (lf 4765048839) (lf 679955) (lf 3490073) (lf 524334)) (node (lf 26940786647049) (lf 794719) (lf 3178861) (lf 8456241198)) (node (lf 105015642841255) (lf 7315742795) (lf 13826023502) (lf 1062972120357503038)) (node (lf 1441187619047702584) (lf 2039929) (lf 900819985864507416) (lf 1441187619047702584))) (node (node (lf 2080579607) (lf 679959) (lf 3195179) (lf 138550679928886)) (node (lf 12483649698) (lf 1892581) (lf 3391869) (lf 116553870311488)) (node (lf 12416639145) (lf 1135039063399416036) (lf 13087014958) (lf 107757508788232)) (node (lf 1026937276696404162) (lf 2056315) (lf 116556688949272) (lf 1026937276696404162))) (node (node (lf 10551960982613777367054) (lf 2023575) (lf 3178813) (lf 1032256)) (node (lf 91277957943850287122169870) (lf 15906676933) (lf 13087014936) (lf 127558314950664)) (node (lf 137451504287914) (lf 1974385) (lf 116559171977292) (lf 1153022671622438962)) (node (lf 99135754527523827993837576) (lf 141304224719085) (lf 16643981342) (lf 99135754527523827993837576)))) (node (node (node (lf 1204359) (lf 100949364644900102929432590) (lf 3252619) (lf 116559507521576)) (node (lf 127005875314855) (lf 614427) (lf 3408225) (lf 16107159664)) (node (lf 12349489316) (lf 108807751488355205487820840) (lf 11275624488) (lf 122608297689136)) (node (lf 69823216705567) (lf 139104933028053) (lf 12482723864) (lf 69823216705567))) (node (node (lf 40134926082057) (lf 1744981) (lf 3440927) (lf 16107044910)) (node (lf 57727649128457) (lf 1827023) (lf 3506545) (lf 100064014368822)) (node (lf 9076626847213796245654) (lf 15906726059) (lf 1335392) (lf 140753327874156)) (node (lf 581699) (lf 13872496543863466164312) (lf 100064014286872) (lf 581699))) (node (node (lf 3691241495) (lf 974871) (lf 3211569) (lf 116560715481146)) (node (lf 26941189349415) (lf 1990891) (lf 3408255) (lf 1117009263874179148)) (node (lf 136351858475176) (lf 69826572574799) (lf 100062001020963) (lf 134148203872264)) (node (lf 6912811079) (lf 8523833451) (lf 92363272028190) (lf 6912811079))) (node (node (lf 417827) (lf 5973385289) (lf 3375425) (lf 786508)) (node (lf 1369129474381430824) (lf 15369543845) (lf 138551552344088) (lf 122608297689102)) (node (lf 173731159187514) (lf 62129454063665) (lf 13087260748) (lf 140749837041720)) (node (lf 127556839325892) (lf 139105000128748) (lf 102258474074142) (lf 127556839325892)))) (node (node (node (lf 1409359877) (lf 1071978770998051014) (lf 3449251) (lf 138549740404776)) (node (lf 1035927981061849222) (lf 1728715) (lf 3514795) (lf 837769590141796398)) (node (lf 1499191) (lf 136904835899593) (lf 12214255651) (lf 130856849883184)) (node (lf 69823216607263) (lf 16980549845) (lf 14227767320) (lf 69823216607263))) (node (node (lf 43432789794827) (lf 102762974726248130400632852) (lf 3178789) (lf 12214337590)) (node (lf 128105521160357) (lf 1585320401457348688) (lf 3375481) (lf 954863185017077814)) (node (lf 31339772715033) (lf 16846250155) (lf 16644333688) (lf 90165322481672)) (node (lf 1613893) (lf 13872496542763149099064) (lf 954865381221548056) (lf 1613893))) (node (node (lf 10330573028832560988180) (lf 1777863) (lf 3195187) (lf 13422362688)) (node (lf 26941189316623) (lf 7852597349) (lf 3539327) (lf 122606552645640)) (node (lf 33539064487979) (lf 69826438291535) (lf 136352529055808) (lf 101160438923284)) (node (lf 13893165191) (lf 16980598971) (lf 12482723870) (lf 13893165191))) (node (node (lf 1466531) (lf 8120967257) (lf 3424585) (lf 131955220676686)) (node (lf 11289920815357227327522) (lf 7047274535) (lf 1597470) (lf 122606552743972)) (node (lf 35738356244511) (lf 141303419363561) (lf 116561319805012) (lf 35738356244511)) (node (lf 1663051) (lf 14093884496544365527102) (lf 100059853537310) (lf 1663051)))) (node (node (node (lf 2617319431) (lf 62128917192783) (lf 3293461) (lf 837761898123837480)) (node (lf 26940786663433) (lf 6510321741) (lf 3309923) (lf 102258876825646)) (node (lf 93696104730988573316399126) (lf 136904835670185) (lf 1335360) (lf 1004407182856798264)) (node (lf 35738356260921) (lf 8523800691) (lf 1032216) (lf 35738356260921))) (node (node (lf 115460667523219) (lf 134154714497220) (lf 3211559) (lf 116560447045686)) (node (lf 10994520702000933650442) (lf 876647) (lf 3506553) (lf 102263037722682)) (node (lf 66524816023577) (lf 13429788193594314408036) (lf 1597566) (lf 97861903990792)) (node (lf 46734412128261) (lf 9445854497302812229816) (lf 138546787221528) (lf 46734412128261))) (node (node (lf 3959676955) (lf 1827015) (lf 3506487) (lf 786496)) (node (lf 61026184060943) (lf 16443580645) (lf 13086605336) (lf 5570691080)) (node (lf 105015911276715) (lf 131957436268774) (lf 109964249792584) (lf 130849266335764)) (node (lf 57729259986953) (lf 68727329366077) (lf 13825064990) (lf 57729259986953))) (node (node (lf 15369314469) (lf 16711885013) (lf 3457359) (lf 14227865684)) (node (lf 12282388627) (lf 16040927463) (lf 13086851102) (lf 140752454975524)) (node (lf 35738356146207) (lf 7852679219) (lf 1135039060579942512) (lf 35738356146207)) (node (lf 12249124497688531386436) (lf 17249042680) (lf 116553870311454) (lf 12249124497688531386436))))) (node (node (node (node (lf 155655) (lf 100949364644900102929465414) (lf 3187075) (lf 109962437656616)) (node (lf 88859811084653856798556166) (lf 761883) (lf 3391835) (lf 16643981408)) (node (lf 16443187379) (lf 1908841) (lf 138549404860446) (lf 1004407181917274154)) (node (lf 69823216705591) (lf 68727597867093) (lf 92365419511832) (lf 69823216705591))) (node (node (lf 13356032135) (lf 1745107) (lf 3522841) (lf 13422362670)) (node (lf 57727649128485) (lf 778319) (lf 3244397) (lf 116553870311470)) (node (lf 7010591510958326464662) (lf 7315742763) (lf 14228414548) (lf 1071979319612260414)) (node (lf 1441187619047702576) (lf 66528440393833) (lf 100060658843672) (lf 1441187619047702576))) (node (node (lf 3691192343) (lf 778263) (lf 3244331) (lf 12214845494)) (node (lf 128655344099490) (lf 1925349) (lf 3416479) (lf 954876376337989708)) (node (lf 16711622839) (lf 138554573168874) (lf 131954482479150) (lf 127550328799240)) (node (lf 125358554259650) (lf 8523849851) (lf 138546921832472) (lf 125358554259650))) (node (node (lf 303139) (lf 9076798002143725928598) (lf 3195197) (lf 113263120072776)) (node (lf 35737416622121) (lf 15906676901) (lf 131954482479128) (lf 17181696008)) (node (lf 68723839311931) (lf 62129856946225) (lf 116561319460940) (lf 1153025970560024632)) (node (lf 99135754527527676485877768) (lf 1153060609606975724) (lf 16912449566) (lf 99135754527527676485877768)))) (node (node (node (lf 1597575) (lf 100949364644899552838074382) (lf 3293443) (lf 11275075624)) (node (lf 819747502366670982) (lf 1007643) (lf 3440993) (lf 138555109113976)) (node (lf 16376070322) (lf 108807456308923179341512744) (lf 900827139132686376) (lf 5570691120)) (node (lf 34638307647519) (lf 16980582645) (lf 524312) (lf 34638307647519))) (node (node (lf 9740205152082650513412) (lf 64327135043605) (lf 3473695) (lf 16643981358)) (node (lf 101716168335525) (lf 12986944728738600517712) (lf 3178869) (lf 900819989488533558)) (node (lf 1515577) (lf 16846282987) (lf 786499) (lf 140753864745076)) (node (lf 1614019) (lf 13872496543863466164280) (lf 900822184887795736) (lf 1614019))) (node (node (lf 12282159251) (lf 103367511432038938879508502) (lf 3309873) (lf 12483035194)) (node (lf 34637904994347) (lf 1925315) (lf 3441023) (lf 1135023662652096588)) (node (lf 1531963) (lf 69826572574767) (lf 102261024309283) (lf 17180524552)) (node (lf 13893181639) (lf 8523833403) (lf 92367432777758) (lf 13893181639))) (node (node (lf 1351843) (lf 8120901717) (lf 3506497) (lf 16643981388)) (node (lf 11216124835161333678120) (lf 1892455) (lf 13087260696) (lf 130856849883150)) (node (lf 173731159212093) (lf 13577312604388730732592) (lf 116561319559252) (lf 1044942872669454404)) (node (lf 1044953874296258756) (lf 140754468897004) (lf 4295344158) (lf 1044953874296258756)))) (node (node (node (lf 4630585349) (lf 53331750412365) (lf 3547567) (lf 11275321384)) (node (lf 1384489) (lf 2056395) (lf 3539297) (lf 100059853537326)) (node (lf 31339772796967) (lf 136905372803273) (lf 12214362166) (lf 17181696048)) (node (lf 12819316918) (lf 2023543) (lf 786456) (lf 12819316918))) (node (node (lf 43432789794823) (lf 1098997070630109380) (lf 3195173) (lf 109963377180726)) (node (lf 127555698237606) (lf 1585320401457315920) (lf 3424633) (lf 102261024358458)) (node (lf 66524279136281) (lf 15772246187) (lf 16912769148) (lf 91264834125832)) (node (lf 46734412161093) (lf 141303956283625) (lf 102263037575192) (lf 46734412161093))) (node (node (lf 10330573028832560988168) (lf 2023641) (lf 3227955) (lf 622656)) (node (lf 61026184060967) (lf 7047258181) (lf 107213658325027) (lf 122606686879752)) (node (lf 67624059232299) (lf 69826438094895) (lf 13087260736) (lf 5369200660)) (node (lf 1646665) (lf 16846315707) (lf 524318) (lf 1646665))) (node (node (lf 1315073083908046852) (lf 6510288921) (lf 3457353) (lf 136353267253326)) (node (lf 11289920813158002606098) (lf 7449927719) (lf 13086605342) (lf 122606552842276)) (node (lf 69823350956091) (lf 141303419347177) (lf 136352529055840) (lf 69823350956091)) (node (lf 5302231115) (lf 14093884494345342271550) (lf 102258876825630) (lf 5302231115)))) (node (node (node (lf 4764803079) (lf 53331750395977) (lf 3375385) (lf 92365419708456)) (node (lf 57727649128487) (lf 8389402717) (lf 3342691) (lf 102261024309294)) (node (lf 105015777091763) (lf 9150634525732254580904) (lf 548928) (lf 122608297689148)) (node (lf 35738356260913) (lf 8523800631) (lf 138546786975768) (lf 35738356260913))) (node (node (lf 46730922074131) (lf 729159) (lf 3227943) (lf 12214599734)) (node (lf 10994736881380318601250) (lf 942183) (lf 3187075) (lf 954865384040333370)) (node (lf 66524279021593) (lf 139104396091627) (lf 13086752814) (lf 101160438923272)) (node (lf 1026937276696404162) (lf 9187586568371679461560) (lf 8456339480) (lf 1026937276696404162))) (node (node (lf 10551960965571011592206) (lf 1826967) (lf 3178809) (lf 16107044928)) (node (lf 25841409253391) (lf 15638241477) (lf 102258473984024) (lf 14160625672)) (node (lf 104466155454634) (lf 131957436268750) (lf 1117002671837872200) (lf 134148203872276)) (node (lf 57729259970569) (lf 14020088513050675347548) (lf 14227767326) (lf 57729259970569))) (node (node (lf 125355601207458) (lf 16711885001) (lf 3391829) (lf 136353669906516)) (node (lf 12550824083) (lf 15638257831) (lf 116561319460894) (lf 122606686961702)) (node (lf 69823350956079) (lf 16443662515) (lf 131954482593904) (lf 69823350956079)) (node (lf 12249124504285802504266) (lf 17249042672) (lf 11274666024) (lf 12249124504285802504266))))) (node (node (node (node (lf 155659) (lf 100948774286038799349235726) (lf 3195139) (lf 11274911784)) (node (lf 88859811120682653817520134) (lf 679963) (lf 3318163) (lf 16912449632)) (node (lf 16443138213) (lf 66528037642313) (lf 138551552344094) (lf 122607894986800)) (node (lf 34638576082975) (lf 13724936101522781798484) (lf 376856) (lf 34638576082975))) (node (node (lf 108862792450183) (lf 1728707) (lf 3359007) (lf 14227767342)) (node (lf 57727112224777) (lf 1040479) (lf 3342701) (lf 837769590544482358)) (node (lf 9076653869361651925158) (lf 7449960491) (lf 14228676692) (lf 140752455188542)) (node (lf 1441187619047669808) (lf 66528440393785) (lf 954863182198259736) (lf 1441187619047669808))) (node (node (lf 2080563219) (lf 974919) (lf 3457327) (lf 12482773050)) (node (lf 15704875170) (lf 1925351) (lf 3359103) (lf 116554675683404)) (node (lf 136901614297257) (lf 138554573168868) (lf 136352529055790) (lf 129749620490248)) (node (lf 1630279) (lf 8389615675) (lf 11274616862) (lf 1630279))) (node (node (lf 319523) (lf 1777753) (lf 3244349) (lf 13422559304)) (node (lf 62126769446959) (lf 16443547845) (lf 136352529055768) (lf 122606955347982)) (node (lf 173727132655674) (lf 62129856913457) (lf 131954482479180) (lf 882806687403638840)) (node (lf 1044953874296258756) (lf 140754468946164) (lf 1032222) (lf 1044953874296258756)))) (node (node (node (lf 1597587) (lf 122059683872966) (lf 3318163) (lf 131952670539816)) (node (lf 1035927981128999074) (lf 104576584825608356753915930) (lf 3473761) (lf 16644030584)) (node (lf 16376021156) (lf 136905372803303) (lf 107213658619944) (lf 127558314950704)) (node (lf 69823216672815) (lf 16712114405) (lf 13422362648) (lf 69823216672815))) (node (node (lf 2885804043) (lf 102762974726248130400632900) (lf 3490079) (lf 16912449582)) (node (lf 128104447402149) (lf 12986944728738600517712) (lf 3195253) (lf 954863182198439990)) (node (lf 35737953558553) (lf 16040943819) (lf 1597536) (lf 5368823816)) (node (lf 1630403) (lf 13872496543863466033208) (lf 102259682131992) (lf 1630403))) (node (node (lf 12282159239) (lf 1777875) (lf 3326257) (lf 136351925076026)) (node (lf 26941189349391) (lf 8929278100447367282850) (lf 3473791) (lf 116556688949324)) (node (lf 34638710399027) (lf 62129856700463) (lf 107214866743354) (lf 91264834125844)) (node (lf 13490512007) (lf 16980599027) (lf 376862) (lf 13490512007))) (node (node (lf 1368227) (lf 5973385241) (lf 3522881) (lf 1032268)) (node (lf 1369155862660497448) (lf 7449944167) (lf 107213658325022) (lf 5570691092)) (node (lf 1564735) (lf 132507192107241) (lf 1080980471888609364) (lf 1153051260133146692)) (node (lf 127557845983430) (lf 14093884496544902529118) (lf 8456093726) (lf 127557845983430)))) (node (node (node (lf 2483200005) (lf 62127843434573) (lf 3211529) (lf 837761893963087912)) (node (lf 26940786663461) (lf 137453853360330) (lf 3162467) (lf 100062001020974)) (node (lf 93696104730989123407855638) (lf 136905372803241) (lf 12483584058) (lf 122607895019576)) (node (lf 1564858) (lf 8523817079) (lf 16643981336) (lf 1564858))) (node (node (lf 43433863667727) (lf 118761551708356) (lf 3227941) (lf 12214435894)) (node (lf 127555698237604) (lf 843877) (lf 3449251) (lf 102263037624378)) (node (lf 35737953443865) (lf 1941613) (lf 16913031292) (lf 93463857414152)) (node (lf 55530505183301) (lf 141303956185273) (lf 109959619084312) (lf 55530505183301))) (node (node (lf 2080595987) (lf 1777815) (lf 3359031) (lf 13825065024)) (node (lf 34637904994319) (lf 7315693605) (lf 13086605347) (lf 14965669896)) (node (lf 94905178124558541550665754) (lf 132507192090831) (lf 109964249628744) (lf 127550328799252)) (node (lf 40136939708425) (lf 16846250171) (lf 13422362654) (lf 40136939708425))) (node (node (lf 1315106069458231330) (lf 8120901657) (lf 3391821) (lf 138552290541646)) (node (lf 11289920815357025861650) (lf 7986798631) (lf 13086752798) (lf 1004407181514620964)) (node (lf 35738356211743) (lf 132507124990184) (lf 138551552344160) (lf 35738356211743)) (node (lf 100344827939109294114947140) (lf 115457101795695841518534718) (lf 102263037575198) (lf 100344827939109294114947140)))) (node (node (node (lf 2617368583) (lf 62128917192781) (lf 3424537) (lf 92367432974376)) (node (lf 57727112241161) (lf 6241820749) (lf 3178857) (lf 102263037575214)) (node (lf 101717107957927) (lf 1925227) (lf 1597504) (lf 17181696060)) (node (lf 35738356228145) (lf 16712130791) (lf 8456093720) (lf 35738356228145))) (node (node (lf 46730922074117) (lf 974937) (lf 3309863) (lf 131953610063926)) (node (lf 10994736874783047434250) (lf 942187) (lf 3219847) (lf 1135009369001033786)) (node (lf 11511056563710617518104) (lf 139104396091621) (lf 109964249595950) (lf 5369200648)) (node (lf 116561655931074) (lf 9445854497302006923448) (lf 1135020364117164056) (lf 116561655931074))) (node (node (lf 10551960982613777399830) (lf 2023623) (lf 3359035) (lf 16643981376)) (node (lf 61026049810447) (lf 15638241445) (lf 102259078152216) (lf 6375997448)) (node (lf 137451705688242) (lf 131957436235982) (lf 109964250038344) (lf 17180524564)) (node (lf 99135754527527676485877828) (lf 14020088513050675216444) (lf 786462) (lf 99135754527527676485877828))) (node (node (lf 30239724216359) (lf 761939) (lf 3359063) (lf 138552693194836)) (node (lf 16308920467) (lf 16040911015) (lf 13087014942) (lf 122606687060006)) (node (lf 69823350956063) (lf 2007157) (lf 245784) (lf 69823350956063)) (node (lf 12249124504285802504260) (lf 17249009904) (lf 100066832859176) (lf 12249124504285802504260))))))
set_option maxRecDepth 524288 in
private def p13017 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1d1c3d1800280ef0014399873700ca0304017872e80eb0c9c06f802f017d005e002873300ca005a005c01f01ba019403a8085056e0aec03b800b010101d60328439087612f425f8433088601dc15c8080802f005c03a4081805e037405f407984fa0c6c1de400b8f2a10ca001c3d906820b0c1ad40018e7200143998001012e1cd404a811f00e6029417e40018e7200040a680050e661cbc39f8003086610dc25e84b10882119c0628737019e00bc05640018002047c39c8073000a1ccc03280790152032439b800b06fa1d2c16c872f005e01dc39f8433097a110404080ac801701cc08f80790202002c39f808d012602c417f87450e920d9c04180b4815301cc16382cb0126002c08040838006067421a87a701d901e603980790126002c080872f0596033c0544079858e0bfc064874901a21cda000c7390e6a125c00084bd0866000e0028733000604143a54017800a1ccc00b87308007019416c807680031cd439c8073000a1ccc0328001020a1cc439f874b000601e439b80bb0103054405a4079800a1ccc032873f002e01d421b84b1094a0b6406483310656100c3a387490ee20c8419d4003800a1ccc03287390e62005c03a84370962119c39a814d0176031439b4001888210e4002873300ca044c041811d01020bb415b82bb05ea1d0400080030e9201e405f84350e6e12fc198844b0e7e06743d080ec8177110421c80bd01760aec0018084818b05340ad8741033a059a05ac1950e8102ce21b84b108ce059a056c065017502a606487368107001439980650226047c39a80970105008616b833a800f0ee412a83c0800b1cfc0548005015a1cf439c81a10c46031439b8739019e1cba002c00502061cec00384450816115400280c501960da40a684a2800f1cd4054800501661d1417980c501961cdc04a8007029a0da2003c069017a02ec15f8003000e02143c980f6800b031406587350e6e01a405480950e7a0014010873b022a020c21d84090886114c39f815301e60afc05e40218e7a1ce42038005018a032c39a87370152025439f81070e9600843a3832507b6118c07f4021815202d401082fb06520dbc1ad4021800a02a439e80c501961cd439b80950e721d241938021029e03fe03484390882021400180be8043101c39c40058e7e1cd417b82bb018a032c39b8069000a02f405f879b005e18c43c085ce800b1ce439e81a101fe02a405a82df0e6a0bd43a482f705f20af415d82b7018a032c39b8069012a1b7c36d844108861014204845d0876050409f808104ee000c010824d000a120439d8413020e1334398874b06861e6c0aa83f30cc503fe03680a9016a0b7c39a82f50e920bb439e86dd0dc2045439d8425001e03fc19682ce88c71014231816c884b0314065873d015202d416f82b705760af439a82f50e9201b439881150e761cfc083874b06860534089810105960b921a1c7390342031439b8069017a11042028463093e12b40b4840301520254194842506860e1a002c0c501961cd439b80690152025415d82bd05e602fc3a28443088a02cc204840b0e7a10ec22a8115000a0202201c3db0e8d0f56201800886d3031439b81030e7e0f5439d40c58e72031439e8369080f068439f4369880e1cd405480af00da0da4063832b06620ddc32e44078e7201b406383310e9203543114369815202bc3a2873900da0da43cc874685cb1d3417d837306b503ce033811501e5053e25e844901d503160a783310189053e05480ad0e6a019c05987450e721d241b3810902061cfc3a5873b05a60dec062832b0e8e0ddc1ed8531029d0316172814d00da03121a3c40700110b961728347094702a4056873500ce04243a5873106f600e407b4347815202b439a8739068e125e069872e868f02a4056873508a6102421d8067012a02cc3a282f3010a007c397434387b20d0c3a6836306e20dd43a4874507520d1a228c4af097e1282212c22b045a07143a1441580aa105421242e582061cea054c0a900da0b9403e42ef88aa12c4222414f86420bbc19d82c1094612f424b40a98f4a1d2c39f874707b61cc4054873d0e72040c39d806b06f600e43d58741029e067407b81690f5211423d5c7ab029a065a3d5c0390f4a1d2c1bd806b0e7e0f6c07b8451080a118c0b541c5835a07123d4c4bd08c502a639c873f034201b403e82df0e8a02a430147a7897e112a17ec08f05fa1d123d2c2e9094f01b403e44118822129a3d1c3710e9910f6205843c893b0b04208849c8f430d8c1ad479f887212f4224479d897e110a3cdc1510e7d1e6619580c6883706b417581c0838706b417581c2881f103c20d479780da0b7c03e4795897a11023c9c43b097e114a002c00501e91e4613c82388f1f01b4175807c8f1b0cc4063434785de0c2a1a2c345058a0d1a3c2c4c9084d160e09c81310276160a1ebc01b05e602121eac1530c41032e39a873901961cda199c2ab0f090cbe19980c683e30f5c1ea82ce83d707c412981ea865b0cbc19682968f17122c3c4c4c508f91e1e0fa81f8848b092c12283f08f0b0734108435f87a60faa1aec35f058e0d723c1c427099210723c0c2a900b60f34030877f87e21df6217849309a11dee0638333066a0a5a3bcc277026a0eba3bbc1770ee51dd6151826905320ac23b9c04b00bd1dc63a4874706ca1ce2156c2750559) (ReplayFast.packedGroup 6 0xdf4125824700aa108421184a9092611d425d81e3076606cc1bf8234867b09dc09e802b06120cf21c4c2a305610df61128277027a0c2400183b1049212e4254847503c606cc11b400384ee04f4015830900aa000c1d8436d8552010c02f41e58432079203ac075034d0da623581a4859f0f441e782ce86cf12dc239433d867a01521adc3cd054e06141ce83f0811b02341a1c241047e06521a0c399076108c6110823085fb0bf403242938526099219ec24b076107960e481e48677073432b4331884e132425983b085ff09ec17f42ed82fe0e5c09c82a9008609dc176812680130024243840c85870aa4161432d8726053a195c04300a50ca615481910ee50c7e31182a9031a1dca188c4c908f10c3e1e9838d07cd0c0e038879880ff063c03f42ff844a0bfa180c0e502fa069a17fc38b04710bf607480e50c550bee0be85ce85db132423584b3083a069c1d880ab00a901fe03f811884cf12a422340b98172058a03bc1730086068c03b80a084c7062c0cac2a705d902ce15380b2817b07cc14b406580ca1844306860304e60a8c30a8397017a18041e6817507e2065426340bd8c2a098c3068603017a0194308839704e6099c076861305ef0f4c049426384c6185208ec11d021d098e131860c81db0a8c14e83c501d9098e2e380650c220e5c0b78273054616040218127032b13240ca4127884e131c02f828d07e101f603e810d05d2042a092c12504c6049a176c77f00bd020e1e6808285cb08943c842d9898a118216bc221036a08ba165c4c908ad0506264847f049902b60bb80ad0281099e2ff85c70c0605dc30682a30c2a099c2648427098e1dcc14680c884cf019430882730546065624481950561094614680c0815b109c0b280ac82b711c42374155899e054e254847a82a30aa40c8826681db0fc406e82b080cb019430640bb854e064c07640838316016c04140658c2a0a9c301806504a2094c13d85810c161dd424484c9084e131c05d8613078a171c0bf804307e6018c1a482110c1200dc2fe40bb8176019413d860b0eea122426484c7084e160412982510c06185415383f90c1e171c0bf804300be0a341f9834905b101960ad85ff0742180c05d81550c2a0a9c03283bd0b8e05fc2c0827502a6184c1fe83c5053a0c3c1b98151011a122402d84c90c02131c1f985fd05960d54155860885970e840aa86150a1617f41aa8609042209840e9809101f204aa0a9c15500ca056c2ff83a1077a02ec1fc860f0b0209d430185fd01ce0b2c0a98606859702ec1fc860f0c0618540aa806502b617fc1d083bd0b8e05fc18282a7056a124424984ab06da0cdc1f583d3059618020adc6030c2a05e40ad85c6859718541e6805b011a065614d860682d30c3c16583cf07cd02ee306860300ca055430a82a705ae18040b48613078a065414e85ff02a20e8424483bb0992094412984c70b8e05fc05d83f285b30d2c108860881770d2410880bb0c110b5e0aa861500ca0f340ba85c702b6016c2ff8083074213241dd848904f61dd430542cb86220b3c19e83d107c9099e1e282670ee50b0e05a8043092a017c15fc47108610af625b84588577123415cc4b7083d055630185c702aa18540bf860d02b71854153806502b6030426384d10992124c244842f02a20a143b942b78992020a133c77d0181065630a8065078a0a7406480dd02a105a61e983e682cf11ac23684c90926109c248805f050a0ac20adc615054e019414682830ee6037c0a840b182f202c4064407580ea131a0aac1450bfd054e10f821d0c1e0c5430240df81be109a0a8c2a30eea0ac43058267029f089411c41418096028209fc2250469048e2498490822b1e0c029411380860282083c389071e0b3a080c0e7034d0196032861481ff03e40ae40f3878e05941ef409381f2057a032c065012503b61a683f2811b0a9c04640df89921222041c2a70105019606f860106fe0e4430580650c05023615884890992020e21384c701050196150817502ca019404684c30496131421480a10b8d037e04983910c16171c076838f01be17fc07c850b00fb01f408540ed8b8e0e44305838d028a184c2ff80df81be1832075c27d062a0efa06fc3c50eea030406ec4890197132426340c9854e0e740bc83f0818b12243ba40c1854e0e740c883f0817b05f42fe40bb86aa17f205ac275056102ce1f880b1898e02b6264846b034502a626284c281430aa40b9805b00bd024e1c68612811f088413482330f161dd2046c2a7078a01941f884c3098a132a041c05f04960fc2040c493085d01de2138075899211aa032c3c507bd005e09d827700a9002e181830104c9000e25d84930845000639780030e6a005c21984bd0872000439e80050e661ce4050806501a6002c00f8737010a0bd417987490e8a0cc417240038006005c21984bd0882000403980050e66019403b8741024602a4064872f0e6e01d43a482ff011e0b9405b407780021cf439c819f000a1ccc05080770e72035c397400380021cf439c814d00061d040cf873f0166005a03bc017086a12fc22580ea802f000439e80050e661ce4050801680070534000873d000a1ccc39c80a100ca056c39b8017086612f422080030e92034419380bc8007000439e80050e661cfc39c87370342028400b84370962119c0b48433097a110403b831f064a)) (q (ReplayFast.packedGroup 6 0xaa432d805d0cbe09dc001812d00a204d40ed8489003a0e4c1fd875e803b1bbc32f80950eba053c1d383a904f205043ab875f0ca600740e580f107b21d54088816d015e119c3a7843d010d03c632f80950a3a1464330840107060e041b1837506e61d443ac875b01e20c8424e844e825b0054002858d0baa010c154865b00ba197c13b800303b604b41c983fb0ed504b624683670ea608ac0a78769041e09e40d9865303ae091c1d281de802b16342ea80430cb6017432f8277025a088c02a801500a5088e2c6865f04ee0ae424680f683bb122407b4015800a0054329812d045616342ea80430552196c02e865f04ee000c0a186330732075c0edc27701ed075e244848d06760ec40098095060e076c0a082230e1a0104078840f0899005632d858d00ba197c13b8279029e19541bf829b0472123419d8014805b07d41024015800616340a182290c6500162c685d500860aa432d805d0cbe09dc00180950cb20014110829904721224245848d0f120cec15c823b03ba08c41198053002a0e141d38141003a075c0168417067a05b43aa41dd8cb20a642c682770006014418f837f045e06cc1a3865303ba0eca1a3c1eb060a0eca18fc6590ed208b43b381d5022108ee2c6805d0cbe09dc32d8659053208e424682b9067612243c28221000a175402182a9000604b402981430c660e640a0801d0476076c1d8423b8b1a000c04a851d0a320a9402c831e83ab01ec0e2405d80ba049c002c58d0cb617540218659053208d4096800180020014085405d8cb61754093858d04ea000c32c829904761224245878506221e2402e86530caa06d4118822f00a20dfc0a48767038f106c088405d8b1a010c00180950a3a14640ea827d06360ab40f781eb0cae071c0d9805d046200cc01a82a5802600f40168347082d0a8e026801080bb0a9402e400787f2001a0b3c2a302cd0ad6038877a811f0a64047409f813e0f5a030c2a900c103de15182b481eb01ac07a40bf80d603da042c067010901a603480be840f0a941034233844208ca117c221045d0ace15182b2873f0a9c1f840638552018a1c8c2a707e50e3e15383ee86fb0a9c1fb420d854a0832105c2a504150816152820484130a9410442bb897e0aea1a3c4bf068d0cf625f8464849b12dc126433b896e12d2158c4c505610cbe2628476851f132414743138992117a167c4bd07a90b0624d82c085771264160428f89060a3a158c485051d0936240824c855f0e5c131c3cd00b6098a043c067010d097e025805f8552017a11dc27504730a8c1574237854e0fd2114c3990ef1084e1548776842301c43c641bd80e20cba061c1ad037900ee114803a812301c4061406f80de0242107c225047507061128236837f06b40df4169835a0702099c2ab041d031e03880c681070aac108407f8556084a001c07f0006020c2c64007871a05a400340838cb6020c329823900ca00ac13a87750912123426484b7083e0ac409986330baa109c12f864700b60db40c3862285630ee402a425f8a3603e403e42398cb2049e13d8238810709f40418315024e0efc12f81ee824f0c5413e83f90cc60aec32d8661053a1754110827505460ac424584c508fa1224264827d0086049c31983a103d60ef40d9837f045d020e13e865b01060aec28d851f0676198413e838d0776001c1f3839f06260b3a19dc7750912132432e85d5098e198c1e280bb0c45020e13e80830577196411cc2250471020e2ea865b0eea122426482a300860aec33086630106191c093863306130e3407c810c824f0e740c8812685770f641fe413d836a078203fc65b000604f42c682750cc205143198045025a019403f866280bb01741458206855b07340f7407f853a0a8c15884890992115c03f4239872208e211ac2750546015415d82ac839f09d40f18774827b04f413d86590b1a01940e78653005604b413a81450c661dd402281e3882a12520e7c27d027b1634032812d028a0cb431986590eea1224264866308ae011403fc39d00fd000e32d858d00ca197c0f180030cc20a7419e8235053a04f413a82a30a36147c158830909221964249822509760df411c83b3020a0c140f78261039e00ec008423584f20c2432c40038cbe163403282350006194a11ac65b0676197c2c6832d04690cee32d833b0cbd08d632c87750912132415182350cc5078e0f1838f0b1a0194329865f0007198c1cb80030773010c2ea433b84f20cec32c438f84f2196432f865b0b1a01941c783090cc10e3e32f833b8cc61dd424484c90b1a0a8c11ac3970baa010c04181270c8e05bc0c882f70c65078e032858d0cbe196c0f182350cc20a741848659044a0df41128065027a09d415182b10922123424984b70976107c1d783b304960c1402a80a7046e19543c7876103de085419d430984420a7413a877509161244262849308fa12ec1844235846a078c32f8663072e196c14c80650b1a04f413a82a30562124424984bb07620c1432d82990b1a09d415182b10912132423f82210b1a196c13a82a30baa010c12681c703dd0df61bf8238861304f41c2822f076606cc18281ea846b0cb432c41e380ca163432f865b0ca60c2411a81e30cb108d6329865f0b1a019411a877480ff01fc311433d8ca602d615180b5046b12442468493096e12ec20f833c83c708940158277027a) (ReplayFast.packedGroup 6 0x19208ac785019607ba060c04500a6045420e828d019603020fec283063d07be0bf81e985460a341b641d58f0a032c030828d054502de0ea80b6810f021c0a741c583de07a416e81c483e30eb411f83b283cf1414283801083a702741e741cb84e2072a096c04b025904d613b813483430f14064419f879a05d4151408b8106074c008407b81f201ec045419b8432072410241838f0a0aa41e380a100b6090c1474181835a07020a6c27504de15b2092c18b073e046e125805e821306c4113810387a60a5a07ec0d901df03bc10a821d0ab103be2b082190aad038614d821503ea07f41d240d9835a06bc0f340d782760f92045c125011607c40af40cd806e0182055c283051a0b0a053c2db076a0c72052c2e30389028e33a83550d1d027e0c385e681230084000407d806e0d54376403b8d220d5433b40218122027c01080ab0076062403e403b80760b3404882910146031c0b140a3804202ac0c48090807700ec01080ab0122027c008825b04ba009c0448198807700ec048409f85220266039807102c5025e1ce811a8127019c04f403b84ba03f401d4021812200840a18149052206640af8161020a084418183eb07f6035c070862e804301940498097004202641db8714812f008404980970df60edc0524097814602641db86e480430084048809701f2052a04cc0a5014d025e14881a102bd024e04882910206129c1a3816280430194066802100ca05140488291076e0264081819e80430194048814d01b20ffc1fd83d90126066c0b584690822025c010409382060424049402186c60264379818306ea1c4c38883210041036603280cd8e061c5404d86e48123065c048409385220fac087833f094d02460488093012a1b6438582f501461e5c37b40918156036403281490dd61c2c39383ff06c60244066870501de00bc22480d10f2a1c940348371064a1c8a06cc18102860f02055c0d901550aae0bf81730b6906f60138010834304840cc419f8332057a0cec05b06d9062607c819881571c2c38d81a10e39029605286e301461be2052c0a5015506160fa83c50615060e1558373033d029e37986d7014e1c3a0c0c181031206140c185f8831306042f986ab03161a9a055c0ab0da5024e0ce81bd0312024a17ac6d901561c820dec1bd033b0fbc0ce41bd812617d40c986b6812f06f404b809b0da506f636a80a30de1024e35182f5012606f42f681790bd106f60bf81910d2906760ce869f02fe17aa0cec17302ea17ba049c2910125066e37a8709012e1bfa070c1bd0e3d026604c80e10de2029438040e1813a025c37c40998de61c3c04c86fc80bb0e7402e40d9833a1c240cd870681af035c1f480d901c10fa61f4870a81af1bb439280d70e2506060c083ef0bde05dc34c43c187820fc42e5818b0c3d0fc60b981750b9906160c881850be90bd634d85ed03161a8a00dc01b05e9060e0c186b681c3038437443e981b61baa0c4c187031217e2066c19707d2033406b86e687df05f40bd81710bed0fa638280cf0dd5067e14883fd07fe0e341f5419d833a067c38b43c18c2e17241b7c17f0c350d7621e808485eb0bd404242ab85560dbc1ae43a584d20e9208dc04b03220e0c08d43278312064c2e940d1864e034407783c100d10f3e00f82f301a603bc3cf808487170d541c8413f84f60e2c09f438f84e203da160c3cd0581037e11e82490472037c02f430b84360d2c1d3838f047e091c11c830b04090e9e26784d102a6048c102823d04710826104828104710a1e14d823883570a6c10f82388083012c1cc827303220f3c009c3a707110016009836d00c60a1c02c80570032093402081ab000907f60fe848a87cb09dc02943df84ea0e221edc1d3026503b61ce80ec84bf07d4104418f866e0f8208ac04b022a097a0c6c31903d506060c0818d032606242f8418d8bd2062c3494181830206140c885ea830306340c0818f0bed0f5e141838883fb0cbc0fe43d5808a014a0dec72b07b61cb20aec15f037a05721e8c3d307d20c0c0b143cf850a0a0c0ca43c18f3a112a1ddc1770096059c0d141e784fa0c540f343b9860e19421d3c25109110e9614c8238858306241604335866a031a1c1c45b057a0204057c4cd015d023602d818b079a02321a3c2c5018d0d060da876e80bb012c02e432982460e2218fc28903f903ee14c8269043a06d407d42eb85d60712185c153091d00b610a802c860f060c02d825e80bb016c02e42e7899a011412642cf82a610b2160c34d072109463c280cb015f0944194404d809a02ba096c191025a030215dc3cd05470e5c1cf4135826a0d0211dc1cd026508ce13c832c839706d40e54231872e03b2111c30b057612820a0c04f054504b626880038102018a000c0010cb6195410e86530006050418c82150cae04b432f858d04ea07ac0d982ad04f219640e58661039a04cc14a81db838a0b8c17383ea83af0dfc1f541cb85320e143ba816d8f1608ba0a0c65b0002050432e412d8cb604b40b6865681bb03741c441c784fa0c6c156416d8002000c0b6865d062e071c329821d0ca9071e13e82ac82db00040a0c21f0ca904b600082150ca903ee1188789091608e2078c397078a0e7a057c0fb0075021e173816880bb0f340c18194803b071c107401580120b02002c2cf0831000600a8001002a00142c685d50086))) (q (q (ReplayFast.packedGroup 6 0x5fc15580f50d7a04ec05a821d036a061c0df81430ecd01de139807305360e24245832f0912032c3c280770126025c04c821d036a053c1bf83eb066e07dc052c28b06da166a04cc5b7033a1ae204bc27305360e2424487850196024c2458789065e045404682a30b5a0a2410e81b503ee0cdc05f409383a204540ce86bc80ef09cc039829b0712122c3c483a302e605fc15580f50d7a08740da814f016a0dfc0c383e707d6050c1ff80af06ea0292039c07705321dd4244878500e6024c35d819d0b79024e08a808d0b5d01ce0b9817f0d7501060268233065a0e4c148825304ae0aec107810f035a01cc08f81bc803b009c000813504e60074056829b0712122406581c50b42067c2d5402780420f4c0488041004e047203bc5b9022a1b3a013c0f905ee01341e980990212050415a8011018e096401382c502420224253810a808309cc000801d015a0a6c1c4848d0676122c197802107a6024403581db008201dc05e81eb060a025c0c680930c89025e18283a30f2e052c2c18097022101de14d8076817b1ab408a85a280831acc08a8040815b1ac408a85a4814b030c3b383a90ed901de10e81b503f21ca405e406b82d20e4c12a835e805f05ec031402180420004139801d005e13ac27485bb0b8a01ac2ce85a905360e5c0c4804d071216fc24480cb046e014e1a4808a805f045434840218042000413980f10912032c03b849502b600bc1d183fb01ae16d409d8053032e1a7c3b280e702860662010c00104e603c424480cb00ee0e8c1fd859b015a03e4026827301e2122406580770cde1e140218021027609cc0788489019601dc24a815b0c621a040bd80f301ce072c3458065014a19a2010c021044a0ad40ae811d02de0a5403186310a7614e401b801107b619e2056c0ad04e603c424480cb00ee1912073c13902ad035e13980f1015a122435480cb00ed02fe139811503a20fac1bf81d2813b01cc14b409387460e5c1ff8092803b00740988273009605dc0b381a701ae02b41cc80f301d202741c480f7050a0dac1988212813b0e640258489091a1e14165833b060e018c08c83b102d6007c179835d08cd0076139801d026205dc08b837b0096059c0d380ad07320aa407383890eea03dc142827f042610ac19d82bd049a0ec408c81d905a60bc404e80be83a70a6411740e78912039c24640418b4e01042e141d18b6608e42e141c58f0a07a40ce86a883830cf421d40e380c2038c133842c834b10b43c2815309120822041c1d10105066e144819a82d30e4c0b483ec814b0c640c680a506f106663c281e9033a186a0c4c29b059d024e04983e6830f05cc1b74087810e07020c1c1c9071e1224188802c82c305cc029415f865211b2073c78505960cec073415781ca069a09ac17f04b503d60b9817f0d71006e04d801a80bf032c3c280a10b6a05fc151828d00bd03ce0bd8100816f0c6405b818c819f0a7416140bf870e114418640ad805e09cc078849502b6123419d848905961e141cc813102ee012c08b801d042604641d881a700c60e0402b801f05e6027406980bf0f260212017c0ad04e603c424a815b091602a424483130f0a0a7402d817302ca00ba034c3390d1500be1e380f3030602840ac8061034a055c1f083810646011c01780cf00d203d208ac27302fe0e5c0218115015604162448105032902b609880ac822f0e64025811708b6048c0408134803b007425984bb0f0a048c09ac213020b0a141c440f1853a0e22034c2ef00d1039e1cc813102ee012c08c83b1034e074c03140d784e604c41dd40c384da0a7c11740af85c6030a053c1cd0389025e1bf81f081270dfc1d5406b82fe01aa03bc17f01e101ae0bd859e80cf03e40334017802e02ba033c1430219014e0bf817b0d3d00e61588428803b0e6409883ae800b00142ca401782760cec15c82bd026a08a406b8017022e04641bd803900cd00160028001003a0b6c029813b033201aa038c68301ce18a2035c3d302be058418181ff020a0d7a00ec00500020b6c01083a307a603e40b1807102120bdc026801d02820c0c10883d1018e0ad4008835f07fe0b1c1278259004e0ddc0e28089014d019e05f87930125001600080770d120014033806b012e152a03bc00100ee061c34482ed00c9061e1d183fb01f204ec0a1876300d6001634380050d1101de00081870276010c1d183fb032e1d940a180770312153435f80050d8106260b282ae80ef04ec03b828105da1b0208ec1630312058200ec393003a0aec08e405382f605dc34b4009801210fa002c13b008609dc154839702fe0f141cf81e9099a1344259841d01020ebc00b8053070a00120f4c785019607a210bc217006e089a0c3c18702f605cc34e41878d6a061c35042818c3a161403b861883ff1c6438d82b502c107ee0fd828103fd0b6e326859504ba1a2200ec393003909561f1816985b605a2094c25504ae04a216dc2e105c6083a167c1f5042a0d541d38236850f085414340c183220302157c2af0da10aee17282ce815f10ac057416985ca05a4107425d872e097211cc18b057505b605281ea829f08740da816d047100760a7827900390b3e20d820e852f01b4085429187260072131c0ab073d097e14d83de83af0cdc0eb425d8086098a12dc17702e61aa2121c16500ed089e1a7825e840f0b3c10341ef81d2) (ReplayFast.packedGroup 6 0x1f435786c70aca158c03986cd01be0074365407380fa1abc02686c70d9e15942b186a500e61b1403f80f10912014c049407f84ea16e203ec6c70d9e011c2dc4075819204bc03a407b86b2020a006c1af036201fc006406f866a04ca024c29f009101b611683dc80c300ac0e74057879a05d40d180b301d211b2025c327013e194200dc0d50035012613582d6806b05fc03740338536033a016c14300d900a613a832a8007064c001400d805213cc002800c805313cc00e800c801f0d540be8236801b00342bc800d0aa2003427f800f0a9e148c16682c9005a15dc0148108805b05fc1e280bd09c500a62a1836100f900561aa817d03360e2a006c061002a003401485410a46159c10d807b0ad500a603080150a46085400680290afa01ec2a240298a46003410a829b056612241888217005202b42a44029842a0a6c15984890622085c29e400d8a02148c27d84f7042a1424062834b001a0e942448311005a091c08784f4802b018429180d901de039400a80db0a110056291806101b203bc07280d906c606a407e82750086040400a8095006601ec1a9835102fe02ac07b805f00921224245848d09a202fc052832f06ce098c01a820304020a1402b839b0a7e135c2a0804b019a00a40ef81b7013100ce2b5828709121e140178548802b010c00a856b0abe144414d802b026e08d200ac04304ea06a403d835306a205fc05580f700be0124244848b091a134405f80a5065e0d9c13180350066080c100828500ae0e6c082850f0a1a1354066804b005200540db81de820b04dc02a802b0a7d04062aa807b0a7903f6276807b09b5039607e8101030603942b5410181b2157c03d853e81fb036427d818309f1039603d854081b70d5427a40cd84460b5416881f680f700dc1aa819300f6030a062c29b030901862b485230aea139c13a82870aa6140c24480430f0a00bc2a3400f822e003c13980db00c2007426c813b0a0213ec0d5849502b613d40b8810080c3003c03080db0a46045c0d6818d003a136427d8273050e031424a815b09121e1409d8113034e13bc07284f4801f003c06d857500c2139c07e85710eea12243c281130a05018600780610aba156c00e84f880c3045c0668523053607d410c80db001e0414281805b00c2151a082c271050e1224065819f020a1422066c523022e036c10c82710a8207740b8878509f6016c0664117801e15d400284fe81b7154400780da81fb09e40c040db8aa6007427b40cf84d2053a05ec0430006150a007c00f017a1552007c0bd09ee02f427085510316016c13a80cf06da1e1415f848909a6148c08b877501ee03f408c400d835a003c00684fd027e079a05ec0bd01b6138a05ec0db09b205cc08d80bd09d9046e291821b01fa139208cc1ad0ade04fc2bd40db8a46036c08c8175078e046c021805b0006033c2a1411b878e05d427f8275023603c208cc50902e6016c067857881b7036c283811902ea0f3406d8523035a04fc27e84ff0eea046e24480cb071613d2025c1c90432012c02a81e105aa04dc11141198a12036e291817302261e1415f848909a6049c06d81170af21dd42b94117879a0d2c1c840db82261e142448127029a14bc3ba80f701fa15ba062c17109e901de260808506ca01da025c27103c9005e1cc81770096017400b403b8d0e1664000803b0d1a00742f2409781260312040c04b0706031a01dc03b0c5e1a44343827502fa179404080ab00be069c09384d10cfe0e443ba80db012e122201dc5e50a6a14dc09786430d221a1c0bf80ab00be13440268391069218bc045803a812705fc0494115899610a41e68245014104460bf80af02ca0da2073c28901cd043e0be818881e70e5c11b406f869a01bc0794105803a001207ac34d06aa19ca075c273046103a611f832881cf091c106406f812611aa012c02500dd037e0a2800681bb09cc06e819e816304bc05840bd817a02bc24440d7825e0f52030c03702f6018406f8206810b05fc1e283910efa0db200fc01f01a60212063c39d0231030e03180610492092c145828d041a05541be40bf82fe025a05ec05b079a0d0c07b409781961e1404b40b587f203aa03dc42d034a054c11e820a80db01b403d40af80b6032c3c283cd024902b60bf834b012502960bf82b6812f0184031828d0489024e3c280cb072208dc146811a810305fc235846d02ce032c09183d7048901de1e283e080e7064c039402f806e00ba039c3c50716000c2688241024603c2001c38b09a200dc0014049883a0ae43c2848d0091017e091808100930f7c142836c808f09d40218191073a004c05582850329010618a81ea804f02ac0218273072e07a40824021828602da00ec01d004e0004010827305520104039829b071212243c280cb00ee05840498221008e0f0c151865100b60674024828e808f00040138021003a0104139807305360e242448785019601dc0b08093008e19440ce859a809307cc0fa823b0b81011e139829b0712122c3c4832f0912032c08a8397011a0a8c11b81d507920f2c02f84dd09be0a241a48049008e0ccc2d88215012e06ec0dc809980660d4c00a40978186075c0fb407784e600040138021003a0104039829b0712122c197848901961e1403b83c3012e024c1518099043a06d405281f8812f00840008027003a0104039829b02e6)) (q (ReplayFast.packedGroup 6 0xcbc244878504fa049c02380a70cf208540708787066e06cc020800700760e341af83b90bcd00260028003003a179a003c003053a00143458069043e07ec0fe806c800b00140238003000e000409385e3001200ec17d80ea8013001c0028047024e178c000800300d6174c06e829b0bb1001e0018009001e00ec14e808d000e002c327400f80120014023800305fe0074327808d053619b2005c0030016002412e804b004d002e001800b003a165a005c009000a011c00182ff00760a74046858a801300140238003003a0024093859680130014023806b000205fc00180ab00be13441c8834904ea007401d829d000e14cc05d804d0021001e00f8005800609a414c8005000e1624009857e800f000c000800704d20a641c4849502b6123415c848901960b2c0bc839d003608da003c007012a0014001826905320e2424683670912032c3c280010a2a144c2e8801d02fe02fc05d826306da18dc1ca8247051601640a48009001601440078635043a04f2007c00304d20a641c48489000208ac00a80b70c7202b431f400b8006023c07d837f00f218d2004c26905320e2424682b909160cbc01480bd00320a9410e81b503f1001e002800304d20a641c4849502b600041158065026e001c2e8801d02fe025c05d8043034e0d2400681ef0c6a18fc18a816d06ed001e09b826905320e2424a815b09120b2c0bc8045018e069c04d81ce800b000c13482990712122c054848901960004002808d079a067c0ba84f309e215fc1c885e3069200240a385cf05821784003831700760ddc0b2818e8013000c0008299011a09a41c484890196067c2f184f109e605d424a815b00ca04dc02b81a702ca07bc01d80df0bc1001600285d30b1601343108001000609a414c83890912025c1a480430a2e1e14017808b0c910016001826905320e2424480cb00120014007800a802b005404b400f81f205740b7800f002b0d24199400f80460e42005c0030012001413482990712122406583110002002c2ed85cf002a003c1aa8289078a0e541238397040a00ec2f1821b028a02d42f0400b80060024002801702de03e41348299071212540ad80010456007404b80a30166051408582eb00160c5418d82fd01ea01940d381370b0d002e0a2827d074202440f683bf04c209641fe80210015005e07c815c802b176c04185ce8013002400a85db09e213cc0268053002d008e04883c3078a047401d83350206096403740178002173c0be800304d20a641c48489019603cc1c885e3078a032200ac00304d20a641c4848901960c4400080150b9d002607c8003003a00242cb8591028a031401940098006000404b8349009a010c00680650286002404e80118116028a006c13700c10026001826901f20a641c48145013a1224000817f0196098c1ca8097069200340268010800b0134001826905320e242448785000214842c785d7012e010c1a48625005e022c33240038bbe00040028689000600ec00b80090c99005e0bf85950a5614bc12e80af00ba1a14235863d01be1a0c027805d002d00262ca830f07f21a0c0048035025e005e018863c8013019409b8034800700042ef85950a5214b41e28003012a008c31e812f010204b403a80d30012005c02381270d09008e0188002803f049c02340038bbe00042ca804300ca0bb409b86850486193400f863d024e01c4001867100e609f418a82ac803f0bb43428137078a010c040825100ea107404d812700aa09bc0234009878a09bc110812f0102027c0608151025a008c17c803d007e0164004801e806300c403d868480631a2403e803b024e011c15080010b2a177c04a80710ce2071c01c864d00b602bc088816500ee00c201cc12700e500c61e2817f0542088402d80890222059401c808505b200c4052407d8bbe01f4002c0050d0901f62ca85df00860004295852f024e037c3448683000605fc326819d057e134c058407b800a177a038c0010bbe05fc314803706aa030c21682bf02a6134c03e400381f200042ef807b0ce21a0c1a5817f0c5201c40018037051a0f0c05c80e280f702441d0852b0a5e01ec13e823b039a0504149407b808e199c059866b01320d140df83fd068101ce02386290cce010c1ec83c5000619c40a280f900e60ff408581c30cd60264049407381f20514026852b0a5e01ec0458357020e043201ac0350c51013e03281ef026e069a012c4890eea011a00dc27501da01140978025018e0d6c0d3805502d6070400d40478cf61774340804f0c76011c2c9404f803a19f4039804f019302cc01d404f8002164c13a80f100e6007433e83a10d02149c29280f9009a051406480650023013c00840c9892a056c09b83010c4d01ce340864b00e60232051c0a30c5900e61548039033903161bf810c80e70a6c14c8072817b09d402181e307bd02ee32080130d1d012e02586208167051418440b1858218a2052c3cd02b100c601880d0813f0a9c1ce82e7034100e602d8038813300ec34183390cd5024e1a2834081030644040408b801a022a044c18b0229013e0278089025501d60bc8074810705f41c5407d82fa0d5400780e70715002e005812a804b04bc03e400b84ca002c012407f85be0ba41de407d82f209d40d180b10506057a039c6c30bf616e403986c90d8e1b3c0bf805f0156134405d86a480e7) (q (ReplayFast.packedGroup 3 0x1c00280030bce1a3c021866f04be122424587850f12049c023800f01f203fc0b1816f052a018c0068000801f0014003800b0bce000c337825f09121e141d080430a7603e40a2810b001e04a4016807f094d003e00285e702de018c0488335056a18c401b8259026619e2006c631006e19e411d8669001a0124032837f00cd002e000800b000a000c2f38043014200743c2868f024e0092005c0050ca1001e00080050c8a0024347812f000e002c023827b010d002e0018275008a0014337829b0712123415c80550cd200ac032821d045606d40df81490ecd001e0018275000a19bc14d8389091a0ae406b848b0152) (ReplayFast.packedGroup 0 0x1000a166a000c0090016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13017 : (runProg 5 (evenMask 217) (s13017,get4 s13017 0) p13017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h64 h70 h72 h78 h79 h80 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u71 := (R u80 (R u72 (R u70 Z381 70) 72) 80)
  have u68 := (R u80 (R u72 (R u70 Z390 70) 72) 80)
  have u88 := (R u80 (R u72 (R u70 Z393 70) 72) 80)
  have u104 := (R u80 (R u72 (R u70 Z394 70) 72) 80)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u76 := (R u80 (R u78 (R u72 Z814 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13017 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2012,(R (R Z3316 u96 96) u112 112),(R (R Z5316 u22 22) u86 86)⟩,⟨Z957,(R u45 Z2299 45),Z3719,(R (R (R Z5498 u22 22) u86 86) u127 127)⟩,⟨Z1306,(R u113 Z2616 113),(R Z4240 u79 79),Z6384⟩,⟨Z1583,Z2947,(R (R (R Z4937 u22 22) u76 76) u86 86),Z1583⟩⟩,⟨⟨(R u1 Z102 1),(R u45 (R u43 Z2103 43) 45),Z3436,(R (R (R Z5420 u22 22) u86 86) u87 87)⟩,⟨Z1000,(R u45 Z2335 45),Z3794,(R (R (R Z5546 u87 87) u96 96) u112 112)⟩,⟨Z1391,(R u49 Z2682 49),(R (R Z4334 u22 22) u86 86),Z6612⟩,⟨Z1636,(R u107 Z3035 107),(R Z4991 u76 76),Z1636⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R u43 Z2214 43),Z3517,(R (R Z5451 u22 22) u86 86)⟩,⟨(R Z1067 u22 22),(R u49 Z2505 49),Z3873,(R (R Z5746 u112 112) u127 127)⟩,⟨(R Z1435 u26 26),(R Z2781 u102 102),(R (R Z4392 u87 87) u102 102),(R (R Z6857 u68 68) u104 104)⟩,⟨(R (R Z1780 u66 66) u102 102),Z3104,(R (R Z5041 u76 76) u127 127),(R (R Z1780 u66 66) u102 102)⟩⟩,⟨⟨(R Z748 u16 16),(R u107 Z2239 107),Z3591,(R (R (R Z5471 u22 22) u86 86) u96 96)⟩,⟨Z1168,(R u113 Z2553 113),(R (R Z4084 u76 76) u96 96),(R (R Z6008 u68 68) u104 104)⟩,⟨(R (R Z1516 u77 77) u94 94),(R (R Z2839 u87 87) u127 127),(R Z4624 u102 102),(R Z7447 u104 104)⟩,⟨Z1859,(R Z3182 u64 64),(R (R (R Z5218 u22 22) u79 79) u86 86),Z1859⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z2020,Z3320,(R (R Z5320 u22 22) u86 86)⟩,⟨Z970,(R u45 Z2309 45),Z3758,(R (R (R (R Z5502 u22 22) u86 86) u112 112) u127 127)⟩,⟨(R u90 Z1348 90),Z2648,(R (R Z4252 u79 79) u127 127),(R (R Z6460 u88 88) u94 94)⟩,⟨Z1587,(R u90 Z2976 90),(R (R (R Z4954 u22 22) u76 76) u86 86),Z1587⟩⟩,⟨⟨Z156,(R u109 (R u107 Z2141 107) 109),Z3462,(R (R (R (R Z5426 u22 22) u86 86) u87 87) u112 112)⟩,⟨Z1007,(R u45 (R u43 Z2395 43) 45),Z3830,(R Z5662 u127 127)⟩,⟨Z1409,(R u113 Z2708 113),(R (R (R Z4349 u22 22) u86 86) u112 112),(R Z6630 u104 104)⟩,⟨Z1678,Z3067,(R Z5000 u76 76),Z1678⟩⟩,⟨⟨(R u43 Z530 43),(R u43 Z2223 43),Z3545,(R (R Z5457 u22 22) u86 86)⟩,⟨(R (R Z1094 u69 69) u87 87),(R u113 Z2513 113),Z3881,(R Z5824 u102 102)⟩,⟨(R u90 Z1454 90),Z2787,(R (R Z4420 u87 87) u127 127),(R (R Z6871 u68 68) u104 104)⟩,⟨(R u43 Z1789 43),(R u45 Z3117 45),(R Z5197 u79 79),(R u43 Z1789 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R u43 Z2243 43),Z3604,(R (R (R Z5480 u22 22) u86 86) u127 127)⟩,⟨Z1219,(R u113 Z2557 113),(R Z4114 u76 76),(R (R Z6124 u71 71) u88 88)⟩,⟨(R (R Z1541 u22 22) u26 26),Z2853,(R Z4640 u102 102),(R Z7757 u104 104)⟩,⟨(R (R Z1885 u68 68) u104 104),(R (R Z3208 u94 94) u110 110),(R (R Z5223 u79 79) u87 87),(R (R Z1885 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z2047 u71 71) u104 104),Z3328,(R (R Z5324 u22 22) u86 86)⟩,⟨(R Z985 u87 87),(R u109 Z2320 109),Z3762,(R (R (R Z5508 u22 22) u86 86) u127 127)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),Z2665,(R Z4312 u127 127),(R Z6480 u88 88)⟩,⟨Z1591,(R u90 Z2988 90),(R (R (R (R Z4958 u22 22) u76 76) u86 86) u102 102),Z1591⟩⟩,⟨⟨(R u1 Z213 1),Z2177,Z3467,(R (R (R (R Z5430 u22 22) u86 86) u87 87) u127 127)⟩,⟨Z1024,(R (R Z2458 u16 16) u64 64),Z3854,(R (R Z5686 u102 102) u127 127)⟩,⟨Z1420,(R u113 Z2720 113),(R (R Z4355 u22 22) u86 86),(R (R (R Z6758 u68 68) u74 74) u104 104)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z3077 u64 64),(R Z5005 u76 76),(R u113 (R u65 Z1723 65) 113)⟩⟩,⟨⟨Z579,(R u107 Z2227 107),Z3553,(R (R (R Z5463 u22 22) u86 86) u127 127)⟩,⟨Z1152,(R u49 Z2523 49),Z3885,(R (R Z5868 u112 112) u127 127)⟩,⟨Z1468,Z2801,(R (R Z4572 u96 96) u112 112),(R (R (R Z7232 u74 74) u88 88) u104 104)⟩,⟨(R u107 Z1827 107),(R u109 Z3139 109),(R (R (R Z5210 u22 22) u79 79) u86 86),(R u107 Z1827 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R u43 Z2247 43),Z3620,(R (R (R Z5489 u22 22) u86 86) u112 112)⟩,⟨(R (R Z1227 u8 8) u22 22),(R u49 Z2578 49),(R (R (R Z4194 u22 22) u79 79) u86 86),Z6296⟩,⟨Z1574,Z2868,Z4684,Z1574⟩,⟨(R (R Z1889 u68 68) u104 104),(R Z3234 u64 64),(R Z5247 u79 79),(R (R Z1889 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2054,Z3412,(R Z5368 u112 112)⟩,⟨Z993,(R u45 Z2330 45),Z3767,(R (R Z5531 u87 87) u127 127)⟩,⟨Z1385,Z2673,(R (R (R Z4329 u22 22) u86 86) u96 96),Z6538⟩,⟨(R (R (R (R Z1623 u79 79) u87 87) u96 96) u127 127),(R u43 Z3009 43),(R (R (R Z4964 u22 22) u76 76) u86 86),(R (R (R (R Z1623 u79 79) u87 87) u96 96) u127 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z2204 u74 74) u110 110),Z3498,(R (R Z5447 u22 22) u86 86)⟩,⟨Z1042,(R u49 Z2491 49),Z3862,(R Z5724 u127 127)⟩,⟨Z1431,Z2748,(R (R (R Z4366 u22 22) u86 86) u127 127),(R (R (R Z6823 u68 68) u88 88) u104 104)⟩,⟨Z1748,Z3100,(R (R Z5030 u76 76) u102 102),Z1748⟩⟩,⟨⟨(R u45 Z633 45),(R u107 Z2232 107),Z3575,(R (R (R Z5467 u22 22) u86 86) u96 96)⟩,⟨Z1157,(R u49 Z2531 49),(R (R Z4056 u76 76) u79 79),(R Z6000 u68 68)⟩,⟨Z1490,Z2819,Z4596,(R (R Z7279 u74 74) u104 104)⟩,⟨Z1843,Z3158,(R (R (R (R Z5214 u22 22) u79 79) u86 86) u102 102),Z1843⟩⟩,⟨⟨(R Z906 u22 22),(R u107 Z2270 107),Z3680,(R (R (R Z5493 u22 22) u86 86) u127 127)⟩,⟨(R u90 Z1281 90),(R u49 Z2591 49),(R Z4220 u79 79),Z6332⟩,⟨Z1579,(R (R Z2892 u88 88) u104 104),(R (R Z4708 u112 112) u127 127),Z1579⟩,⟨(R Z1965 u6 6),Z3301,(R (R (R Z5276 u79 79) u96 96) u127 127),(R Z1965 u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2015,Z3317,(R (R (R Z5317 u22 22) u86 86) u96 96)⟩,⟨Z958,(R u45 Z2300 45),Z3733,(R (R (R Z5499 u22 22) u86 86) u112 112)⟩,⟨(R u90 Z1335 90),(R u113 Z2617 113),(R Z4244 u79 79),(R Z6400 u64 64)⟩,⟨Z1584,Z2957,(R Z4940 u76 76),Z1584⟩⟩,⟨⟨(R u1 Z104 1),(R u45 (R u43 Z2115 43) 45),Z3437,(R (R (R (R Z5421 u22 22) u86 86) u87 87) u96 96)⟩,⟨Z1001,(R u45 (R u43 Z2383 43) 45),Z3810,(R (R (R Z5550 u87 87) u96 96) u127 127)⟩,⟨Z1397,(R u49 Z2687 49),(R (R Z4344 u22 22) u86 86),Z6616⟩,⟨(R (R Z1648 u16 16) u64 64),Z3052,(R Z4993 u76 76),(R (R Z1648 u16 16) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R u43 Z2218 43),Z3519,(R (R Z5452 u22 22) u86 86)⟩,⟨(R (R (R Z1089 u69 69) u86 86) u87 87),(R u113 Z2506 113),Z3874,(R (R Z5762 u96 96) u102 102)⟩,⟨(R u90 Z1441 90),(R Z2782 u86 86),(R (R Z4404 u87 87) u112 112),(R (R Z6863 u68 68) u104 104)⟩,⟨(R Z1781 u66 66),Z3105,(R (R Z5046 u76 76) u127 127),(R Z1781 u66 66)⟩⟩,⟨⟨(R Z749 u16 16),(R u107 Z2240 107),Z3598,(R (R (R (R Z5472 u22 22) u86 86) u96 96) u127 127)⟩,⟨Z1172,(R u113 Z2554 113),(R (R Z4104 u76 76) u112 112),(R Z6012 u68 68)⟩,⟨(R (R Z1517 u77 77) u94 94),Z2840,(R Z4626 u102 102),(R Z7696 u64 64)⟩,⟨Z1861,Z3195,(R (R (R Z5219 u22 22) u79 79) u86 86),Z1861⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2021,Z3322,(R (R Z5321 u22 22) u86 86)⟩,⟨Z971,(R u45 Z2310 45),Z3759,(R (R (R Z5505 u22 22) u86 86) u127 127)⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),Z2650,(R (R Z4254 u22 22) u86 86),(R Z6464 u88 88)⟩,⟨Z1588,Z2984,(R (R (R Z4955 u22 22) u76 76) u86 86),Z1588⟩⟩,⟨⟨Z161,Z2155,Z3463,(R (R (R Z5427 u22 22) u86 86) u87 87)⟩,⟨Z1008,(R u109 (R u107 Z2419 107) 109),Z3831,(R (R Z5671 u96 96) u127 127)⟩,⟨Z1410,(R u113 Z2714 113),(R (R (R Z4350 u22 22) u86 86) u112 112),(R Z6700 u64 64)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z3073 u64 64),(R (R Z5001 u76 76) u127 127),(R u49 (R u1 Z1694 1) 49)⟩⟩,⟨⟨(R u43 Z531 43),(R u43 Z2224 43),Z3546,(R (R Z5458 u22 22) u86 86)⟩,⟨Z1149,(R u113 Z2515 113),Z3882,(R Z5825 u102 102)⟩,⟨(R (R Z1464 u76 76) u96 96),Z2795,(R Z4493 u112 112),(R (R Z6872 u68 68) u104 104)⟩,⟨(R u43 Z1792 43),(R u45 Z3119 45),(R (R Z5198 u79 79) u96 96),(R u43 Z1792 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R u43 Z2244 43),Z3614,(R (R (R (R Z5483 u22 22) u86 86) u102 102) u112 112)⟩,⟨(R (R Z1222 u8 8) u22 22),(R u113 Z2558 113),(R Z4116 u76 76),(R Z6140 u71 71)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z2859,(R (R Z4648 u102 102) u127 127),(R (R Z7758 u64 64) u104 104)⟩,⟨(R (R Z1886 u68 68) u104 104),(R (R Z3209 u94 94) u110 110),(R (R Z5224 u79 79) u87 87),(R (R Z1886 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2048 u71 71),Z3333,(R (R Z5325 u22 22) u86 86)⟩,⟨(R Z988 u87 87),(R u109 Z2322 109),Z3763,(R Z5521 u87 87)⟩,⟨Z1360,Z2668,(R (R Z4321 u22 22) u86 86),(R Z6484 u88 88)⟩,⟨Z1592,(R u90 Z2991 90),(R (R (R Z4960 u22 22) u76 76) u86 86),Z1592⟩⟩,⟨⟨Z315,Z2178,Z3488,(R (R (R Z5444 u22 22) u86 86) u96 96)⟩,⟨Z1030,(R (R Z2459 u16 16) u64 64),Z3858,(R Z5697 u127 127)⟩,⟨Z1421,(R u113 Z2725 113),(R (R Z4358 u22 22) u86 86),(R (R Z6787 u68 68) u104 104)⟩,⟨Z1731,(R Z3078 u64 64),(R Z5006 u76 76),Z1731⟩⟩,⟨⟨(R Z588 u16 16),(R u107 Z2228 107),Z3555,(R (R (R Z5464 u22 22) u86 86) u96 96)⟩,⟨Z1154,(R u49 Z2524 49),Z3886,(R Z5972 u68 68)⟩,⟨Z1471,Z2804,(R Z4580 u96 96),(R (R Z7251 u74 74) u104 104)⟩,⟨(R u107 Z1828 107),(R u109 Z3141 109),(R (R (R Z5211 u22 22) u79 79) u86 86),(R u107 Z1828 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R u43 Z2248 43),Z3654,(R (R Z5490 u22 22) u86 86)⟩,⟨(R Z1276 u26 26),(R u49 Z2579 49),(R (R (R Z4196 u22 22) u79 79) u86 86),(R Z6304 u88 88)⟩,⟨Z1575,Z2871,(R Z4692 u127 127),Z1575⟩,⟨Z1890,(R Z3235 u64 64),(R (R Z5248 u79 79) u96 96),Z1890⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2057,Z3418,(R Z5372 u127 127)⟩,⟨Z995,(R u45 Z2331 45),Z3773,(R (R Z5532 u87 87) u96 96)⟩,⟨Z1386,Z2674,(R (R (R Z4330 u22 22) u86 86) u96 96),Z6540⟩,⟨Z1626,(R u43 Z3011 43),(R (R (R (R Z4965 u22 22) u76 76) u86 86) u127 127),Z1626⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R (R Z2206 u74 74) u110 110),Z3500,(R (R Z5448 u22 22) u86 86)⟩,⟨(R Z1063 u22 22),(R u49 Z2495 49),Z3863,(R (R Z5731 u102 102) u127 127)⟩,⟨Z1432,(R Z2756 u22 22),(R (R (R Z4368 u22 22) u86 86) u127 127),(R (R Z6833 u68 68) u104 104)⟩,⟨Z1749,Z3101,(R (R Z5034 u76 76) u102 102),Z1749⟩⟩,⟨⟨(R u45 Z634 45),(R u107 Z2235 107),Z3578,(R (R (R (R Z5468 u22 22) u86 86) u96 96) u112 112)⟩,⟨Z1158,(R u113 Z2550 113),(R (R Z4068 u76 76) u87 87),(R (R Z6005 u68 68) u104 104)⟩,⟨Z1503,(R (R Z2835 u87 87) u127 127),(R Z4604 u112 112),(R (R Z7280 u74 74) u104 104)⟩,⟨Z1847,Z3176,(R (R (R Z5215 u22 22) u79 79) u86 86),Z1847⟩⟩,⟨⟨(R u90 Z924 90),(R u107 Z2271 107),Z3684,(R (R (R Z5494 u22 22) u86 86) u112 112)⟩,⟨(R u90 Z1283 90),(R u113 Z2602 113),(R (R Z4224 u79 79) u102 102),(R Z6348 u64 64)⟩,⟨Z1580,(R u49 Z2902 49),Z4716,Z1580⟩,⟨(R Z1966 u6 6),(R (R (R Z3313 u96 96) u112 112) u127 127),(R (R Z5286 u79 79) u102 102),(R Z1966 u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2017,Z3318,(R (R Z5318 u22 22) u86 86)⟩,⟨Z959,(R u45 Z2301 45),Z3735,(R (R (R Z5500 u22 22) u86 86) u112 112)⟩,⟨(R u90 Z1337 90),Z2628,(R Z4246 u79 79),Z6420⟩,⟨Z1585,Z2958,(R (R Z4947 u76 76) u112 112),Z1585⟩⟩,⟨⟨(R u65 Z130 65),(R u109 (R u107 Z2129 107) 109),Z3439,(R (R (R Z5422 u22 22) u86 86) u87 87)⟩,⟨Z1002,(R u45 (R u43 Z2393 43) 45),Z3813,(R (R Z5560 u87 87) u102 102)⟩,⟨Z1407,(R u49 Z2688 49),(R (R Z4346 u22 22) u86 86),Z6620⟩,⟨(R (R Z1649 u16 16) u64 64),Z3054,(R (R Z4994 u76 76) u102 102),(R (R Z1649 u16 16) u64 64)⟩⟩,⟨⟨(R u43 Z522 43),(R u43 Z2221 43),Z3521,(R (R (R Z5453 u22 22) u86 86) u127 127)⟩,⟨(R (R Z1090 u86 86) u87 87),(R u113 Z2507 113),Z3875,(R Z5817 u102 102)⟩,⟨(R u90 Z1443 90),(R (R Z2784 u86 86) u102 102),(R Z4408 u87 87),(R (R Z6869 u68 68) u104 104)⟩,⟨(R (R Z1782 u66 66) u102 102),(R u45 Z3108 45),(R (R Z5056 u76 76) u127 127),(R (R Z1782 u66 66) u102 102)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R u107 Z2241 107),Z3599,(R (R Z5474 u22 22) u86 86)⟩,⟨Z1206,(R u113 Z2555 113),(R Z4108 u76 76),(R (R Z6028 u64 64) u68 68)⟩,⟨Z1523,Z2844,(R Z4628 u102 102),(R Z7747 u64 64)⟩,⟨Z1862,(R Z3205 u110 110),(R (R (R Z5220 u22 22) u79 79) u86 86),Z1862⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2022,Z3325,(R (R (R Z5322 u22 22) u86 86) u112 112)⟩,⟨(R Z983 u87 87),(R u45 Z2311 45),Z3760,(R (R Z5506 u22 22) u86 86)⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),Z2651,Z4280,(R (R Z6469 u88 88) u104 104)⟩,⟨Z1589,(R u90 Z2985 90),(R (R (R (R Z4956 u22 22) u76 76) u86 86) u96 96),Z1589⟩⟩,⟨⟨(R Z164 u8 8),Z2175,Z3464,(R (R (R Z5428 u22 22) u86 86) u87 87)⟩,⟨Z1017,(R Z2456 u64 64),Z3842,(R Z5679 u127 127)⟩,⟨Z1413,(R u113 Z2718 113),(R (R (R Z4351 u22 22) u86 86) u112 112),(R Z6712 u64 64)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z3074 u64 64),(R Z5003 u76 76),(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨(R u107 Z554 107),(R u43 Z2225 43),Z3550,(R (R (R Z5459 u22 22) u86 86) u112 112)⟩,⟨Z1150,(R u113 Z2516 113),Z3883,(R Z5826 u102 102)⟩,⟨Z1466,Z2796,(R Z4533 u112 112),(R (R (R Z6873 u64 64) u68 68) u104 104)⟩,⟨(R u107 Z1815 107),(R u45 Z3121 45),(R (R Z5207 u79 79) u127 127),(R u107 Z1815 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R u43 Z2245 43),Z3618,(R (R (R Z5485 u22 22) u86 86) u102 102)⟩,⟨(R Z1223 u22 22),Z2575,(R (R Z4120 u76 76) u127 127),(R Z6160 u71 71)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z2866 u64 64),(R Z4676 u112 112),(R Z7818 u104 104)⟩,⟨(R Z1887 u68 68),(R (R Z3210 u94 94) u110 110),(R (R (R Z5225 u79 79) u87 87) u96 96),(R Z1887 u68 68)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2051,Z3339,(R (R (R Z5326 u22 22) u86 86) u127 127)⟩,⟨Z989,(R u109 Z2325 109),Z3764,(R (R Z5522 u87 87) u96 96)⟩,⟨Z1362,Z2671,(R (R Z4323 u22 22) u86 86),(R (R Z6492 u64 64) u88 88)⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),Z2999,(R (R (R (R Z4961 u22 22) u76 76) u86 86) u112 112),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩⟩,⟨⟨Z318,(R Z2202 u110 110),Z3489,(R (R Z5445 u22 22) u86 86)⟩,⟨(R (R Z1040 u68 68) u88 88),(R (R Z2460 u16 16) u64 64),Z3860,(R (R Z5712 u96 96) u112 112)⟩,⟨Z1423,(R u113 Z2726 113),(R (R Z4362 u22 22) u86 86),(R (R Z6800 u68 68) u104 104)⟩,⟨Z1742,Z3089,(R (R Z5011 u76 76) u127 127),Z1742⟩⟩,⟨⟨(R Z590 u16 16),(R u107 Z2229 107),Z3557,(R (R (R (R Z5465 u22 22) u86 86) u96 96) u102 102)⟩,⟨Z1155,(R u49 Z2525 49),Z3910,(R Z5976 u68 68)⟩,⟨Z1475,Z2807,(R (R Z4588 u96 96) u127 127),(R (R (R Z7259 u74 74) u94 94) u104 104)⟩,⟨Z1837,(R u109 Z3150 109),(R (R (R (R Z5212 u22 22) u79 79) u86 86) u96 96),Z1837⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R u43 Z2249 43),Z3656,(R (R Z5491 u22 22) u86 86)⟩,⟨(R Z1278 u26 26),(R u49 Z2588 49),(R (R Z4200 u79 79) u87 87),(R Z6316 u94 94)⟩,⟨Z1576,Z2877,(R Z4700 u112 112),Z1576⟩,⟨(R u45 Z1892 45),(R Z3236 u64 64),(R (R Z5258 u79 79) u96 96),(R u45 Z1892 45)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2060,Z3432,(R (R Z5377 u96 96) u112 112)⟩,⟨Z996,(R u45 Z2332 45),Z3774,(R (R Z5537 u87 87) u112 112)⟩,⟨Z1387,Z2678,(R (R (R Z4331 u22 22) u86 86) u96 96),(R Z6572 u94 94)⟩,⟨Z1627,(R u43 Z3018 43),(R (R Z4977 u76 76) u87 87),Z1627⟩⟩,⟨⟨Z463,(R u43 Z2212 43),Z3501,(R (R (R Z5449 u22 22) u86 86) u112 112)⟩,⟨(R Z1064 u22 22),(R u49 Z2496 49),Z3866,(R Z5742 u127 127)⟩,⟨Z1433,Z2762,(R (R Z4384 u87 87) u96 96),(R (R Z6842 u68 68) u104 104)⟩,⟨(R Z1778 u102 102),Z3102,(R (R (R Z5035 u76 76) u102 102) u127 127),(R Z1778 u102 102)⟩⟩,⟨⟨(R Z746 u16 16),(R u107 Z2237 107),Z3581,(R (R (R Z5469 u22 22) u86 86) u96 96)⟩,⟨Z1160,(R u113 Z2551 113),(R Z4077 u76 76),(R (R Z6006 u68 68) u104 104)⟩,⟨(R (R Z1513 u77 77) u94 94),(R (R Z2837 u87 87) u127 127),Z4612,(R (R Z7281 u74 74) u104 104)⟩,⟨Z1853,(R Z3179 u64 64),(R (R (R Z5216 u22 22) u79 79) u86 86),Z1853⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R u107 Z2276 107),Z3708,(R (R Z5496 u22 22) u86 86)⟩,⟨(R u90 Z1286 90),(R u113 Z2605 113),(R Z4232 u79 79),(R Z6356 u88 88)⟩,⟨Z1581,(R u113 Z2928 113),(R Z4720 u127 127),Z1581⟩,⟨(R Z1967 u6 6),(R (R (R Z3314 u96 96) u112 112) u127 127),(R (R (R Z5313 u22 22) u86 86) u87 87),(R Z1967 u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2018,Z3319,(R (R (R Z5319 u22 22) u86 86) u102 102)⟩,⟨Z960,(R u45 Z2308 45),Z3756,(R (R (R Z5501 u22 22) u86 86) u112 112)⟩,⟨(R u90 Z1342 90),Z2645,(R Z4248 u79 79),(R Z6456 u88 88)⟩,⟨Z1586,(R Z2971 u26 26),(R (R (R (R Z4952 u22 22) u76 76) u86 86) u87 87),Z1586⟩⟩,⟨⟨(R (R Z139 u68 68) u71 71),(R u109 (R u107 Z2139 107) 109),Z3460,(R (R (R Z5425 u22 22) u86 86) u87 87)⟩,⟨Z1005,(R u45 (R u43 Z2394 43) 45),Z3817,(R Z5653 u96 96)⟩,⟨Z1408,(R u49 Z2694 49),(R (R Z4348 u22 22) u86 86),(R Z6628 u64 64)⟩,⟨(R (R Z1650 u16 16) u64 64),Z3056,(R Z4996 u76 76),(R (R Z1650 u16 16) u64 64)⟩⟩,⟨⟨(R u43 Z525 43),(R u43 Z2222 43),Z3540,(R (R (R Z5454 u22 22) u86 86) u96 96)⟩,⟨(R (R (R Z1091 u69 69) u86 86) u87 87),(R u113 Z2511 113),Z3880,(R (R Z5823 u102 102) u112 112)⟩,⟨Z1448,(R (R Z2786 u86 86) u102 102),(R Z4412 u87 87),(R (R Z6870 u68 68) u104 104)⟩,⟨Z1784,(R u45 Z3115 45),(R (R (R Z5193 u22 22) u79 79) u86 86),Z1784⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z2242,Z3601,(R (R (R Z5476 u22 22) u86 86) u112 112)⟩,⟨Z1210,(R u113 Z2556 113),(R Z4112 u76 76),(R Z6120 u71 71)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z2847,(R Z4636 u102 102),(R Z7748 u104 104)⟩,⟨(R Z1884 u104 104),(R (R Z3207 u94 94) u110 110),(R (R (R (R Z5221 u22 22) u79 79) u86 86) u127 127),(R Z1884 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2044 u71 71) u104 104),Z3326,(R (R Z5323 u22 22) u86 86)⟩,⟨(R Z984 u87 87),(R u45 Z2312 45),Z3761,(R (R (R Z5507 u22 22) u86 86) u127 127)⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),Z2659,(R Z4284 u102 102),(R Z6476 u88 88)⟩,⟨Z1590,(R u90 Z2987 90),(R (R (R Z4957 u22 22) u76 76) u86 86),Z1590⟩⟩,⟨⟨(R u1 Z206 1),Z2176,Z3465,(R (R (R Z5429 u22 22) u86 86) u87 87)⟩,⟨Z1019,(R Z2457 u16 16),Z3843,(R Z5681 u102 102)⟩,⟨Z1419,(R u113 Z2719 113),(R (R (R Z4352 u22 22) u86 86) u112 112),(R (R (R Z6742 u68 68) u71 71) u104 104)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z3075 u64 64),(R (R Z5004 u76 76) u102 102),(R u113 (R u65 Z1720 65) 113)⟩⟩,⟨⟨(R u107 Z558 107),(R u107 Z2226 107),Z3551,(R (R Z5461 u22 22) u86 86)⟩,⟨Z1151,(R u113 Z2521 113),Z3884,(R (R Z5827 u102 102) u127 127)⟩,⟨Z1467,Z2797,(R Z4536 u112 112),(R (R Z7209 u74 74) u104 104)⟩,⟨(R u107 Z1819 107),(R u109 Z3137 109),(R (R (R (R Z5208 u22 22) u79 79) u86 86) u87 87),(R u107 Z1819 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R u43 Z2246 43),Z3619,(R (R (R (R Z5487 u22 22) u86 86) u102 102) u127 127)⟩,⟨(R (R Z1224 u8 8) u22 22),(R u49 Z2576 49),(R Z4192 u79 79),(R (R Z6209 u74 74) u104 104)⟩,⟨Z1572,Z2867,Z4680,(R Z7829 u64 64)⟩,⟨(R (R Z1888 u68 68) u104 104),(R Z3232 u64 64),(R (R (R Z5234 u79 79) u87 87) u127 127),(R (R Z1888 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2052,Z3352,(R Z5363 u96 96)⟩,⟨Z990,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3765,(R (R Z5527 u87 87) u112 112)⟩,⟨Z1383,Z2672,(R (R Z4326 u22 22) u86 86),(R Z6536 u94 94)⟩,⟨(R (R (R (R Z1622 u79 79) u87 87) u96 96) u127 127),(R u43 Z3005 43),(R (R (R Z4963 u22 22) u76 76) u86 86),(R (R (R (R Z1622 u79 79) u87 87) u96 96) u127 127)⟩⟩,⟨⟨Z320,(R (R Z2203 u74 74) u110 110),Z3491,(R (R (R Z5446 u22 22) u86 86) u102 102)⟩,⟨(R (R Z1041 u68 68) u88 88),(R u49 Z2490 49),Z3861,(R (R Z5716 u96 96) u127 127)⟩,⟨Z1430,Z2734,(R (R Z4364 u22 22) u86 86),(R (R Z6812 u68 68) u104 104)⟩,⟨Z1743,Z3096,(R (R Z5028 u76 76) u127 127),Z1743⟩⟩,⟨⟨(R u45 Z631 45),(R u107 Z2230 107),Z3572,(R (R (R Z5466 u22 22) u86 86) u96 96)⟩,⟨Z1156,(R u49 Z2529 49),(R Z3918 u87 87),(R (R Z5984 u68 68) u88 88)⟩,⟨Z1489,Z2816,(R Z4592 u102 102),(R (R Z7278 u74 74) u104 104)⟩,⟨Z1841,(R u109 Z3151 109),(R (R (R Z5213 u22 22) u79 79) u86 86),Z1841⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R u43 Z2252 43),Z3672,(R (R Z5492 u22 22) u86 86)⟩,⟨(R Z1279 u26 26),(R u49 Z2590 49),(R (R Z4216 u79 79) u96 96),Z6320⟩,⟨Z1578,(R (R Z2889 u88 88) u104 104),(R Z4704 u112 112),Z1578⟩,⟨Z1964,Z3237,(R (R Z5267 u79 79) u127 127),Z1964⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2063,Z3434,(R (R Z5381 u96 96) u127 127)⟩,⟨Z999,(R u45 Z2334 45),Z3793,(R (R Z5541 u87 87) u127 127)⟩,⟨Z1388,Z2681,(R (R (R Z4332 u22 22) u86 86) u96 96),(R (R Z6600 u64 64) u94 94)⟩,⟨Z1630,(R u107 Z3033 107),(R (R (R Z4978 u76 76) u87 87) u127 127),Z1630⟩⟩,⟨⟨Z474,(R u43 Z2213 43),Z3505,(R (R Z5450 u22 22) u86 86)⟩,⟨(R Z1065 u22 22),(R u49 Z2499 49),Z3868,(R Z5745 u112 112)⟩,⟨(R Z1434 u26 26),Z2771,(R Z4388 u87 87),(R (R (R Z6850 u68 68) u94 94) u104 104)⟩,⟨(R (R Z1779 u66 66) u102 102),Z3103,(R Z5040 u76 76),(R (R Z1779 u66 66) u102 102)⟩⟩,⟨⟨(R Z747 u16 16),(R u107 Z2238 107),Z3589,(R (R (R Z5470 u22 22) u86 86) u96 96)⟩,⟨Z1164,(R u113 Z2552 113),(R Z4079 u76 76),(R (R Z6007 u68 68) u104 104)⟩,⟨(R (R Z1515 u77 77) u94 94),(R (R Z2838 u87 87) u127 127),(R Z4620 u127 127),(R (R (R Z7282 u64 64) u74 74) u104 104)⟩,⟨Z1858,(R Z3181 u64 64),(R (R (R (R Z5217 u22 22) u79 79) u86 86) u112 112),Z1858⟩⟩,⟨⟨Z941,(R u45 Z2298 45),Z3716,(R (R Z5497 u22 22) u86 86)⟩,⟨(R u90 Z1290 90),(R u113 Z2614 113),(R (R Z4236 u79 79) u112 112),(R Z6368 u94 94)⟩,⟨Z1582,Z2946,(R (R (R (R Z4922 u22 22) u76 76) u79 79) u86 86),Z1582⟩,⟨(R Z1969 u6 6),(R (R (R Z3315 u96 96) u112 112) u127 127),(R (R Z5315 u22 22) u86 86),(R Z1969 u6 6)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13017 ok13017)
