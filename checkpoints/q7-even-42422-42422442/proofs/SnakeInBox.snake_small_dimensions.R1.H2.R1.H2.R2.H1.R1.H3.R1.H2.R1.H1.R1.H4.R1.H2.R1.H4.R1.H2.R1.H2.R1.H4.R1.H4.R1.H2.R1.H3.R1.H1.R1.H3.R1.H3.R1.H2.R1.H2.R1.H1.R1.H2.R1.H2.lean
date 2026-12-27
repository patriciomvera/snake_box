import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s27502 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107213927612432) (lf 57349) (lf 57349)) (node (lf 125905692565637) (lf 1004379691844468744) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 801728703729385480) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1957999)) (node (node (lf 110511187370119) (lf 1144021520219095098) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062944631225090188) (lf 1004403881503293454) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101141137) (lf 9002812830075578630164) (lf 15101141137) (lf 15101141137)) (lf 16577781943)) (node (node (lf 11879456911) (lf 112160789856286) (lf 11879456911) (lf 11879456911)) (node (lf 64325255864341) (lf 950367284521107492) (lf 64325255864341) (lf 64325255864341)) (node (lf 761883) (lf 6789194542823244169252) (lf 761883) (lf 761883)) (lf 3326229)) (node (node (lf 101715631349897) (lf 139651667968076) (lf 101715631349897) (lf 101715631349897)) (node (lf 105565532897432) (lf 140752455073840) (lf 105565532897432) (lf 105565532897432)) (lf 1925315) (lf 3375437))) (node (node (node (lf 1597579) (lf 1409187) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 1004403881100640264) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 1153012773199069192) (lf 128106595147913) (lf 128106595147913)) (lf 1958125)) (node (node (lf 13624254603) (lf 112159850332176) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 950357387842568212) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 140748629737510) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114816699)) (node (node (lf 12013756563) (lf 12081004596) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319140) (lf 1004400584578973734) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2056403) (lf 1153019372550635562) (lf 2056403) (lf 2056403)) (lf 3260709)) (node (node (lf 12550627475) (lf 8264961087021922041886) (lf 12550627475) (lf 12550627475)) (node (lf 483381) (lf 1062965522885083192) (lf 483381) (lf 483381)) (lf 15638241477) (lf 3440987))) (node (node (node (lf 13221568645) (lf 13423370312) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 122606285062156) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124504285601153092) (lf 1153051256106614792) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 7986896947)) (node (node (lf 112711552868493) (lf 100065759117336) (lf 112711552868493) (lf 112711552868493)) (node (lf 92484965266054652776169490) (lf 116009886548010) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1777875) (lf 828760198708920370) (lf 1777875) (lf 1777875)) (lf 1153061709118554334)) (node (node (lf 954846693886673028) (lf 116560312827956) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 100617327796375) (lf 950356289807319082) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 9003056044246666379320) (lf 778319) (lf 778319)) (lf 3244337)) (node (node (lf 88521357598865) (lf 1008908577555300392) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362543153) (lf 1062965523690389572) (lf 4362543153) (lf 4362543153)) (lf 15638257831) (lf 3195245))) (node (node (node (lf 10134610055) (lf 107214597963816) (lf 10134610055) (lf 10134610055)) (node (lf 12550758539) (lf 1044957718492545036) (lf 12550758539) (lf 12550758539)) (node (lf 12322920488879339913230) (lf 1062937482520002574) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 134705544077493)) (node (node (lf 13892837519) (lf 819749700382408728) (lf 13892837519) (lf 13892837519)) (node (lf 1482805) (lf 130856044986478) (lf 1482805) (lf 1482805)) (node (lf 729173) (lf 130852622024766) (lf 729173) (lf 729173)) (lf 3547567)) (node (node (lf 12282159239) (lf 123157785346106) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542169) (lf 140751649718314) (lf 35737953542169) (lf 35737953542169)) (lf 141302345441441) (lf 3277117)) (node (node (lf 303139) (lf 1144030865128407124) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 140753864646772) (lf 1663171) (lf 1663171)) (lf 7449960491) (lf 3539321)))) (node (node (node (node (lf 155659) (lf 13087473688) (lf 155659) (lf 155659)) (node (lf 1026919682161262724) (lf 950349690455752712) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503777927) (lf 1044923083607834632) (lf 15503777927) (lf 15503777927)) (lf 17114718443)) (node (node (lf 684626317392527492) (lf 918844288233209928) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879637135) (lf 1062965520066510862) (lf 11879637135) (lf 11879637135)) (node (lf 696403) (lf 801730904363253796) (lf 696403) (lf 696403)) (lf 1693418338862825560)) (node (node (lf 11879456909) (lf 139648580960286) (lf 11879456909) (lf 11879456909)) (node (lf 64324987297813) (lf 1062965521542905892) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007691) (lf 6789203550022498926628) (lf 1007691) (lf 1007691)) (lf 3473689)) (node (node (lf 7969714099905612644488) (lf 123159530176596) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228341803) (lf 950367285460631602) (lf 4228341803) (lf 4228341803)) (lf 8929278100447367282850) (lf 3359055))) (node (node (node (lf 872488965) (lf 12214255651) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 1044951121154342920) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 8707655911099364409352) (lf 128106595131529) (lf 128106595131529)) (lf 1958065)) (node (node (lf 7453250302387237781643) (lf 139647641436176) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 167129056083984) (lf 950367283447365652) (lf 167129056083984) (lf 167129056083984)) (node (lf 9003002017000365523092) (lf 93469226287146) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 958573)) (node (node (lf 10182836929063844724740) (lf 13423181896) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1499191) (lf 122606687076390) (lf 1499191) (lf 1499191)) (node (lf 2056347) (lf 8560118009296671146032) (lf 2056347) (lf 2056347)) (lf 3211559)) (node (node (lf 10551960965571011592206) (lf 9371810767442782191646) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356244511) (lf 1099000916973879352) (lf 35738356244511) (lf 35738356244511)) (lf 15906676901) (lf 3440993))) (node (node (node (lf 11074183301) (lf 14228414548) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999369) (lf 950352989259120652) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832738501) (lf 747685508469276684) (lf 14832738501) (lf 14832738501)) (lf 16443662515)) (node (node (lf 7527046280383705464964) (lf 112160387203096) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102816619602099) (lf 116010423418930) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728711) (lf 1098976176351641650) (lf 1728711) (lf 1728711)) (lf 17249067201)) (node (node (lf 1677910035) (lf 105565330604086) (lf 1677910035) (lf 1677910035)) (node (lf 1107986675685277846) (lf 1004403883382341674) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1827023) (lf 1153055658179723332) (lf 1827023) (lf 1827023)) (lf 3227955)) (node (node (lf 123705863954577) (lf 1144019866924613672) (lf 123705863954577) (lf 123705863954577)) (node (lf 141300197695649) (lf 140751649931332) (lf 141300197695649) (lf 141300197695649)) (lf 9076870068535266164902) (lf 3162479))) (node (node (node (lf 13356032135) (lf 139651063988264) (lf 13356032135) (lf 13356032135)) (node (lf 97318390292621) (lf 1099000914021089292) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695949) (lf 9002839848374808018958) (lf 1695949) (lf 1695949)) (lf 1103514964915290292)) (node (node (lf 26939175854093) (lf 8264952076524132401176) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864371) (lf 950350791846445092) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510288921) (lf 1098986071956291652) (lf 6510288921) (lf 6510288921)) (lf 3244301)) (node (node (lf 10330428896601853558792) (lf 113262583201856) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953443865) (lf 1004403883784994864) (lf 35737953443865) (lf 35737953443865)) (lf 876645) (lf 3506497)) (node (node (lf 1351843) (lf 8264961099116549947444) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 6493884492663606050824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15772246187) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 878301993096364056) (lf 1204357) (lf 1204357)) (node (lf 10847144912192706764834) (lf 950352988990685192) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 40136939708425) (lf 6125057697579801018376) (lf 40136939708425) (lf 40136939708425)) (lf 17114718415)) (node (node (lf 900803498022609030) (lf 86871082516496) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040419495) (lf 950349691261059092) (lf 16040419495) (lf 16040419495)) (node (lf 1990867) (lf 140748495519780) (lf 1990867) (lf 1990867)) (lf 1693418338057388088)) (node (node (lf 11879587985) (lf 12482723880) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 1099000915631702052) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827037) (lf 1153049058962374692) (lf 1827037) (lf 1827037)) (lf 3408159)) (node (node (lf 7969822190145161560200) (lf 837756396002148382) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 102816283967642) (lf 1098994319501459506) (lf 102816283967642) (lf 102816283967642)) (lf 7047258149) (lf 3539279))) (node (node (node (lf 2483134469) (lf 12482723875) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 1098994316682887176) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262138234951729288) (lf 7231952413996934955016) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 17248919729)) (node (node (lf 9887797105876965343236) (lf 1143993478645350416) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450157) (lf 1062972117538930708) (lf 1450157) (lf 1450157)) (node (lf 680007) (lf 828759099197292592) (lf 680007) (lf 680007)) (lf 69827243663423)) (node (node (lf 99516071190675) (lf 15033794656) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307680295) (lf 1044957720237375526) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321741) (lf 1153029268558086192) (lf 6510321741) (lf 6510321741)) (lf 3162411)) (node (node (lf 86441664369572064459407374) (lf 837769590141796392) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956063) (lf 127558314950718) (lf 69823350956063) (lf 69823350956063)) (lf 1892455) (lf 3539297))) (node (node (node (lf 1006706695) (lf 15033983072) (lf 1006706695) (lf 1006706695)) (node (lf 1342130966965346338) (lf 950357387305697292) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 15906480269) (lf 6494001588452941152268) (lf 15906480269) (lf 15906480269)) (lf 2007157)) (node (node (lf 87420906365067) (lf 139648178307096) (lf 87420906365067) (lf 87420906365067)) (node (lf 133603213615283) (lf 10738098238) (lf 133603213615283) (lf 133603213615283)) (node (lf 2023647) (lf 1044936279357980728) (lf 2023647) (lf 2023647)) (lf 3162371)) (node (node (lf 10268893331) (lf 116560447045686) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 1004410480452206634) (lf 1515577) (lf 1515577)) (lf 1585320401457348696) (lf 3359031)) (node (node (lf 123708011454617) (lf 837768498280611892) (lf 123708011454617) (lf 123708011454617)) (node (lf 140750441873568) (lf 1099005867393450088) (lf 140750441873568) (lf 140750441873568)) (lf 7047028777) (lf 3506547))) (node (node (node (lf 22541666230281) (lf 819754099167117364) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390243469) (lf 1004392886386851854) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695889) (lf 747685509006147604) (lf 1695889) (lf 1695889)) (lf 1040503)) (node (node (lf 1225005488064806920) (lf 8265096191712208519192) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 29140480991253) (lf 950356289404665892) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272277) (lf 1099005863165591656) (lf 15101272277) (lf 15101272277)) (lf 3375377)) (node (node (lf 10330573028832560971784) (lf 112163608428616) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 94298575369917379513745432) (lf 1004410480854859824) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 106994141370981130044981282) (lf 3195205)) (node (node (lf 1351717) (lf 9371783759039157452854) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 720654014831771656) (lf 125908377215173) (lf 125908377215173)) (lf 1639370194860933196) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 327715) (lf 1204359) (lf 1204359)) (node (lf 12282290311) (lf 950357387037261832) (lf 12282290311) (lf 12282290311)) (node (lf 12101532535098123534344) (lf 1153011673687425032) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 17114718439)) (node (node (lf 2885804043) (lf 100065222246416) (lf 2885804043) (lf 2885804043)) (node (lf 130853696258214) (lf 950352989795991572) (lf 130853696258214) (lf 130853696258214)) (node (lf 102762974726248130400632900) (lf 828753601639153702) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1007675)) (node (node (lf 3422724115) (lf 13825065000) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025317) (lf 1004396186532397094) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827019) (lf 1153018272770555942) (lf 1827019) (lf 1827019)) (lf 3522847)) (node (node (lf 3959676955) (lf 1144001175226744862) (lf 3959676955) (lf 3959676955)) (node (lf 1126002723126591642) (lf 950367285863284792) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7852564517) (lf 3359063))) (node (node (node (lf 4630814725) (lf 12886237248) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 1004380791624548364) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 9002839845076273135624) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1908913)) (node (node (lf 1207006482650996740) (lf 86871619387416) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 106114751766673) (lf 116009483894820) (lf 106114751766673) (lf 106114751766673)) (node (lf 974919) (lf 1062946279820984368) (lf 974919) (lf 974919)) (lf 141304358985975)) (node (node (lf 117108257235077) (lf 105565196386356) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957927) (lf 1098994318696153126) (lf 101717107957927) (lf 101717107957927)) (node (lf 761933) (lf 1153055656837546032) (lf 761933) (lf 761933)) (lf 3309867)) (node (node (lf 999887088878043286) (lf 1144014369366392872) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 69823216672799) (lf 134155384815678) (lf 69823216672799) (lf 69823216672799)) (lf 7449927719) (lf 3211625))) (node (node (node (lf 9597689991) (lf 107212987236382) (lf 9597689991) (lf 9597689991)) (node (lf 11611234443) (lf 122604942245900) (lf 11611234443) (lf 11611234443)) (node (lf 61028197556295) (lf 792721504877281294) (lf 61028197556295) (lf 61028197556295)) (lf 958517)) (node (node (lf 10671497359) (lf 837753097467265048) (lf 10671497359) (lf 10671497359)) (node (lf 8929061901273753084066) (lf 127557510103144) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2023575) (lf 140749837697080) (lf 2023575) (lf 2023575)) (lf 3260675)) (node (node (lf 10671546515) (lf 109963645616186) (lf 10671546515) (lf 10671546515)) (node (lf 4362543159) (lf 1062972119015325738) (lf 4362543159) (lf 4362543159)) (lf 193520556818520) (lf 3277113)) (node (node (lf 1008911880453079192) (lf 1144016571477246010) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 565315) (lf 1099008066416705644) (lf 565315) (lf 565315)) (lf 128108541542600) (lf 3424633))) (node (node (node (lf 79791760605864921497911300) (lf 900827140072210486) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 792728653582860428) (lf 1004396184921784334) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1843405) (lf 6567779561946705330196) (lf 1843405) (lf 1843405)) (lf 17114783987)) (node (node (lf 9731956877) (lf 100066161770526) (lf 9731956877) (lf 9731956877)) (node (lf 3825639445) (lf 950360687451242532) (lf 3825639445) (lf 3825639445)) (node (lf 14564270233) (lf 6494001601647080685604) (lf 14564270233) (lf 14564270233)) (lf 3178773)) (node (node (lf 88520954912905) (lf 139651399532616) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288703129) (lf 1062972119417978928) (lf 106115288703129) (lf 106115288703129)) (lf 1925351) (lf 3375433)) (node (node (lf 88255274414891845003001860) (lf 9371810782835944980538) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 738678308946083848) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15906676941) (lf 878285499884830736))))) (node (node (node (node (node (lf 90117) (lf 878301992559493136) (lf 90117) (lf 90117)) (node (lf 810742502000967812) (lf 639585919447449608) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5302198343) (lf 828750301493657608) (lf 5302198343) (lf 5302198343)) (lf 69826438324303)) (node (node (lf 84122371432581) (lf 954870336271843392) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062946280693858444) (lf 116008006696974) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1646737) (lf 9002839851673342902292) (lf 1646737) (lf 1646737)) (lf 1144050111280365750)) (node (node (lf 88520417976457) (lf 113260301500446) (lf 88520417976457) (lf 88520417976457)) (node (lf 3557072917) (lf 1004410480049553444) (lf 3557072917) (lf 3557072917)) (node (lf 680011) (lf 8560081973902582349860) (lf 680011) (lf 680011)) (lf 3375385)) (node (node (lf 119309428072601) (lf 116562057658446) (lf 119309428072601) (lf 119309428072601)) (node (lf 105565532881048) (lf 950360688390766642) (lf 105565532881048) (lf 105565532881048)) (lf 1925283) (lf 3391821))) (node (node (node (lf 1597587) (lf 1597612) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 116007604043784) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270277) (lf 6789167505832317108232) (lf 14564270277) (lf 14564270277)) (lf 17248936169)) (node (node (lf 10403045515) (lf 113259361976336) (lf 10403045515) (lf 10403045515)) (node (lf 35737416572945) (lf 950360686377500692) (lf 35737416572945) (lf 35737416572945)) (node (lf 8117540287063797563540) (lf 792727003643379754) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16846315707)) (node (node (lf 7748434236364146507923) (lf 12215222326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319124) (lf 950360687585460262) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1728667) (lf 9002839863767970807850) (lf 1728667) (lf 1728667)) (lf 3309861)) (node (node (lf 12550627467) (lf 9371765731446508404766) (lf 12550627467) (lf 12550627467)) (node (lf 532533) (lf 1062972119954849848) (lf 532533) (lf 532533)) (lf 15638241445) (lf 3318163))) (node (node (node (lf 10000375941) (lf 13691805772) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061833) (lf 1004392886252634124) (lf 31339370061833) (lf 31339370061833)) (node (lf 12249052438445024641036) (lf 1153055654153191432) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 111830139851395719213236274)) (node (node (lf 112711552835717) (lf 102264782405656) (lf 112711552835717) (lf 112711552835717)) (node (lf 92487031319406406334308386) (lf 122606956314666) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1827033) (lf 97867272798258) (lf 1827033) (lf 1827033)) (lf 1153061708850118878)) (node (node (lf 7822230218758660702340) (lf 123157382692916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968418983) (lf 1004399485335765034) (lf 135801968418983) (lf 135801968418983)) (node (lf 1040479) (lf 1153049060304551992) (lf 1040479) (lf 1040479)) (lf 3309873)) (node (node (lf 106113677910169) (lf 1144016568389681192) (lf 106113677910169) (lf 106113677910169)) (node (lf 1441187619047669808) (lf 1062972120760156228) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16040911015) (lf 3244397))) (node (node (node (lf 11208351879) (lf 107214866432040) (lf 11208351879) (lf 11208351879)) (node (lf 15772115115) (lf 1062965519932293132) (lf 15772115115) (lf 15772115115)) (node (lf 16040714383) (lf 1098966279539032078) (lf 16040714383) (lf 16040714383)) (lf 134706416615636)) (node (node (lf 7600770206283894702214) (lf 954857689203769368) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825639475) (lf 134154579869812) (lf 3825639475) (lf 3825639475)) (node (lf 5973385241) (lf 134151156957246) (lf 5973385241) (lf 5973385241)) (lf 3293449)) (node (node (lf 1253401) (lf 139650460008506) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 950357389721616432) (lf 4362543157) (lf 4362543157)) (lf 17248821409) (lf 3309885)) (node (node (lf 319523) (lf 1144037462198173792) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 140753864745076) (lf 1613893) (lf 1613893)) (lf 16040960235) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878288798956634136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 1004392885984198664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 1062937482117349384) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1958123)) (node (node (lf 7379382255801213173892) (lf 1144030866671910996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040468647) (lf 1071972719321268238) (lf 16040468647) (lf 16040468647)) (node (lf 942163) (lf 828752502127525924) (lf 942163) (lf 942163)) (lf 1693418338862825528)) (node (node (lf 97317584773257) (lf 1409064) (lf 97317584773257) (lf 97317584773257)) (node (lf 101716973740197) (lf 1062972118612672548) (lf 101716973740197) (lf 101716973740197)) (node (lf 614427) (lf 9002812838871671652388) (lf 614427) (lf 614427)) (lf 3490073)) (node (node (lf 7969822190145161576596) (lf 139652204838996) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341787) (lf 1044951123972915250) (lf 4228341787) (lf 4228341787)) (lf 1876069) (lf 3408207))) (node (node (node (lf 1409359877) (lf 12215148598) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061863) (lf 1044957718224109576) (lf 31339370061863) (lf 31339370061863)) (node (lf 14564270217) (lf 1153018270757289992) (lf 14564270217) (lf 14564270217)) (lf 17248919785)) (node (node (lf 1155085) (lf 711647908646338576) (lf 1155085) (lf 1155085)) (node (lf 167130062790672) (lf 1044951121959649300) (lf 167130062790672) (lf 167130062790672)) (node (lf 729159) (lf 1044928582776586282) (lf 729159) (lf 729159)) (lf 958557)) (node (node (lf 10182981059645284720658) (lf 13691617356) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 34638441930803) (lf 950367284655325222) (lf 34638441930803) (lf 34638441930803)) (node (lf 9224371956932425629850) (lf 1153022671488221232) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227943)) (node (node (lf 10551960982613777399830) (lf 105564659515432) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956091) (lf 140752455139384) (lf 69823350956091) (lf 69823350956091)) (lf 16443547845) (lf 3473761))) (node (node (node (lf 13221666949) (lf 14227767363) (lf 13221666949) (lf 13221666949)) (node (lf 89464347826474012186542088) (lf 1004396184787566604) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 15906480325) (lf 792721504743063564) (lf 15906480325) (lf 15906480325)) (lf 16577880243)) (node (node (lf 918828891447050372) (lf 113259898847256) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 100617462112403) (lf 122607493185586) (lf 100617462112403) (lf 100617462112403)) (node (lf 2023635) (lf 140749435043890) (lf 2023635) (lf 2023635)) (lf 141304358772929)) (node (node (lf 2080579607) (lf 109963377180726) (lf 2080579607) (lf 2080579607)) (node (lf 9076626847213796245654) (lf 116009885745194) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2089183) (lf 1153051262549065832) (lf 2089183) (lf 2089183)) (lf 3277107)) (node (node (lf 123708011454623) (lf 1008919572671741992) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197630113) (lf 1062977069569114216) (lf 141300197630113) (lf 141300197630113)) (lf 1908841) (lf 3211631))) (node (node (node (lf 7305658333200028598407) (lf 107214598930486) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 140752454778892) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695945) (lf 1153029266276384782) (lf 1695945) (lf 1695945)) (lf 134705476960436)) (node (node (lf 26939175854089) (lf 6863008534118911098904) (lf 26939175854089) (lf 26939175854089)) (node (lf 3557187621) (lf 1004393987374891044) (lf 3557187621) (lf 3557187621)) (node (lf 729161) (lf 140750643003460) (lf 729161) (lf 729161)) (lf 3260685)) (node (node (lf 10330573028832560988180) (lf 116561118134336) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543145) (lf 96762593787952) (lf 4362543145) (lf 4362543145)) (lf 876647) (lf 3522881)) (node (node (lf 1368227) (lf 7527109350565335220276) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 6789032397843495747592) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9224444023324234301610) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 900827138058944536) (lf 1335429) (lf 1335429)) (node (lf 10847144904496058220550) (lf 1004396184519131144) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259970569) (lf 6493992579054663139336) (lf 57729259970569) (lf 57729259970569)) (lf 2089199)) (node (node (lf 900803498022609028) (lf 9664004112) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16040419471) (lf 1004392886789505044) (lf 16040419471) (lf 16040419471)) (node (lf 1728659) (lf 765703206855852070) (lf 1728659) (lf 1728659)) (lf 1693417238545760312)) (node (node (lf 6493974569610265067656) (lf 12885426216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 134702322573477) (lf 140751649669156) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810643) (lf 1153055656032239652) (lf 1810643) (lf 1810643)) (lf 3440927)) (node (node (lf 1269787) (lf 864777994169024542) (lf 1269787) (lf 1269787)) (node (lf 137451504287914) (lf 140749434413106) (lf 137451504287914) (lf 137451504287914)) (lf 7315693637) (lf 3375445))) (node (node (node (lf 4630618117) (lf 12483584058) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 1099000913752653832) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302231115) (lf 8560117987306438590472) (lf 5302231115) (lf 5302231115)) (lf 1941681)) (node (node (lf 9887797105876965343236) (lf 1144008873016803344) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12953460881) (lf 1071972719723921428) (lf 12953460881) (lf 12953460881)) (node (lf 679959) (lf 96767761170480) (lf 679959) (lf 679959)) (lf 69826975227967)) (node (node (lf 117108257235091) (lf 17047060606) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 1062965521677123622) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794717) (lf 8707908134668730171440) (lf 794717) (lf 794717)) (lf 3195179)) (node (node (lf 88521357615247) (lf 864791188308672552) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638576148511) (lf 129757338239038) (lf 34638576148511) (lf 34638576148511)) (lf 7449944167) (lf 3162467))) (node (node (node (lf 2617319431) (lf 17046986878) (lf 2617319431) (lf 2617319431)) (node (lf 1342130965958639626) (lf 1004400582834143244) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130305886822541) (lf 8560036924712169029644) (lf 130305886822541) (lf 130305886822541)) (lf 958579)) (node (node (lf 9731956875) (lf 711652306692849688) (lf 9731956875) (lf 9731956875)) (node (lf 102816619585683) (lf 14161281086) (lf 102816619585683) (lf 102816619585683)) (node (lf 1826967) (lf 1062950677867495480) (lf 1826967) (lf 1826967)) (lf 3187075)) (node (node (lf 10671562903) (lf 123157516910646) (lf 10671562903) (lf 10671562903)) (node (lf 3825655861) (lf 1044951123436044330) (lf 3825655861) (lf 3825655861)) (lf 1585320401457348696) (lf 3424567)) (node (node (lf 123708011454609) (lf 837769597792239670) (lf 123708011454609) (lf 123708011454609)) (node (lf 140750441808032) (lf 140753059340392) (lf 140750441808032) (lf 140750441808032)) (lf 13282128667113555558440) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 878301994975412276) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304007577765) (lf 950350790370050062) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101173961) (lf 792721505279934484) (lf 15101173961) (lf 15101173961)) (lf 974951)) (node (node (lf 1225005488064790536) (lf 10603528222) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 64324987412517) (lf 1004399484933111844) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368585) (lf 140753058922600) (lf 14564368585) (lf 14564368585)) (lf 3440913)) (node (node (lf 88520954929289) (lf 113263120072776) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115288719541) (lf 1044951123838697520) (lf 106115288719541) (lf 106115288719541)) (lf 1892581) (lf 3227973)) (node (node (lf 10773132748219717271556) (lf 9371810780636921724982) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 117111478853765) (lf 6789041405042750504968) (lf 117111478853765) (lf 117111478853765)) (lf 15906726093) (lf 3473791)))) (node (node (node (node (lf 1597575) (lf 1335336) (lf 1597575) (lf 1597575)) (node (lf 15503646887) (lf 1004400582565707784) (lf 15503646887) (lf 15503646887)) (node (lf 12101532535098123517960) (lf 6494001586253917896712) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 17114718415)) (node (node (lf 9597722763) (lf 102264245534736) (lf 9597722763) (lf 9597722763)) (node (lf 1071953479747289230) (lf 1004396185324437524) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 102762974726248130400632852) (lf 1044926383753330726) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523833403)) (node (node (lf 10403094675) (lf 14227767336) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 950356289538883622) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056415) (lf 8560118003799113007142) (lf 2056415) (lf 2056415)) (lf 3178789)) (node (node (lf 10671579283) (lf 918828892587393054) (lf 10671579283) (lf 10671579283)) (node (lf 1126002723126591642) (lf 1004410481391730744) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 6778560549) (lf 3424599))) (node (node (node (lf 9463472261) (lf 12885450816) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 950340894631034892) (lf 57727649128485) (lf 57727649128485)) (node (lf 1679437) (lf 1153022668803866632) (lf 1679437) (lf 1679437)) (lf 2105521)) (node (node (lf 95117487743115) (lf 10200875032) (lf 95117487743115) (lf 95117487743115)) (node (lf 12953460909) (lf 122606553661476) (lf 12953460909) (lf 12953460909)) (node (lf 581655) (lf 1071953479075741744) (lf 581655) (lf 581655)) (lf 141304358953199)) (node (node (lf 117110136316053) (lf 109963242962996) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669491) (lf 1099000915765919782) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101305045) (lf 9002839868166017318962) (lf 15101305045) (lf 15101305045)) (lf 3326251)) (node (node (lf 999887088878043278) (lf 864793387331960872) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1581121) (lf 17181597758) (lf 1581121) (lf 1581121)) (lf 16040927463) (lf 3228009))) (node (node (node (lf 10134560903) (lf 864780749256523806) (lf 10134560903) (lf 10134560903)) (node (lf 15772000427) (lf 950367282910494732) (lf 15772000427) (lf 15772000427)) (node (lf 12322920488879339946054) (lf 828750301896310798) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 7852433461)) (node (node (lf 13892722831) (lf 864774695634141208) (lf 13892722831) (lf 13892722831)) (node (lf 8929043885775664726162) (lf 127558315409512) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002143725928598) (lf 107762877497406) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3285391)) (node (node (lf 12282159251) (lf 112162668904506) (lf 12282159251) (lf 12282159251)) (node (lf 31339772715033) (lf 1071972721200316458) (lf 31339772715033) (lf 31339772715033)) (lf 15101304993) (lf 3178813)) (node (node (lf 1008911880453079184) (lf 1144026467081896012) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 581699) (lf 140753327775852) (lf 581699) (lf 581699)) (lf 7449976939) (lf 3449251))) (node (node (node (lf 79791760605869319544422404) (lf 878307492936286266) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062946280693907620) (lf 1004399483456716814) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101173905) (lf 6789140490831622602772) (lf 15101173905) (lf 15101173905)) (lf 16577880247)) (node (node (lf 88520417992841) (lf 102265185058846) (lf 88520417992841) (lf 88520417992841)) (node (lf 7852204085) (lf 1004403882979688484) (lf 7852204085) (lf 7852204085)) (node (lf 1008925627771322520) (lf 6789149506826970382372) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3227925)) (node (node (lf 101715631349909) (lf 113263388508236) (lf 101715631349909) (lf 101715631349909)) (node (lf 105565532897460) (lf 1071979318672736304) (lf 105565532897460) (lf 105565532897460)) (lf 1990887) (lf 3408201)) (node (node (lf 10773348927598900822020) (lf 9371873833230728282170) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7822338331541218279556) (lf 747685508200841224) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906676909) (lf 10939924496))))) (node (node (node (node (node (lf 90119) (lf 918841536031588368) (lf 90119) (lf 90119)) (node (lf 1026919682631049378) (lf 950340894362599432) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15503794375) (lf 87970057535496) (lf 15503794375) (lf 15503794375)) (lf 69826438291535)) (node (node (lf 110511187370117) (lf 1008913531800387648) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879669927) (lf 122605076463630) (lf 11879669927) (lf 11879669927)) (node (lf 1843345) (lf 747687708834709540) (lf 1843345) (lf 1843345)) (lf 7986815033)) (node (node (lf 9731940489) (lf 116558836432926) (lf 9731940489) (lf 9731940489)) (node (lf 7852171301) (lf 1044951123033391140) (lf 7852171301) (lf 7852171301)) (node (lf 1007699) (lf 9002803831672416895012) (lf 1007699) (lf 1007699)) (lf 3408153)) (node (node (lf 119309428007049) (lf 123159127523406) (lf 119309428007049) (lf 119309428007049)) (node (lf 1531963) (lf 116010422616114) (lf 1531963) (lf 1531963)) (lf 1990851) (lf 3440973))) (node (node (node (lf 7158066364012550996100) (lf 12080930868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 122604673810440) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638012101) (lf 6789194527430081380360) (lf 15638012101) (lf 15638012101)) (lf 1958121)) (node (node (lf 11476787339) (lf 116557896908816) (lf 11476787339) (lf 11476787339)) (node (lf 1369129474381381648) (lf 116008409350164) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 9003002018649834406036) (lf 801734202898137130) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846250171)) (node (node (lf 1220629) (lf 12483657786) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 1004403883113906214) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056395) (lf 140748897370154) (lf 2056395) (lf 2056395)) (lf 3326245)) (node (node (lf 837756402512576650) (lf 7084387480700872769566) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 173727132631092) (lf 1071972722139840568) (lf 173727132631092) (lf 173727132631092)) (lf 16443613413) (lf 3375457))) (node (node (node (lf 11074117765) (lf 13826023502) (lf 11074117765) (lf 11074117765)) (node (lf 57728186064937) (lf 950350790235832332) (lf 57728186064937) (lf 57728186064937)) (node (lf 12249124504285601153036) (lf 720654015100207116) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16577896691)) (node (node (lf 774698310208405636) (lf 105563317338136) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 92487031301390908245950482) (lf 116010289201200) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2023641) (lf 1044932980823097394) (lf 2023641) (lf 2023641)) (lf 1148555360443678942)) (node (node (lf 954862087049461892) (lf 139650057355316) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 828762948696850582) (lf 950357389318963242) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 778271) (lf 9003074058645175894072) (lf 778271) (lf 778271)) (lf 3162419)) (node (node (lf 123705863954585) (lf 918839882200645672) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288670369) (lf 1098994320709419076) (lf 106115288670369) (lf 106115288670369)) (lf 16577781927) (lf 3309933))) (node (node (node (lf 13355835527) (lf 109964249595944) (lf 13355835527) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 1062972117002059788) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092016033906830) (lf 140748226936846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 134706416615604)) (node (node (lf 1187857) (lf 1008900884732313624) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 134155385176180) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288969) (lf 17181179966) (lf 6510288969) (lf 6510288969)) (lf 3178765)) (node (node (lf 31337759301653) (lf 109964048269376) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825639465) (lf 1004400585250062384) (lf 3825639465) (lf 3825639465)) (lf 9445746397716005191840) (lf 3350935)) (node (node (lf 352291) (lf 7527091336166825705524) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 720652915320127496) (lf 46734412161093) (lf 46734412161093)) (lf 15906726059) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 107212584583192) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 950350789967396872) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1098966279136378888) (lf 1646665) (lf 1646665)) (lf 17114718439)) (node (node (lf 900799099506311300) (lf 83572547584016) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040468623) (lf 1098994317085540366) (lf 16040468623) (lf 16040468623)) (node (lf 1745107) (lf 90170691403812) (lf 1745107) (lf 1745107)) (lf 1693418338862694456)) (node (node (lf 10805715081) (lf 12080021544) (lf 10805715081) (lf 10805715081)) (node (lf 101716973740181) (lf 1071979317867429924) (lf 101716973740181) (lf 101716973740181)) (node (lf 1007643) (lf 8560118002699601379364) (lf 1007643) (lf 1007643)) (lf 3522841)) (node (node (lf 7969822186296669536392) (lf 139653010145376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840811) (lf 1062965522482430002) (lf 3959840811) (lf 3959840811)) (lf 7315726437) (lf 3440975))) (node (node (node (lf 2483101701) (lf 12214362166) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 1062965519663857672) (lf 26940786663433) (lf 26940786663433)) (node (lf 15638012041) (lf 6789203534629336137736) (lf 15638012041) (lf 15638012041)) (lf 1941737)) (node (node (lf 42332338626571) (lf 819734300642836496) (lf 42332338626571) (lf 42332338626571)) (node (lf 12953460909) (lf 1044957719029415956) (lf 12953460909) (lf 12953460909)) (node (lf 974937) (lf 140748898172970) (lf 974937) (lf 974937)) (lf 1711434936395595868)) (node (node (lf 10182981059645083369476) (lf 13825835086) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772796967) (lf 1004410480183771174) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 140749300023344) (lf 1810525) (lf 1810525)) (lf 3326247)) (node (node (lf 10551960982613777399822) (lf 864790088797028392) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356211743) (lf 122608700391486) (lf 35738356211743) (lf 35738356211743)) (lf 16443547813) (lf 3490145))) (node (node (node (lf 13221798021) (lf 14228676692) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 950356287794053132) (lf 1400875) (lf 1400875)) (node (lf 13758931085) (lf 828750301762093068) (lf 13758931085) (lf 13758931085)) (lf 16846315699)) (node (node (lf 1171471) (lf 116558433779736) (lf 1171471) (lf 1171471)) (node (lf 133602945179827) (lf 116010826072120) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728663) (lf 101165807681592) (lf 1728663) (lf 1728663)) (lf 17248821441)) (node (node (lf 3691192343) (lf 112162400469046) (lf 3691192343) (lf 3691192343)) (node (lf 1107986675685179542) (lf 122606955511850) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1826975) (lf 3309875)) (node (node (lf 106113677861009) (lf 1144027563506122792) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115221553312) (lf 1062977070374420584) (lf 106115221553312) (lf 106115221553312)) (lf 7047274537) (lf 3285391))) (node (node (node (lf 1122313) (lf 109964250415176) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 950340894765252622) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893181585) (lf 1153049057485979662) (lf 13893181585) (lf 13893181585)) (lf 2023543)) (node (node (lf 26939175837705) (lf 7084369463003828371480) (lf 26939175837705) (lf 26939175837705)) (node (lf 3557187605) (lf 950352990869733412) (lf 3557187605) (lf 3557187605)) (node (lf 5973286937) (lf 1062977066146562152) (lf 5973286937) (lf 5973286937)) (lf 3293453)) (node (node (lf 84628054252196339615170568) (lf 123158187999296) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362543129) (lf 122607358165040) (lf 4362543129) (lf 4362543129)) (lf 942183) (lf 3547567)) (node (node (lf 1400995) (lf 7822284277342989189172) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 8559919828922833928200) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1941613) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 927848735823216664) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 950356287525617672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12101460469257547055112) (lf 6789140484234552836104) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1958095)) (node (node (lf 1006739467) (lf 11543904272) (lf 1006739467) (lf 1006739467)) (node (lf 16040386703) (lf 950350790772703252) (lf 16040386703) (lf 16040386703)) (node (lf 1744981) (lf 792724804620124198) (lf 1744981) (lf 1744981)) (lf 2056315)) (node (node (lf 1204243) (lf 13422362664) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 140752454975524) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056413) (lf 6789194543922755797030) (lf 2056413) (lf 2056413)) (lf 3473695)) (node (node (lf 2080595987) (lf 927828389891735582) (lf 2080595987) (lf 2080595987)) (node (lf 137451504287898) (lf 116010825269304) (lf 137451504287898) (lf 137451504287898)) (lf 7315693605) (lf 3391829))) (node (node (node (lf 2483200005) (lf 13087752250) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 140751649439752) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 8707691939896383438856) (lf 15772262603) (lf 15772262603)) (lf 2105577)) (node (node (lf 1207006482650996746) (lf 7084387473004291375120) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 1581233) (lf 1098994317488193556) (lf 1581233) (lf 1581233)) (node (lf 778311) (lf 882802294725836848) (lf 778311) (lf 778311)) (lf 14093884496544902529118)) (node (node (lf 117110136283283) (lf 100067638165556) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104703966975552176150) (lf 1062972118746890278) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6241820749) (lf 1153049059767681072) (lf 6241820749) (lf 6241820749)) (lf 3244331)) (node (node (lf 88521357582479) (lf 927841584031383592) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216705591) (lf 130856044576830) (lf 69823216705591) (lf 69823216705591)) (lf 7047274567) (lf 3228003))) (node (node (node (lf 2617368583) (lf 17046683715) (lf 2617368583) (lf 2617368583)) (node (lf 10994736881380117200906) (lf 950360685840629772) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8707854107422429315212) (lf 8560081960708442816524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 958565)) (node (node (lf 87420906365063) (lf 810731499300388888) (lf 87420906365063) (lf 87420906365063)) (node (lf 133603213631667) (lf 14966587454) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023623) (lf 1071957877122252856) (lf 2023623) (lf 2023623)) (lf 3227907)) (node (node (lf 10268893319) (lf 139650191573046) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558569) (lf 1044957720505810986) (lf 35737953558569) (lf 35737953558569)) (lf 1585320401457348696) (lf 3506487)) (node (node (lf 864779649745617040) (lf 1144014372453990454) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1153027619828400288) (lf 140753059438696) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 15638257865) (lf 3375481))) (node (node (node (lf 40134926016521) (lf 954870335466537012) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577741) (lf 1004393985898496014) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679561) (lf 828750302298963988) (lf 1679561) (lf 1679561)) (lf 974903)) (node (node (lf 79724190736521) (lf 11544018974) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412501) (lf 950357388916310052) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368537) (lf 140753327358060) (lf 14564368537) (lf 14564368537)) (lf 3457297)) (node (node (lf 101715631349911) (lf 116561655005256) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107974297) (lf 1044957720908464176) (lf 101717107974297) (lf 101717107974297)) (lf 1990885) (lf 3260741)) (node (node (lf 10773348927599102173218) (lf 7600923351756606799930) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 125908377247941) (lf 1152999579059339272) (lf 125908377247941) (lf 125908377247941)) (lf 15906726061) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 548904) (lf 1204363) (lf 1204363)) (node (lf 15503515783) (lf 828737103797354504) (lf 15503515783) (lf 15503515783)) (node (lf 13490512069) (lf 6789149491433807593480) (lf 13490512069) (lf 13490512069)) (lf 16040960233)) (node (node (lf 10403029131) (lf 105562780467216) (lf 10403029131) (lf 10403029131)) (node (lf 130853696258190) (lf 950356288330924052) (lf 130853696258190) (lf 130853696258190)) (node (lf 134704738771141) (lf 1062940782262845478) (lf 134704738771141) (lf 134704738771141)) (lf 17114816755)) (node (node (lf 12013707411) (lf 15033172008) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 1004399485067329574) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826971) (lf 1153029267886997542) (lf 1826971) (lf 1826971)) (lf 3195173)) (node (node (lf 10671579275) (lf 6863008537417445982238) (lf 10671579275) (lf 10671579275)) (node (lf 4362559541) (lf 1044951124375568440) (lf 4362559541) (lf 4362559541)) (lf 15906709733) (lf 3359067))) (node (node (node (lf 10000343173) (lf 13087801408) (lf 10000343173) (lf 10000343173)) (node (lf 31338833158153) (lf 1004384090159480844) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551710789) (lf 140746615668744) (lf 59928551710789) (lf 59928551710789)) (lf 1153052362330144944)) (node (node (lf 112711552835723) (lf 11543969816) (lf 112711552835723) (lf 112711552835723)) (node (lf 12953460881) (lf 116009618112550) (lf 12953460881) (lf 12953460881)) (node (lf 974871) (lf 1098975076840013872) (lf 974871) (lf 974871)) (lf 9445881521099734106334)) (node (node (lf 117110136283269) (lf 112162266251316) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107859607) (lf 140751649685542) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804045) (lf 140749434241074) (lf 14832804045) (lf 14832804045)) (lf 3178801)) (node (node (lf 999887088878010510) (lf 927843783054671912) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 4362592313) (lf 17181696062) (lf 4362592313) (lf 4362592313)) (lf 16577798375) (lf 3342697))) (node (node (node (lf 11208302727) (lf 878307491057238046) (lf 11208302727) (lf 11208302727)) (node (lf 102815948431499) (lf 1004410478438940684) (lf 102815948431499) (lf 102815948431499)) (node (lf 12322848423038629232654) (lf 882793497424855054) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 7852433461)) (node (node (lf 10671480971) (lf 1008889885857480728) (lf 10671480971) (lf 10671480971)) (node (lf 8929061900174174208146) (lf 129756533358700) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510288981) (lf 127554087092286) (lf 6510288981) (lf 6510288981)) (lf 3318163)) (node (node (lf 10671546503) (lf 113262180548666) (lf 10671546503) (lf 10671546503)) (node (lf 3825655849) (lf 1098994318964588586) (lf 3825655849) (lf 3825655849)) (lf 141302345474209) (lf 3195197)) (node (node (lf 8265006124671624741008) (lf 1144027566593523790) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1614019) (lf 140753327874156) (lf 1614019) (lf 1614019)) (lf 7315742795) (lf 3473785))) (node (node (node (lf 84122371432583) (lf 954870335869190202) (lf 84122371432583) (lf 84122371432583)) (node (lf 8707655931444491223180) (lf 950357387439915022) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679505) (lf 9002749779680795328532) (lf 1679505) (lf 1679505)) (lf 17114783975)) (node (node (lf 9731956873) (lf 105563719991326) (lf 9731956873) (lf 9731956873)) (node (lf 31339638464533) (lf 116009483092004) (lf 31339638464533) (lf 31339638464533)) (node (lf 761931) (lf 8560036937906308562980) (lf 761931) (lf 761931)) (lf 3277077)) (node (node (lf 101715094446217) (lf 116561923440716) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992472) (lf 1098994319367241776) (lf 864792845495992472) (lf 864792845495992472)) (lf 1892547) (lf 3424585)) (node (node (lf 99517413499013) (lf 9371873836529263165504) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 765699906710355976) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906480301) (lf 13087408144))))) (node (node (node (node (node (lf 155655) (lf 1144021517400522768) (lf 155655) (lf 155655)) (node (lf 1026915284114751620) (lf 122606285029384) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512007) (lf 882793497022201864) (lf 13490512007) (lf 13490512007)) (lf 1648386740300103782)) (node (node (lf 110511187435657) (lf 1144021520621748288) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879669903) (lf 1044951121556996110) (lf 11879669903) (lf 11879669903)) (node (lf 1008919579920498832) (lf 792723705108496420) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 7852597305)) (node (node (lf 10805715085) (lf 123155906297886) (lf 10805715085) (lf 10805715085)) (node (lf 7852171285) (lf 1044957720103157796) (lf 7852171285) (lf 7852171285)) (node (lf 679963) (lf 1153018272636338212) (lf 679963) (lf 679963)) (lf 3424537)) (node (node (lf 6789122479188201341064) (lf 139651802185806) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228341811) (lf 122607492382770) (lf 4228341811) (lf 4228341811)) (lf 1597603) (lf 3457357))) (node (node (node (lf 1089541) (lf 13087703092) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 950367282642059272) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495625) (lf 8560081958509419560968) (lf 13490495625) (lf 13490495625)) (lf 2105583)) (node (node (lf 13624500363) (lf 123154966773776) (lf 13624500363) (lf 13624500363)) (node (lf 167130062790696) (lf 122605479116820) (lf 167130062790696) (lf 167130062790696)) (node (lf 9002984002601856041108) (lf 828755800662409258) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1007725)) (node (node (lf 46732801155093) (lf 12886310976) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296204436) (lf 116009617309734) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1663131) (lf 828759092620623920) (lf 1663131) (lf 1663131)) (lf 3162407)) (node (node (lf 1302559) (lf 9371783745845017919518) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 1098994319904112696) (lf 35738356244535) (lf 35738356244535)) (lf 15906676933) (lf 3408225))) (node (node (node (lf 13221601413) (lf 14227767331) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128457) (lf 1004393985764278284) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980293) (lf 1152999579327774732) (lf 13758980293) (lf 13758980293)) (lf 16846332147)) (node (node (lf 918813498284261508) (lf 109961363914776) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 92487031319405306755432466) (lf 122607358967856) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777815) (lf 1062947379332612146) (lf 1777815) (lf 1777815)) (lf 17249067233)) (node (node (lf 1237015) (lf 102266795671606) (lf 1237015) (lf 1237015)) (node (lf 1107986675685277862) (lf 950360687853895722) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1843423) (lf 1153051260133146692) (lf 1843423) (lf 1843423)) (lf 3195187)) (node (node (lf 106113677910161) (lf 954868679756480552) (lf 106113677910161) (lf 106113677910161)) (node (lf 141300197695665) (lf 1099000917779185732) (lf 141300197695665) (lf 141300197695665)) (lf 15503777959) (lf 3342701))) (node (node (node (lf 11208417415) (lf 116561319460904) (lf 11208417415) (lf 11208417415)) (node (lf 97318390292645) (lf 1098994316951322636) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101190349) (lf 1153018271159943182) (lf 15101190349) (lf 15101190349)) (lf 134706416484532)) (node (node (lf 9346855575561) (lf 7084360455804573614104) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579221) (lf 17181696160) (lf 31339638579221) (lf 31339638579221)) (node (lf 794713) (lf 1044942876427747396) (lf 794713) (lf 794713)) (lf 3195149)) (node (node (lf 31337759285257) (lf 112163071557696) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639449) (lf 950360688256548912) (lf 3825639449) (lf 3825639449)) (lf 843877) (lf 3375425)) (node (node (lf 417827) (lf 7822239241346715402292) (lf 417827) (lf 417827)) (node (lf 46734412128261) (lf 6124949611188743929864) (lf 46734412128261) (lf 46734412128261)) (lf 16040943787) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 107213927677976) (lf 1138821) (lf 1138821)) (node (lf 10846928731713944436742) (lf 1004393985495842824) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 57729259987013) (lf 140748226887688) (lf 57729259987013) (lf 57729259987013)) (lf 1958119)) (node (node (lf 900803497552822404) (lf 6641512492847125954576) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11476983951) (lf 116009215361044) (lf 11476983951) (lf 11476983951)) (node (lf 1728707) (lf 1044925284241702948) (lf 1728707) (lf 1728707)) (lf 13872483031964266987576)) (node (node (lf 11879456905) (lf 12214255656) (lf 11879456905) (lf 11879456905)) (node (lf 134702591025331) (lf 1098994318561935396) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608356753915930) (lf 9002839860469435924516) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3359007)) (node (node (lf 7969822190145161576584) (lf 819741997224230942) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001260109995) (lf 1071972721737187378) (lf 138001260109995) (lf 138001260109995)) (lf 7047258181) (lf 3457359))) (node (node (node (lf 1409392645) (lf 13087719478) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128487) (lf 1062972116733624328) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906121) (lf 828737102388068360) (lf 128107668906121) (lf 128107668906121)) (lf 2105581)) (node (node (lf 1206973497100812292) (lf 837748699420753936) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11879686289) (lf 1062965520469164052) (lf 11879686289) (lf 11879686289)) (node (lf 729111) (lf 801737501433020464) (lf 729111) (lf 729111)) (lf 2089087)) (node (node (lf 10182981059645284720644) (lf 14228488276) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638441930791) (lf 1044951123167608870) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510321749) (lf 8707746005082144538672) (lf 6510321749) (lf 6510321749)) (lf 3424553)) (node (node (lf 10551960982613777367054) (lf 1008905279020367912) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956087) (lf 127557509644350) (lf 69823350956087) (lf 69823350956087)) (lf 15369543845) (lf 3514795))) (node (node (node (lf 1105927) (lf 15033720928) (lf 1105927) (lf 1105927)) (node (lf 1342104577679573002) (lf 1004399483322499084) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 14832738445) (lf 1044923083876270092) (lf 14832738445) (lf 14832738445)) (lf 9224480056519836713138)) (node (node (lf 43432789811215) (lf 123155503644696) (lf 43432789811215) (lf 43432789811215)) (node (lf 102816485367955) (lf 122607895838776) (lf 102816485367955) (lf 102816485367955)) (node (lf 1827015) (lf 882806692772347960) (lf 1827015) (lf 1827015)) (lf 141304291655872)) (node (node (lf 3691241495) (lf 113261912113206) (lf 3691241495) (lf 3691241495)) (node (lf 1107986125593821334) (lf 950367284923760682) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1843297) (lf 3326259)) (node (node (lf 123705863905425) (lf 1144037459110920232) (lf 123705863905425) (lf 123705863905425)) (node (lf 140750441873584) (lf 1099005866588143720) (lf 140750441873584) (lf 140750441873584)) (lf 7047258153) (lf 3482023))) (node (node (node (lf 40134925950981) (lf 123158389948512) (lf 40134925950981) (lf 40134925950981)) (node (lf 130303739125901) (lf 950349690858405902) (lf 130303739125901) (lf 130303739125901)) (node (lf 1843407) (lf 1153055654555844622) (lf 1843407) (lf 1843407)) (lf 974963)) (node (node (lf 1225005488064806924) (lf 7084387477402337886232) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 7852171315) (lf 1004396186398179364) (lf 7852171315) (lf 7852171315)) (node (lf 729113) (lf 1071984265401319528) (lf 729113) (lf 729113)) (lf 3326221)) (node (node (lf 10330573028832560988168) (lf 139650862661696) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825541145) (lf 950367285326413872) (lf 3825541145) (lf 3825541145)) (lf 942187) (lf 3178821)) (node (node (lf 1466531) (lf 7084387493895012302902) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 1152998479547695112) (lf 117111747322053) (lf 117111747322053)) (lf 7315693645) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 13087522846) (lf 1138823) (lf 1138823)) (node (lf 10847144912192639614982) (lf 1004399483054063624) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135754527523827993837576) (lf 8560027915313891016712) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 17114718443)) (node (node (lf 2885787659) (lf 98965710602256) (lf 2885787659) (lf 2885787659)) (node (lf 96768433111182) (lf 1004393986301149204) (lf 96768433111182) (lf 96768433111182)) (node (lf 64327135043605) (lf 801732003874881574) (lf 64327135043605) (lf 64327135043605)) (lf 1040507)) (node (node (lf 1812111379) (lf 13690830888) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 950352991003951142) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810587) (lf 8560081975002093977638) (lf 1810587) (lf 1810587)) (lf 3490079)) (node (node (lf 2080595979) (lf 1008893184392364062) (lf 2080595979) (lf 2080595979)) (node (lf 137451504222362) (lf 122607895035960) (lf 137451504222362) (lf 137451504222362)) (lf 7852564549) (lf 3473749))) (node (node (node (lf 4630683653) (lf 12885426211) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061861) (lf 140752454746120) (lf 31339370061861) (lf 31339370061861)) (node (lf 13758980235) (lf 8781478916191355863048) (lf 13758980235) (lf 13758980235)) (lf 17248886961)) (node (node (lf 1207006482449645572) (lf 9371810759746200797200) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1450129) (lf 1099000914557960212) (lf 1450129) (lf 1450129)) (node (lf 778263) (lf 1044931881311469616) (lf 778263) (lf 778263)) (lf 14093884496544902398014)) (node (node (lf 99516071190661) (lf 102266661453876) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 1071972720931880998) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761941) (lf 1153051258790969392) (lf 761941) (lf 761941)) (lf 3260715)) (node (node (lf 8191075032088930599054) (lf 1008906378532012072) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216705567) (lf 130856849883198) (lf 69823216705567) (lf 69823216705567)) (lf 7047274535) (lf 3342691))) (node (node (node (lf 4764852231) (lf 17047249022) (lf 4764852231) (lf 4764852231)) (node (lf 12550774955) (lf 1004403881369075724) (lf 12550774955) (lf 12550774955)) (node (lf 1695823) (lf 1153018271025725452) (lf 1695823) (lf 1695823)) (lf 958549)) (node (node (lf 9731956871) (lf 819738698689347608) (lf 9731956871) (lf 9731956871)) (node (lf 6863008549520194945170) (lf 116011631378500) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1630359) (lf 1098979474886524984) (lf 1630359) (lf 1630359)) (lf 3252619)) (node (node (lf 12282175639) (lf 105565599039546) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558553) (lf 1062965521945559082) (lf 35737953558553) (lf 35737953558553)) (lf 193520556818524) (lf 3522871)) (node (node (lf 1008894837821472912) (lf 918836590108311610) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1153027619828400288) (lf 1099008065611399276) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 15638241481) (lf 3408249))) (node (node (node (lf 40134926082057) (lf 878307492667850806) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 950352989393338382) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758963857) (lf 1044923084413141012) (lf 13758963857) (lf 13758963857)) (lf 8523800631)) (node (node (lf 88520417992845) (lf 98966650126366) (lf 88520417992845) (lf 88520417992845)) (node (lf 3825639461) (lf 1004400584444756004) (lf 3825639461) (lf 3825639461)) (node (lf 15101272217) (lf 140753864228980) (lf 15101272217) (lf 15101272217)) (lf 3522833)) (node (node (lf 101715094462601) (lf 123158724870216) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 1062965522348212272) (lf 106115288719513) (lf 106115288719513)) (lf 1876163) (lf 3342661)) (node (node (lf 10773348921001831055364) (lf 7822284280641524072506) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 117111747289221) (lf 6789068426640514777096) (lf 117111747289221) (lf 117111747289221)) (lf 130307900154029) (lf 3539327)))) (node (node (node (node (lf 1335435) (lf 1597480) (lf 1335435) (lf 1335435)) (node (lf 127005875298439) (lf 950360685572194312) (lf 127005875298439) (lf 127005875298439)) (node (lf 13490512009) (lf 8560036922513145774088) (lf 13490512009) (lf 13490512009)) (lf 17248936173)) (node (node (lf 11476770955) (lf 109960827043856) (lf 11476770955) (lf 11476770955)) (node (lf 130853696225422) (lf 1004399483859370004) (lf 130853696225422) (lf 130853696225422)) (node (lf 134704470204565) (lf 1098969579281874982) (lf 134704470204565) (lf 134704470204565)) (lf 17114816747)) (node (node (lf 12013723795) (lf 17046683688) (lf 12013723795) (lf 12013723795)) (node (lf 828761849185206420) (lf 950357389050527782) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1728715) (lf 1153049059096592422) (lf 1728715) (lf 1728715)) (lf 3227941)) (node (node (lf 12550660251) (lf 7084369466302363254814) (lf 12550660251) (lf 12550660251)) (node (lf 532539) (lf 1044957721445335096) (lf 532539) (lf 532539)) (lf 16443580645) (lf 3391835))) (node (node (node (lf 11074084997) (lf 13423108168) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999397) (lf 116009215295500) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551661581) (lf 1153049057083326472) (lf 59928551661581) (lf 59928551661581)) (lf 7852679219)) (node (node (lf 95117487743109) (lf 98966247473176) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 122606687879206) (lf 1466419) (lf 1466419)) (node (lf 103367511432038938879508502) (lf 140749300826160) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1153061709118619870)) (node (node (lf 810731505810817156) (lf 113261777895476) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802102669479) (lf 140752454991910) (lf 135802102669479) (lf 135802102669479)) (node (lf 794719) (lf 140749836894264) (lf 794719) (lf 794719)) (lf 3211569)) (node (node (lf 999886538786652302) (lf 954865381221548072) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592305) (lf 1044951125180874820) (lf 4362592305) (lf 4362592305)) (lf 15638257863) (lf 3178861))) (node (node (node (lf 13355786375) (lf 918841536971112478) (lf 13355786375) (lf 13355786375)) (node (lf 129205167038635) (lf 1044951121422778380) (lf 129205167038635) (lf 129205167038635)) (node (lf 12322920488879339945998) (lf 1044923084010487822) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 134706483601589)) (node (node (lf 10671480967) (lf 1143997876691861528) (lf 10671480967) (lf 10671480967)) (node (lf 8929061901273685835922) (lf 129757338665068) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973385289) (lf 129753110380606) (lf 5973385289) (lf 5973385289)) (lf 3350935)) (node (node (lf 12282224791) (lf 116560715481146) (lf 12282224791) (lf 12282224791)) (node (lf 3825655833) (lf 1099000916034355242) (lf 3825655833) (lf 3825655833)) (lf 15101272225) (lf 3244349)) (node (node (lf 1008911880453030032) (lf 1008922876307046484) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1630403) (lf 1099009165123027054) (lf 1630403) (lf 1630403)) (lf 7315742763) (lf 3506553))) (node (node (node (lf 110510650499207) (lf 1008913531397734458) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062946280693907596) (lf 950360685974847502) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1843401) (lf 6789203541226405904404) (lf 1843401) (lf 1843401)) (lf 17114783927)) (node (node (lf 10805715087) (lf 109961766567966) (lf 10805715087) (lf 10805715087)) (node (lf 64325255864357) (lf 122606552858660) (lf 64325255864357) (lf 64325255864357)) (node (lf 1007709) (lf 1153012775078117412) (lf 1007709) (lf 1007709)) (lf 3293461)) (node (node (lf 119309428007061) (lf 123158993305676) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717040857240) (lf 1099000916437008432) (lf 101717040857240) (lf 101717040857240)) (lf 1990891) (lf 3457353)) (node (node (lf 125906229502117) (lf 950336496316022792) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 792721504474628104) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 130307497500845) (lf 107212047712272))))))
set_option maxRecDepth 524288 in
private def p27502 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37ae038816e9ab715141dc8d5a8edb152c6f542078092081a37bc76d0ded1e2672486f282e31fb43c4416982e212bc0b44df58a8e07146fa43ef891a0fba6f8c48d1be13aae2e884eb00ea3aa620184189d4f0b243f34ea582be358a751c57d0049358e0cf854d1ac639440df4ea18ea21e9274fc03f064d35ae68b82491ad53a763f687670faa1c0c1e18691048e05ba74dc14d066a08d40b74df98d3219c474c47e786ea37e2252c48d09490d1e1a387e69adf067c6b78e909d330edc1c9c54307253a162778e849d2f39d43464e8b82763a2a74ace930646197c33085889d2704f409a80249d2315340af819f037d3a3e33f8e8d8a961a8430986c49d1712341ba84f5064e366c2534e89864e0ce41924e878d1a0c1c0b54e5b8a7e14cc34b8e5a8e1f1c3c3f581ab0a1a1ada742c16b1bca1a32741c5470d9637aa1a3c7e90fad0d161a284d9068d0f4636483d09cb339643444393872606aa740c1571cff13d40c54e7d8a2a145c1ca4e7b8912195c24d4e158a9a38526fec1ab1bfa0f0a73cc4f51c71382628b85111c1139de0438d7c9ceb35e43eb4e73810601f40124e718cb61a323a8c7ed0ea139be3eb868c9cdb026c0124e6b9c361f523ccc7ed0f3212fa734c6790cfa1622733c50d1c2d3996328868c8ed71db43b54e638fe61e3e3e7878e9cc301cc0b74e5f8cb21a3272ec53f0cea1a6c1da8e5b8d6e38742aa4e538a9a1a840cf8e53037635b66b68e3a894b04ec2524e598972106272bc6971c2d39562a68e5500b206f272ac54d1c4237cc0cd80248aa713942a94e5389a213646b14e5181b2077a727c601053938b63b387690fda1ebc38787ad1c5a06aa6efc48d1bbd39362a8814b0f6206ac38cc76d0e311d4e3ed87529c971ea4724c7db0e0d391e15f83949c8b1d9c3b487ed0f5e1c3c3d681ab0a0215526fdcdfb0fd5390e2a68d629c8315346fa4e3f8a9606e429486be9c47388c3874e3d8d3e1a742c44e3b8a961a843624e39891a14f42524e37891a12921f7c3ef094138d666683c1196538ce24684a09c631ebc3d64e2f9ad205aa049c54b0c261b0a048c091001a024a716c4af0aa938ae14883909c53184c35e4e2785920e42712c2c907291836304860d0b1138162a18e049c471fb43d24e218a9a38260af81b89c0b15543d287ed0e1e1fac70240d1833a03440db4e0789c6122470347578eda1d5a3cace090f29387e34b8d5d1c2e38763d28e1b8fda1faa70cc5430cee0ebc35b4e178a8619dc1dc86b69c2b057c6b14e1384360d3a708c7e90fcd383e2a283a9033206aa706c7e90ef5382e24484dd093635ec6ae4e098fd21fba703c49b02d61c163ca87e90e0938160d584bd0d6d380e0ab818a8e2f1ebc38b4e018d1a37fe3d687af0fbd37f63878dfb8fda1d9a6fcc1570cfe0d226fbc3ad06b233326fac1531ac537ce0ce81b883ef00e40fb4df18a7a0fbc2514def86da13bc0b74ded8b8e171426d4deb8d4237a633f86be80d307ac2e380689bcf096c2c44de58fbe1ebc3854de38b5619926f0c06109b51d863e687609bbf14ec2524ddd8e621c6a6edc1ef061e192416d4dd98b4a19926ebc937073e24e26eac11d008604fa6e9c5bd0b1137461ec849707d5354e2f08d529b9f07842cc830503e91d7e04a80e9015d1c7e38f87d30ebe0e922fac5f50b1101a603482209b03012c6c047bb8fa61eea6e6c1a3034200926e5c1e507120efc6d54dc9809e00926e3c3c1054d1b9e3f286e68da31b440054dc581d20a92393c7270fc61cf415247bf8fa61f0a200c3dd08a610023d9c3d90b2e125c1f647458fc61d12386c16f0dc31b8438645718ae21efc3f187b29b87019426d4dc187ba10026dfc06909b51f1e3e387c09b7b0aac6ddc6e70f8f1f9439f46df8dbe1f1a6dcc7e30e4d1cae0f4804d0b5e082236bc6d70e5536de6da85df0e761ede2b886df0f6d36d62ef82509b671c9c3f1873c843f1624012821f0b1200943408161069936c632486649b5f025c1274dad8e521cce3f287328da71b4c3a2474b82320b02369c6d30eb60e9236dc6db0e95369e0f48da69b57025c1d2824f0e621d6a6d4c1e9040d369e022820693570ad44d54da58e621b926d1c3dd009a16bc1fe46ff87ba01342d783fe8423078c10846dd8dba1bfa398c7e30e611d1e39487e50e8d080e0f482029b431f14376c7a30dd9367e3748d9d8fa61dca6cdc1e9009a16bc1034d998f86365e3e9871e8f6b1b5c3da85709b2b079402a82129b271fb43874d9186d60d641b688d691db0d741b788ec9b1f014c2db82129b1b029c2954d8b8fba36263e7877e9b0f08bc1118c1696e32dc45b784da8d4b1a9435185889b0b35940df8d83833a00926c0c3dd093e16ac2004d7f89f206326bec4f9031d35ee3d38d798fd21e52221c433088535de0e188c69aeb04ec0c644b7897a12dc35b4d7384ae0e5a6b8c6a10d8135be2a5867f0d421b146b6c293072d35ae60d8c250466309a6b4c70f0fda1c0a6b3c54503321a6c0d683938d6e1c5c3d787f4832317a429541878322131c0c34391872614a41c84d6582b2066c0df4d63833e06e26b0c4ef06be1a326afc3ad1ab5357629f84dd0a5e15526adc14f0355356629f84e90ab1355e2988d558a7e15462748550813b0274050852a9aa707941c482509aa3047416d4d4f83c207da6a6c043018d) (q (ReplayFast.packedGroup 6 0x3d6e06e80df00493aee2e88eba9cb301d42e88e589e5718047954f598cee3bea7abc5af1b813d563c787aa9ea712ec22e4f51876606647714f4f8a1606a27a6c4d508c93d2e1b3868c9e93033c3e74f479d2e126a7a2c3b71d953d0e02383fc9e8319346a84e6388b6398c35a4f3f9c923c4a79ec4d903713cee20180cf1e261df420c4f398a6e049c32e849a9e6f149422a4f358cfe1b12799c0cd037d39967328e368faf06643eb4f318116006409f4f2f8f1e1c52781c6971e053cb60938e069e571a5c35a4f2986ce05ac793c4bd0d193a7e01e8e9e8e0b1c140b44f258cf60b343274f238a121ad2790c50d0d6d3c7e13083969ccf364c70d8d5b9cce356a78ec3670cb6049c74247b98bb616342e985f10f421ee278dc6970ce21ad278cce171cd6358278bcf091bca3ae278ac19f037d1b8637087f69deb15ec331415b82b63bd2789c7130f1a3612788cf091bca3582781c3b91e06385a787c69b1e1b19c435b4ec98ca23b2275cc35f1d713c2e1f28d7a9e1305341af816e9e0f19c472d4f05880611726c7c1611b1d3c0e3fa8717035d35ee29786571aba35ec24c4f019c3a155277fc0cd08bd3bde77b86c49dfb19c477dc6970d6d3be629384649def18042304ef58596048a73ac5ab07f919ae73a84988ccf19ac2ba86669cdf138c32b85370936381c6bc84bd1cdd1f5e34d83b30725104633a84e30912195c29b8d610faa1f5c3cc8d7908221262779c43308b93bc6285845c9ddf16446a74eed8a5e195c2aa8d7b09353bae0ac81229dd312a46d183269dcf19fc7144edd8b420ff2368c6d10df13b662f382649d6f195c6b04e9b82de395672487a90ab139166c987a50ab138b6219845a9c170b241a24e0581b23a4236ac6d50dd137e61ad8ed89b6f00f402084a29b6b017c26d4daf8ca204942534dab8ca217b43564d8f82b600926c3c35b1d3536162a08edc8eff13d43bf41e583ca36da6b3c15f1ca923b629f8e448fdb14fc71647e983ca36aa3f2c54d1b091f8e0cc8df88fb7066470247d989be3ada3e9c52f1c151f462738e5c8f9f0edc6b341f78b3607da3e6c36b11d91f261168d868e97079c3a547c1846a363a3dec1e51b5d1e8e0f28db4835b15140d6420f83c6083a2acc53f0ab10b160f382c48587079c16142c783ce0b1a160c1e70581084e0f18212842f078c10b425383ca094a127c1e5049d09460f2825084ab079412a43e987b20fa21f5c3d907d50fb61ec83ec83eb07840fa41fb83c207ea22ec54108b9126e244849a8933122424c45578a7e155a35bc5430d6d06c62a281b0835315140d441af8a8a06ba35ac5430d6911862a0846088b7150422d445f8a82117a0fcc1e103f107ce0f081f28dab1f4c36a46fb8fa61bea3b8c7e50ee11d763f2875c8e3b1f9438e47a18fca1f023c3c7cf0f0d1bd63e786f4897f1f6c25f472f8fb61cba3cfc7db0fb11b663f486d88f071fa43c1479b8fda1e6a3b2c7650f791dde3b287768dc71e8c37147598f9a1d6237ec7cd0df91b463f186d08f3b1f8c3e446438fa2190a287c7a10a1d1e6e3ce850e8db31e7c28744bf8f3612fa005c6d900151b5636a800a9d331a6c0cc8e989dcb16dc10ac1e30429154e29f85529dc7053c0d5c54503550fbe279853d07dd358633a8d609abf15146af4df38a9a37ca3d9c0370f6535c62a58d70841707a4105420983d208221fcc3dd07f10ffe1ee83fe8c9f124432741238926048a102c1e9040908860f582208acb151c2b244a9891a12a2251c48d0945129e24684a688730f8421c43fb87ba0fea1fec3dd07f9102e1ef840a84cb07b413244658a921192362c54b0d891af62a586bc8d83152c36042dd83de0b7216fc1ef05bd0b6e0f782da85af07bc16b42d983de0b626a8c1ef1aa106f62a681bc836f15340db41b98a9a06e20ddc54d03751b0e2a586c29acb15346b24ee182a2062276fc15f037f15340df4edd8352142c22e4edb8866110276cc14d1daf13a42a8c53f02de392c2a8470d89d2357438687b09da739ac3464e0d807602223dfc53309411ebe08680908f5b053419b44178ba2105a3bfc18b031e04cc73940d18a9a03423b9c15f06911c2e24b8b7c8e1317c43df87728e0f100c22184151c1a1e0a35fc54b0d421afa250c53f0aa21eb43d487af0fb61f7c3838e9c882f123403b84ef06de3b4c25e84b902de1c2438587cf0f5e1dfc3ef84170d260f8c32884a09dab0b2473e4e9d89de0dbc03b85d11d39155629f85549bf3052c6fc4ed3891a13bc1b785d11da21a4425d87dd0fbe1f3c3d7877f0e16105c0b483e3024a128a768c4ef06de01dc2e8816f1bca1a42767c1c51c293b366cd831e9d030dd409d8e809d9715140a581aa9bf737ec1e14ec9824a38da763c12503151df63ed877c9d8b392c0b44e9d9d3a05ba761c6910faa1fae3f685430fd61ada760c54b0c261b02714c54b1c511d263e987489d7f37fc3484ebd8d36150c1da86770d6d1bce03a86f29c0b139c34d83b71c093aee1ae8eb98cea1a4275bc5d100ea0f9420d4de98a9a37a275ac54d0a2e06e23bcc1710ef13ace0a981c11d63153406c81bc9d5f12140ea4dfd8a8a37f274ec4bd0d211bce75580f10efa1f6c37942078642081c191470f876219c41b58545029613bc74e870e9c9b15147264ead8b3a162221bc14b02d5068e0d184370a55) (ReplayFast.packedGroup 6 0x36cc0758a2f0bbe094c398873d054d36ce1dd80990a3a146c5728d730bbe22bc53cc3891765272e2a585470d9e244c1df8bbc936b09dc56f85470a9a41644da89cb020e076a4e5cb5909a6130c1bc8db3031926d682c81fd0a9215340818181136a02f44e5905b14f1272e2a4854d1126417c48c49b58206031c822801714f202342a6842d16aa26d482f8892936b2d242a484d10a96151c269854d139a26544e586871f662d7c4da83130691417e06788f2a0bb1d94396505b80b2038a82cc5470a9a415e08381d69b670c743548b5e956f2adc3548ab095cb36cc1524adf948209ac13b827115862b7c5728ac7159e0f042ef82a70e7a1cc4128838915a92b9656f83190d522b9282ac03103e541468288b9f16d208ec57d505389ee1592828d05116ea08fc5795051846e09145834d05848a08fc682504f8476090461240b180660fa46cf80b0a09b109c6d14db398b2094a154c0550b6e0aa46d982129c8b033c72281aca09713dc0e8818a9fd7071c7f5504981c23a42823c2b3039a0f32822c03b01ea409a821c4290b4201041ff40a38236028c012504189ca156222dc7f30fea1e3c718845b0956155260dc4f5010604e40c448158082168421483fc819709ac02280ca90270b7c192480b9016343467e8231182d202e4058225047a307a405cc33044e346a3fcc80d1016205440987f9019e1bca184c309047608bc1238c1086130c24120822918350c261848c12a07f00f4047503d864e047416f503b89ce3efa81cc021002a032a81bc179011140d62d48da89a4b0e346924c7f838606e2102c5ad04090c2611a8cf886033afc2aa42ff8446242a17ec30905fa342c1808c7885fb0bfc17e8c80861334ec63f83091a1140ce29d84f10ac940c627e8554a05f1b04361867d1c7940b629885548a07140c25f502b808e409a814c0eb18c9409e04d80c6a04b027c063502389d201cc2ac8e4b1e11408602484a89f73012402684a29f67053c33a84e707723ee47becf7d0aa90f6e0158ecb035e141c0cb819500a212fc09683db0da13b263cf8e491d9137c627983ef1be219440928fb2a03f078c0f38334a03b1c543c787130a8a033c20184bf0a06117280dc61b1ae14066277816a9d9313bc6b08ec902d5405e278853b202a19246a890169f6719d47d950139c66404c71b50178cca16ac25150159c6e38cc08e9013809604fa732c5150a2e0e5a717c67509de3d440cc87131c5e1e7c0928e64a023095c13d500f8d2e1a3473586b4a01b13cc6f8500b8086011c251500981ae044a7a0c3971e820e426c1cffb037a06ec0ae8d82a00f39a4361500581a6035c0124fc7808a3f1a16cc57505b13ac60e38eb0a0071a6c7e45001995e0e346514fff833e06ea7cbcf971dc53a1e2aa87a90f3e39247434ffd8cee396a7fdc19b02b206e23e9c65d0fa53bae0cd8eea9ff3095c13f4ff78076031a7fac43308bd381e0938e069fe7095c0c983969fe3095c1c84fef8a4a1b027f6c64d05b53fae06c81ba9fd31b2c7f14fe7829a052c47c4fe58cea19c44aa4fe39fc6159426284c71c7d3f8e28b85151e7a38a274bc6571d2d3f86309863c9fbf13bc0398f089a930f9432b8d489fbb0f946754e979d2e1262703c5371c0d38be0a78e2f1dc53f6e6cb86e89fb3131c2b24fd78a661f427eac0490b5a082a2dfc4e70b7d3f4e0a58e2f1d953f460258dc09f9f01cc76b48f189fe15522dfc4e109de23c224dc535093516f62df85bd09b53f36297849a9f9716b43344fc99f5e15527e3c5a904ee082a7e2c14d02d52f8e3388f4697bb2f743548be29f871a5c32c8f189f831964769c6971da61ada7dfcf670d193ef60678bf09f7702641274fb98a0213fc1c94fb784ae09e27dac25f0b111d5e3ab87f69e8f138432b85371e8d3ece0a68e849f6339ac75e4c598e661cfa5f8cc4517e203b462c4faf8fd61e927d6c36f00e205a27d5c6570d1935a66b48f509f4f03842324fa586e63a4478ec2c9068a0a3c1c848e3924e238c0e981cb117a24bc36688f502963e944918fab1d063e9c4998f1d12413eae36689250fc624cc7d4c67f01253e9e1b986cd1f313e9632b84e311ea22547d289251f3a24cc34b8f189f4b052c7a887131c92242c6f5c36f1bd53df673387a49ef30f8429548e391c6249c45e892f12623df47d289331aba1ea43cf86570ce23de43464fa58d9219fc3b686c3124a0e8449083730c5318a41e74f7d926224bc7be88bc9f4709840124f4b8cb23d2a7d0c5ad0cc53e7e3648f9d8c2635c275bceb71bfe35727cdc07501e13e6615a83ce9f2f388c6ae4f958cae3c427c9c61b0d853e4626c81be9f1f08640124f8d8b76167c2c44f8b876606643d28d931dc53c763388f1c9f131d543a987171ab71fc46ad4f878ce21a327c2c5a51f07178c2c44f8180e20dbc76b4f7f8d420e527a7c0cf1e9e117a7becd5d0f521e7c75b89229ef7033c0d44f7986de242a7a2c1991e89277e2e088e5801a0882471c8e511c613a44ef48e589c613744724df980e237e27bbc719096606a26c5cd8b0d113dd620584da8faf053c3eb4f73819e3c127b8c14f1cae19dc25f87f09ea73d4c0d44f6f892e106a7b6c57b0cc93dae2d583f89ed31c643f04f678fbe38c42aa4f6586a61a323cdc4330f353d8e26284d903113d8602383fa9ebf13640c54f5d837e))) (q (q (ReplayFast.packedGroup 6 0x134c2b58863147b0d241a682cd043617ec2c448d783da1e740fe81ff11621aae1bc86aa916313442a584d30a9a22c446b899910b20ed4457898e91af13442a584d307660edc43488af137122c626884d30ad6218c457c34905960b3410f46ab8a9615341b9856b0d5626e446b87e3131d22ae2a5854d115622c41db88ae8f3b147428d8a3d1ae61e7251ec9f9177928e61df83bd16d127e62a585470d9d27362a689cd139f0ec41d783ab133927362a5854d139a27c41d489a2939b152c2a683a7075a269a4e5cfdb015d27265d583c11701270e1d889bd89ce3c1a4dbcac707822b3a4dac54709a6153426181d903b601f40c64995958e0efc56a49198036162246fc6ed015d234e07d8e7304b202a23d0c5330fb51e762a5854d132a152c2a6879d13260edc4e4479d8a9615341d483ab13311d661dc83b513491cce02987a08ad30ecc4fc43718132094a107c42d011907862a4854d01360dc2027c733009e083c17081e1054e0eec2a58547077e1b3c5de449f8bc2094a1b8c0f520b509a62d985d283ef039406341e183c21d0439e8d970e6207dc0f981f5000600b401a858b0ad216442cc859504d209bc1298b5115362d7c229849f1fa109a648c8bcc841f013c39982e104d21d046cb81f3041e07d2134c54b0a8e0a9c53583bb0d9d083e2cc8a690b2229842cd8a5d005a00d450088df1479013e158804f16d903be02e8024809f147428d8d730e660b8402780ef04d2234c38d8db90eb20a141438a471472015410740ef809e1ccc1708a4f04de2de42ca81f50e3636e40778b1d06e21d66194856b0d57152c2a683b5076626621b8c211041e16e402a8b7b052629ea077c2e104de2de42ca81f50e361c843ac879d013e07b4148828f16f629ec07786ab06e226f44578107158d0dc619482e10a92152c1c38b6506720b2c5b483bd06e2058c4da83b7139a21a40678025017e22c24dac5470a9a264c42c83cd004a02fc0eb46ab8bb61534110856b0b62181c1da83b7131d03be5bc8019043215ac1c38b6505be1924077456b8a9615344c886ab1385013e399804f05c20ac4527827b16860e244da871b1b721cc46a98b7b04a2093c2b580050132084c53d8295163926d60f084cf09a2134c26181f703e6373c5b8803516fe114c6c08a9e91a707840fb81f303ea00b401a85910b321654469891904ea29745008a3d11be29a24cac9bb13220ec44e14919945e2ac45ec8bc311bf127c82148d3979a09d453047bb86ea063a3d0c5b904251cce3d08733009e2bbc28e851b1ae6152c4e1838915fd1e86027873315de290c3dd87a08bef17dc2c447bb8a3614746b9854909a2134c2a688d30f76237c57f8389132222bc4de83b914e226c404d80e300c60d3246fc1cd15751eee2a3854d0f75234e2a3854d06f21eee82b8aba8f43013c2a585470d9e2c52399c04f148609a457987330f420efc57f47a184de2c2c583858d04d22bcc2a48547054e1d0439f87bb0dae1e844698b0d0bb616cc2f885d30876103424380bf020a282c2098b0307fa16ac3548b1091a70a4c1488a7115d61e8e02a85b704251cce31a8b148de30dcc1a6404f809e09ac1368a650de229641c3873314a51bc6027826b04da095c3d1854b138615344c884d109a629641d883b9137626c41b983488d570ee44d8404f95be013c35586f111a60aec13f48d38c5e29aa378c5470a9a04340ed46ab809e2b7c2a5854714d61aac1e486ce8d57246453486ab1402292c28e851b09a2152c269854d0986234c0c6831102760e6452986f1071a26444e189bf0692387c4d848d394ae292c28e851b09a2152c269854d11a60c441cc8a530de20e344c889c311b213a47be83491361234e28e851b0a96151c2a68a3d02ce234c46f88dd072e1f6c46c49199402292c28e851b09a6130c18c8313063a063452b839914a628f40b3838d11b122b60c681d88f472994399c3130d5229a2378ca4b0a3a146c2a383990e66294a027c51d0a36151c13b8271136a246402786f107322d94399c38d1381013e13b8271123226d456f804f0de2147428d839916ca0e344de90608de32de418980ef8d522dfa027c27704e224645bc89b515be15242a68a7b01ee026c071804f00c62c7445680ef0de226544db8329041e1ca439990630f4526562a589cf13851bc628e851b1ae503be2a4854d132a03bc37886f502e21eac2ab855909fa417a4dbc51d0a3629e41c483b9072e26c2456c27114f603dc4db89cb20ca3ecc4565065a08a22bc831c3b716d9418608388aea08b147428d9044a0bf12ac22e49cb8a96041c45849b78a9a041c45548ad820e22b248cc919136a272c4db89cf0ce21f3a4e7c199139e1e946c983890359273e2a58547139e3c0e2738558936f147428d854b136e0e5c4e149b78a3a146c2a3905f13820e6416489b7029e3c0a82fc27703fe07a428e851b0a3213442698a7907620ee41cb89bb10c626c41b98349069a0b3410d90598b123ebe30585ea94f329e425e81af1b261e947d7504585920e627d7c4ad0ab129e629986971f5e155a4e5c54d11e524664da8adf0a9a272c0818a7911e6152406789189b67151c2a681da937b15242a68991019e26f253cc2770a8e15346d981da939726d404c827713960eec82280e515ca0a942ef873d0e6229e41275045936a272c1dd809904ee) (ReplayFast.packedGroup 6 0x8ac59a4859809e133c378885891032eac1158b3e90fb2b3c52c824300ba281a42cc3cf10fa216443b887f14a6218c354822b174521fe02e8635132d21f643b887d0d522e8c122822b0f3a170459a487d9752294c12285c10f3921de5258b7e90b3088431a89b516d22c741198b748de307fc0fe81e90a3614742678d730776013c17084d109a61bc41a4821b059a0b2c4348311062621dc441887d10b2133a43ec54b0a8e22142c488d7110e0e2443e888110fe19c426e8d5d0cae1ea45d4879f048a1a22443cb5f0d522d62442c51b0a323eba441c1e904b60964135826d043e21ee55b85110a320f7422a887b17b229a45e3843f108521ee1ee86a91786125c426487796da2dfc42d8b4304da292a42dc3890fd2293c13b8a4a899f133c2a3854b14f5133e4ca8b6d099e2654027851b09a2216c0f5899106ea060451e8a250b8208e41108aff0036018c0ff830b0632193c2c4825b0c160a7242ec9cb03f5216e2678995009e2ca41168a2503022642267c991009e133c1b58995172d133e0278995136e21ec26784d30a9a130c43b885b10ba220c0c68db302622c0c10c80d700d5220e2a6885d10b614740bc815b158521ee4418b6c90ef013c4ca8877136e270443d8883972e08ac1218ab090f7013c26884d310f607bc1658b97069a08dc121821915fe2894434831306222c0c821888317722a9c24b8bac90f7134426984c3069607ac10c887b031a04c441e8b0290f7134c268834b043207ac28e854b0a8e1444261817902b62c0c43d8887110a1f6c1ee852f0946220a520cb9b04562cb24e6ca7504562a024e0c99516d926de4d48b6c936b26d4592822f173d26d61158245166126a65cb8245176121de027851d0a36095c822839903de0b3c4da89a9139a21a452089b7132e27044c888771587234c6d949c19382013a520c51b0a3a095c1cc89cd062226a44da9045070a0b84575827f16762b0c3f48a409677151c269854d098626440ed818d01f62cea43bc54b0a8e153443b88871106221470f885c95d7273413b851b0a3a095c1cc83111352151c269854d09862bac4c881db02060632575c51b0a3a095c1cc89cd10d207fc4da82d103de411428c8aeb16f641644d4804f0b82296652c8ac696f7152c2a38877110e220c70f8884939b26a44e64b79940e08e455d4b718afa08740124b5195e6285c1208b74969b00ec02e8089044202ec7514b3b8c3a28e414d8b0d8b8208824dbc5470a961b3c5c049b58a8e15344d489b503b226da51cc05d00b20a6a4dac9a90a36147412b8399059e07bc822854709a6153426189cd0622062c0c681db136a03ec46981030afa09fc110829b0c3e27224e6c51b0a3a095c1cc82d103de4114027905104f62b7c2ce85c10442006c2fa49a98a3a146c12b8399208a013c2a5854706160e043678b8115ce2c540c08239146d265628e851b1ae6151c2a689a9139a28e41ba81d913292bbe12c8f8e939b153447e89cd15dd2c0e28e85190a8e134c2a684c303b2076c469818d026e009412c80d3017602a2469c51d0a32234a577c54b12dd234e08188d295d7153447e49cd876e255a4d4c54b0a9a273457587590ad315a44d44aeb939a152c2a6899f13e62b961db89ee95bf2b7c5b48af3044a2c7256fcadf15d608dc5924adf8456088c57d4ab19652289454dc5c1150b01741104a7b8d9e2b9a53cc247141529ae01881fa94cb2b1c1e48b808ec71bb43b14a5d8262056a52ccabf04562b3a378c4d109a61bc2529cba904562cea525c6a916f1270656d8245159d265e4e08997145528f65128247176127061238243173d26e64dc8b1d142e089c57949b99372088c1168a0a9373283c11c8aea9333176c2f84997848a091c51049918a8e15340ec48df8a3a146c71248b1946e08f458a48ab805e237a431cb350d522cea3cecbcd0d522f42355c38d0fd1188662c82aa8b0316043108aeb04762cc2310c22f04462c1a2c0caf316ea08a458e456b94ae08ac52342a59f6623ca027c79d0776013c17082ad0ad60a945b68b4307121fa2152c04f01561e74156851b0a3a35cc2b5827904fe18840ff81fd03d20eec26884d310c60a9439e87310d56264445580d301ae22c42bc85810bc6009414c822105960d224c8c2a50e7a1cc45a68b97012e2b943de85e1071a2edc5c3861d0626263e5d8868717711aae355830b169a2e1c1c687bc8c43188414e48638f3a146c28e8d7301ca218c2a3854d06f21aac0eb8ad490c7013c055879d055a15ac13f88598c5e0f3a2b5c56b04b21e7415683bb009e0b8442c8b6d10c609b418c88d791ae2eca42cc56b04b21e74156804f10b22db41dd82e110c715242a68aff20aa1c7439f8dc5054a2a1407280ed01c6016451248598ad6096412d851b0a3a35cc0fe81ff04da2ecc42c88630626235e3548bb890c7152c48f84d109a60d242a3890f0fae3ecc4e047d78cee1f5a42cc1ed0a96151c2a689971332264442c88631fae263a457ce311e0521a628884c306220c4c71b486389a2134c457456b84b2096c28d851d0f3a35cc156804f015615ac46b82828ad71e7428d851d1ae61aac12d81ed09a2152c269854d0ad6218c4cc8859076a28f44c748638ad61e7428d851d1ae61aac12d81ed09a2152c26983b3076e21a451e89b88ad71e7428d851d1ae61aac12d81ed09a2)) (q (ReplayFast.packedGroup 6 0x15ac103804f0a3a146c26884d311c621a41ca8349124a09bc46bc54b1265216e1d9835f1c5d1446469856b110a081c027851d0a36152c28884c306e60de4185831706320e5471b88e315aa2b2c42d838713b1234e027854d11e915ae027856b121522c626e8e4490fb13fc2868e4c90f713bc7d88eb890b70ee41db89d28e3f0c7c32486628ad72214443856b15be26e41b9871f079221ea38fc04f110e216c2b5c8b1110e1c7c442856b079221f2458c8870e3e22c243ecabb10fa2b1a458cb15146e08e45c0471f910a22c41b9888710f60f2438f8b8091630174442888720a217041e6842d102a0c9c0bc903e8803011c2d384008c17183c3058588915b195c4e34887856a2216103804f124d220e0f781ed073122062f585888f83078c3e0487f80ba022243ec239140d21ee4408ac690ef21ec5a848638a3a146c1ca485b967e2e04111822d045e2c5451b86f117a92166022903484a3178412846ab8c7e0b1a103c3bb0a96151c36782068a3308ec48544298a96153449288f5126609be3eb8922840f081c21483bb0a8e15340ec8bbd009e15341ba8518840f10a41378207009e242a103c3bb009e27246d9810b0d5621640f4831d0622081c2d18bab146e09245ea485991622eaa40ac59f0bb11bc62d1864e8d57151c269854d098622b2327c03f1b51146647a83ad1245133e47a870f126510a6573826f877627e20f0c59914d5013e158804f099e10a40f0826f06321bc45bc83c9146e08e458a426f83c2133c1dd804f05c209bc5bf851910ee2db4136885b168514665a888770c562e02137c1e1009e09bc28c887d0505146628e826f08520c5c269830b0246134428d864f03fe07f40f481f103c2133c1bc8373009e0b842a3854d0d561e7413f88630b8214645b880d3102a075c42c48638442006c03185890bc60a723cec25b04b22dc444346ab87761aac136886311051aae3ce822d1402284c3558a1a8f3b2c6452386ab164109be0f08429009e21fc13781e903fe0c2c1358883048e1e74431c22d10c51e76268851b0c9e133c21483730f3a1704442888792320882137c27b04de08e4441ca330d5228ba43fc1e1009e09dc43ec62d10f721ec5158239160d21ee11d8a7890b3091c50341e183c21bc62678a6508511a3e12c80248b0325444af83b51315078634784cf08520dcc02781e1153616045ee86f10e3d1606267842906e6078454d868f0a3a134c28884c310b218ac31181e903fa0c2c18b8299053e38dc091825904d6016443d80248a3307ac28e851909a607f41858277024602a45b841e190fa1a3c267842906f20dcc027851d09a6205411781e115fe2ca40f481fd06160c5c02e81230442220c12c8b7083c321f434784cf08520dcc2c081e104de0a5c14e805d0e83170c110426f84d609bc58886a916151606027868f10fa205411784cf08520dcc1dd888703da0964469858114860174147822114e215f407482ab0e821cfc3a486e711ae0c3443f88eb805e1d7a46bcb1105c20c9457b803d0c7e0e1c0128115058d234e12c81ed0d1e10a428e84d30a22130c0fe830b062e09b471b812310c621ec0774887899e10a41bc837305c21474269827903d207f418583170246220c5238dcb1631220e02e82210112170c5b880d3053920561708b0717621e741368277102921f602784cf08520dcc0f8888107921c7a347c87d08520c642678373009e1c7c34748819576088c11d8abf15362b6a43fca93044608ec54b8a9b155921f6214831b09a6147418781230632133c1bc8373009e144426188590b0207ac02e8b4d044209e42b9857b0afa09643318db70049216654d862b0c460a0c0f0829e8e3f2c54111823b167e2a6c5ea468f88520c6c28e830f06321944267837906e60d4428d8d7307760b845b28a9f16da01b42a5854d070e1c7c2e58a9b163a0cc447589f1133a19c4277814b02de3794347471f95e600d45ba85910e3e07ea40ac85916a91bc6136861d053110a6267804f0852414456f856b00ba0f3c1e6862b050600ec081820e8ad715ac3788af3047a285a378c243046e282a2b5cb6915f608e45104429899e013c170842904da09dc2b586f11692295c43f8dcb13511bc62b5842904ee09b402786f1099e0b8412282430456205443e8bb110ff18ac1e7487d879e18ac42ccdcb14c120565098b1915362d522b5c42904ee293c1368b43099e0eec17087e907122db2214c04f0de2146c28e8d7310b20c4c2148b6916ca0d744a3838716d910a642c831309a6147418e8123009e07f40f484290ad6205413f888510fa17045b88997017a413243ec3dd063a013c37881ff03fa07a42a384d30a9a130c110858900ba197c0c68dc10182075c43e48158ad60f7421488590626134c28e831d024607f40f484cf009e0964012887f079d15ae0ff86f110b20c7421484c30a22128c2b5805d1dea08822b5c04f132e18d45d58243146d10a642c831309a6147418e8123009e1bc40ff81fd085215ac44389b504d6078414d8623110115ae52088830a32152c2a3854d0a2215ac22a843f12fe24044c08fb3129910a644389b503d2152c2a384d30a9a130c1ee8429102a17640c588d30c1e023451c805904d627342b580e9112222644548fb3114d221e443822b045a2882443cb250486283a40ac429102a11f404848839746) (ReplayFast.packedGroup 6 0x33dc739865719ee1b1c77483b112893ba632b8ce29ce70eec7394ee184ae399276ec36b05460f0a572c3b915c93ae61f28ea389c214d424c45e98bd214aa633cc571856039c633450d829e1432535c0cf086629aa064c26b019139ce36786271ce319fc71d4e638b4e0fe271ac6570cd538be3f9878f1c0138963388f489c3f1b5c3744a6b94d606ba703c67f14e12a4e067843307621c443f987f50f1e1c5c22e84bb035d17a63508a93072e10e62f484388e230ec477e44b3819e10cc29c854503320ea434c81ad00ae1c4425986d891a7195c4694e0188663dca6fec78b0f223ddc36c4dfb88223e526f5c6c71f39377e2788dde9b9f07fc13d4dc181c60a5a6d9c9c71631369e3388e5e9b1b100c7314d8189e2402c5bf4d7b8d8e1db26b4c25b0bd5356e03980cf08063cfc6f74b9b86da13bc33883b1173529c6363809280af151421980cf14e206a425886d90e21002e02b8195032e002c37e81289aa719d41ac868c98ff184c14d4c59886628824e3c36d0f3e39243a989c71ac214446f78333066e18fc08c82c70e8e1f025eec2c91fe11ade1b6814b09de151433883b10d2e1adc53087f10fea1f5438187170d1a37bc0b5865707b529866c98e1b14c12f663c7879697ab01145924bd18ae63db25e3c3031a1d2f0e2bb85850cc9293e6f682208d0715f42c28683149d2ef65e2843f17ad2ee60ab834c976f15140cc869915012ece1a683450cf60b725d8c04d1ead2eb60398c0e9757024460747898f1203c25d4c317174701241044b9f9f120ee41994b9b8d1a1f546c98e1b1e423b2a5cbd03d06412e1e08e82dc9703368c4594b7f89e2377c73a842896f707a40f6827896f335847b48f5096eb1314263834a96e3109476e4b6d89c239ea5b4c5a904112d966079029197d2d7e15d83d696b30d7c7424b55819e11725a8c0590111234e34b88d2935f1b2c77348e98b5a09c46d348dd935e23a41b288dc969b08641a64b4982963dea10fc1ef043e0b7a5a1c67f0d85234e4698efc967f192454f4b3b855a0f3259ac3531641032604f80c8966319647df4b2d857a1b241ea4b2984ba0e5a592c5ad04112c863388fc0935f0d9c1b789ae963b16943314b198e26356a58ac35f0cea1e7c3a98d610666194415f8322962335a44f04b0b84ae0a72583c40314e12c0e12b82988cd7174429a83e50cd52bfe30089e295ef196457b4afb86ca1a3257bc6711c012bce364876c931f263c04949e78cae19644f34aef83fa0a0a575c37315bd2b9e1db8f0e95bf0ad41e64ac3853e2bbc14e4abf8d923ea255bc2b507a52ac627385550f521e7c7248f28955b19d47b24a819c2235e429c84e10cae12645408a20954f19c47df4a9f8b5a199254bc39106720a62549c54b0d4236341cb4a7b94f638da540c43d0d5929ee2798ee894f307a418f4a75876e400a4f8c4371c9635524e7cdb70311269e1d683a913e1268e4e789a3134d29c621980cf035229ae797845c8fd7052c33887eb14cb364c70d8a648fc30eb40a5836d13ba35843ea87e11b261dac0d780eb078529a669c856319791fae1b684ef0faa1c0c34683070a21143633883b1078637f43b3850d0fd529961d88a619e1a14347654a59875637ec4d44a57999a0e246534347868e1ab2529c613053d27b632c865713d9293e1ef848f09b5292e05d80bf0049291e27a81331dc119ae270866a9487290c69a862d1a6d290e31a862f1a65290614586c4880f035c10c8406947b0b3c091c151024528de2628f5e9467274c110406b82aa01aa517c1ef03d60d2a203c40700d5268e1d489a2945713847384a25950229fc26d4a21891214d436c4a1b9092213401247bb905e20ac012469382ae1eea345c68b095a1a4a335c66b0d25285e193831f0c920b7a509c1bb037a145c7ec4a0f8a720f9474b4a0b87560e9c4aa4a0782be06f24fcc5431c361e642828f0c93470e9c1d589a2855308bc15449e38ce2403a32ec65d1c0d27862778dea93bb13bc78849d989ca3c2a4eac4ef1e2d274e0f58b708eb30ebc3ac49cd807a40da4e5c23f209d272626e8d7a938f13bc75c464389de3c22245c48b0c85270634b8e189373054c63f40cb813e032a271c4e31e7126460a98990885313c421449b783963fa24dac31d1fa926a634d83ab1e1926761bb81572095265e36483ce932b074481949918386390a4c7c67d0cf238f430686c08e3f1c7c193491988663c1246fce35077a0efc65848d785660f3243ac6590cae21d2469c7ef1c221ab2459c4f10a7638ca3e4c3dd0b0a15dc27a84a31c6604ec332456b85fa320c1728c7c86130c242b587c919fa08e460f48b1855a0f3a443c3b703571adc25e81aa910b01c476b48698a96123c1ef85498cfe15222b5c309184e340c1138d168a93055c26d451d82be0d32288c36d2031134612b827b06260e42214c53b094509be12b81ff04f1081e2738eec809f15ac443804f09a2134c26188d30a22081c13788df06920c44485818d0de2235c4db83b7124909be2148885110e14441e68207039a234c2b5804f0a3a146c2a584d3098609bc492839506260c440c686f110d215244994869809e248a2a4c3b9131e2e5a137c26f033215242a5854713c627744ea89e111660ecc45844298a2215ac027851d0a3613442698869072a0d242144207910e221428883cd11a6)))) (q (q (q (ReplayFast.packedGroup 6 0x10441f682e112a6002c4c483ed08220f6c095848109ea19cc49846bb825610444c683db07da3a9c095877089030e7c4b0412b87b60fb4170812b00aa25541f682e100aa139c2ac87a71af214cc240812502762db44a84055873e139c2ac87b10ed61ea43cf87a50ea2364c33a835900a9120624086dd0d76120427385590f521e7c746866d0d1a195c4a846bb89021aec36ec351146e3a3235dc48107da0b841cf84e70ab21ec43b587a90f3e1e943a88d930d7619d402ac3ad029e1c5c7bb8d5f066e1a441e181af0ca6065402a85b7045e0b1c3a382128d770fb427a89230ce73a347708a370ce63fc2240c39f09020d644a3448189ce15643d8876b0f521e7c3d28751128e19d41d6814f066e1a441e1822f122104ae1ed841107da0eec1948e81073e120475382c90d9e332c27385590f4e35e4299816305c204ac5b6898a82571d2c08c874d0dba04ac0948037139112061ed86bb06d6120235dc3ed073e3a0427385590f521e7c3d38d790a66257c32b8b6d0d16049438784f90d6f25642e889108ce70c3c71b43db8ce610441ed895307760e046fb43db87b623441ed84e70ab21e946c986b70ce61a844608359075a1c5c6af82bf03260e521edc4e70ab21ea43d287511b261adc33983ed05c20f6c4aa83ed05c2139c2ac87a90f4a364c3a883db1c920db421b812509ce15643d4879f1d1a1314336868d0ca2195c4a88e371dc2248a1edc4e7029639241b6816f086e151433a83ad1d6e0f6a35bc6730ee21aec27385590f4a364c3d483ed05c20e7c4a38eb70d6d19ce3f086731032052c1cf84ef0ab21ea47248533122212844f089590906226a40cc6730ee30e7c20889608ce70db41cf84ef02960ca41f682e1059220642ac87a90f3e392421b816f00561dc466c8ccb02321d2c3a6874f0dba1d940968657139233dc345868d0b1e0c642098673192209042e94819882239cc3b6898c87eb19841fa84a88fc31aec3b8876d11a11dc62088e7287b7407c1ed46b7829639246f7836d203213bc2a2894710621ada3aac59103f51ade33a83ad07b512061cf891088230fb4170841102c613dc24086710e221fbc3f88d790f3e11e43aa84e10a6e195c5b6800b0d6d1d563aa847f09ee19c438887f10f3e40cc29d813b085238dc6c08b7f0c7618bc6d186511b6e061c1a8868d050613ac494475592fa121423788a51526260a35bc68d024a0dac387890e890310440b183ed05c2120435b800b073e251c24a84f70e1e258c09b86c708fe11e44ac83fb1fba256a35bc41107da12043aa839f128e1214237847f0d6d1d56740895f090a11e4452897d08de12cc4c146b792ba226c7af89588d270e7c4af44818822058c1f682e10d6e002c349847909011a4e6f58954890313dc753869306ea1204043891f11520dac1518cb1056224ca240c981092a12041b5891e8017195c29b84e10912151433a8359075a053c6a98e971e8e1f541ec80371b261d443cc8d5f035e407c005470f86ea380a35bc6b71bd6262a35bc41107da3a04794848508fe25e44aa88a908de3d7c4c3441188220fb417087550d6e1c3c40c475588f21044242846f1192223454988ca882311e4208466b859238ec715834e8903262c32b89790cd6247a208c411090a11bc23f88d11152261c6ad897888231d542a288c9029613bc3b8897d0cae21cc4a68f950fc21044450848112e11dc61b6839f12b61a840a584f10a7621cc4a68ec90e261dc44954873873e256c1f682c91fe224aa3aac5450eaa0db40a584ef073e1b1c23f903310e637ac4ac895f1bf6251a439c76d12b2257c71a891090e3402c06347719fe6357a3aac6c708fe40cc46388cd07ca195c6758f6b19ed1aee1cf88c28bf3139c1d886710296299443e850b8f4a3db41c943ed87460fb428587110fea38c478189428a170e8c2858479127917ce29b8b6c87db0fb41d18944886b111c29543ed873e3c2428583a30be624f43578e8d19ca19e435d8ce107da338c32b894119c6339435d867f098a1a8429e8e3307ba0fd42fc83590d0e21c466e8e690c5610d22fcc67f07760dec66643ed8cce199424a858b0bf20fd42d6859f19be336c6468cdd0bb600e42d9860707da1dc43e545f38d420e8c28583ad0eaa194474789e513ce21cc438853d1d1a131433c867d1c660fd430685f30b111d563aa83ad07463a3c4f484e70ab23a343d4866d0f3e0ef43464f738d5233b23aac3ad074635ec49a47178cea053c38b45f38be610d621a82630bd51c5e19987551c621c5c7b94f779aa61f543ef8d931c623dce6af8f6d8a0215527b4c53320753d963098f349ebf033c2758675075a053c80e81ae9ab7052c6ad4f57824e39ba7a4c14b0cb93c9e2578f269e73186c79a450b8746142c774c39f126d378e2518de31c6d142e1d185390a163ba479c850b074611bc4a28897152624fa79cc50b090a0e8c29c8ee99286139c2aa87a51c361c444a2450b874614e4774894309ce15543d287a70f521ec46c987510f061e7c3b58e8f126a0d641d6814f1abe354c79c83c3035e142c35480e908893ce633a8359075a053c19b869107860aa40d74ee99dd23ca636390329e2f32fc607823919213c4612b827c9dd33ba4785c39f1e130e8c49b4f0789b23a32774cee91deb0e8c4a04ee98cae199c1d18ee9126a0eb46714ee98cae) (ReplayFast.packedGroup 6 0x28c0dc47ed89ce3c044d444b78ece12dc3f68e1b095a3c82808ce310ab105ae0a6835f02d53e467c886c49b6f36dc726500f8a7636dc5bf500d817a030c0124e5182be2b560dc8e51037d220624784910a3e148444043718bbe0dc2569cad515a6136a654c387071a32a26ccc5c100cf01a4110806709b5342e6cc81fa990309b43784c7998f20c0c18282eb190131e663c82ed060e342a63ccc7905de31f2801c6450c960c927fcc00f04b236a20fcc59103f11cb611281f8800b1cb439d8213000a094a7f9c15f1e6a3fa629481be9f8b0d5c7e24e6189da39825d5c0e500e62eaa0cdc19b036d1c160e89052824f049c38284e281ab05540e080d5036d2e7e33b8b9e9fbb04640944d19844e08e468c4d51862a3542052c00f0149046e08d81a49f5f14bc298897c814b02947d74fdb845a30fa7ecc3a112813f5641a882f0766205a180c4e706013f4632c86751ed13f3639582090b4610c27a6c6591ed1322e7a68c8a9f83070c0a981b90a523bc2051c18f0316016401e80a29f7f00fc7dbc5a304113ec6249848d02893e6e3178454939f13d409c89ce9f2b054c75841b18332053c1d981b097470c745d14e93830202226b6ce931bbd17a60cf86a10a9617a269dc19f0d4235b2252c4f509490b8e1718d0b05ee34ea171c2e305d6343a32ecf031c3a26a222fc1711c36117a1b0c3610cb93dd6277836d0d1937860928de09ee300bc0574f5f86322c927a9cd011a1a08bc67d4c8b990e322c1228c8e98f731ec17a8d0e9e9b3d3411d823719a13d3665b823f19613c966f68f74866f19dc19b4f238a62155a258c5410a621e6a22cc4b108b21b6222fc46108be12e47914f1f8a0e06c20d4cf1f0f4a3ec40d44e2382a607140de4c8399060c1463d4d7d9ea2388c7814d679ebe0c8a4fec1c302ae0ddc6be80851acd27ee4fd83b7075227f24fdc9f5076227ea78fc1711b263c9227ec2a31f3506a62ab855909fa06a24d3c0cf1b2605c478f86c2835f0ec40d6c1af0f4a06b24d1c9a713453cbe26e8fcc834306847a9479d83d61e72764c35f1d9139662758e589be30d7c6f84b5589c23e52476c5431ee1221e7a686c28957066470d8d930d36221a0d6c0cf11da156428084fd095606b47978b54835312bc0d44fb18a02155a0d4c0cf0352117a78fc6011e3d23b62ab81af0f491c5606784e50aa6100c3d2871502e2361225bc3b10ece1da44768e1b1c6223c425b4faf84fe2da413c4fab8f4a155a7d0c023002a050a7c7c257055e09fa7bec49309220b6a7bcc355078521f63818e491b261ea443e4a6180e22982778c6c91d8121f66aa85011d950e4e274814b077219dc7be887d0a020e4a439c4e910e529861ad816e835f05c46c980cf035e06b425d8ef08a1721f40a584e70ce229842854f7786d6242a7b3c5d71ecd032602280c89ed7052c7434f678baa16227b0c48f1ef13d7e7d0831e9ea70b4c0914a798432382a288c1ef14f1101e0a5851080ab101c02a4e5f86c6397a245c6890b1a176c17185b30be2122c2b84f4f856a3fe2743c3670ce2139c2998e869e8f0fdc2514f298576265a74dc0731d353c960678f1f9e9e12ec230441980ea106238ac7151b261e3c3d2903108b93c2629885550f4a364c0b88433019e3d4a035c21900d53b0e157901087b737341ed4ebf82a204c40c44ebb86be3b2458c4e8d8ca23e1a73dce37095213cc6d149ad8a5e049c32d8ab091cf26b446d836511cd26b61b3836f135932466488223194139de02481449ce739cc66c4e7581823d0a739c3c1197d39362518e751c6d38d63388e2b0d2213fc7b34e2b8ce23b0a701c3a90762258a46ac36306d60db446a4673826219ca35dc4e70d7537ee1578257052d37de0a783ad035d37be1578fb68d771d9c3b48e1b1c621aea4d3c3b1134d37863288dde8e2f08b4399440786c6139c1d68f7705de1c5a0b0c07f02c2101a6adc945024e262a665cce5077e32fa5ecc61b13052a4e0f781ed07211eae6c487aa94cb04940c34a3788fa121451b4a3d8806105251bcccb1526002c51b896b1292195c33a8f6906ba244a51bca371526002c4b3800b1ab6055c29984e7127225ac51e83a1010e39dc27c895703120d440928f471cf62f645324d5b8016055c1ba8e77147928de51b800b118933ae14e8ce180c6088266dc67506ba3afa666c5a70b4a38ca556c65915592bee110829e952728dc0058ccb118a259c27385590f4a1ea40b8879f09ce2a4c49c86590742255c4898afb14cb299425c866d1c7618043088e2d12d12a4e740891312921d1c54941a98f221c640d443efa01a0c6c1f74a37946e1214665c00b12d928de0b18a3696db0d7c4d94a37801628dc549c48312c928de0058a3694cb19c44b74a3d92d627644b24a378a66244c25088c4941f0ecc4f248af915e1f7a3cac6590a661e524f8c7f10f3e1a223cac67506a640ea2f9cefd0f2a17ca4f4c0651bc1279e32f8f2493cb14cc726498786e60f32439c53313e120c602c8024903313847d547e186d60d64487477189d6283a3a3c4eb1d751b7627086571aa51aee4788f0c8ce7068451e44118b4617042ec43ed889a3d821edcf1f004904ae2948f6480170eec208800b0d5e0ec43678ce480171044095898d0d7604ac1ed816308220fb417086730276262400589528ce71aec09583db02c6)) (q (ReplayFast.packedGroup 6 0x14aa401c379208d1fe615f83348e331a847708eec85e3074c81941b19e6a0a540de40c58ff2214429980c5101242bc42280150046008400d81b11aaa1ea417888570d923ea40498ef10f76131428a814d1d923adc42642f18ffa20246aa87a51b260bc440b87a91c921df43cf8171002a008c010801b0ce21f443dd8719019a207c1b788851d5612ec420845d08ea42aa38cc15f07ba00540118021003606fc28b881f06de01c40b48f691032049432884a9143506c600a80230042006c0d886750ce21eec55f8856836320240d88503890621020d8c1b110ae154c3d28d930d920e147788fa90a523fac85688171faa3b2a0d8c4e7002a008c010801b0d361f6c7e48817076a41dc3dd40c5a15e2114062880309ce06c442b86710a6629d47ca88168363120c42084e7057a005401180210036201c3dd86751f820054011802100361eec1c2857d102e3f540d880cd0c262bea0d8c14f080615040d887190e26140c7824807839a0ddc59648038ff22142062c7f910a242bc1c288450ffa03144038803157e3f52403d0ad09ce391440b4803902e389442b40c5900642bc0e188051372201c28b87c907ba00541f080211086213442b86570a5e19c481d8351167603147cd4807a15e070c55b48058d923cf2401c7f9108a201427c885f0332214427385310fb63c2481688070f4a21a4401485f8ff2214400a8021108a10cc85785410046006c273902d0f4e205c34c89b90a2e064c51087c91435201621d87f9090d200e6c98f5110051fe685786cd0ff211e423f8843215e26546a488408ff31214404847f002a006c04584790ff242bc366880510be072c40b485f802a006c04583dd00460084819884114361ff41f28073180d201642f8889100a072c5d647f9a15e21143fc81d308fe11e440488430296066458388408ff306640d390af108a11e423f8fbd05420af43fc814b1082210c583cb070ff93ef681c801508fe069c422802100361214071808b1f7a1ff281cd0af0d9a11e481c90af05760f4a445c657111542ce3669052a1630dcc4cb4d4987ba16142bb884d0cc63522857c39f1079342629e87c88a93123c1ef84f50a9131ee2a781d8969337a40af8fe885fb01cc038886485e732a466142f183322d22174c2f105fa0ba41798c7a85c70b8c68482fb05c542b60cc881680af052c02b4a3d9b1228f2855c433108542a61b6867110313d8627a84a29ddb15340cf8f60933b139c0928eec828b074400a8023133a38fc0a250978a761f22687c6510ad713d484b42f185fa15ac17382f11a1d41de0e390768a37148428d84daa14f13947544f2d86ce3cb279dc14b1e75412e2fd85f49ffb16942c44be581d22f923bcc40307ca10cc51e877908b939fe09d8e7e96b3053433b8b589db313a47fe4eb18ba238aa16cc2d9041109961948067838e153406c904b1fd63ac41598ed90a46067426384d900ce15e42e1826505393b660e380d920963fac1598297053e067476c50a5856607b40f580d9052d428e33a835d060142860e4904a9cc30ebc0a68e6113f21c0a6d9c675075a053c3f587d71b65427e1128d28a13b13bc21b8de10d19426e20b890a880f0494203412b82be04ac56a4f07833e3c1c56a4e479c8e0cca84cc6750665425e09d84a69d9b0ddc27a82c91daa04ec76684a29f130ddc8234ebb82963aea19bc14f1f120cda84acedd121540761cf89249a7711fc49441bb9a7606ea7bdc0e11ffd38fe1b98e3e8a0f407425f85071ef5424e3cc87931d713cfe067840302963cfc7304f3b89da01cc79d4f259b7e3c920c8c191073535463248d50a123309460e822318293cc601e8f309a9b026c6a64609839a22522f5c6090bd5423e68d823b1a291c1e1f28706990b321411d8c9aa11b13a4530c14d14c13cf677880930a523cf27e2c1cb1c293abe75790328f1301cc3c48e609c97392c7e2508b829e29aa82ec4db067e293a6cac5b70ba641746ca5089870a0b7a843c4f51c65374601b8dd082ef016c0bb80888d570464355508599ee33cc3438cd89ef30a8c7bc5083839e28da840c1c920ed41fe7ad87e4a0fb366c253507b8276377a83cc14d1d910f561bb81d107a9408602690209e6b38842948f34a0ef0364503507583be41840ed4ed389c2195c3388ed296372d9c5b1832d163541ce5bb90718d522df2837c2571f1e03dc14e506d83b228da835c1c7209541a615c9067838e0f327f7c5290375221e7f78886a0cb005c0635063828e390a830c1531e29417e09b818ca0b3095c2924eb582a6071475a50578c361b02828c1471e4e0d440c5504f8f3e2062825c0d91ffd411615983d2a07f06644f2503d889a40aa6d8c5ad07220c4c6d84f2182a63c825d1c5ad174540de0f781eb068914960cf86a1072d135e07086c50a4a14a423284d7037d3b1676285549c7f0b247058e3f072140d662580e717fd320e6cf80b68163104c05845498a96152242ec59510b9017e20f805f08150a6e0f581ed053506de0ce81b6978f320c1838bc69a130c14684503185de0b8a594c0251b9a2ca2814c1c11c81407e0c1817509b54066275877d1c923aa43428e609c5b05c470d8e2d09721ad278fc287079938fe14283cc8147070c0a989b9037a38fc26280a28f23076c00547198a8a1e343c884bf0e323c7a75aceb520a53c860e284f71c46) (ReplayFast.packedGroup 6 0x214442183dd002a161401180210aee006c04581d3056603144598ce907ca286a062c6630cca10a418d83cc8117082c1cd8845062a210420180c50a0a031c42881451012052c27781a70a820054010801b01c61ff404580cf00e63c4c80c8a03097d0c56063847f10a1051642180150046008400d909708c2286c0a2882f0cea053c17e847f10810bf627084890a82100c84940c789ce2114105839b108640b43d281710a720314063880908c20c5417e88411c02411c3fe42fd84160e6c4218539018e2024230831509ce40b43d38d790a9e141400a80230042006c27d8a1b05fa126c0e6808714c913ee3e485150a2e35cc411446187ba194432c8657104e15ac42640c782c6031c2308502818f153c1cd8843018a069c42283dd002a008400d80e30ffa075c06380cf18ca311462e843f0c5e31821cdc0c5108a11e44288533073620240a584fb0ffa1c5423a884089f711e4428839b09f611dc42044fb9012118629984a1103d0e6e105847910a214cc00a80230042006c6848a1b0cae0bf4823831586a20ddc81d8675105d0bf6105801b0042008c00a8a1b0cae16142bb866310a2141406281a7108a038c3fe80cf0352318c637860107962c2c411420b907a082c0628851062a215c33887110fe20bf41b5881e862b0314282820b10a2208c00583150ac61db218ac82f0cea0d6417e87131abe064c42f42fd8f3e392440c884d212e4274404420b8a0a031400a80230042006c273883d00aa15643dd87a51c361c447478856818b1414105881707360f740628e151d22072417e84f1085222cc434831506360e441478e0a85fb11fc2b180150036022c2c285770cc62024426865718860bf43fe41bb8cae278a062c8170736118406284fb037620f4296c6cd156d06ee0dd80c5073611840a3852c8377031440b839b08c213ec26c819f037513ee26c814709f614b435086bf0aba3bb2296c80910ae0054011802100361eec33883a3075e27044e387f088c3205c23086a11c863c54776855d111235c227dc1cb1079118640b854d0d06157c72188168737205c2a681530a0a0e6c10584f71d9e1a0a105c20b10a10e6e40b8505041637d438c886e8417205c06284610416264441a42e986a23b1a105c0c5106a082c7d28800841714b410581c709f60ad41cd80150036022c2be85770f3221d41e782210bb21ffc7f882e906160c2227dc20b0a5a0e6c4008fa50f320f2400a80230282194419183cb0a9e13ec273854d0ab21e9470d871f0d2a1a84341888b071e06d43388e4f0d691c7e00a83c9004605040cf85771ae636a438f479987361e62400c39b10ea1e621cdc20b038e14b42a783dd002a008c1cd8fa5178604fc254853d090d0e6e15a820b038e067c296839b10012036719831d09450e6e1ee80150042095c73283910736203413d82790bfa031a1cdc3dd002a16140118bc305b604fc1cd851509512006407886d10d6408c400480d86220c4c25447ff802a006c045857d0aee17646d4830910c2219440690230ffd082e1ee8e151c863ffc263820b10d227e42538e331cfa39941868f1e841741ac70a852d056a005400d808b0afa15dc10583cd04421764174830906163fc46d442e990ce218475b880c841716142bb8663002a008c16d837f1f422cec10582e9104d14b6282819f1fd62044296887509e621a2296c8091022194428284e707ba0054011802100363e9443c84f31c6614b42aa87a90f3e392459687ba90f3141440480150046008400d8a1b0ffa3e94297882f1bf2207a408c50507ba2044279886910f23e944078ee11c663fc47708d51094527e61ee802313f2128c18a831b1e3e0e424fcce651cfa0a1c6ed83cc90f313cc0cf84e707ba0054011802100363e944fc8a2110f2128a510c125062a0e54350882f16b2215a4fcc4f309ce0f7400a80230042006c71988798a5a15543d4879f1ac21eea434c3dd002a008c09f8bc3094d20462828799901221344d68d5d104e1ea47d2879f1ac220ba230c81708c21416062883488c320f42308857175a1184273854d0a0a13cc3cc81530f921a0c29685550f521e7c3388e5f14411e663cc87a51e051e6670d87991c0a15f400d8f1b0c020adc06c8afa8f33386c2a781df1c2a00540118021003627043dd45058a9e11845d686cf09ce005400d85050ffa15643d28e1b0f32077c0458e15181e2704408807310f11e6627388450ab21e940b8854d02a613d468486831d2203344208919108514165d684610a9a14140a984f50382385434145059082211482087a50806139c2a78e1b0ce2067c2a080d91c0a2b540a3879913f214141d788690d692eb65d6883d109a301e299867109ce15544de87a9077a413a5d6c46110ad1b761ba8e0a88c31a84776852d09ce0f742aa87a50f5205c43cf8e491d1e1b74230883d105e2cb45568d531012343c41346dd8d423bb429684e70aaa3a3c3d4879f002a008c010801b107a20bc36e8a1a965b35846d7816a88c31a84776853d033e131426384f31c7606fc30080cd08c12c1e26c8ad491130a4c2924461908a3fd42308403111129d616483731acd28864118bdd104d21a630082b710d1117e22f8faa895b091411f8c1288b714c4219845b1c5a1ad43d284ad0aa9265683a8ffe910b17b47a74869853a095c435485f8d42152c1f0848f1dc2))) (q (q (ReplayFast.packedGroup 6 0x244c122822b16a62c5c101c5c10be9077610a800115da01ec01c8b41062e2d1c1e08a110486244a03dc5210a460e5c249800115da123473b849109260b745a28b4b070e2a6417689368073000457685230a421244249803900f60c2c1cb82dc80f700e40008aed00f609cc5ab820306320772101c00115da01ec5a282030a42148c1cc827316ae09c4524851f0a261cac5a78455087e27ac102c3871695080e0008aed05da0bbc54c8ba316b900e60008aed00f609cc5ab803903b9042e145888080732d1c01c8a1100022bb403d8271149200a426684c117462a640c682f902ce22fc45d831304622d1458b8fdd05121bf453b86eb01ce089203dc0391422000457684cd098201ec4da8a99040a0c645a3818d02ce22f203dcb5d00f60004576804916ba080c6d48b470b4607d203dc00115da123454c8d9b169e125c497403980022bb403d8b47021601ec0008aed007e2d2c5a385230a42132c266839700722c941898b4506920cac1c389468073000401c8aec83eb1a1c5a941dd8d522d720a1c00115da042e32786f10b5a07e203dc00115da00fc7af8b5d00f6193c2d4821080f70004576803f1ebe00e65ae8273042100b601f848d09260c5c0be8142800300040fa8a9880032b041348039005a042c0008b4703020f1429184cd037e18c40ee403980022d1c016818104d229dc01a807b16a600e40f88b4104f208ec01d810308021c6c6dc87a310fe2c5a134c02d007200045a381f100b22b040c082690e5a09e2134c2b1007107d6016803d00a501ee03d802d00022d1c21681f50121089604a8f7080f701ec56081f1007200b4085827880f708940164079881a0242016c02d04d218e45a0402d942200e40f88b5304fa2d4c03c80e5142200b412084010e461b8c1348b41078e00045a38523099a0bfc53b805100f62b040b183c5037e077217fc26916822d4c508802d0482100438d8db907d901e6508802d04d22d0412084010e461b8c38d8db9007207c403c827d85fe1674140407980f201441f68a7684d32844150826904fa159a134ca1104d2159e5a9863516c109a611c802d08021c8c371856714ee1c943b2871b1b7216441348b5b052a1f0458b427d807207c417f859d04f918c62b18b608b3b12342068413169e112c73143c7878e2d82200cd4f03e616642c882e116ba0e0c5a943ed851a0a245ad8733162d0f2e2dd83ca878f158c56042ff891a0fb201cc2ff042200e43188b6087071244246885885ff2d7401c8001168e148c2908b61078e249c17f830f0732407217fc03900022d1c5b083c709221234334859f16a6242c0008b4704820e0c50881f583022b0201ccb41007214645a9403980720bfc58b403980022d1c2918521121608e45088a9b06722d2c1cb8b45077e0bac1c3892706e62742000c001168208dc01c871d0e7e07d21e5c491091e16747c142f784f2238a0facdc7168100e60008b41046e0bdc0f981f5007216545ab4039891a00e40188b4f08022922000c00107962b02000c001162e2d2c1de85230a420e5c2668289037e29dc264851f051611942658a4110ca219c4c9823f16a618dc5b0486793f60edc56080cf022222da432c9f5134a033c15b88b48e5b00ec082808887db103420983ed169d159e02880eb00f107e60fc8b5285cb010c7d8422582062b0210ac179158108463548b5683f31a1c5ae4001844a08341a8848d099613341a682e500021ca438e81f90b3616545a78b570802415452441f980021ca438e84cb06a21334106834d05ca1cb4013802d006a284454c805390ca2b02000c4cb06a21334106834d05ca2d2c1978225091a08443a2871b00023b9410a8b530ace1cb401c802d169e410c5084001844a123400080530e5a07e4508859b16a6410c5a742e585c20b947be8b4484232d2c19784cb06a21334106834d044a148c290849109260bdc1cb82df168a08441c3856d05850f2e1e58b60906300ec2478493013620c2432c48d092605e40a04861953a059c50a485f86d6243242ec79f1c923a72171d03105c521662cf8668908b2f1c17c82f705f631f2421c5e10e6636b412948418cf6374a413c19f1efd204629984e71e023c6a407ce1d1e35200632b8eb8896f0ec425b44b58062217222cc4b508b11ffe017812c814b026c05247fd89ce38d2276c4ed1d351c5629b871482d713bc0b547bb834e31ea2f5c69f0bd51e662988df88d5713c480742f585ea1aaa07cc0f920791c7e2cb8dd0887300fc7af427784ee2162053c0a708710a6e14d8ac28e33053458a471589c23a5a35cc4ef1e9519ae33f866a8d07053c5cf457d8d02384a2aec8d511cd141629d8d808a070ec457244fb997e33641158ca089af0864525449b84360d321eec0971905080e024831704050e6e686823519f50c6e29e8f46862b0c5418d8d6b048a090c60f431b862a307468a82471a350c5618a831b045a08bc619431b862a309411a8d28862b08ac1198231184d082e18a820b1ea608ac1198d02862b0c548478237047e345a18accfb19f2091467e420b844608a484f41d39c86136471d41458c36135a063c61b01c2221c26b86b91f21031630d815301c2135c0df808b89aa3be2011c379002a16142bb8ed505921f24331832117ba36a200dc3dd018e214400d86510cae22cc426401b84160c54420839b018e) (ReplayFast.packedGroup 6 0x18c1488ae9096a2cca031c1ed0796018c1e385c315d208ec597406385c2018c10b42f783c20504016800700020b840fc875f0dd2365c82a821785222ba20fcc29114e507860a0802d000e00042f381ed05c2078411181f30e461bb43af8217079607e454486a91519085e0a0802d000e00040f685e703c2088c17081f30e461bb43af80ab054212442468a870a320a0c48d8657163a2a320f0ca6f0ebe1ba436b81e1160a081611787a283c30f2c0fc8b090d522c3a0a0c1410616001c00081ed0bce081417084cb099a0a4c148834f03c22c9c54a8b1f14e60efc017838707da1d7a0f0c5210a460e540f082f7042d07865418baf03c208bc70f87a285ef0bdc53e83870662251a17bc3bf005e1d7c37586ed0ec21d0c1d28dc5070e08bc5c5414182822e540038001054212341df82f70526249c53f83cd01d2182447142f783da124424781ff0c150816248848f0b76168c2c44141800e00041488141000e00042f381ed0922123c102858903fe168c109890a840b08142dd82131216001c12b8000842f29b410b8aaa840b001c00082930b7616c40a08351099613341a68213000e000448581fd05ee242c0f6848f0926081412c8dc885ef124424984cb06a213341a682df163e2c9c19583871361084e1158245165d081610987290dce0cbc0f0caa511d62a0a0a0c351000e00042f381ed054202ac2498141064e0a0c0fc83c70b86082c10281e1142d08161a8831f05c20e1416482f7040a2ba457e832f865e243a17bc7210ec20f041d241e1899613340f0421781d20aa2101caaf087e2aa20a0c351000e00042f381ed05420c9c148814103f312442478f8c83c30a441a6400785c2001c3138dcb17750506105890a816f1aa455740638eaa07ec2cc8bce805b00c40178a90800f001c12682a10531001e003802d07820efc0318b85077e2ed401783bf0782025c12682a105c2123424f87350e72365c3768f71016e03b4151843b20aa2bf418583131762287c5d38b99007e0502031c007012e0b845508ab31546127c185830f0e6a2a4455a8d9703c1014e2cc81fa805b001c170802d00a60e143f4405385c2372c5c282e11b96025c126849109260b7c19c8b95176a127c39a87390e62365c376873d040a3dc41018afd01da2ebc0298a22805b018c01683891549018e12685230a420e5a016c00715420b84248849305be0ce40fc8aa2800f124424682bf1ace0e342918521049a0afc1cc8217000e29b40748097049e1cc439e82f70555001e1c685230a42093415f8399042e025c0038a95049e2a3c398873d00c600b417bc3bf154900b612682a10156123415580e501da2814016818105ed085e170821712210fb63b183a4842f025c12787e90e720a8c45540078a42148c12682bf07320e3404b82e1049e1ce437680070fd23dc41518910800f0b841c68097049e1cd43a486d7000e0cc4552400785820b0c003856d042d0f1e248848f1f090f1637d8fdc8517158c3674225845e2c12108c2f50db61cdc1274205806208dc0f94203848a0a9a0fcc3c10fd1042e2e0810a8283125c0198001012e05043bb871f081a07e47b886e90dca1bec398812f093e058c3d78ae083f303940faca390119050604b86ef0e021cec3af812f093e2b84545807b82c603ea029c62d0de202ac31c827e8073132c2668349153500b601f8e9280030004576807b005a00e418e805280730004576807b02820c4c5ae802d000200e457641dd86560e1c0a1c6d30e9505060a0807b092212346b34141805a01ec0008aed0632014e5ae803984ee0842016c07b00022bb42918521091a050401c802d06160c6454c8b4507322d740298b4f084e1bfa029c48d092e08144af403980022bb40a08039168207a4248848f168e050c13f81dd00a608ac58b85c12095014e0a0848d03ba410c5a7807b00022bb4291852100a62a6448d849703ea2d72029c00115da050401f805283bb00e45a08b4716a6091403d800115da148c29081dd03eb0c4c5a28399044907760fc8b46828329245088039168203b40a083bb00f6000457681dd04fe0a2c5a383c5063a2d740fa80391682090c0008aed03fe080a1e2ca1100722d045a38243099a130454c818d02ce22ea101c0391682000457681e90c3a080c5ad8b170e4e1c5a145c00115da01ec01c8b41149205040ee81ff04fe03b41dd81e905162d4c30e820316b62c5c17fc717045a1c9a145c00115da01ec290852306160e645a280391682091c112c2051221080e248848f0405077601c8b4100022bb44858247045a090c5a98b17168e168c2e0837311ca36a20a0c039168201ec0008aed028207f449383bf16950506246849303ba0504112427d84560cb44d940fb81f62d42112c1dd00722d040008aed03d2148c28f848f09262a641128b47078223140b3891314222b041158b1700ba009404480fb0151089654c852300f600045768521091a0c2c18c839916ba09a45a786ff084e12340008aed1532148c524807b06162d14290839906322d741348b4f176210ec31f8119005e00e45a082e1142203b405c86e90e920892134c49712be08561cf896a83bb292403d82e100022bb40b181dd153200bc10a830b06322d145ae81191fba18fc37c8745044b0814163421580722d0403d800115da07a4248848f168e0f04493827f03fe)) (q (ReplayFast.packedGroup 6 0x8940f982c51272087c4a189b711ee11fc2378485127624fc79f8896858b087c35082c505e226dc195432f8d923f82178c21f0d420bc4195c3a112c10bc635082f10742257c47d83671e910bc635082f105ef0e8447d42f18a2a1a740f3812506ce0b1427784370e06052c32c86cb05e21a84742866d0d860e8444d89a70c362572162c1f305271a84134c3a112ad087e0f986a1043e255c1d08938843f2afc14986a1126e087c2998515126a05341af82a711ee09a40e38f03112e1ea47e7907909e624ea153c199141d09a6149893506be19d40a68163043e1a74294851504d206e432884c71bc6049474242938cb2087c299869d0d4214541d08ab1024a378c27989590f7e2442134c5290a2a06e47fd84c72025087e10f8941044a195c27485331e0627243d4879f1c921a2c793816f082624ec4868f810906225a112c36f1219087e35083a1135a257a101cccd040618f210bc6cb0e09080e2d0859f1c6507ee0e2905283e71a8478541e789e2378a077c4f51bc502ce1d1892080f7165468585f0805b0dd40c64007800e18bc016400780f6001c15080ab0506242a016c2e100f6001c01680b303e61c7439f82a7077e2eea059c0071626001c15080ab0166018e3178282800f01ec0038001121609b40ff8063091a246c24886630cae2f5a031c07b01de018c170848d03f60d44185831904061aa45ef8bcf172216cc2c68119123620740f386411ed21c5448e843f08f2245a0f3c1e70bb61ed43db87c30e9e02dc16286750e29080e3548ab483f701ec48581fd03fe001c0008491091a359c248848f0926096412d8257043d05060a08bca83c72abc5eb84971781050e1b6835911c105065eb8687174103be07782250282050c31a8bc8828710fc0a141418156144c077851f044a115403d891681df001c000826d0167242c03dc063000e000426484cb016601ec11680ef0282085c13685c90de218ac51a414181de01ec316814081df01ec1168223054202ac28f848d0a2603bc0a08a091612410c22a8b01087e0a0c49540ef80f608bc116822b00c6001c00081ed091e124c0778aa3174a2e8450f8b9d005e00fc37882251732164c05b87c504b21bb4012875f00b229fa077c07b045e08b4031800700020c2c18c820301de28b40f0c6a9146103be112803f0de203bc0a1c63517b503be0f180ef15662aa45508ab50b72176c1ec8593016e18fc2b840ef83da123c249802f0d522f7c5e28593016e1f1412c86ed004a1d7c02c8a8c80f703bc059848d00f61bfc1128b2f084e091c506407b8166050c59980ef152a00bc0318b3701560b8428f8513165611542c9843f016e1f0c3e28d9d0df61bb43d98b3906261d7c05c892b163e29cc07681fd1fba283403d8abc828703bc0598063000e000426484cb042e17243158b3c81df02cc54a802f00c62cdc170848d15d208ec11c8b2f141a410c595859b03f61c9436f80b70c5a2cca05bc5db087e17c2059c0b70166018c003800105c203bc2b985c103ba00bc29084cb02860a3c36281e114de2bf4074875f077e36f20f0c4cd051e148c0df8491092608ec5438baf0ebe07e4374879d1b2e01040fd859b177d050e19481e1160a091457c833915ea050c57e41e1865208dc11d8b9d06722e2c5d78143870e0efc0a141dd83ba08ec11c8a2883bb28241238b0481df02dc29180ab00c6001c00082a10a42132c266828f0d8a06fc077822100ba07840fc84910926095c0ee881283f3248c49983b911e9078657e8239144503be266800700020a3c29181bf00c6132c29086c5015602dc1508e8903ba03bc18f82c9124a24cc47a83b715fa08dc5ca40ef81560a840ee837506e603ba0eec1ed0922123c12d8ffd050503be45e84cf124d02de0038001016e02cc0f682e103f2078418983190b5a3fe40778a19143e0f040ee8a2283c3085c0f68491091e09a42c48ff901de28c412d81e081df123c249803f01dd09a628980ab0a3e12342d781ff08aa24bc4958bbd092e0a4a12fc6a9179d07e610b81ed0922123c121824704be07e42c485a30405097e017831306322e0c5ce81e702320a3c1128a7f04be2e620fcc02f03f22e9c5e7830b051e08945c88a8d178a079c08c825f812a01443af83d90da907e60fc828f044a097c3548ba084bf03b403682a1015612341498497114a24bc354811304be2f6c1e4826885271aa45e04225891a109437f421783da124424785e50b52162205bc0b3000e000424685c1016e090c1238b9d06322f3c101826d1b3624bc24b8bbe84072f3c0fcc6a9179502de2e080b3000e000405b8a29048a287c18c8a3103c209b43548a2c83c312346cd892f092e289a05bc573000e00040f6848f09260782059c007000207b4170848f092602cc05b85730b822aac1238a0503c300fc02e868f1b5102de1708007000202cc03181ed0922123c0f08a050486091c5518aab0632168c55a85890bca02da0f0c1ed0156148c290851f091e124c26584cd0a2600fc02e8025051e098412c8ff90d8a06fc5528d9b0b52080c22a89d713360edc4ed40b383da1244247848d005a2a4411d82391556281414785c1208629b4554809501d2166c0fd87230dda02cc10185e51d59018e00380010526018a0a0c2230449018e003800103c20bdc0fc8141005a001c00082e1012a03a43af86e91b2e) (ReplayFast.packedGroup 6 0x13647f4462b992a32dc11a8bfe8c1b09ec315827e899f09ec5ea827e832f186c00d860c82d3158c31e40a3834e0754005405780ae065c482899112be2124426816912fa14e434c866712a219d4267898909ce028a267c057032e133c482466780ae065c48281c306ee2cec49741978cce25440cb898b1cae1fcc3c786fb1f66262237dc72d114a05a44be847f0e4e25d20cbcf9f032d199e0cb805706ee1bec71f89410cce196467b863b07991bee02b819715e6262c33881d113121bec4a08f4d06ca246a37dc05702ae0ddc37d419792be1ccc4a88737032e1f5c4c54197832e015a39bcf8b0e751cce02b8377157e262c1db8737125e2d7c36687328e5b12144c4848312ea41043d4879f0e9e1cb44a8474f9f12015a39dc05702d225f40e88f2313111cde02b81d10e6726f44c4472d8e8e246a394c67b06911c86812827a899f1b3426746d186ee070c56f41979de20f441bc81f280af065c02b81cb08fe25d4366816912fa1b445098983019a0364219891b114a3c143c6877d1d55015e48280570e42257a393ce010e511c860cb847f119a052c4ba81971bd6262c39088cc80af24140cc869902d225f429c88cd032e1c9c45280570e5311bc4c14727890a065a006c00d20c91b8e36583d28da3072c0708a128c3b00fc13c4581846a246a0cbc8cd131216040cb86d112a20d7c0a6819f09d205a430e87a91c923fac0b788a50db701c448d46d189d21b8a0cbc8cd1312160448286db0b0223344c484e902d21874368819712811b463d4879f0d7219c436846db8db62542391c1d707991bae7248a608da71e6448545bf83e63b9a197c2bb0bf60cba2c0c95f1fb2257c36989890b7e1bac4a886750d92160472d898a8dd72334426816912fa14e41b986c90e46262c4829077114a355c40887a90c021e7c15a892f0dd6246a392c2b9038e261a369c989119a257c7ec816912fa14e43928951054e241449782bb07a6071c36988a48e4b0dcc458892e8e4319c4768891a82d311e40b441958cfe3e4a0b4c43b131225f40b481948da737e448d4215914a3b7448d4169842a1b4c390890502d2213442489fd12ea13942999077114a15543d4877d08d2260c755891a8e431b4c3d087248da705a434c8533109221341c289510da62414273867501470e844a083790e421b240514721931616047e446d39afa25420b4c7210e4a1c844668723120a13a43389077114a15641d087a50f52250470d8e49056a3c6c300891b06e621341b7807102d23da409286510da624ba391c7230e4b2afc4c5472383320edc4f24721919a254423e88a5204611d44ba471d9ff63d6c0de471983e63d92375c4e906de01c47628f87024a1944369d037064e0c8c0fe82cb1eb60a6a245c14d13c10bc61788de8832b25f40ca895f0da6254442588471d1e262c24586ea8df719cc1648a791c4e0d24130867b0df6286a245cf030f4a386c78d87a90f3e1e9c7088e310a661a5c33884e70cb21ab42458f868da71b4c4b58055120a054c0cf81bf0f2a250449786730e311b4e4c889051f661b4a38dc1c11c291c6615880e100361c645498f5a8e3317f438bc0c315dd1c166ff8d528df704dc53a46f18c022c0a17cc2f9060e3e1a232c465003519a635486888bf316242ff8dce832b153c4be819512be19a475288cd12d6153c0ec89050bf228dc4c588a51ce218040d48bd88dd725045ee892e8cd3233427486690dc715643d4879f0da219c435c8fa5128119a633486d195e6262a334c8cd0a9e24140a58e87128238fc23e81d6832f0eec71f8bdd11c5065633488cd0dc6257c4a884e90a9e06544b585590f4a386c4e08f07131506560a684e905c2211c425896b120a15641ab83ad10fa1e9421b816f13ca364c0158195032e37dc09680510da11b8e4af86e312a1057612b8f15053a0a5c0ae87408dc7233427485590f52392436d8905033e3fac452908d12351b6e1c986d39f3e262a347c44d050519a64a0879512a119066988413185514361ac850c8c6f08a460e46319b462032315c0451f6d18767d785548c3313a4762460b8a2e0e62304cd391a2608e462145f58cea0c022f3c741052d0a662dd82988bcb11c400d45bb8c2a006c30545b98a8231622d8c5b1045e08b45f645b197ce091c62945a197d2314411a8c548b3b08e469a459b992232fa2cccf5b1b05142e070801a834b142c45f41218242069201ec03d027d165626684cb0691164666f86a919c515c630c867d1c7506c633f815f03620d322b6c16b0fe1159e1c88fed072d14660248b870aea0822179c2f319520e2465244cf9372145c0fd409186f2024211ec4cf047a090c68144cf9a5208e468644b591e6244425a891c898f0de419144b59afa243a247c18d030e054c0ed416b9c921c64092816a88ab19b425c8ef68803057c7ae43ed86262c921ecc59300660fa21e3c3c71b22236a1e3cd9116d90cc63308e36865707ac0f6829885e31a7434f860d200d0a4e54f8b80843f37b41a741f38d420bc449b81f3043e230c14989610d921a8429489b911f61e544a388071686226c300861103522572178c1f307420a4c4a182f11e061e946c98f51157e24d2178c52903e60bc44dc83a111ed0bc610f82c5874222fa149c1f30d961454382821f117e1a841d088c283e707cc1498938844b01c4488421f858a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa740fe9026898f0de40ab849b0276144432982bb098e283e19382cb140916fe36485be94170dcc1914a09850609fc0ff8de69343137472c85d11341008e549867306f2008a4d1c13703fa268a502d04b03fe07f42dd85890536096c14c827f043239b24d1c3271b5609ea011ce2702ae194c53a8023026e29e47d1477f839a38fa06ac15306ea0b243298d6681a3067c0a981c101a21c6c60d877f01aa0094339837a80d71eec432815307c2280c83f84d5010201aa4d0c0751edd1c8639082828fd3070c5754729856a3a4406f815f0e6e095c10f85150d460e4410d82d3209641fc267902104f519561c083228bef03042fb432f8bae0cba031d0a500c5194e166872880c70f7c15d81c700c61fa2301c6550ca6180a3a7cff1059e1cdc351869504ae0ad45498f9911c20a747818a030f4e1d3c4f58e111b55238630f8dcf0b7504f681b89a1026a04f447049a1a06e0c9c19181fd05962386501829a80c7166405f81fd00c5217e3d48e4910bd235633089a0916b1944193485fa11a242a3f4c1c720891f1e27a89a286cf0d9c7ab47ad856a1f1a1afc35f0f59161e01488d481eb03d445a445388a623821efc58707bd1cee1ac87e88b0b04ec2c243e186ea1cea1a6ca2f06990a6e1f0829a90270d8c42f47a382c6204a2d8c5310f45028e1dd80a28b4316c42d044c78276131a0f3c53b03cd280e070801b1eb527ae0fe8327008609e24d0c13d064d17de2fb82828f7713e44f54501a05a23220d5c3b1035513fe1da83b7134112de1dd87ba83571d9c25b8d931c36140427f81aa9147038445147bb8f76002a4fec4890a6e1b624fdc96d0016241a1fac13b07e927e60d3906c8a7b0ad429e49f79f2e015a4fac2450456326a3d7c4f30f5d27ce75b80568f8f184c195853d8d92184c7788093131e14543e343f189e60fc21fac53d07e9221e30d80e1110d196e32d8f2c93d70dd40ab8137010a06323c0cb43052a2d222ffc5ff0f011bee74886fa93b727fc0038a1492d700ac4b5470789be1c1a3e2c7c517dd26961148c208f1f100c7008a6b0f1e12f43f98efa934705e46db46858332255a283c40309d615140a786750a0e3c4a093c367024d140e4d185028a83100c2a084ef0296033c79f8f3b1e261a14283479b8a6e2692091c1310245179e3cd85e70049275e65e8687196d27463f188f68eb3225c1d0889a8ad32ffc65b8241190d140e281856913e5140e2818758933f0edc1dc89468b333fec2cc47598eb2267a4e3c5710e4d26e67388e910c023bfa3d6c6750f5926d61d883af11f126ce1d188be935f0ee459a47078a6a1c1a4d6cbff196a104c65b49a79cd63dd24d2c53912f9176620685d8883f0cf420f47c7898a080a0cdc15903350b5e00882d6816f164c07480b70f8e0aaa208c42d082119163228a9e8207040c7fb405b80b636d24cdc5151e6d239e0a981be90ff171480f40b1812a039c058438f887e239a1b0c14b06c102e61c7864d05bd02d601f887e800702d400180b880c3038c0308dc29327132c29086bc91cb03b4472406180c2038a0bbc05d007604140bb43fd881a0ff24b5c1671fb923ae6d28370841f28e410745b780ba083a20fc33f09b505de0bb808d083e10ac82e420f8076041410740058b6e174c3b280048c9f16a4139864e91cf00cc64183e891cb00cc21f83d91b3e02e2058c58d087e02c2470c5a71e85235604a80e7015d22de20684868ff31fe47f8488b91162332333c6130ccd22d601d8b50915722ac5058963075e251a455c95712de0ed44a4488b9da62342444c90111fe0f9448248838fc6233a43ece0312ae0edc4b748798cae212243ac9af06e607ca437c65713ed1dce1168cfe89371a0424d45e784b2179c14e409d891a027233dc67b05aa1dca436d0790fe121ae0e583d28e3b054c70489cf0e391bc610686f090d3376426748678cea0d64348486582620b2c7754549833e3d72198c69f0a2a152427a813b0661216609882cb063d142e711850b1e411d8615787608e3b054c38e44659e621aaa19bc3b9066d0f7e1ef8464909b07448594519862214621ecc43f07b1212e1898b3e9093015c4b5431b89ea0c6a423c4ef16592076157906e87b72a4c1ed4813881a2eaa033d07700cd1ee62d987b890232fc481a80eb17c9203629d84f1050609ec04f8870813b027443847619fe2095c1678761053906460cf853b09e2151c24682c902be2a4c0c886a313cd201e6f682988fd313bc730421f85622c0a0c8c1910d02087a3e2c0e917e900b60ab802c8f8719e471447c185623c42302c67f0289068609981a08b0b04e40ab85850e390cc619885888b0b054c09c813302f641fc10c8bb288cb15dc2c2860487c30f7c1f084648afb15f40c8c6a503221622393c2570e4d1ede10d904a863704e418d47b5833e220c7ae47b3826604e47ad47a38f463fd23d7c3f3094d1e8e7aa855687e30fc4253479b83d607b414b477989be1de23ccce1b1df51d8e2a0879a8ec3035c8028a4b03fa37ba302c5bb07c23e9c00d46038c0618143db474f84ae07f413d473b82a60d361a4834d0596086483f4737833e35ca399c0e120c117fe20181711de506c61ba81c1036117de2ff85f68e5b041c141472799d62c0a37dcd6505b5147633f851c837b06f47fd801b0b3106f60a280e109b206f2333c6c30d82) (ReplayFast.packedGroup 6 0x243a048c00d065e0084488861706a20cac3668091123e18241da81cb115e04b2048c32f0d9a0aec0484609917613bc30488f28c2f0de4195432f865e0034010890f12220ede1b9832a865f003448e83b7001a224c01089111036207c0a683510a663f3c48a832f123e0ed476c432f8d920cbc4c743b7801a008419b837911750cde488832b87422432187cd251a79053e45c88c7076e28420a4c96312c2251c7d988fa825b40cc02b40b982923af2006c2ad001902461b983d308de11fc778861314e2006c34e832b205e19f482581ff08f205a4141827b0e422054021801101720c92006c12d00420d44187837906e61b34006886b0122053c47c8909112222e475e8fe70dc1053e0a787e30fae23020a7c8a912aa23440a78b108123230c4b1894711f613bc34b899f066e38ac1178d2c801b04b4366830f06e611bc00d847f1de2184c53883d301221a7c34e832b0cfa39a4825847903fe05a41418197001a2c32304c3b303322de47e986510cae04946ef80568bf30edc1da88f8861f04b401086cd10d617e41bb8e07061e122c1d089d1117d0c3e461889b12c624dc47d866502960c3a2fcc6cd06fe07441e9448b87422512096c2ad0259052637587f0825b04b4010814906e60f220a4c12d12a600844b088a70292263475e87f11c920f241bc848b119d052609680210bf20f22096c12d02920ddc1b9802106a21d6428882c58a66139c16280710942154430c83a11e0624ec47b8125128a1e943d4815f0ce205c43cf8e4910323e1c0b7846b00ae194425d893f08ea13cc71b893d0c07145c7998ef28a23230c4b184a9126d05261b985be825b0084288860906f215a417083510a66185c35f882d105223044aa84ef00e212847f286190ab2252c09287a50f4e1ea42358e1b0f061e7c724894f1e3620647c3816f0c06015c328814908ea1c0427984a7129a04b41f1802f08851afe2998fd70ae1185e2b488a91fae2262304c0210a2217e61bc86c91de2184c1e980930a521a7419581d709b219f40df83df131e037c670904b03fe065c70682828ae337e446845699186226c4a384e91caa4232288c5690ae214cc28883a10fa225122b8c9470f2a24da2b4c1f31de114464a38463874224d21e4c9610742250a1a2c56914422fe41238c8e861f37944f042a5862e39ea137cc71045e31da0cbca41147234643b94061854a2472010c345090a0084137806104ae0e44378891e80c3065c010825707220ab41a2835106fe3f14030426f868a1214156834504de1b34435426f8042095c1c882ad068a0d440cb846304de0f240cb825707220ab4549837f05a20c2c13c827b0ae203d428882ad04ae0e441858057061e18222b8c29d0bf616ea231c37300c32a5c19d83390c020a5c052806108c6015c0dd8d5b1cdd118e02b88d1037713840dd40618a8e1234278846300c109be1a282ad0d9a0f4a0cbc2571cca21341a2402184ae39941568a93068a26dc35086cb0ae2415c74182170d7e1b04010837f003619e430b81970bf226bc1374a41947230641118c20947330ac68c8d068d1f112c34746098cae1822283c0cf0a0d28d67698944915f3b4c48f480f80320b6a370c6e113c10d16407834513223e7c4c6825707220ab412b88cf06a213bc378894306fe196457f8a968de30ab412b83510a220c2c02b827b0a6e1bc235ac14d0cee1ad2407c3451f3e21cc12b8391055a26441a88533101e144418580570de209ea407c35106fe2a5c300855709d2203c2ac4873833e3fac4c888d1123e22a478187a90f3e39244f0908d097a255435c8fa51289199633886b88aaf14cc45f84e715ee155a1a2cf9f04ae0ab41a286648de317b41a3c6710d2e0d1a332c90707220afc37888cf131a0d4434184ef12a60dcc54b89430c021992378c98d06a20ddc3418952868b095c1c882bf1f3e0d441a2891f11e61a0c487837306ee24347b588ba8d6b0cd437886b4868b3e7c51a825707220ab41a88533068a0dcc288830b00ae09ec2f688730d2e3f941a3c657068e2062439c9551d6e23421a2ca3504ae0e441568f9f06a20dfc54b82d306720b543008297068a242443988f6868b14cc5498345115e203c6aa48af917e21ce27386658cb2278a1a2c53310ae234443988af024a356c1008665068928d67cf835106f20ddc517ca27145223dc3ca88f8945314cc12b8391057e1a0c49a84e71fca2cc2513c9550f2a2512508c4eb1d6112a633884a8915f234445788a8854b247c152890e804300845084a23845e2fea508c017001e00745084a218ad208ec11c8c08935f00343a08dc08403035c8028a4b040237ba457c0710aa114461568a20895322bc35c44a38952139c251814b0f2a3a1c4aa44a9931a254c7e188ce894723444d788c0868b095c73284a90e560d12191c2bb06f204ec28884f51f32095c7f88ee110060b4425284a311c21344425829d0bfa40ac13c4263864e098c1914a2184ae3fc4770830f061a0c2c71b84a904f609e4279845294370aec5498f991676095c7f881d708e20b4400d88e10ec1284e60686a9181528465498b288aa313a40a58550868b12a471b8def1d86169c2798e7484c70c4483e426185920d147138a93059229e413082630436179474a44c782ae0de4329849b056a3a040e6813b0a22131c82586610b76162412d827b04fe)) (q (ReplayFast.packedGroup 6 0x40dc0af849b07be194c82582e10a860ab40df8d6503262814141827b04b616240f2807109d215643d287a71c3635e470881f5004e00ec02188d5064e015c32889fd09321ab42ee843d00f60dbc60a41f59aca057c1a6829b0cda3caa0f2c543055a003478187a50f4e386c78d860105361c5c46a88c91502015a0ccc2ad001a229c44684e90ce20dbc78187a50f52386c3cf8f1b1f0e20643008651027a015a0b7c1991d21033e00680b9054e00540eb83df02ba40dc067816f119e23744a1807109de049c32c805713c6180439483c882df0a9c0ae80150172033c0eb83d306ee07940b7819981be03741ef800d02be126c81b867b1fe20b4c0cc41e59d2205be1db8510819f229c44684a9112d00560ae80b907a60a9c0e1801506fe19c40b78851120e258457387cf0fde033c1d08985128611a4263897f176e015a0b7c00d02ae126c81b88b1055a139c78187a50f52386c3cf877d1e3618040a4816f0ca60794573881720960b1416b881703e90b1640b8157001a194c24d9037055a0a7412d858903fe0a0c42c800d02ae126c40b8653206e0ab414e825b0b1207fc14f8219053640343dd88d51112272402b41e582ae0034329849b206e22c415688352096079416282d7940a07fc52e85890a4e14a46b442c5906a07d6825827b051e18d410541e5906a055c0068653093640dc156829d04b616240ff828310b200340ab849b106a194c81b82ad053a096c2c481ff053e086414d900d0f7623544ad89590fb2015a0b7c93715ce23da052d08700ad005605c800d055a22c415381c317ba05bc10c8ff105a60b5412b8157093640dc00a8851114e241c4a1904b03320d9432c84cf014a31a458580cf0c2a261200ac0b9001a0ab445882a703862f740b7821902ba3fc416982d517ba00340ab849b206e0ab43388f0309ce1e943d48e1b0f3e3c6c3008b0b014a06642bb801508c22f0c104868d1a0a1a220ccc257055a412c0128f4f008a09ea0b7c257043e0a5c3118615014a416c18a415d801a02e481b82ad07a60a9c42b88a9131a05740eb88d102be13a424d85590f521e7c724887306de27847d68963058a3c9c09286530ca2283c505415d87a626344548857001a02e481b82ad054e070c0ab890909363c0c27387a90f3e05744b183010ca605bc02b84f5098e0c6c1fa813b08ea16ec2c4818d04b607d20b7c1990d323c0c3d4877d0f3e1e9c708853f0a66195c10389c9176e26844fe86ad006e164c1f485dd0e11057642b8855206e0e145ee82571fe20b544a2904b06ca1964267860d1a82348c3468d450b9e173433781e482930d946d340b9817203ee156800d0d9a0f3a05cc3d3054e00340a481d7055a05bc4a988a7131a233c33b8071029a0d6c07d84ef0c86275405c8703045e25843a887f881f7254c6128d27076a258412b815d01f603d430e416f854e05240eb83d3001a0b5c4aa8899118214cc03884e91fca3c0c1b784a10c321e943d4894b024a05c43cf8e4908d63e1c40c86b902de253c3288057126a051c25d8475129a180c53d42d785ae0034156853306461f441ae85690e9e155a191c2d70d2e14cc274835b1cba15642b487a504ae1d4470d8391057e1ad216bc8a90a6615c20a4c3d3054e070c0a4890711f2242429982d70fa223ea16bc90911f219dc1f7890682930a9c1e981c306460cac16b814886470f4c12b8391057e0c8c4a9898d06ba1a0a191c257001a0ab415381c307a60fc47d985330d2e3c0c3d287a71c36384478d8601043e1c9c14e84630ce60c8c4d1805713a6195c04d88850d59118e514836512690fc64aa8fe507df3c0c1ae87a9145e1e7c191881900ad0cae195895287a7003479443b786de0b121bfc89b1122229c3d088a886ef22fc1b28556866f0aec85885be865f2474488891f0f4223ca195c98d0fae258216cc91d137a247a16bcf030f4a364c2558f5112a90a9e0068b3a829f08cc64a40198ce2195c4f88efc801b0064242800c825b22ec3f188f281230b5c16c4021824a0fc200cc00d025a018c09683730122003415c8021096a00641b9837906a21a640a78953131a233c48384ff0a8621ec70b81991da617443f787f100ae25dc3a983ef08e20d7c4bf8985045e14e42198b6b0db1053e1b98533029e13bc15388f90fb62552153c37306a20a9c484887b0bf23c3c2e88ed30fea23fc02b8e3107de40b4480414f8d320dcc1bc835111a222e40a785f90956139c44587a507de140200cc12d06e6008425a8091001a0ae400c8851109e1b244c785fb07a607fc39640198d320dcc1bc800d057200841a8853306560cbc417882b11f206646aa8551094227943d2806d129611b44a786c9131e15cc2ba81ff070e065c2fb8221129a00643b182df17250cbe15388170f5a27ca195c809117223040cc83b30f5a27da180c5330fb6122a096c00d025a0dfc83b812d01220c041958943131a233c483866509561f52195c533074225143ed88f6860304b42df837e825b0ddc0488463012200841e48337001a120c33a83510a660e8449d85d106010246006802112c202441bc83731186251c09689630726018c47d412d804204b402b8835106614f2096c02106e6251c1bc8eb711850246010896100420244461893706fe16fc25489628123008449b835106ee3f444a3400d801a00844888091076e) (ReplayFast.packedGroup 6 0x4f447a816b12663c0c3d2875102e2386c0358e190cee3af41d785090d2a24940cf8995019a117425d83591c8d01ae4988f030f4a386c0b5893300d626a4492406b925a05ac4998895126204f447a89231e061ec437b87a90f3e3a44066806b125213f4485406b82be0eec6b18e151046208403589210ce20d8c51580fb125d05ae44a892d126204f447a819902d6248a0ccc895125a24c409e88f50c2640744988e3b03a619b4781835901f61ea4827892e82d735bc80e413d835206bc0d6860112660eb41d489231ce22492096c8e301f715342468931112a208c410812d01f6249c0ef8153027a3a2c330865f073e24940cf82c91cfa15f209ec931025a225407d81df1e061ea43cf87a51c3604ec27a892709ce248c4e08d5310ce0e7c49986510b96249429289950ad60a3c48582631b360604143830881f7070c01080fb117a248c369892a825b24c4490813d004204b209ec9210746249a096c795124503ee0e18021117a248c8118df1125103d64978057090a2252031c71117361fc43288e49080e377a02bc05711ea018c0e2853b02a6273c3e488210b31018e0318d3a817321b44e04063917a13c429d909a80af015c493806301721b2c43a8629168502e602b8927126619c405c88bd0296242c7688d3a817314ec426406380ae249c29d884d00c613c429d8923117a3aec499406380ae249c29d821700c613c429d8923117a216c49240639f3e249a02bc057203a37ac49940578e220ec43fb876b2129010e0f68fb4804730fc1138d1e8043008405c800d0776010c490837300460dcc8234043801a010c01080b9001a0eec03183730efe008e47188d6804302e400680210046249444a805707761b4447188bd0742357449087a9130e195c3cf8e49027a26aa011c00d077638544c888e2804302e402b800d077635743d38d790046238c45e84e312420dcc71f83d10041008e00688f500462afc49940238172015c6ae87a90f3e1374299800d0fb62494011892105f21f4a05cc06306e602e415e90b120ce03d4010c00d0a66008207ac06301720dcc13040b980c60dcc299800d121603d43f480b9112a24cc45e84e700e20dbc25085550c3224a43d4812509e61e7c746826281eb0ad40318533001a153c858802106e60034766872281731b2405c40a58d2e116a03dccb1048e300a031c00d121616fc49089331e06139c3d4879f0291010e1d089248043249447a87db126500564ce8186801b01ec07d800d066e263400a80210e4a241c02189610332220a006c021002a018c07d807b120e254c00a82b9001a265c4c683b91eb21fc43cf80a512ee1d1c48e40a58906005203dc021002a018c00a8533014a03d419b819903ea3c0c3d2807b025a12840b5848311fd05ae6c98f450906256203dc0150a660cdc0fa891f06de120c03d40f5814a14cc010800d03320f4c273816b0ce207d472d81b303ca23ea052c021001a03ec0cc8a1a80f724244bc814b00ee3b5a010c02101f6250c1e483d301f600540069047008641a42518906804306640528043002a41dc1e9807b0a6606940108f6b03e9010e0069037002a0ae402183cd1fe211c416982d5003603d42dd861f04023e3c26b8dfa81eb3fc416a821f0f6e2072052c1c7002a03ec1e9800d208e289c05280f4825b04b448841a5917e23dc3f1893682d72344484895512c607940b540f581ea06920e3c015038e0a9a0f2c5f912aa0ecc48441b383ca267c1c981b283cb25544b183b303c907d646188b90fb623420f2c96311a240fc48441d78d3a279a0b5c4e702d61c4c3d48f6d1dc506ce46088f9207e251a0d2c8f7128606944a24199802a0734153416f8b260e3a0b2cc2d05d630520aec4f50e563ee4592908682b73ee48058282827b0dbc79389e0826b319c3e280eb01da311a07ac935077223da052cf030f2a1ea4460879f0cc901ee245896280c30c9c08e8320802b03ec0308015054e029419b891d038622ec27485590f521e7c3d28e1b001a057c24d891f103e206c15d82d91e361994300890d1f4a194c488904b01ea015c09e86610b12096c14e827b036601ec50240f589d215643d28e1b1e3619c43d4879f0f4e38446bc85330d2e150c24486571e5e272440c838b0d5a1a240b28a81097e103c3dc40a5802a018419b891d123e207c40d82bb054e00340eb832f02ae2f7412b8ff10936243473282d509ce3c0c82588690f5209ec3cf82f90e56081c052406181f60182067c56d1e19018600a83d3123e2474299890f001a01843e8879512221d3c48640b98f021472021c00d079d008617b88f6802b0a9c00a800d0ac622c200ac0b9054e057400a8697019e0ab4006903703ae057c24d83df0ca6412c504816f0332010c467896100e20dbc01080f5185e0e24611828f04d64242010c00d06de19c42778071055a40dc0af849b07be194c8258a091aca281413d825b0b1204d43cf8e4910ba3e1c40c8fad12ee19440108056826b057c0df81930a861fc40fa87170076011c46a897f186230d450e879b087a143a021c00d02be126c1ef8653008606cc78187a90f3e1df4724813509d2003481b82ad06de3eb403d8f87024a281445a413581c206cc006903702be126c1ef865320960ab44658eab1aee01ec502827b04b60a3c7b3820a80f7056c0928135040e015a021c533001a))) (q (q (ReplayFast.packedGroup 6 0x6ec278853b206602e447c863b0c4e237c0e18a96856f0e8c47b41bb877624241b6839f11f6058c0ec81d503762414278853b017223e415b82f10386069416a90151bb20d320ddc53703760d1c1cf86010bda0cbc47d41b383662472047c40d011d08de11b8c26814b25bc4b3896d014a25a21d4c23d0752090468043ad8986134c0c443a9848e08f21d3c2f9100e09821b2ce7106c904ce099802487270b4c01241e7890225b20adc39f12c504fe0f382d3202a04fc6ec884b2016019a010c15b0041006e00d802087171c84010437f8d1e008216cc2d900410de64f5802086ef238401043738f8200821b2c9c700410b16162802086bf203401042bb857600821adc73700410d4e3068020869b133c0104337a0b20082130c26100410cbe40e802086572c0c01043239bde008214dc29b0041087e10f80208637134401043018f3a0082139c273004107f60fe802084d709ac010427184e2008213ac2750041030e061802084db09b4010426784ce008212dc25b0041096612c8020817b02f401042b18562008217ec5fd00410a0e141802085f317ec01041ff83fe008213cc279004102ee05d8020817f02fc010425d84ba0082060c0c100410bae175802085ef0db43b842f197ba00820dbc1b70049010e36382648037006c02142eb8036282216cc01b1409034600d80d085af006c2cc42c58036179a15ec01b0e390aee00d87608323006c0c842b98036161215ac01b0f650ace00d907e855f006c3da42ad80360f82153c01b06990a1e00d82f08503006c200427f80363d7213dc01b0a91099600d898e84c7006c42042618036412a12bc01b07b5089e00d8d6c843f006c52542178036363a100c01b1b9907e600d8d8283eb006c73441e5803638f20e9c01b0d49074600d87e4839b006c2c44025803600920e5cefd0eae0d7a0e3c53711a5070e12b80208367243c02a88f2835f2dbc3858a9c83570a3c08941a99dd6280a0d2cff10041066633f81eb03de057c1a741958c66019a0b5c00d10720e8c412414383da07bc1c883ab106504f65bd8020825b09ec01040fb808a01aa00dc00d003617941ef81db107a002c40b400d801a008200dc46f003503d61578020818b30a42098d2e80d709fc01040678502008202bc4e70e0a3c0a010c057018a01ac010892700ce23d41d883a9075a24cc49289230eda27e42b18a3680cf015c0108927018a019c49183a7124a03641d789330167067c35086131f21019e02b8e0500ae008449380c5124a0eac49980d90c263fca010c0570042019c47a4021818a069c01081a51245008601080fa80d7031402b806b0166249c7598f8903f102ce0358933018a015c1d783b10756248c47a871b124901ae062806b11ea03d449383ad0752248c49281570cd602ca07ac0f5124a04b4491867500ae07341598803124219641a986e31ed224c2096c0211d0624c207ac06b11ea031402b83b31f12248a062c0f5126203144de8932818b04f402b80c5057a1b241eb80c501ea24c401089230f2a03144908379025904f606280f51262015c1dd8823039a26f447187ad126504b6062805701ea24c4010892304ca23d445e903f072624947cf8932818b031407dc93101eb121402b40c581ea24942a7892700ae26f449980c511ea01544fc83a312463a9c49040c580ae40a46b788bd028603147508f0281eb0e7c49340c59ade209c49182bf029a4262035ceb300af01ac498805701ea03144918021124e076c07d892f0a5e181482489330fda2492062c12d125e01ac49880c511ea3ecc49980f503b6208c3d6412d80d624c406288f51f6624cc07a81db1aba1e946c98f510331031607a806b01f603141dd816a818b03d4035893101f624bc29780c512661f4449280570e66077a062c06b01ea015c09683bb018a077a07ac0f5027a24cc02b8195110e23d20cac13d126603d402b8195203624920cac06b126206546be8922832b04f449980f5032a015a09ec06b1262225409e88f51f66248c0108927076206ac84a413d8ce201ac49884e7027a248c0108e15124e24941d58e5a827b03d402b80e11ffe24941da8ce481eb01ac49884e700ae04f4495902d0f4a386c07a89270042248c0d489331d7a3ecc4928f7b11e906a607a86c9124d03d603583bb00ae1b3c07a800b11ea074c80e413d88d2015a07ac6110d9d01ae237805780d611e407a893300ae249c44a813d11ea24b4035892b096637ac49240f580ae249c09e88f500d60ec407a8f771da504f603581a9126604f40e288bd00ae249c496889501ea42a43ee8d8912163aac69d41a980d604f40e288bd00ae249c44a8d3b01ea195c03989dd073e248c6bd8924827b015c035892d035234ec49386c7126604f407a41a9925a01ac69d8057124e3f8c8198933125e04f623c892b0ce2195c1cf82fd20c6249202bc06b00ae072c296405780d624b444a8057027a1b2c55b413d9a76100c47a893301ea13ac2a08489117a23b436682b507aa248a02bc895077601ac0e8805711c501ae4968895126201ac4938021124604f447a81ad034b0ecc0fc81999f3e2492096c12d124d04f644a806b027904b60e1812c827b24c449380211246208c09e892503323f5c4994199924e1eb4402816b8386238a09ec931124e00844918991117a13a442f855880d724b444a89310776) (ReplayFast.packedGroup 6 0xc9c422819883971aa466b41c78d861b0426285150ac906560ca8278837718e43168282833300340c8c0ef127105b61d783c30ece1da470d8e3111e238620a3c4e91c963562094c3b11cce1d9c7bc40ef825203bc47b8719126a01544a18deb1e15050e0e18392825325140948943003211fc49d8479127a03bc47b83b10f1e11bc49f4129928a03bc4e188f6824f195c02b40ef9e16049c4a280ef126a067c1ad81c30d2a3d042b38e1900223fec3fa8e311e06250c23f8479038a2dfc051412783e60d6c77440ef81de1c644a240ef81de250c23f84790042006449d8eb501ca22fc051846500e630f41df82b1185503be0af83bb0a9e03bc32e8d63126d03be07789bd07560d6c49b40ef824e24fc0af85150a5206fc06681291e061ea43cf89bd07561acc49b86a301de25041de881881df05ac15a80ee825314cc22f4127825225142378127128504a60f98f38824f11ac49d90410f4a386c82489a9126d03464c880d0822f0b9c4b540fb83320a1a079c0f71a9903ae0f7864903990016117800481cf075c19840b982be0a9a02fc3e500be03b407585ff0885028e237847f003211e405c80a301ce25c44be840300e6049c338839f0e760f3c49e40e781ce25d41b6839f07463b4c4ac893b075e03a6178894a81cf100c338836d073e0e8c39d877112820d8c4a840a3919a232446383e509be028c40040b988fe11e44b9898312f6232c33882f681471e5c51e87970f0e1e4c0b883e50a6a110c0738918813b0e7c4ac4019890a006444880211d6a22341b687fb0746225c1cf889b013a229429d84f10172072a04eced3075e0bc444c4019890a03ec04e888d09ee11e445083b10e221fc43cf801920f604ec23f86510d56227c01684eb1aa6226200cc019114902760b184850145017e3bc80e90e0d008601080df00bd019613082b105d5018e28a860a80bf018c02f8df500c6008402f806505d2006434940658d5e0eec0a18df50a160dd4455405f80be0ec4197405f8042018c17483bb1dfa1fdc3b58019120a420c10a40198d2e3bf43f787f30dea1fc43cf8d790ce20b8427b81630a861224270840f0cae3b4c0e3801915022004751812506a20dac1e085ef022e0f9c21f81290e021d942e985b5097e051c828818d039e01b407988928043018c357839f00423bd41d189371bea23dc1d888131469008607d80e500c613dc23c8547091a14ec0c8800b08de18bc23f863b004204e40b6835f11660a4c3228bd10c8e0adc04e815309b6017c20580651021008629d802116fd06461d18063038a03ec47b83b10e221fdc3b583e082db11e423f863b1b460e2a07dc3a3090a225a031c16d00c61abc1dd80fb0aba0e8c49a83af07a614ec27880b881f705b403186af01f606ec1d883d081f70e8c031816b0a8e057c1cf89370562070c1ad81a51c2a067c29086a305a615841d3828101f604b20b6c9b300c71214031816d07560ebc46182f1118105b6031888d1dfa1fdc3b58edd1175037e278853b08f21214317847f0c7618c41af406382da018c24280df044a089c5498190844f3bf43fb839f0ed60f7c44d406382da1abc03140df82da13c429d86af044e037c031c0630375089e35783f481bf037c54981a503860ac416883770539037e549816d044a037c06e82270ca219c44d38efc844b05b4278853b0d5e0eec23c83b102860eac0dd8485044a22ac0d281c305620b3c1688377053a037450188711f7209e2112c4f10a760644488841708fe25620e5c899113606460c88e9101be0374330822682db08940b686af073e0bc4200416d844a0eec18d88cd12a219c46c88efd0d2e13bc0a681cb0fe238ac3cf8e490ea63dd41998651057e1954092858102d90c6e1128d911da5089617483ab075e08944608951128e0db429c8657068e0efc2f682b1063629a2112c3ab044a0d8e178895e844b0ba429a83ab076219c432b82f111f6230c840836d1eea226c38a8347077e1f7421f86f5044a03ca174c6af08f20d8c4be83a3127a0ba4464836d07920e7c1d783cf92b60bc44a642e9874624f435784f705d207141e7890085d3103c092800b0e1e24044a68153075e0ba21b1c47f09e214ec23c89710ce210f4005846f090a24044bd88a108060d8c464873b073e253470a895a86c7002c480897109d6054c4e78e4d027624f41b18b21075639044ad443d88f225c427584f10a7610f43e381c512021c441d187f1127a1e7c09d907b005a19446a9894c887b11e44b884f10a76232420b8916881f17cc1de8be2880f00344b7440192be258c461836d1da50fd61cf8947118602e44b143f18d5230d21f7c36f11890fa61e0891287c33b7448643df9dba24421edc6a918710e4e81b8b4d07260e421ebc2b105050f1e3e683c686cf2ccc3548b3884bf148428f825f06cd0f5662186a918810f4e51a8940837706ec48443d186da1fac51a80631de90ba676982e90be50f3e1d883c906d6245a1e6c6971c550f267698980876f3c2c4f6432f865e2412161c00d03a90b06398874505820b0c004856f04a90ed64ff8a010a550d9e5e68bcb0a5502ce06c80b2865f195c270832f11f2354c1cf87d511f6386c4e08deb12110cbe1d1839f11ee0bc447d41bb86da0e7c47d83b5037624141b3832f1da50ed648383a3137a0cbe47b82f1136906ee1cf88fb0d5e)) (q (ReplayFast.packedGroup 6 0x9340358009005200ac26484c1086202a402e89cd159900a60f4801b000a0c5c18e8311000e0024126806b001a00a401783e90c5e09145e9402f83d21244015c5c104c100a600d8007000a0c445b1838d063a2df42908523049a0e64006848d0fc221ba004c00d001200ac014821307d100ae2908523049a0e642468b67174e2e745c18b23071a08bc32b89be8013093403583cb085a0022014c5210a4609341cc8b6316360e344a34009801229545b38b23143e2e9404b822d10850026006802900122942014c5210a4609341cc838d00520f0458d8946805326ec4f78b1b065a090c506400996c6286458f8b8f01da0f0417f4007803607fc0028311063a0c5c20681e90a46148426584cd04e2099c13980010732001c085834b00122e845c68b33071a0cb44d88231085a28b2004c6a9178a05bc53340078036001418e827304ce00041388317081a001c004816f14ce29543438a5e80132f145cc8687177d001e00d8005062e0c740a04005803600340048319099a00bc6bf800506260b842918521005202b4474800107322d9c54e8b63142a21841c688ef11b20d5400381168053006c0048319099a00bc6bf800508ea00a4133826d16ce2dbc5bb8a4d10c210fc46440298a26148c00d8009063213340178d7f000a0c4c170840d0a42147c0008399006e09cc03f8a5114aa28ec1da838d005600a201bcb6716c621841c688c2805f001400d800906320c4c17085230a4200bc3278b67153a2dbc5b1803704da00041cc812e805f001400d800906320c4c1708475081a003405a800104ce02b45b38a9d16de2d8c5bb8a4d005e10fc1ec891712ce1dd41b486fd1fb902d600d8009000a0c6418982e10a4614841268399019223a45b38a9d16de02d45b1412f871a00a2064c5210a4609341cc82e1081a01fc5288a551476296c05ac38d006e00a6006802880ff148c290824d07320034170809700fe2aa45e08b99171200bc2ef838d04aa255c488873506d20f1203fc5230a4209341cc800d05c200cc0b78aaf17422e341c6802992ae24441b483551fba001e16086f8800b006c004831906260b8420681e90a4614842498029019200041cc800700fe10b413b800d000a2aac5518aa1071a059a002c1e9106202d40978b8917162e3458f858f0bbe0012097c00d0992132c26684c1071a04bc5438167144904be1c6800d1f761cd43a486d70e9604bc0b38205164504be5ce832d165d02d60f48831016a058c0d78bbf17162a1c01b838d025d06be00681af050e2e0a0d7c00d0992132c26684c1071a059c5cc8a25006e04ba0b3c3c1048a26ea097cfbb078a1cd2003c5210a46006c004831301920e640008029000e0c645288a55071a0f0400689bb0b2a093a064c0290036001c0048319015a295400683c1085a297c12289128053006c00380090632148c290851f099a144c6bf8029015a295451d83b504860f040b3800d11b500a6290852300360024189839900020c642668d7f000e147c289802914a2295451d83b5071a090c0b388d88053002426084c9086216b40f48277051100260148271001102b623a80ca8053002400d81e9092209dc13581ff005210b423f85bb0a420034265863d0d8a1b3a03fc07f043d00a626484c1051210c2004c01b081a132426080ad086203240ea89db03c6002431681ae8013078c170848d000e00a454e8b6f0e3e1dd43bb86fd0dde1ffc09780090db63dc20f1ca67000e2df20eac4c1099202b412b41af8d52298a064c40d003603240d781d504e61aa40f141d5819206bc13981d503c5032615080c8815b006c20680ad0c9e0a340d780c98192001c533428d891a2124349848d0a4621243278521051a001c1e08a55061609b41cc428d870a123442482e1149a2df454e8b6f0e3e00bc3b787750e8a1bf417a812f16c60c2c1648b6706ae2542127c00714aa09141158a5f15362912064c1af000e0322056c01b08ea1034246828d12fa21241498a6317822f5c003839f0066165c1f58b77021e1dbc13388a50e620004056824e85270a4c21f86a917890a4e3548a66851b006c0f1840d0d5207565e28a6700660f6421f800707ba06bc1338000819328ec24b8a5a8153148c28f849300fe03f40548024803712442468fcb003600fc5b480c903aa006c01f81e9092601ac146808104b20092146c00d00360a34086847f03bd0a3656e86a915c5006e00684c1099210c431684c1099210c41c181d501921034246806b20e6006c1db8a31178a299c4728bd6803712442d185d500350a2631285d51101075624684931cee132426081d504af18e4218416f812e05ba0eac0c9081a00fc327800d04ce082408780010b16095c5a881d5147e2b7456b8097071d075629184cd037e075212bc03f0a46099c28f80c903d2124c040802501520a241468521001a124426584cd1406095c36282dd069e140c5528b8505da375a064c2e504e2003402284c909823f347df810508ea0114064800103d220c47e3840d0a46124c5ea82090ae641cc1498a8505020a9c5f0862705390a9e23f819903b60c1c54742939f8e2f5402282090b160a9c0cc8307052629b2153ca8d0527148c289836704be08bc6ca4287848a0fa2030c1d700c204741718198844f0ce45424225864a31e40cc421d82763d8210ac21d0b9107be12484ac83af) (ReplayFast.packedGroup 6 0x2744b08e07066e251c19b809d12c2001c06a889b0086230c3638eb4808720cc0398b5512be13c429d86c70086184c1588202828b01d40d040d5801a035481490a11e0d04ae0fe828281ab02742428960816700344ab409d801a02cc003809d113a41043d4877d001a022c4b48eab122502ce05980d481f7184c15a40d5801a255c04ec337073e022c4ae8533000e154c3d4877d066e027406c802b018f3aac0d0409d8c260cdc1cf85331fe6251c1ac86b70be9022e070808a800f04ac04e80d5025625e46f5800681170514063861b011503a617880ee81ab0644074812b01aa002c47f8f7b01f5064604e812a81d304ac0d980e9034e11bc07d40e983f6256447f8191118e04ac3f58db301d1064600688ff036607ec4ac81cf0322227c09582f1129604a609481a083f70e7c09541b381aa04ae006896481ab0354003895881ab19744bb400792ee001c0d380d51d1e01544a5400791fe067c09580c7000d04ae006812b11fe26540708006825711c406a81a7000d03564bc8977138623fa068c4e70a660ef4553400781f625dc47f84e7000e231c6ac87a50f521d443cf8e4901a225e406a894b073e19d44338959104e0afc6c381a081ab0034068812b12f103460068977118e35643d28e1b0a661fb44e089591d4a252a003c9770a66054c0688979074603bc003894b06ea1fb44ac8f1d1e29001e0688979000e25da068c97701aa25d40d9894b09ea20fc02b87950ca203bc09d839f1c72256406884868367003427a848d02a6153433f8f250a3a0dd40c8c1b3032103560068977092a195c1cf8959040e015c092894b01aa08fa07dc0fb11fe07ec4638df5013907ee0b182bb014625e207dc0fb0a76231c41f88ff038a054c0fd89cf037a0b6a07dc8ff01f611e416982db804225e2169c53b091a17a404e42bb873e0cdc4ac40fb88f203ec278853b0aca072444f848d05761fc41cf89590bd225e434b83a31c3203a607480ee857704947248fad034103ee278853b06da13bc2148ddf07c619442d584790a0a368c15d879f20f23e1c4a580fb12f10aee4b98971086614e43c28441073e17b41b9895883bf00340ef41a183420aea164c00d1d49068616982e305a60b6c48f83af05920682171c2e3121d0b4e006891285930aec169800d122637ac48f890f0fc20ebc16480211a7d0b8e17883a312190b6e15d82db066e23ca16dc00d1226002c1d180ef073e02b448842c986a211e448b82d3121e0b2433a891b0ee211fc48a42d3801a244c07682f105750b2600684790a76244c1c0837b20f6121410e8319073e244415881c306be09e423f845285770034488839f12250ade01d803f05050ad60068b070d890a9e0068380842b102410a40f7801a03dc079848e85270ce44078220851b003411a421f801a0e8c44e41d59a3e104c68e41b3801a0e8c4b2416182ae054416d415d82aa36fa0adc15b02ba26320adc05502ba25540ad82f101d905760ae800d034e1e420aec15d0fc206ca0aec3b102c205741b581a1937a24720b0c00d076227e44de891d048e17444bb8087187905761d887fd079a003442789f90ce212bc27084eb1d3226244bb8961034205840e182f1043e39940ae8322836700344fc86710762069c0d987fd12a61a0c73387d7057e1f544b086910d16070c270865105de018c4c484a5128506ce0d985d109060752144c19f072d0a1e13c8451025909fe28e8a1684fb0dac1f742718d3a1f0a00cc00d00321b1c00680191f3a00aa134c1e50d9d097e3f0804884af04c413f401980322272002c005114d09562cf80ea849f3e7c0ef889d1ca6002211fc3a3032101fe064863d025a168c03f42359bae3c2c13442318296196a01bc037046105be1d4816e84670ac47f04231901608c431b8c14846309041cd4213986a30c421f8bea840b3d54820401b8076026c00d41e38c420dc20f0c0a3131623441b08908827f13c429d81c3034a405c16a813e8093012448941d591fe252c02a897683a325bc4a483b911f906be65e81ab8d5232e201bc80b047e00da0b7cc33139630520b3c285035505060068963065222ac4de4139819a0742099c68511f904be09c8132822f164c21f85f11b42000a085c00d06f5006600c88a881db0e8c07740c983d207b409640b5864a400c16f40ad8c261a841ad800d152635c415d856303b502a61ba832080ff07942f5807183ea1af2002c005115101261ae89488073344467f8235183100de1198249182100be4888071118500ae44d839f0053003444e401b80b20092002c3bb0a9e00140ed800980162242002c0051132001e1d789bc800b14cc00287ed113500167488005074603bc713828f0db900161d182f1111d0006000848d08ea2ec2000c01b000a0c74003800920e2006c0028317063a0c4400480290bda148c2898001048a090c115825f06ce00e40f040018012006c006800506220c7423a85230a42123401589c5052609ac0008399115a26ec1c68b908057006c0028317063a00241e080298d522e9a004c01b000a0c4418b8595000e006c006800506220c7418b85230a42123401480010732002413b8bd716ee2e845c683c1071a21ba014c007003607fc006800506220c5c024826d16ee2e845c683c1005209f459940298922124c1804009800e006c0028311063a0c5c02481e90922)))) (q (q (q (ReplayFast.packedGroup 6 0x7140d0836b00420a9466c405391861abc0148e03034219c476e87990ecd005646180b30a9e001c4a3801512c601f402b401580fa153c0148015011602cc4ae80071e06251c3d4877d034219fc0a987191d560dd405c832720bd00562a780830052153c0ed807d0e32014c1ba801512bd01f6419807d016a035c4af80d102ae0af47b287190302126c07340d181ae257c05a80b300fa20cc4b182bd03020e8c4de893701a2219432884a51d3e145c14040e581020aca06bc029016a02cc6ae87b10dee1ea43be879f00fa055c03688330cae06841518e5901e202040428138816b153c01481db11f6002c059407d928e153c03e4029839200a4041408783423c0c3d4879f0e8e00aa014c02902ae0a341ba88330ca6126c032405389ea0d3a014c0b300a6258c0e489610052001c4a3805782ae0a34603837512be13d46ba4053817e015c07a80870e321f9c3098052810f0724041c94700fb001c05940578392258406c88fb01b6257406b80b5019a00a402b80b3000e251c03e895f09ea00b4146407d92c235743d287a91b2605c43cf81a106d6206425e84b91b09015e4198125025e081c4af405385960a6a014c28d016601f4041883300a6073c02b815301b200a202bc8fb00a6073c00540538342021c03e808300da20cc4b08007128e0dd402b802506aa04c418f81f1021a3a04029895f041a35741b585d10f521cbc1254057821a001c4a3837500ae0a8473980bb04b218bc0354057800e251c087837503420dac658402f81ea044a003c9610282258402b88c3029a0d5c07284ed005e257c1b984e903be20cc2ac87a90f3e39240d981bd000e211a017c057118605341ab896101ca00bc386405792c2049c1ac867500ae051c4af405789ce13d4146855900aa015c09d87a711f619443548e79094e1e0c045895b07c60edc4ae412792c20394194832f12c61aec10540e592c20394093895e828f195c7b440e586522584146814101ca230c1ab814d1ab2051c15887a5024a1d440d9867500ae19441a582bf066a083406c8a528367258425b88fa81cb258414680e500aa23ea072c13b09ea034c0a98189010e06cc0d0408d81ca02321c9c0e5116d0226072808881c70394071407981ca01e20edc0e503b5077e07281de85870394161400587260012015c02b0009021e04380048183030400240f581ea00121dec47d00090eee23d8004877311c400240ff81fe0012083c107000904460888004820304040024109821200120e4c485000903f607e8004821b0434002410f821e0012082c1050009036e06d800481b3036400241c18392001206bc0d7000902ee05d8004817f02fc002407d80fa0012069c1c10009020e0418004816b034c0024043808602d20b3c28502cd0ede2988eda80bf14d402f408d881a02321dac40d07f10ec620683fe875710341fd400787e6001a1d4c46b000d0e7621280068737109c003439388ee001a1c7c41d000d0e2e2ea80068707175c00343818842001a1bec42f000d0dee211800686ef10ac00340818102001a042c085000d0dce279800685d71014003416b82d6073216cc2b105b10a6606482ea80730ac414c40238072008c12089a486e333d465f8cad03c631921b7cf170c6a0d12101c2b104050da607a81da86cf11fc0034315862a06821b1c28f02690d860b382b486bf352c62084131a8d0d5616582cf128d0cce6c58ea8839f073c002423d84b608f20a5c14b02c60ccc00284ed06770dbc0d0432789f2001a191c2b118fd0abe0ff82f9025908de11b81a0854b0dd414642378ba208da11ec57f0af2160c130812c846f30fc2ce8d1083df06840b7c16f03de08f411b8c16818b0314699424f97ea31ac2098c6c83ab0754610421f8862001a0dbc475000d066e18c82a48227402400240ef822603ba0b3c167051e03be40880048087010c19340e983ea0b6a029c13106ea1c3c1658b7480870cec192402b8906001a014c19b036d0066182805280130dac0d040058032002401488a9114e00146ac87a51c36270444c821f01d200aa004c0290086076c0044043805600a44538043049e0c8c06688a301de229432b80571d1e2262077c47511423c0c3d4879f0f4a05c427381530d4200a421984551372397c44c80ef00ae04ec33986510f5e0aba1a7c13b005909a61ce8198801b0034134427d801a09f212fc00d04bd04ce006813283a300340e84049801a0122052c00d0149079e00681e68697003432a4347801a27ea199c00d13f10cc60068502865f0034455432d801a21f2191c00d13290a2e006828a86430034757431d801a394218dc00d15a9076e00681da85ff003441c41d9801a076217bc00d06f90bd6006896c85df00344a442e9801a259a173c00d11890b96006883a85c7003441b42db801a1b3a169c00d11f9065e0cb81a0857707ac0f482b586120682002c00d000a227211fc2170ca5000624680010dfd021e0438006846b11cc003420b9ef20682101c61306c907ee10581a083630a8c0d0407789e214ec20b81a0808701dc1cf804280ef00340d08077000e25240d881b38a66174485141b1801a010c1c281e6834f00341e34077800e010c03b81918ba2068203bc00d070a079c2728235073e15643d4877d0116027475481a11d5601dc44e81b1118903563d590a6813b00344b44043866e) (ReplayFast.packedGroup 6 0x3bc13b8045007a0fb450982430396334a029c053000e002c2e081eb051e33840418e2705aa09841a94053807a0054029828f010600d452b824317fa0e246024053801603bc00a826b04ee18d41cf8b6506e100f60058635197d006e1788006802b002c00a862d0259005600581bb0016170400a8a8506dd00561b7821903d6096c148809f051e00ec14d8217001617040f5801b0b3e095413185d9002a0d2200dc061067208940be808f002b0df41c080148017002c03d8077190a0d1402f805704f2006c11d8abb157205da00dc07b068a017c0058077190a09e46558c8f03d6020c0298227007a0e242e18c77000e0a74181801b059e066203bc22f0446323a01ec11d02fa0c3401e405780ae01ec02981c3000e0e1c03b405780f60d1402f8227067217142e18053051e070c02b800680f701ec048826d0105024603d809104d6020a048c09b00be024403d806b0872070c0038077070e164204dc0910016017c04d816700d5026e0228f5f0145024602f800b00f602e404d8439016e024205cc09b0872024401f82770b522da45d482e104de09b405c822f189e32ac6628097071a084205ccc971892324c31f8119012e0e34163874d0e8a1bb43ad8f7105460e9203dc00b00be0c2c01a809b087200fc0488b6900f5024664f822f19e101ee02f830b001601ec03580b70672070c04840b79ee608bc3548c9c80f7017c185800b008a08242b9807b016e026e04d8247144502de2ba85730525026e64d822d181101ee005805f00f6089c1378307033101ee0be8dd48017017c65b800b0c5632541148c87087200fc65e807b06162da40d5407b80be32dc005862b192a08a46438439197a01ec136805f001618ac65b8c950452321c21c81ae80f732bc6519001035609dc2d48c4b1752025c1088c728017017c005809b006b0ce4185810a801701ec65b805f068a002c6398c87060600d402e8ac5158e2a143a0857b1976026c05b82df023e37b40c282a6816f321c1c281c319461d546ee825080f7017c03d834502fa0a9c02f807b00170ce4657800b00a502d60d2800680f701ec19c809b995e32cc005c1a5001501ee5d48573062e1cac0348a8505ee26b40bf821e80bf322c05b807b196e32c41248bff007e017c02e80b504ee2da462582e104da328c04b809b0e8232ec2f082530e721bb47b880c918e5026e6518097007e0ca404d83ed174632bc8008c7305821b947b8409b93ae32c203dc09b191601ec1228243181200fc5b482e104ee313c13680b91955032618880828173372c66e407b9916026c13b80b719a2313403d805f04da02e446f82aa8173329c04b873d0e7e1cc437387bd1ee20e14041851918e902de05b89f519a208bc64c40b7996e053c658405f9916017401f8089011a0c9c02f80b7013600fc04183ed0c5e421205bcc8b007e0174044808d064e017c658808307da275a02fcc8b04da026c65b803f00ba32cc02f815702a20a3c162405f8316070c003851900bd02d604d8cb701671744015409b991602cc04d8245045e01ec64c80b5016e0a541488c5b11be078c65340b799aa04141de85db189a413408b8cce816b322c04d824500f600fc1178c9900ba2b3456780c90112023419380b50ae615ec6f6815702a20c04035801b058902d6059809b048a322c03d822f1932017401f8089011a0c9c110815703162e8c0e5409b8166322c0648cd10782090c1158c091936017401f809b044202d4044808d02ae0c9c0c58ba319e20bec0cc82f1062204c40038cc5004a0e3412c8caa816b00fc66883c1016a0a4466e808300d632ac1c48343068202ec0a18006816b02d4677409b807e170c677809b016b03f408283bd18be313c82680b719cd026e2e1857b0ae6017456c8adb011202341bb8ded02ae0544519830100d6026c14e40b399a6091467640a39426091c7b98cf081070bcc03ec391000d01de147800700ee331402f8cc280ef01f403b81a080fb16dc20881ba80ef32bc60080ef047209ac644405f85e60a141c38caf05e60684123823b048a30046448cc1087209b466486a9198d015e1c2839f05de0cbc1d986c51fde0b4a029ccdd191a08ec6594015867e0ce419e851b15a6005420f852315920e54005401590c62b2c005c387000f001c0058961002a1efc0d040078016258400a8d590f4a05c41d4895d036e256c21985310f4e058c01581df0166001c4a382b100ae014c6658e21140e189c0c980cd1e6a16c422e89630d62116202bc2b10016258400a8d590f4a0ea44ae81630056077c0db895b0166001c4a381ad11f60c746658ad1032618bc25886a719bd014e47d800b0166258400a8163096d002e005836700ee0052005c00b12c600540b180a3016500a6277879f1c923e1c6f084368017072400a8163016600a447d82c3001500a605981b1002a0db43638e070cce251c066814d0f120d9a010c05d01190056461801512c211bc4ae802112c61b1c0148e071d6a251c47d850706cd0086010801506ce2582010c01512c2015c4ae84030042014c02f4021918600544b081c50042017e23c895a8043230c00a89610166015c4ae802900420ac465f903300be257a029c8c300a6251c357802911f60cc484540578166230c02989470052015c09488fa80af038446180151c462582029c0b3118600544b0805311f6)) (q (ReplayFast.packedGroup 6 0xdfa017c02f076a0be4024402f806e00bc00781db0002012c02383f707260ac407082830c5e04d201bc0410095003e000800f089a0dfc0dd805a801f014c000800f008e0104026400f80a6003c01f802f000200dc5b880550062016e31d81a10ba233ca02ac3fd0b5608940eb83ab091a2dc401b81ed07c60ac41dc8283015603e408282b5067207e402a84f5075a3d8c523815d004901561a3805b1e061e9c3c1806300aa052c46040639202240c298844280b70bd4169814b05cd014e007800100a6011c0ca4053806e04b40338109089a07da026c1bb05620d82007c00f006e000402580bb07ad012e01b8048807f012c01b803f00930ac4018c00106fe00c201fc03f0212005201fc04b006e000405140378b4e00fa01ac32d05a500c6141812d008e014a017c3e30392068403a82b108de11e427585d108361dec6c487830fba00bc018836b05461a2c3548a4280630ba404e84070a7210cc3388669088100be0d082b11c0e184c1b28007073e1d1c177401985220ad2000c0010e55000e17a840705de14cc3e880b4800300045d88003005e099c0188019209a04ec01b8186803300045d880030062006401782670b5e01341fe8373006a0da409d8153031a00de18580c8806b000482640318c7600ba00cc001003100be0008019000600bc0f480010b5e01341fe8bb10276054c1b9904d031a0c2c0cd81a90a2e239a017c015000216bc02683fd03b600aa016c2f505de139c66d8f02800b0c2c0cd8063000d000e0008003000a077c00cc5af009a0ff41b34005834209f40008003009a001401382730172336467a8f5f006900165d885af009a0ff41b9853b01be1592001c031000311e41de8001000a001c00182670342077c13e80830616295a001c0b70003000c1cd84490b5e01341d884a50ca211e40018005077a06842d7804d0ba213ac05f804f0002023402d866d0d121f7c718904103cd000e00c81a1077616bc02680bf005e00b411a83b100ea025c001836b009100be00c85af009a04ec05e4019809a16bc05f83bd00320ec40db40198276025c0c3818d02a6076a002c03704ce399401b8267005e19cc2d7804d017e001400c804f000207a40d180250132055423c81db033e0e641858313062212940c683b1010102f61d88234806f00bc33982fd006e026405e825d00d502662d7804d017e07a40128155013202041d880971cfd02660c48ba9031d00de23c80050032013c00081db033e112421a402f800a0ac40d08479004f077c005400581820064027804d0b5e00040f480050892111c1dd8027076214ac0cf8201006e076401740979ebe2ea471c4037809a16bc05f8155094a04ec18c818c804f0684086810f001500660db8515009a16bc1d881a100320bf423c83bd00ea009c18c8ba3093a000c13e835d06d600b41774027894a02e41ea40198b5e01341d881e903a61a84000851508f20ef40d0804f00f2023427a8155094a0b6c02d85bd087217446a1868104bd000e001863b1875000e06b801903de30cc0d08027000630941518c3b0c4e30dc61a86a918722e8c5fb85db0b6630ec16d884b0d5e30b430382ed0f961d741d28387185d009e0718c3a803318bc61d4003987618d40738beb006e000c37786df0032308c013826d186a30ec619858d1332189c61b40378032308c013826d01ce10ec10980318b5e013407a40278562039c141862d03dd006601380190c4a07bc0188c39006e09dc1f840378032009c31281ef17d600c461c8c25006e025c5fb83071b9630ba04bc31100fb19640cc4037849a01f2018c019004e18940f78031186a169401385e30032189413b8ba317d62fdc04b8f710dca1cc418a82950b862fcc07580e51f7500c600c824d0bda04b41a6831300f9006600c8c35049a0424033803117460f6a018c019186a04045f9809902122fac5fb88eb1ee1006601385e304ea09cc5f58c15012e00c405786e91b2e006461c85a501fa30cc7778755006e170c07740fd8c4630ea013cc370562039c1268beb04f201ac04b85a9093e1ce437680af0006009c019843b186203d61fe802a80fb30b41c6807c81df3054170830502ca05ac3248c3881cf041c60140e5871a30b2071c5631805035e31a8c3a81a300cc3af40cf872618d410f40c980fa0c3c1c483871a4102fe19384f5076102e631d80b783be0052056c04503ed02060428080814703d4141409f817e04aa04dc0ad000d024619b800681030204012401f8ae615d40324013803e004c0fb813c811f070c003408982a60c9c0168865010a039203dc1531be60c9c03d8ebf031204dc0fb8a0301dd01ee04282d680ef076c00a406194060a6a02fc2a7019d01764f480e2807f112c1fe403d856200560d0800b8016005401e800b0c4a18b431a806b041e303a01ec00b007e00f431a8c0e807b002c00ac015007a18d4650403d845a00f202bc62d0376072415b8053813e07da01fc03f002a166c31a800a807f00fc0058635002a13ea01fc03f00163d7c640863519ea00d63548cf6802b002c2e080150b4600d454d803f00ba3efc02983750bb2022401540538016005401a805700a6020a02bcfbf0b8200fc54d81eb04d6320412c823f0531014e7df85c1153607ac16682cb05b100d602b801500a603bc13580350105015e00a805301de09ac041801500a6) (ReplayFast.packedGroup 6 0x5404580170d8e000415886130a52067436284c509aa19e433e800f021e07dc01d80ce801b024400a80010562004c00b86c70636003409b8256801b003c00080170d8e022c0dc831b004206fc00f80dd019a003400a806d00020ac400981a1073e027417482f51e4600643d287b1010202243a881710dee048c12f82ef005a3bcc07882bf0cea12ec1178334801b005404580170d8e000415880130c260e4c06784d505d600343624021802a0e4c193401f802a037400b86c700020ac4009801f055e07fc01080f303ee0a3c0c1801101f1008600a857500020ac4009801f055e07fc08181f7051e03dc00881050b3e040200bc01500020ac40098097002e024c76082650cce136429481f301ba06e417c801f03fe08cc07981f70b3e004401740178c262d0c04b801701ae0e7c78182ef1f160b4a00bc46f002e14ec1908023001e08740f94017802e184c0e34017802a11bc138861313260ac42a58001058613dc1b3855b004607cc00b80250042032c13681ff021e08cc0d086630b7a01d40b983d4804b005412c81f30c262d0c00082b10026099417c801f0466277c0fb4021802a041402b8196802f0054237809704e20004161855b0562008c34f81f30c26264c5a180130a960abc0f2866303ea005c09680b90c5a407c2e38104802f005400082b1002611bc16184f70ab6008c34f81f3055e07d41b381fd034201d42e88021002e02341ea862d187d008600a861313260ac42a5800100ba07dc19180210269008e00a827100020ac400986130d7a19f41308023025a01fc0358045014207da011c015012e09c430986bd0cfa0004158801304c208cc4c9854b014e096c12c852b00e203bc051859f0b46089200cc2051231000601e80190046000404382ee80030004072801b00323c0c3d4879f01ca000404d8fe509ce1f840d080b30d2100660e4801880470394000801a803303940118907004a254c00c80010052026c4c640298d5e143416d815a804b008c0ec89070032000415880e500ce0dd416d815b001234aa011c0d300020154011805901f5008e4c6801901a6000407e88cf0746066434b8953075e017a00cc01903820bd200cc2d305ea00642038697039e0b9c00080e50036069c1778f19163200a443c4019810a0006085810d00020ac40e4810701fe008c01982828003043407f8051020e006414582b100d60004015824f0c7a0d7c148804703aa0aa47ed81a08033006408680ff00a208ca00cc6c700320e7c00a802b05d20bd429c83a113b20664424865f004901460008032804b00040d0802b0ad61284173401985620434072810b057600942dd82af03fe0062012c0d9021a0ac408582bb01ca02bc083806501ca04341588107034201ac12c85790576007c1dc863d02d2027c00780e9042a00941cf8015022a0ac401582e905c60b9417a809d0a7213942ac840308661e943d387a91b2605c43c1877d1e0a031402885a1043635941778f5105a5014621f8095082a01442c3806f0da9031601582b1018a110422282ab1b760342057c00f006700542f6802b05620ee40e4862f049e0e7c06b82e9013a13942ac853308661e9c3c18441088a00cc04a80af0dda1d0c15586411485036600a80cd01b6036434c802b073e0ba416980e7013a14e42a284331bfa2462087c13d00c9042e0158107021504060bd83750201042e07282b1027a007c2ec85c10c1e0ac407f829e81cb06640858041000e03940ec80eb002a1e6c0f0884905ce08c416940e5816a038c32680e4821701040e780ed02130054003819905d2101c17a853109ce15543d4879f02920682041c21b01062ee2072c0d901ca02d2082c1fb03020ad2080d089064900560d082b1002900d61c28034805f0e1401740078406001a07ec2c9000d03e61c2827e81eb0a2400340ef870a0482075c13f000d039e1c2813281cb1bec00340e386b6001a06bc38503cd03561c2832e81930e1415c40c38e66001a060d061000d02fe2b38006817b37d400340bb84f6001a05cc385172d02c67208006815736c400340a3870a046a04cc32b000d025e7ce8006810b37ac0034083952e001a03ccfff000d019e753800680c7074c003405b8d46001a02cc6a1000d01560cf800680a70b44003404985aa001a00ac3bd002a11e423481b70ba201d402482a3185618d4613404d9a6e1aa469c4015836e013414381c3000e005403680c3077a01e401080530b9601b42348479073e0122029c007002a113c00781fb051a0e7c1a88375043a21e442482ef09d6174429b85f50cea0bd4199846701390136026801501860ef413581b700420a5a026c01501860ef402c808d036d005615880148097021405b4015802a11e400783bd03b611a40db82fd13360d6c0038191073e0514024c09d05ea035482040479a6a34c462b80b11855010e6988c2b082634d2020c3a1033100fe06e8259053900de1cb8006801f008c007836680633854003402f844a010c32582dc80470684000800f073a0e6c01783090c76008a017c2b1001e0e741cd8001006e00bc0138001001e0e6c017837b071e0e74018803f008e21dc0b7841f06fe03e40fb8b65002e05d4527403f86c60652018c02f0c5e00c201bc1dd16e62bc41208a14805f00ac007c001001e00bc0838111021a0a0c0dd862f046d00be000802f0562))) (q (q (ReplayFast.packedGroup 5 0x2d4047804900360e9c0044017808200540038005001a0274005800f0002004430081df07260ac417f808910ca04dc030400b802a001c00284070ce2003c0e282e70ab6157c1b382e9001606843b884171091003e00a8005001a0274003840705d2003c0188a071c421a6c0668193002e0d9c48c878b0b720e84424819901be40ca00bc015000a0bfc00782d702be0ac4006800105ea0e4c0258017057a01ec19381891092066409287d2802f000415880b6801f003c00a800505d2003404e800105a6004e1b38e010f1a1df4063400d88de000400681df000a0b9c1d4800705b61e8a007c2b100ee0002006c01507520014174846f05ea41043d38d790f4a386c003840705fe00044008efd1092003c00681db03a200d47408108801b030c070800d01a9004600a8457014900360648edf0a2e3d82005c00506760b9a002c39f0562000400281a10546002c006800103420a8c05a80190022014c0764011802a023c00d82f9016a151c00082b10026004413085bb00720b0c2e2808300d213dc00b84da8037148429180368033023c158812d0156158c026401789ee151c15884cd09b2055c0b98161055e00e40078d9906ce158c0214011802a023c00082b10026015407a85210022057c0ac81b5017e0a7415785ba802300542a380010562004c0df80dd0012157c1d3400d802a0ac4005808f0002004c0ed81df0a9a0304061815301ea033406e89850a42016c00483a70de60c9a004c015025a02b403540058012139c00290110fbd001600a84e70002153c00380110ca200142e586910cda12f425c8fe50ce2214c4c08f230f4a1ea46c9877d0562005c7078909001a08f432c8199034210640138383071602a416681cc801b001c4298017000209a40fe82ad03be0b5a002c011001a00141cf80178cb2006c0cc4005802a0044273854f000e0ac400b801914b205b416d83a30cae34ac0cc8951011e001200cc1b10001005e00081b1002a001c4aa82b109ce153c00c80d5011e0b6c55686571a560664002898a801b004400b800c8033005400383c30ed21aec7188f231301003632880010a9e001c158865903320e7c16d800d03be332a006c2b1000201dc00a80010562023c13c800d055e013c00980f502a602c405d852100c60414034887f06f1005e328854f00fa0ac400081a1004e002c1ba816f02f2075a008c4e7000e3e1c793868d0cda3f941d18199002a001c4c080011e461ea43be87a51b26214c2a782b1003606847078e59004e242404481370559003600a801d002207da003c0010562005c3638077001a0104003400d802e1b1c00082b1003200340a980b68033) (ReplayFast.packedGroup 3 0x54001836700020014174800d013a004405e82e700e601e40668779109240cc06f80ea8023000c002801105ce071401e4011800e0014203800b05de3af43f88e4900060d9c7ef80008007005400282e9000e101c00582ef05ea14c43e88015000e001420382e9001a027400582ef05ea003c30082b10cee10cc79187a50ea205c4001808f01320afc14e820d019a117425d825f0669003e00a8007000a101c00582ef0cee0ba4006809d0866029434b8d8d06cd002e00a8005001a02741748001001e002c169801303b5002e00a8007000a003404e800b001e000400886010726077c193815f0a9a0ac417f803f002e)) (q (ReplayFast.packedGroup 1 0x27400582ef00061a5c1b3800905a638bc70b40098006151c0078601000a000415882ff0022004c2af80e3011e00fc290805b00120a740da83a68027) (ReplayFast.packedGroup 0 0xa8001000e00141748407001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27502 : (runProg 6 (evenMask 217) (s27502,get4 s27502 0) p27502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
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
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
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
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h60 h62 h64 h78 h84 h87 h95 h104 h120 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s27502 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3992 u22 22),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z928,Z5956,Z928,Z928⟩,⟨Z1782,(R Z6768 u16 16),Z1782,Z1782⟩,Z2787⟩,⟨⟨Z176,Z4552,Z176,Z176⟩,⟨(R Z1146 u94 94),Z6132,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u104 Z2093 104),Z7246,(R u104 Z2093 104),(R u104 Z2093 104)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u104 Z389 104),(R (R Z5065 u14 14) u78 78),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1323,Z6322,Z1323,Z1323⟩,⟨(R u45 Z2301 45),Z7424,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3420⟩,⟨⟨Z608,(R (R Z5171 u14 14) u78 78),Z608,Z608⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z6492 u64 64),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u113 Z2516 113),Z3671⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4130 u14 14) u22 22) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z986 u84 84),Z5992,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1873,(R Z6805 u64 64),Z1873,Z1873⟩,(R u120 (R u104 Z2869 104) 120)⟩,⟨⟨(R u65 Z227 65),(R (R Z4760 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1201,Z6190,Z1201,Z1201⟩,⟨Z2202,(R (R Z7319 u16 16) u64 64),Z2202,Z2202⟩,(R u109 Z3147 109)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5089 u14 14) u22 22) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1355 u94 94),Z6360,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2323 109),(R Z7587 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3493⟩,⟨⟨(R u109 Z663 109),Z5253,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u62 (R u30 Z1526 30) 62),Z6554,(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,(R u113 Z2551 113),Z3737⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4156 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,(R Z6040 u16 16),Z1005,Z1005⟩,⟨(R Z1964 u40 40),(R Z6880 u64 64),(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R u49 Z2908 49)⟩,⟨⟨Z289,(R (R Z4909 u14 14) u78 78),Z289,Z289⟩,⟨Z1275,(R Z6242 u16 16),Z1275,Z1275⟩,⟨(R u107 Z2226 107),(R Z7343 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3261 u95 95)⟩,⟨⟨(R Z507 u78 78),(R (R Z5121 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1400,Z6402,Z1400,Z1400⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7761,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3547⟩,⟨⟨Z808,(R Z5368 u84 84),Z808,Z808⟩,⟨(R u30 Z1636 30),Z6638,(R u30 Z1636 30),(R u30 Z1636 30)⟩,(R u113 Z2605 113),Z3811⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4268 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1082 87),Z6084,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z2021 u40 40),(R Z7064 u16 16),(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z2992⟩,⟨⟨(R u87 Z346 87),(R Z4954 u22 22),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1307,(R Z6282 u16 16),Z1307,Z1307⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7374 u16 16) u95 95),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3339⟩,⟨⟨(R u107 Z558 107),(R (R Z5143 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1425,(R Z6446 u64 64),Z1425,Z1425⟩,Z2480,Z3602⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5498 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6710 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2694 49),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4052 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z933 u84 84),Z5970,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u107 Z1830 107),(R Z6774 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u120 Z2815 120)⟩,⟨⟨(R Z188 u84 84),Z4592,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u87 Z1180 87),Z6154,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7296 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u104 Z395 104),(R (R Z5072 u14 14) u78 78),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1327,Z6334,Z1327,Z1327⟩,⟨(R u45 Z2309 45),Z7434,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3436⟩,⟨⟨Z613,(R (R Z5178 u14 14) u78 78),Z613,Z613⟩,⟨(R u30 Z1468 30),Z6506,(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u113 Z2521 113),Z3680⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4141 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z993,Z6010,Z993,Z993⟩,⟨Z1879,Z6825,Z1879,Z1879⟩,(R u120 (R u104 Z2876 104) 120)⟩,⟨⟨Z244,(R (R Z4767 u14 14) u78 78),Z244,Z244⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),Z6206,(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,⟨Z2206,(R (R Z7324 u16 16) u95 95),Z2206,Z2206⟩,(R u62 (R u30 Z3176 30) 62)⟩,⟨⟨(R Z480 u14 14),(R (R (R Z5093 u14 14) u22 22) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1360,(R Z6372 u95 95),Z1360,Z1360⟩,⟨(R u109 Z2327 109),Z7647,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3500⟩,⟨⟨(R Z746 u16 16),Z5276,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1575,Z6564,Z1575,Z1575⟩,(R u113 Z2555 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4166 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1009,Z6050,Z1009,Z1009⟩,⟨(R u104 Z1980 104),(R Z6918 u16 16),(R u104 Z1980 104),(R u104 Z1980 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z296,(R (R Z4913 u14 14) u78 78),Z296,Z296⟩,⟨Z1281,(R Z6250 u16 16),Z1281,Z1281⟩,⟨(R u107 Z2232 107),(R Z7351 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u120 Z3299 120)⟩,⟨⟨(R u43 Z516 43),(R (R Z5128 u14 14) u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1409 u95 95),Z6412,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7832 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3557⟩,⟨⟨Z812,(R Z5381 u84 84),Z812,Z812⟩,⟨Z1670,(R Z6650 u64 64),Z1670,Z1670⟩,Z2626,Z3818⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4312 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1124,Z6096,Z1124,Z1124⟩,⟨(R u120 (R u104 Z2078 104) 120),Z7135,(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,(R Z2996 u124 124)⟩,⟨⟨Z356,Z4986,Z356,Z356⟩,⟨Z1311,Z6294,Z1311,Z1311⟩,⟨(R u43 Z2249 43),(R Z7381 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3375⟩,⟨⟨(R Z586 u16 16),(R (R Z5150 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1430,Z6456,Z1430,Z1430⟩,(R u49 Z2491 49),Z3618⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5593,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1754,Z6719,Z1754,Z1754⟩,(R u113 Z2726 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4076,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z958 u23 23),Z5978,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1841,Z6779,Z1841,Z1841⟩,(R u120 Z2821 120)⟩,⟨⟨(R Z192 u84 84),(R (R Z4751 u14 14) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u87 Z1187 87),Z6174,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7306 u16 16) u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u104 Z399 104),(R (R (R Z5077 u14 14) u78 78) u84 84),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1341,Z6344,Z1341,Z1341⟩,⟨(R u109 Z2313 109),(R Z7482 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3462⟩,⟨⟨Z617,(R Z5197 u84 84),Z617,Z617⟩,⟨(R (R Z1513 u94 94) u95 95),Z6526,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,(R u49 Z2526 49),Z3688⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4145 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z997,Z6022,Z997,Z997⟩,⟨Z1887,Z6841,Z1887,Z1887⟩,(R u120 Z2881 120)⟩,⟨⟨(R Z269 u14 14),(R Z4798 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u120 (R u87 Z1231 87) 120),Z6220,(R u120 (R u87 Z1231 87) 120),(R u120 (R u87 Z1231 87) 120)⟩,⟨(R u43 Z2216 43),(R Z7333 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3226⟩,⟨⟨Z488,(R (R (R Z5097 u14 14) u22 22) u78 78),Z488,Z488⟩,⟨Z1371,Z6384,Z1371,Z1371⟩,⟨(R u45 Z2331 45),(R Z7672 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3517⟩,⟨⟨Z750,(R Z5352 u84 84),Z750,Z750⟩,⟨Z1582,(R Z6612 u95 95),Z1582,Z1582⟩,Z2575,Z3764⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4172 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1064 u22 22) u23 23),Z6058,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u104 Z1985 104),Z6947,(R u104 Z1985 104),(R u104 Z1985 104)⟩,Z2946⟩,⟨⟨Z328,(R (R Z4920 u14 14) u78 78),Z328,Z328⟩,⟨Z1287,(R (R Z6261 u16 16) u95 95),Z1287,Z1287⟩,⟨(R u107 Z2236 107),(R Z7357 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3317⟩,⟨⟨(R u107 Z542 107),(R (R Z5132 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1413,Z6424,Z1413,Z1413⟩,(R (R Z2456 u40 40) u64 64),Z3572⟩,⟨⟨Z822,(R Z5432 u22 22),Z822,Z822⟩,⟨(R (R Z1674 u94 94) u95 95),Z6684,(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,(R u60 Z2648 60),Z3840⟩⟩,⟨⟨⟨Z158,Z4422,Z158,Z158⟩,⟨Z1133,Z6112,Z1133,Z1133⟩,⟨(R u120 (R u104 Z2085 104) 120),(R Z7174 u16 16),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z5042,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1315,Z6302,Z1315,Z1315⟩,⟨(R u107 Z2269 107),(R Z7390 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3392⟩,⟨⟨(R Z591 u16 16),(R (R Z5157 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1434,Z6468,Z1434,Z1434⟩,(R u49 Z2505 49),Z3633⟩,⟨⟨Z883,Z5662,Z883,Z883⟩,⟨Z1771,(R Z6732 u16 16),Z1771,Z1771⟩,(R (R Z2757 u22 22) u56 56),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4125 u14 14) u78 78) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z979 87),Z5986,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1862 u40 40),(R Z6792 u64 64),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R u87 Z2831 87)⟩,⟨⟨(R u1 Z206 1),(R (R Z4756 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u87 Z1196 87) u95 95),Z6182,(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z2176,(R Z7310 u16 16),Z2176,Z2176⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1348,Z6352,Z1348,Z1348⟩,⟨(R u109 Z2319 109),(R Z7511 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3467⟩,⟨⟨(R u45 Z634 45),(R Z5207 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1517 u94 94),Z6542,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2531 49),Z3716⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4150 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1001,Z6032,Z1001,Z1001⟩,⟨Z1939,Z6846,Z1939,Z1939⟩,(R u120 (R u104 Z2885 104) 120)⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R (R Z4904 u14 14) u78 78),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1241,(R Z6234 u16 16),Z1241,Z1241⟩,⟨(R u43 Z2222 43),(R Z7339 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3238⟩,⟨⟨Z500,(R (R Z5117 u14 14) u78 78),Z500,Z500⟩,⟨Z1388,Z6394,Z1388,Z1388⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7687 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3524⟩,⟨⟨(R Z773 u95 95),(R Z5362 u84 84),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1591,(R Z6624 u95 95),Z1591,Z1591⟩,(R u49 Z2588 49),Z3794⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4192 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1071 87),(R Z6072 u95 95),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2008,(R Z7056 u16 16),Z2008,Z2008⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨(R u87 Z334 87),(R Z4941 u84 84),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1302,(R Z6274 u16 16),Z1302,Z1302⟩,⟨(R u107 Z2240 107),(R (R Z7361 u16 16) u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3323⟩,⟨⟨(R u107 Z551 107),(R (R Z5139 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 Z1420 60),Z6436,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3585⟩,⟨⟨(R Z826 u78 78),(R Z5463 u22 22),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6696,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R Z2678 u84 84) u124 124),Z3860⟩⟩,⟨⟨⟨Z164,Z4480,Z164,Z164⟩,⟨(R Z1142 u94 94),Z6120,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u120 (R u104 Z2089 104) 120),Z7191,(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u104 Z383 104),(R (R Z5061 u14 14) u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u30 Z1319 30),Z6310,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u107 Z2277 107),Z7399,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3412⟩,⟨⟨Z602,(R (R Z5164 u14 14) u78 78),Z602,Z602⟩,⟨Z1451,Z6480,Z1451,Z1451⟩,(R u113 Z2511 113),Z3652⟩,⟨⟨Z907,Z5716,Z907,Z907⟩,⟨Z1778,(R Z6764 u16 16),Z1778,Z1778⟩,(R u120 Z2772 120),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4004,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z930 u84 84),Z5957,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u43 Z1789 43),(R Z6769 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2801⟩,⟨⟨Z178,Z4568,Z178,Z178⟩,⟨(R Z1147 u94 94),(R Z6138 u95 95),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u120 (R u104 Z2094 104) 120),Z7255,(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,(R Z3047 u124 124)⟩,⟨⟨Z390,(R (R Z5066 u14 14) u78 78),Z390,Z390⟩,⟨(R u30 Z1324 30),Z6324,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u45 Z2306 45),Z7429,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3432⟩,⟨⟨Z610,(R (R Z5172 u14 14) u78 78),Z610,Z610⟩,⟨(R (R Z1465 u84 84) u124 124),Z6494,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u113 Z2517 113),Z3672⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4132 u14 14) u22 22) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,(R Z5998 u95 95),Z990,Z990⟩,⟨(R u104 Z1874 104),Z6808,(R u104 Z1874 104),(R u104 Z1874 104)⟩,(R u120 Z2871 120)⟩,⟨⟨(R u65 Z231 65),(R (R Z4761 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1218,Z6194,Z1218,Z1218⟩,⟨Z2203,(R Z7320 u16 16),Z2203,Z2203⟩,(R u109 Z3150 109)⟩,⟨⟨Z455,(R (R (R Z5090 u14 14) u22 22) u78 78),Z455,Z455⟩,⟨(R Z1356 u94 94),Z6362,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2324 109),Z7595,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3495⟩,⟨⟨(R u109 Z664 109),Z5257,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u62 (R u30 Z1532 30) 62),Z6556,(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,(R u113 Z2552 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4160 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1006,Z6044,Z1006,Z1006⟩,⟨(R Z1965 u40 40),(R Z6883 u64 64),(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z2916⟩,⟨⟨Z292,(R (R Z4910 u14 14) u78 78),Z292,Z292⟩,⟨Z1276,(R Z6244 u16 16),Z1276,Z1276⟩,⟨(R u107 Z2227 107),(R (R Z7345 u16 16) u95 95),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3262 u95 95)⟩,⟨⟨Z509,(R (R Z5122 u14 14) u78 78),Z509,Z509⟩,⟨Z1401,Z6404,Z1401,Z1401⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7762 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3550⟩,⟨⟨Z809,(R Z5372 u84 84),Z809,Z809⟩,⟨(R (R Z1650 u16 16) u64 64),Z6640,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2614 113),Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4272 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1083 87),Z6086,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u104 Z2032 104),(R Z7066 u16 16),(R u104 Z2032 104),(R u104 Z2032 104)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z348,(R Z4960 u22 22),Z348,Z348⟩,⟨(R u30 Z1308 30),(R Z6286 u16 16),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u43 Z2246 43),(R (R Z7375 u16 16) u95 95),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3357⟩,⟨⟨Z565,(R (R Z5147 u14 14) u78 78),Z565,Z565⟩,⟨(R u60 Z1426 60),Z6450,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u104 Z2481 104),Z3603⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5502 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1731,(R Z6712 u64 64),Z1731,Z1731⟩,(R u113 Z2708 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4056,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z934,Z5972,Z934,Z934⟩,⟨Z1833,(R Z6775 u16 16),Z1833,Z1833⟩,(R u120 (R u87 Z2817 87) 120)⟩,⟨⟨Z189,Z4692,Z189,Z189⟩,⟨(R u87 Z1181 87),Z6158,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7297 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z396,(R (R (R (R Z5073 u14 14) u22 22) u78 78) u84 84),Z396,Z396⟩,⟨Z1335,Z6336,Z1335,Z1335⟩,⟨(R u45 Z2310 45),Z7442,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3437⟩,⟨⟨Z614,(R (R Z5182 u14 14) u78 78),Z614,Z614⟩,⟨(R u30 Z1469 30),Z6514,(R u30 Z1469 30),(R u30 Z1469 30)⟩,Z2522,Z3682⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4142 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z994,Z6012,Z994,Z994⟩,⟨(R u104 Z1881 104),(R Z6828 u64 64),(R u104 Z1881 104),(R u104 Z1881 104)⟩,(R u120 Z2877 120)⟩,⟨⟨Z247,(R Z4768 u84 84),Z247,Z247⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),Z6214,(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,⟨(R u43 Z2212 43),(R Z7327 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u62 (R u30 Z3177 30) 62)⟩,⟨⟨(R Z482 u14 14),(R (R (R Z5094 u14 14) u22 22) u78 78),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1361,Z6374,Z1361,Z1361⟩,⟨(R u109 Z2328 109),(R Z7651 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3501⟩,⟨⟨(R Z747 u16 16),(R (R Z5317 u22 22) u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1576,(R Z6568 u64 64),Z1576,Z1576⟩,(R u113 Z2556 113),Z3761⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4167 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1013,Z6052,Z1013,Z1013⟩,⟨(R u104 Z1981 104),(R Z6920 u16 16),(R u104 Z1981 104),(R u104 Z1981 104)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z298 u78 78),(R (R Z4914 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1283,(R Z6252 u16 16),Z1283,Z1283⟩,⟨(R u107 Z2233 107),(R (R Z7352 u16 16) u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3300⟩,⟨⟨(R u43 Z519 43),(R (R Z5129 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1410,(R Z6418 u95 95),Z1410,Z1410⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7845 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3559⟩,⟨⟨Z813,(R Z5398 u84 84),Z813,Z813⟩,⟨Z1671,Z6674,Z1671,Z1671⟩,Z2628,Z3820⟩⟩,⟨⟨⟨Z139,(R Z4324 u22 22),Z139,Z139⟩,⟨Z1127,(R Z6100 u64 64),Z1127,Z1127⟩,⟨(R u120 (R u104 Z2081 104) 120),(R Z7157 u64 64),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z359,Z4991,Z359,Z359⟩,⟨(R u30 Z1312 30),Z6296,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7382 u16 16) u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3376⟩,⟨⟨(R Z588 u16 16),(R (R Z5151 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1431 60),(R Z6461 u95 95),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u49 Z2495 49),Z3619⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5600,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,Z6721,Z1755,Z1755⟩,Z2731,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4088,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z959 u23 23),Z5980,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1853,Z6781,Z1853,Z1853⟩,(R u120 (R u87 Z2822 87) 120)⟩,⟨⟨(R Z193 u84 84),(R (R (R Z4752 u14 14) u78 78) u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u87 Z1190 87),Z6176,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7307 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z400,(R (R (R Z5078 u14 14) u78 78) u84 84),Z400,Z400⟩,⟨Z1342,(R Z6346 u64 64),Z1342,Z1342⟩,⟨(R u109 Z2314 109),(R Z7488 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3463⟩,⟨⟨Z618,(R Z5198 u84 84),Z618,Z618⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z6529 u64 64),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,(R u49 Z2528 49),Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4146 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z998,Z6024,Z998,Z998⟩,⟨(R u45 Z1892 45),Z6843,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u120 (R u104 Z2882 104) 120)⟩,⟨⟨(R Z270 u22 22),(R Z4812 u22 22),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u87 Z1235 87),Z6222,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u43 Z2218 43),(R (R Z7335 u16 16) u95 95),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3229⟩,⟨⟨Z489,(R (R (R Z5101 u14 14) u22 22) u78 78),Z489,Z489⟩,⟨Z1383,Z6386,Z1383,Z1383⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7678,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3519⟩,⟨⟨Z752,(R Z5353 u84 84),Z752,Z752⟩,⟨Z1584,(R Z6616 u95 95),Z1584,Z1584⟩,(R u49 Z2576 49),Z3765⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4186 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z6060,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1988,Z6954,Z1988,Z1988⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨(R u87 Z329 87),(R Z4921 u84 84),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1292,(R (R Z6262 u16 16) u95 95),Z1292,Z1292⟩,⟨(R u107 Z2237 107),(R Z7358 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3318⟩,⟨⟨(R u107 Z545 107),(R (R Z5133 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 Z1417 60),Z6430,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R (R Z2457 u16 16) u40 40),Z3575⟩,⟨⟨Z823,(R Z5443 u22 22),Z823,Z823⟩,⟨(R (R Z1675 u94 94) u95 95),(R Z6686 u64 64),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,(R Z2651 u56 56),Z3854⟩⟩,⟨⟨⟨Z159,Z4424,Z159,Z159⟩,⟨Z1134,Z6114,Z1134,Z1134⟩,⟨(R u104 Z2086 104),(R Z7176 u16 16),(R u104 Z2086 104),(R u104 Z2086 104)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R (R Z5057 u14 14) u78 78) u84 84),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1316,Z6304,Z1316,Z1316⟩,⟨(R u107 Z2270 107),(R (R Z7391 u16 16) u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3394⟩,⟨⟨Z596,(R (R Z5158 u14 14) u78 78),Z596,Z596⟩,⟨Z1440,Z6474,Z1440,Z1440⟩,(R u113 Z2506 113),Z3635⟩,⟨⟨(R Z904 u22 22),Z5671,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1772,Z6738,Z1772,Z1772⟩,(R u120 Z2763 120),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z980 87),Z5988,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1863 u40 40),Z6794,(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R u87 Z2833 87)⟩,⟨⟨(R u65 Z221 65),(R (R Z4757 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1197 87),Z6184,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2178,(R Z7315 u16 16),Z2178,Z2178⟩,(R u45 Z3121 45)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1349,Z6354,Z1349,Z1349⟩,⟨(R u109 Z2320 109),Z7526,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3488⟩,⟨⟨(R u109 Z657 109),(R Z5214 u22 22),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1518 u95 95),Z6544,(R Z1518 u95 95),(R Z1518 u95 95)⟩,(R u49 Z2532 49),Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4151 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1002,Z6034,Z1002,Z1002⟩,⟨Z1943,(R Z6847 u64 64),Z1943,Z1943⟩,(R u120 (R u104 Z2886 104) 120)⟩,⟨⟨Z276,(R (R (R Z4905 u14 14) u78 78) u84 84),Z276,Z276⟩,⟨(R u120 Z1242 120),(R Z6236 u16 16),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u43 Z2223 43),(R Z7340 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3242⟩,⟨⟨Z501,(R (R Z5118 u14 14) u78 78),Z501,Z501⟩,⟨Z1390,Z6396,Z1390,Z1390⟩,⟨(R u109 Z2356 109),Z7695,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3525⟩,⟨⟨(R Z774 u95 95),(R Z5363 u84 84),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1625,(R (R Z6626 u64 64) u95 95),Z1625,Z1625⟩,(R u113 Z2602 113),Z3795⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4214,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1072 87),Z6074,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z2017 u40 40),(R Z7058 u16 16),(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u87 Z336 87),(R Z4942 u84 84),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1304,(R Z6276 u16 16),Z1304,Z1304⟩,⟨(R u107 Z2241 107),(R (R Z7370 u16 16) u95 95),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3324⟩,⟨⟨(R u107 Z554 107),(R (R Z5140 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1421,Z6438,Z1421,Z1421⟩,(R u104 Z2476 104),Z3598⟩,⟨⟨(R Z827 u78 78),(R Z5487 u22 22),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6698 u64 64),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2682 49),Z3861⟩⟩,⟨⟨⟨Z165,Z4516,Z165,Z165⟩,⟨(R Z1143 u94 94),Z6124,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u104 Z2090 104),Z7192,(R u104 Z2090 104),(R u104 Z2090 104)⟩,(R u107 Z3041 107)⟩,⟨⟨Z384,(R (R Z5062 u14 14) u78 78),Z384,Z384⟩,⟨(R u30 Z1320 30),Z6312,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R Z2294 u124 124),Z7401,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3415⟩,⟨⟨Z603,(R (R Z5165 u14 14) u78 78),Z603,Z603⟩,⟨(R (R Z1461 u84 84) u124 124),Z6484,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u113 Z2512 113),Z3653⟩,⟨⟨(R Z908 u22 22),Z5737,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1779,(R Z6765 u16 16),Z1779,Z1779⟩,(R u120 Z2773 120),(R (R Z3978 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4020,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z931 u84 84),Z5962,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u107 Z1818 107),(R (R Z6771 u16 16) u95 95),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2804⟩,⟨⟨Z182,Z4572,Z182,Z182⟩,⟨(R u87 Z1175 87),(R Z6140 u95 95),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u120 (R u104 Z2095 104) 120),(R Z7293 u16 16),(R u120 (R u104 Z2095 104) 120),(R u120 (R u104 Z2095 104) 120)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u104 Z392 104),(R (R Z5067 u14 14) u78 78),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u30 Z1325 30),Z6330,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u45 Z2307 45),Z7432,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3433⟩,⟨⟨Z611,(R (R Z5173 u14 14) u78 78),Z611,Z611⟩,⟨Z1466,(R Z6502 u95 95),Z1466,Z1466⟩,(R u113 Z2518 113),Z3674⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4138 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z991,(R Z6000 u95 95),Z991,Z991⟩,⟨(R u104 Z1875 104),Z6819,(R u104 Z1875 104),(R u104 Z1875 104)⟩,(R u120 (R u104 Z2872 104) 120)⟩,⟨⟨(R u65 Z232 65),(R (R Z4762 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z6202 u95 95),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2204,(R Z7321 u16 16),Z2204,Z2204⟩,(R u109 Z3151 109)⟩,⟨⟨Z459,(R (R (R Z5091 u14 14) u22 22) u78 78),Z459,Z459⟩,⟨(R Z1358 u94 94),Z6364,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2325 109),(R (R Z7611 u64 64) u95 95),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3496⟩,⟨⟨(R Z665 u78 78),Z5258,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 (R (R Z1540 u14 14) u22 22) 30),Z6558,(R u30 (R (R Z1540 u14 14) u22 22) 30),(R u30 (R (R Z1540 u14 14) u22 22) 30)⟩,(R u113 Z2553 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4164 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1007,Z6046,Z1007,Z1007⟩,⟨(R Z1967 u40 40),(R Z6885 u16 16),(R Z1967 u40 40),(R Z1967 u40 40)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z294 u78 78),(R (R Z4911 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1278,(R Z6246 u16 16),Z1278,Z1278⟩,⟨(R u107 Z2229 107),(R Z7348 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3263 u95 95)⟩,⟨⟨(R Z510 u78 78),(R (R Z5126 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1407 u95 95),Z6406,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7764,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3553⟩,⟨⟨Z810,(R Z5374 u84 84),Z810,Z810⟩,⟨Z1668,Z6646,Z1668,Z1668⟩,(R u113 Z2616 113),Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4280 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1093,Z6088,Z1093,Z1093⟩,⟨Z2048,(R (R Z7067 u16 16) u64 64),Z2048,Z2048⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z353,(R Z4961 u22 22),Z353,Z353⟩,⟨Z1309,(R Z6288 u16 16),Z1309,Z1309⟩,⟨(R u43 Z2247 43),(R (R (R Z7376 u16 16) u64 64) u95 95),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3372⟩,⟨⟨Z568,(R (R Z5148 u14 14) u78 78),Z568,Z568⟩,⟨(R u60 Z1428 60),Z6452,(R u60 Z1428 60),(R u60 Z1428 60)⟩,Z2484,Z3613⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5590,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1742,(R Z6715 u16 16),Z1742,Z1742⟩,(R u113 Z2714 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4060 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,Z5974,Z936,Z936⟩,⟨Z1837,(R Z6777 u16 16),Z1837,Z1837⟩,(R u120 Z2818 120)⟩,⟨⟨(R Z190 u84 84),(R (R Z4733 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u87 Z1184 87),Z6162,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7299 u16 16) u95 95),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u104 Z397 104),(R (R (R Z5075 u14 14) u78 78) u84 84),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1336,Z6340,Z1336,Z1336⟩,⟨(R u45 Z2311 45),Z7448,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3439⟩,⟨⟨Z615,(R (R Z5186 u14 14) u78 78),Z615,Z615⟩,⟨(R u30 Z1471 30),Z6518,(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u49 Z2523 49),Z3683⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4143 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z995,Z6014,Z995,Z995⟩,⟨(R u104 Z1882 104),Z6829,(R u104 Z1882 104),(R u104 Z1882 104)⟩,(R u120 (R u104 Z2878 104) 120)⟩,⟨⟨Z251,(R Z4787 u84 84),Z251,Z251⟩,⟨(R u87 Z1229 87),Z6216,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2213 43),(R (R Z7331 u16 16) u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨(R Z484 u14 14),(R (R (R Z5095 u14 14) u22 22) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1362,Z6376,Z1362,Z1362⟩,⟨Z2329,(R (R Z7666 u64 64) u95 95),Z2329,Z2329⟩,Z3506⟩,⟨⟨(R Z748 u16 16),(R Z5342 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1578,(R Z6604 u95 95),Z1578,Z1578⟩,(R u113 Z2557 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4168 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,Z6054,Z1042,Z1042⟩,⟨(R u104 Z1982 104),(R Z6922 u16 16),(R u104 Z1982 104),(R u104 Z1982 104)⟩,(R u113 Z2937 113)⟩,⟨⟨Z300,(R (R Z4915 u14 14) u78 78),Z300,Z300⟩,⟨Z1284,(R Z6254 u16 16),Z1284,Z1284⟩,⟨(R u107 Z2234 107),(R (R Z7354 u16 16) u95 95),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u120 Z3310 120)⟩,⟨⟨(R u43 Z522 43),(R (R Z5130 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1411 u95 95),(R Z6420 u95 95),(R Z1411 u95 95),(R Z1411 u95 95)⟩,(R u109 (R u107 Z2421 107) 109),Z3560⟩,⟨⟨Z820,(R Z5402 u84 84),Z820,Z820⟩,⟨(R (R Z1672 u94 94) u95 95),Z6676,(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,(R u60 Z2637 60),Z3823⟩⟩,⟨⟨⟨Z141,(R Z4336 u22 22),Z141,Z141⟩,⟨Z1128,Z6102,Z1128,Z1128⟩,⟨(R u104 Z2082 104),(R Z7166 u64 64),(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z2999⟩,⟨⟨Z365,Z4992,Z365,Z365⟩,⟨(R u30 Z1313 30),Z6298,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2251 43),(R Z7388 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3378⟩,⟨⟨Z589,(R (R Z5152 u14 14) u78 78),Z589,Z589⟩,⟨(R u60 Z1432 60),(R Z6464 u95 95),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u49 Z2496 49),Z3620⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5611,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,Z6726,Z1756,Z1756⟩,Z2734,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4096,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,Z5982,Z960,Z960⟩,⟨(R Z1859 u40 40),Z6783,(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R u120 (R u87 Z2823 87) 120)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4753 u14 14) u22 22) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1193 87),Z6178,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2155,(R Z7308 u16 16),Z2155,Z2155⟩,Z3105⟩,⟨⟨Z406,(R (R (R Z5079 u14 14) u78 78) u84 84),Z406,Z406⟩,⟨Z1343,(R Z6348 u64 64),Z1343,Z1343⟩,⟨(R u109 Z2316 109),Z7502,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3464⟩,⟨⟨(R u45 Z631 45),(R Z5201 u84 84),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z6538 u95 95),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,(R u49 Z2529 49),Z3708⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4148 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,(R Z6026 u64 64),Z999,Z999⟩,⟨(R u109 Z1924 109),Z6844,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 (R u104 Z2883 104) 120)⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4849,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u120 (R u87 Z1236 87) 120),Z6226,(R u120 (R u87 Z1236 87) 120),(R u120 (R u87 Z1236 87) 120)⟩,⟨(R u43 Z2219 43),(R Z7336 u16 16),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R Z3232 u64 64)⟩,⟨⟨Z495,(R (R Z5115 u14 14) u78 78),Z495,Z495⟩,⟨Z1384,Z6388,Z1384,Z1384⟩,⟨(R u45 Z2334 45),(R Z7681 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3521⟩,⟨⟨Z755,(R Z5356 u84 84),Z755,Z755⟩,⟨Z1585,(R Z6618 u95 95),Z1585,Z1585⟩,(R u49 Z2578 49),Z3769⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4187 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1068 u23 23),Z6062,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1994,Z6977,Z1994,Z1994⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨Z331,(R Z4939 u84 84),Z331,Z331⟩,⟨Z1293,(R (R Z6264 u16 16) u95 95),Z1293,Z1293⟩,⟨(R u107 Z2238 107),(R Z7359 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3321⟩,⟨⟨(R u107 Z547 107),(R (R Z5137 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1418,Z6432,Z1418,Z1418⟩,(R (R Z2458 u16 16) u64 64),Z3578⟩,⟨⟨(R Z824 u78 78),(R Z5453 u22 22),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1676 u95 95),(R Z6688 u64 64),(R Z1676 u95 95),(R Z1676 u95 95)⟩,(R u120 Z2660 120),Z3858⟩⟩,⟨⟨⟨Z160,Z4448,Z160,Z160⟩,⟨Z1137,Z6116,Z1137,Z1137⟩,⟨(R u120 (R u104 Z2087 104) 120),(R Z7178 u16 16),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z380,(R (R (R Z5058 u14 14) u22 22) u78 78),Z380,Z380⟩,⟨Z1317,Z6306,Z1317,Z1317⟩,⟨(R u107 Z2272 107),(R (R Z7394 u16 16) u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3395⟩,⟨⟨Z597,(R (R Z5159 u14 14) u78 78),Z597,Z597⟩,⟨Z1442,Z6476,Z1442,Z1442⟩,(R u113 Z2508 113),Z3637⟩,⟨⟨(R Z905 u22 22),Z5710,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1774,(R Z6747 u64 64),Z1774,Z1774⟩,(R u120 Z2764 120),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4127 u14 14) u78 78) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z981 87),Z5989,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u104 Z1864 104),Z6796,(R u104 Z1864 104),(R u104 Z1864 104)⟩,(R u120 Z2867 120)⟩,⟨⟨(R u65 Z225 65),(R (R Z4758 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u87 Z1198 87) u95 95),Z6186,(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2195,(R Z7316 u16 16),Z2195,Z2195⟩,(R u109 Z3143 109)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,Z6356,Z1353,Z1353⟩,⟨(R u109 Z2321 109),(R Z7551 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3489⟩,⟨⟨(R u109 Z659 109),Z5247,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1520 30),Z6550,(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u113 Z2549 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4152 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1003,Z6036,Z1003,Z1003⟩,⟨Z1949,(R (R Z6862 u64 64) u95 95),Z1949,Z1949⟩,(R u120 Z2888 120)⟩,⟨⟨Z283,(R (R (R Z4906 u14 14) u22 22) u78 78),Z283,Z283⟩,⟨(R u120 Z1247 120),(R Z6238 u16 16),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u43 Z2224 43),(R Z7341 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3258⟩,⟨⟨Z505,(R (R Z5119 u14 14) u78 78),Z505,Z505⟩,⟨Z1394,(R Z6398 u64 64),Z1394,Z1394⟩,⟨(R u109 Z2360 109),(R (R Z7711 u64 64) u95 95),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3545⟩,⟨⟨(R Z775 u95 95),(R Z5366 u84 84),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u30 Z1626 30),(R (R Z6628 u64 64) u95 95),(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R u113 Z2603 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4216,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1076,Z6076,Z1076,Z1076⟩,⟨(R Z2018 u40 40),(R Z7061 u16 16),(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R u62 Z2965 62)⟩,⟨⟨(R u87 Z340 87),(R Z4947 u84 84),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1305,(R Z6278 u16 16),Z1305,Z1305⟩,⟨(R u43 Z2243 43),(R (R Z7372 u16 16) u95 95),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3326⟩,⟨⟨(R u107 Z556 107),(R (R Z5141 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u60 Z1422 60),Z6442,(R u60 Z1422 60),(R u60 Z1422 60)⟩,Z2477,Z3599⟩,⟨⟨Z828,(R Z5493 u22 22),Z828,Z828⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6700 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2687 49),Z3862⟩⟩,⟨⟨⟨Z172,Z4532,Z172,Z172⟩,⟨Z1144,Z6126,Z1144,Z1144⟩,⟨(R u120 (R u104 Z2091 104) 120),Z7200,(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u104 Z386 104),(R (R Z5063 u14 14) u78 78),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1321,(R Z6318 u95 95),Z1321,Z1321⟩,⟨(R u45 Z2299 45),Z7406,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3417⟩,⟨⟨Z605,(R (R Z5166 u14 14) u78 78),Z605,Z605⟩,⟨(R Z1462 u124 124),Z6486,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2513 113),Z3654⟩,⟨⟨Z926,Z5773,Z926,Z926⟩,⟨Z1780,(R Z6766 u16 16),Z1780,Z1780⟩,(R u120 Z2776 120),(R (R Z3980 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4048,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z932 u84 84),(R Z5968 u16 16),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u107 Z1819 107),(R Z6772 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨Z185,Z4588,Z185,Z185⟩,⟨(R u87 Z1177 87),Z6150,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u104 Z2097 104),(R Z7295 u16 16),(R u104 Z2097 104),(R u104 Z2097 104)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u104 Z394 104),(R (R Z5068 u14 14) u78 78),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u30 Z1326 30),Z6332,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u45 Z2308 45),(R Z7433 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3434⟩,⟨⟨Z612,(R (R Z5177 u14 14) u78 78),Z612,Z612⟩,⟨(R u30 Z1467 30),(R Z6504 u95 95),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u113 Z2520 113),Z3675⟩⟩,⟨⟨⟨Z35,(R (R Z4140 u14 14) u78 78),Z35,Z35⟩,⟨Z992,Z6002,Z992,Z992⟩,⟨(R u104 Z1876 104),Z6824,(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R u120 (R u104 Z2874 104) 120)⟩,⟨⟨(R u65 Z239 65),(R (R Z4763 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),(R Z6204 u95 95),(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,⟨Z2205,(R Z7322 u16 16),Z2205,Z2205⟩,(R u62 (R u30 Z3167 30) 62)⟩,⟨⟨Z475,(R (R (R Z5092 u14 14) u22 22) u78 78),Z475,Z475⟩,⟨(R Z1359 u94 94),(R Z6370 u95 95),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2326 109),(R Z7644 u95 95),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3498⟩,⟨⟨Z724,Z5267,Z724,Z724⟩,⟨Z1573,Z6562,Z1573,Z1573⟩,(R u113 Z2554 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4165 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1008,Z6048,Z1008,Z1008⟩,⟨(R u104 Z1970 104),(R Z6900 u64 64),(R u104 Z1970 104),(R u104 Z1970 104)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z295 u78 78),(R (R Z4912 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1279,(R Z6248 u16 16),Z1279,Z1279⟩,⟨(R u107 Z2230 107),(R Z7349 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u120 Z3298 120)⟩,⟨⟨Z512,(R (R Z5127 u14 14) u78 78),Z512,Z512⟩,⟨(R Z1408 u95 95),Z6410,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7829 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3555⟩,⟨⟨Z811,(R Z5376 u84 84),Z811,Z811⟩,⟨Z1669,Z6648,Z1669,Z1669⟩,(R u113 Z2617 113),Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4292 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1122,Z6094,Z1122,Z1122⟩,⟨(R u104 Z2077 104),(R Z7117 u64 64),(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z354,Z4981,Z354,Z354⟩,⟨Z1310,(R (R Z6292 u16 16) u64 64),Z1310,Z1310⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7378 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3373⟩,⟨⟨Z579,(R (R Z5149 u14 14) u78 78),Z579,Z579⟩,⟨(R u60 Z1429 60),Z6454,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u49 Z2490 49),Z3614⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5592,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1749,Z6717,Z1749,Z1749⟩,(R u113 Z2720 113),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4064 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z957 u23 23),Z5976,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1840,(R (R Z6778 u16 16) u64 64),Z1840,Z1840⟩,(R u120 (R u87 Z2820 87) 120)⟩,⟨⟨(R Z191 u84 84),Z4738,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u87 Z1186 87),(R Z6170 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7302 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u60 Z3076 60)⟩,⟨⟨(R u104 Z398 104),(R (R (R Z5076 u14 14) u78 78) u84 84),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1337,Z6342,Z1337,Z1337⟩,⟨(R u45 Z2312 45),Z7451,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3460⟩,⟨⟨Z616,(R Z5196 u84 84),Z616,Z616⟩,⟨Z1510,Z6522,Z1510,Z1510⟩,(R u49 Z2525 49),Z3684⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4144 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z996,Z6016,Z996,Z996⟩,⟨Z1883,(R Z6840 u95 95),Z1883,Z1883⟩,(R u120 (R u104 Z2880 104) 120)⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4788 u84 84),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u87 Z1230 87),Z6218,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u43 Z2214 43),(R Z7332 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3211⟩,⟨⟨(R Z485 u14 14),(R (R (R Z5096 u14 14) u22 22) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1365,Z6382,Z1365,Z1365⟩,⟨(R u45 Z2330 45),Z7669,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3510⟩,⟨⟨(R Z749 u16 16),(R Z5347 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1579,(R Z6610 u95 95),Z1579,Z1579⟩,(R u113 Z2558 113),Z3763⟩⟩,⟨⟨⟨Z88,(R (R Z4170 u14 14) u78 78),Z88,Z88⟩,⟨(R (R Z1063 u22 22) u23 23),Z6056,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u104 Z1984 104),(R Z6927 u16 16),(R u104 Z1984 104),(R u104 Z1984 104)⟩,Z2942⟩,⟨⟨Z309,(R (R Z4916 u14 14) u78 78),Z309,Z309⟩,⟨Z1286,(R Z6256 u16 16),Z1286,Z1286⟩,⟨(R u107 Z2235 107),(R Z7355 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u43 Z531 43),(R (R Z5131 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1412 u95 95),Z6422,(R Z1412 u95 95),(R Z1412 u95 95)⟩,Z2435,Z3561⟩,⟨⟨Z821,(R Z5411 u84 84),Z821,Z821⟩,⟨(R (R Z1673 u94 94) u95 95),Z6682,(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,(R u60 Z2643 60),Z3830⟩⟩,⟨⟨⟨Z157,(R Z4352 u22 22),Z157,Z157⟩,⟨Z1131,Z6110,Z1131,Z1131⟩,⟨(R u120 (R u104 Z2083 104) 120),(R Z7172 u64 64),(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5002,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u30 Z1314 30),Z6300,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7389 u16 16),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3380⟩,⟨⟨(R Z590 u16 16),(R (R Z5156 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1433 60),Z6466,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u49 Z2499 49),Z3632⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5653,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1768,(R Z6730 u64 64),Z1768,Z1768⟩,(R u62 Z2751 62),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4124 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z962 u23 23),Z5984,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1861,Z6788,Z1861,Z1861⟩,(R u87 Z2828 87)⟩,⟨⟨(R u1 Z200 1),(R (R Z4755 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u87 Z1195 87) u95 95),Z6180,(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨Z2175,(R Z7309 u16 16),Z2175,Z2175⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5080 u14 14) u78 78) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1347,Z6350,Z1347,Z1347⟩,⟨(R u109 Z2317 109),Z7507,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3465⟩,⟨⟨(R u45 Z633 45),(R Z5203 u84 84),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z6540 u95 95),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,(R u49 Z2530 49),Z3712⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4149 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1000,(R Z6028 u64 64),Z1000,Z1000⟩,⟨(R u109 Z1925 109),Z6845,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 Z2884 120)⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4867,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u120 (R u87 Z1237 87) 120),Z6228,(R u120 (R u87 Z1237 87) 120),(R u120 (R u87 Z1237 87) 120)⟩,⟨(R u43 Z2221 43),(R Z7338 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z3234 u64 64)⟩,⟨⟨Z499,(R (R Z5116 u14 14) u78 78),Z499,Z499⟩,⟨Z1385,Z6390,Z1385,Z1385⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7684 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3522⟩,⟨⟨Z772,(R Z5358 u84 84),Z772,Z772⟩,⟨Z1588,(R Z6620 u95 95),Z1588,Z1588⟩,(R u49 Z2579 49),Z3774⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4188 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1070 87),Z6064,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1996,(R Z6981 u64 64),Z1996,Z1996⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨(R u87 Z332 87),(R Z4940 u84 84),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1301,(R Z6266 u16 16),Z1301,Z1301⟩,⟨(R u107 Z2239 107),(R Z7360 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3322⟩,⟨⟨(R u107 Z548 107),(R (R Z5138 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1419,Z6434,Z1419,Z1419⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3579⟩,⟨⟨(R Z825 u78 78),(R Z5456 u22 22),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1677 u94 94),Z6694,(R Z1677 u94 94),(R Z1677 u94 94)⟩,(R u120 Z2666 120),Z3859⟩⟩,⟨⟨⟨Z161,Z4476,Z161,Z161⟩,⟨Z1140,Z6118,Z1140,Z1140⟩,⟨(R u104 Z2088 104),(R Z7183 u16 16),(R u104 Z2088 104),(R u104 Z2088 104)⟩,(R u43 Z3018 43)⟩,⟨⟨Z381,(R (R Z5060 u14 14) u78 78),Z381,Z381⟩,⟨(R u30 Z1318 30),Z6308,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u107 Z2275 107),(R (R Z7397 u16 16) u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3399⟩,⟨⟨Z599,(R (R Z5160 u14 14) u78 78),Z599,Z599⟩,⟨Z1445,Z6478,Z1445,Z1445⟩,(R u113 Z2509 113),Z3641⟩,⟨⟨(R Z906 u22 22),Z5711,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1775,Z6754,Z1775,Z1775⟩,Z2770,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z982,Z5990,Z982,Z982⟩,⟨(R u104 Z1870 104),Z6801,(R u104 Z1870 104),(R u104 Z1870 104)⟩,(R u120 Z2868 120)⟩,⟨⟨(R u65 Z226 65),(R (R Z4759 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u87 Z1199 87) u95 95),Z6188,(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z2201,(R Z7318 u16 16),Z2201,Z2201⟩,(R u109 Z3145 109)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5087 u14 14) u78 78) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1354 u94 94),Z6358,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2322 109),(R Z7560 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3491⟩,⟨⟨(R u109 Z660 109),Z5248,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u62 (R u30 Z1523 30) 62),Z6552,(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,(R u113 Z2550 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4154 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1004,(R Z6038 u16 16),Z1004,Z1004⟩,⟨Z1962,(R Z6877 u64 64),Z1962,Z1962⟩,(R u49 Z2902 49)⟩,⟨⟨Z285,(R (R Z4908 u14 14) u78 78),Z285,Z285⟩,⟨Z1254,(R Z6240 u16 16),Z1254,Z1254⟩,⟨(R u43 Z2225 43),(R (R Z7342 u16 16) u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3260 u95 95)⟩,⟨⟨(R Z506 u78 78),(R (R Z5120 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1395,(R Z6400 u64 64),Z1395,Z1395⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7747 u64 64) u95 95),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3546⟩,⟨⟨(R Z776 u95 95),(R Z5367 u84 84),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u30 Z1627 30),Z6634,(R u30 Z1627 30),(R u30 Z1627 30)⟩,(R u113 Z2604 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4224,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1077,Z6082,Z1077,Z1077⟩,⟨(R Z2020 u40 40),(R Z7063 u16 16),(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z2982⟩,⟨⟨(R u87 Z343 87),(R Z4951 u84 84),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1306,(R Z6280 u16 16),Z1306,Z1306⟩,⟨(R u43 Z2244 43),(R (R Z7373 u16 16) u95 95),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3328⟩,⟨⟨(R u107 Z557 107),(R (R Z5142 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u60 Z1423 60),Z6444,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u104 Z2479 104),Z3601⟩,⟨⟨(R Z829 u78 78),(R Z5494 u22 22),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6702,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2688 49),Z3863⟩⟩,⟨⟨⟨Z174,Z4536,Z174,Z174⟩,⟨(R Z1145 u94 94),Z6130,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u120 (R u104 Z2092 104) 120),Z7238,(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u104 Z388 104),(R (R Z5064 u14 14) u78 78),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1322,(R Z6320 u95 95),Z1322,Z1322⟩,⟨(R u45 Z2300 45),(R Z7410 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3418⟩,⟨⟨Z607,(R (R Z5167 u14 14) u78 78),Z607,Z607⟩,⟨(R (R Z1463 u84 84) u124 124),Z6488,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u113 Z2515 113),Z3656⟩,⟨⟨Z927,Z5954,Z927,Z927⟩,⟨Z1781,(R Z6767 u16 16),Z1781,Z1781⟩,Z2779,(R Z3988 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27502 ok27502)
