import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s41759 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 8707800041680603316260) (lf 57349)) (node (lf 792726454291169416) (lf 954868685058244672) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130306155323589) (lf 9298023791147809767454) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742795) (lf 950356289538883622) (lf 7315742795) (lf 7315742795))) (node (node (lf 11342520453) (lf 3359067) (lf 8781587024572645507120) (lf 11342520453)) (node (lf 133602945179827) (lf 98966650126366) (lf 133602945179827) (lf 133602945179827)) (node (lf 1744981) (lf 9372080988917983051816) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 1556563) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12147925125) (lf 13087703092) (lf 134154378182736) (lf 12147925125)) (node (lf 66524816023605) (lf 123158993305676) (lf 66524816023605) (lf 66524816023605)) (node (lf 1663131) (lf 8855392024062220468288) (lf 1663131) (lf 1663131)) (node (lf 139104664330421) (lf 846770197963816974) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 303139) (lf 756691603313459230) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 927847081589604380) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 950373879980359692) (lf 7315693605) (lf 7315693605)) (node (lf 139104127525053) (lf 91270202982438) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1597579) (lf 3506487) (lf 846774597621006374) (lf 1597579)) (node (lf 15906201765) (lf 1144024269602144328) (lf 15906201765) (lf 15906201765)) (node (lf 100948774286038799349235726) (lf 8855446048566051340318) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930637) (lf 1004417077522071594) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624270987) (lf 3211625) (lf 12752142386) (lf 13624270987)) (node (lf 64325255864341) (lf 112161460944936) (lf 64325255864341) (lf 64325255864341)) (node (lf 729111) (lf 8855392017465150701620) (lf 729111) (lf 729111)) (node (lf 132507192074417) (lf 14161674320) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671546503) (lf 15033720928) (lf 10671546503) (lf 10671546503)) (node (lf 138551351550132) (lf 131956428636256) (lf 138551351550132) (lf 138551351550132)) (node (lf 16980386013) (lf 9150503904843137646664) (lf 16980386013) (lf 16980386013)) (node (lf 17114800375) (lf 1098982772213448718) (lf 17114800375) (lf 17114800375))) (node (node (lf 15369314469) (lf 1116982328389730334) (lf 15369314469) (lf 15369314469)) (node (lf 57729796874249) (lf 1135020364117164060) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 103363623149582) (lf 7047274567) (lf 7047274567)) (node (lf 1148555360443678942) (lf 12617777208) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 96768432144426) (lf 11074084997)) (node (lf 1062946280492531852) (lf 1080987068958376032) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 44535523156041) (lf 7084369471799921393704) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175177933) (lf 116011094655026) (lf 16175177933) (lf 16175177933))) (node (node (lf 1171471) (lf 3277173) (lf 13959299128) (lf 1171471)) (node (lf 1098981675319574692) (lf 136351522422836) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2023623) (lf 9298023804341949300790) (lf 2023623) (lf 2023623)) (node (lf 16443662515) (lf 104462731902984) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671579283) (lf 17046986878) (lf 10671579283) (lf 10671579283)) (node (lf 175926222979120) (lf 1008893184392282140) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401457348688) (lf 9150593983432754987092) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 13872496542763149099064) (lf 90169885884436) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8486322021408760414342) (lf 1134999476013858856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044949476249747652) (lf 6715371534432717832222) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129453998121) (lf 1044951121959649300) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211529) (lf 1071984265401319528) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 846774598292095024) (lf 13355786375)) (node (lf 4362477609) (lf 1144052856904466556) (lf 4362477609) (lf 4362477609)) (node (lf 123709085556937) (lf 9371864816135868874792) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735787) (lf 1826872) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403094675) (lf 3506557) (lf 15839232108) (lf 10403094675)) (node (lf 135801968418983) (lf 116561118134336) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007691) (lf 7822320312737077985344) (lf 1007691) (lf 1007691)) (node (lf 112434676557187077582389300) (lf 9395699724) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 88521357615247) (lf 109964249595932) (lf 88521357615247) (lf 88521357615247)) (node (lf 1663171) (lf 900818886352863260) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1004392885984198664) (lf 1925351) (lf 1925351)) (node (lf 17114816755) (lf 12751896596) (lf 17114816755) (lf 17114816755))) (node (node (lf 57728185999397) (lf 1116999922052169780) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388921925) (lf 8855247890182446678046) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835899593) (lf 1004399484933111844) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490077) (lf 96768029491236) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326257) (lf 129753378816036) (lf 77978150488493595035746308)) (node (lf 1044931881915941000) (lf 1116999922857476160) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 130306155323533) (lf 9150485867354883948574) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846266603) (lf 122606687027238) (lf 16846266603) (lf 16846266603))) (node (node (lf 1138699) (lf 3318163) (lf 8781713125362212110384) (lf 1138699)) (node (lf 8929043885775664726162) (lf 112160789856286) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 8264961099116549947444) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695761) (lf 1004417079266902084) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237015) (lf 13087719478) (lf 130857722298476) (lf 1237015)) (node (lf 11511308765289750364200) (lf 139651667968076) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6510321749) (lf 8855446067257749012544) (lf 6510321749) (lf 6510321749)) (node (lf 9298276040563618382004) (lf 8707655914397899292686) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1351843) (lf 819744752982736926) (lf 1351843) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 1135012667535654940) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 14161117196) (lf 16443580645) (lf 16443580645)) (node (lf 1139548160517701820) (lf 103365502828586) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 872488965) (lf 3277113) (lf 11140530214) (lf 872488965)) (node (lf 12685025445) (lf 1117004870861127756) (lf 12685025445) (lf 12685025445)) (node (lf 131405666967755) (lf 9150666011339979096094) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788191944845590604) (lf 14966669354) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1155085) (lf 3178861) (lf 12752224312) (lf 1155085)) (node (lf 11363716797751741530132) (lf 131952670539816) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 778311) (lf 9298167918430513791028) (lf 778311) (lf 778311)) (node (lf 132507057660081) (lf 1099008065611399276) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10134659209) (lf 16107462768) (lf 10134659209) (lf 10134659209)) (node (lf 140200551833759) (lf 136355548954736) (lf 140200551833759) (lf 140200551833759)) (node (lf 794719) (lf 8265096218100487585864) (lf 794719) (lf 794719)) (node (lf 16577880247) (lf 130851414065166) (lf 16577880247) (lf 16577880247))) (node (node (lf 8412526037914533249156) (lf 1144021518340046878) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135754527527676485877768) (lf 1117009263874179100) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 122608298344462) (lf 16577798375) (lf 16577798375)) (node (lf 9408965512754617893054) (lf 1310776) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 11408965674) (lf 13221601413)) (node (lf 3288686631) (lf 1135030262339436640) (lf 3288686631) (lf 3288686631)) (node (lf 62127843434569) (lf 9150404808059149271080) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980484301) (lf 1098994319501459506) (lf 16980484301) (lf 16980484301))) (node (node (lf 113810124955787) (lf 3408249) (lf 16375513144) (lf 113810124955787)) (node (lf 1499191) (lf 109963377180726) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 9298077847537477845046) (lf 6510288981) (lf 6510288981)) (node (lf 2007157) (lf 8707800026287440527368) (lf 2007157) (lf 2007157))) (node (node (lf 51129237020685) (lf 89620801110044) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115691323553) (lf 810740295393411100) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709958095008) (lf 9150666047623862812768) (lf 123709958095008) (lf 123709958095008)) (node (lf 136905708437736) (lf 96766955749396) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 31338833174565) (lf 1144021519011135528) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044949476249731208) (lf 7822176178857304195102) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 108807456308923179341512744) (lf 116009618112550) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195149) (lf 15973220462) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208417415) (lf 3490127) (lf 104465416257584) (lf 11208417415)) (node (lf 1369155863667154984) (lf 12214255644) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8855446076609906966728) (lf 8265096200508301541416) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203907735759) (lf 130856850522222) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12013756563) (lf 3408255) (lf 1071971073275052112) (lf 12013756563)) (node (lf 1107989974220161190) (lf 138551351017536) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827037) (lf 9298059838636526469184) (lf 1827037) (lf 1827037)) (node (lf 136905641320629) (lf 129751768203276) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 105014032031887) (lf 116561319460892) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681079912863791333380) (lf 1080962874132037660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 122608164077576) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675347548) (lf 127553281785876) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57727649128457) (lf 878307492667850806) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336231399437) (lf 7084369466302363254814) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803241) (lf 122608298524708) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440927) (lf 97867541135396) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3326259) (lf 846770199574429734) (lf 1335429)) (node (lf 15771984011) (lf 918844288233209928) (lf 15771984011) (lf 15771984011)) (node (lf 8707800064226900869260) (lf 9150503881753393463326) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 122608298541094) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033287691) (lf 3473761) (lf 103366038847538) (lf 5033287691)) (node (lf 31339638579237) (lf 131951999451166) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364932) (lf 7527136372163099492404) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13577312605488510992464) (lf 1071979320014913604) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3691241495) (lf 13691543628) (lf 3691241495) (lf 3691241495)) (node (lf 172631513251866) (lf 136353267253326) (lf 172631513251866) (lf 172631513251866)) (node (lf 6241820749) (lf 9298239982621621616704) (lf 6241820749) (lf 6241820749)) (node (lf 2023543) (lf 97866064740366) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 918823944785068062) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 1080973869248479260) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 950349690858405902) (lf 15906676933) (lf 15906676933)) (node (lf 1720444884832141406) (lf 1044931881311469616) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 12617826342) (lf 1409392645)) (node (lf 15906349233) (lf 1008919579315667022) (lf 15906349233) (lf 15906349233)) (node (lf 131405666967695) (lf 9372062969021915398174) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177963) (lf 116011094638640) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887797112474035109892) (lf 3342701) (lf 134153036005432) (lf 9887797112474035109892)) (node (lf 99517816152213) (lf 100067638165556) (lf 99517816152213) (lf 99517816152213)) (node (lf 974871) (lf 9372026952319524274228) (lf 974871) (lf 974871)) (node (lf 1085498367919390896) (lf 16376291444) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10738647188) (lf 16644333688) (lf 10738647188) (lf 10738647188)) (node (lf 139650863194270) (lf 139654620758136) (lf 139650863194270) (lf 139650863194270)) (node (lf 1843423) (lf 8855365009061525962828) (lf 1843423) (lf 1843423)) (node (lf 9372063017957968363702) (lf 87970862792724) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 6912663591) (lf 878307491728326696) (lf 6912663591) (lf 6912663591)) (node (lf 110514274869385) (lf 1144037459110920220) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 1062965520066510862) (lf 16040911047) (lf 16040911047)) (node (lf 3252619) (lf 1540256) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3424585) (lf 12752076842) (lf 1105927)) (node (lf 7449485351) (lf 1117024657037197347) (lf 7449485351) (lf 7449485351)) (node (lf 62128917192781) (lf 7527136365566029725736) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211047) (lf 14966833208) (lf 7584211047) (lf 7584211047))) (node (node (lf 113259295359110) (lf 3539321) (lf 134153170813044) (lf 113259295359110)) (node (lf 11437233557518980268054) (lf 123157516910646) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 8120967257) (lf 9298113876334496874550) (lf 8120967257) (lf 8120967257)) (node (lf 68727597867109) (lf 104464343203852) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1279072873654468620) (lf 107213658325020) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115624206496) (lf 954855485616750620) (lf 106115624206496) (lf 106115624206496)) (node (lf 876647) (lf 9372081019704308629600) (lf 876647) (lf 876647)) (node (lf 8523849851) (lf 97866467393556) (lf 8523849851) (lf 8523849851))) (node (node (lf 26940786663433) (lf 918841538447507508) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893214411) (lf 9297915704756752678942) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404873) (lf 14966833312) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178773) (lf 8560036937906308562980) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1188972292462395396) (lf 3424597) (lf 882808892869345328) (lf 1188972292462395396)) (node (lf 132504104607913) (lf 13825064988) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080987069898670280) (lf 9371900844932887904296) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1144046262788374758) (lf 1540191) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 46731190509587) (lf 3539327) (lf 127556503011396) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 116561655005256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 8855355995265201438784) (lf 1810587) (lf 1810587)) (node (lf 139104933028069) (lf 6493992582353198022670) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8191210140627843104910) (lf 131954482479132) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377215173) (lf 900819985864507420) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 1071972718918615048) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675347548) (lf 747687708834709540) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 128104447402149) (lf 1008906383028650038) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162573) (lf 8855256897381701435422) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052579048063144) (lf 1044951123033391140) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178789) (lf 11006312484) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 855780697364103206) (lf 1335431)) (node (lf 11879669901) (lf 1080973874818842696) (lf 11879669901) (lf 11879669901)) (node (lf 1695823) (lf 9298086841542593069086) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 14161330214) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3162467) (lf 104466222563378) (lf 11476770955)) (node (lf 64324987412517) (lf 98967321215016) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 9150449850652492824628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107241) (lf 1044957723055947856) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237127) (lf 14228414548) (lf 1237127) (lf 1237127)) (node (lf 12953559221) (lf 131955623329876) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 9372081002112122585152) (lf 6241755165) (lf 6241755165)) (node (lf 8523800679) (lf 9529917454) (lf 8523800679) (lf 8523800679))) (node (node (lf 88255274414891845003001860) (lf 1008895937332641822) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 1080976068271767580) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 950356287928270862) (lf 15369543845) (lf 15369543845)) (node (lf 140204578889967) (lf 103366039699506) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 8781587019075087368230) (lf 4630683653)) (node (lf 15906152589) (lf 1117009268907638868) (lf 15906152589) (lf 15906152589)) (node (lf 8781650092566125297806) (lf 8264952085320225423400) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823949) (lf 1044957720908464176) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1207006483456303108) (lf 3457393) (lf 1556536) (lf 1207006483456303108)) (node (lf 134702859460773) (lf 113261777895476) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728663) (lf 7527136373262611120182) (lf 1728663) (lf 1728663)) (node (lf 7852679219) (lf 90169080578056) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269787) (lf 16912769148) (lf 1269787) (lf 1269787)) (node (lf 175926222979120) (lf 864777994168942620) (lf 175926222979120) (lf 175926222979120)) (node (lf 1843297) (lf 9150666036628746534988) (lf 1843297) (lf 1843297)) (node (lf 13872496543863466164312) (lf 738671706507608084) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 127005875298439) (lf 1008898681950724136) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035269) (lf 1135043453861691420) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 14966439950) (lf 1908841) (lf 1908841)) (node (lf 3326211) (lf 1556640) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764852231) (lf 3342667) (lf 127554758180906) (lf 4764852231)) (node (lf 7449436175) (lf 1144046257687216240) (lf 7449436175) (lf 7449436175)) (node (lf 132505178595533) (lf 9150449844055423057960) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523735147) (lf 127558314950712) (lf 8523735147) (lf 8523735147))) (node (node (lf 1543675923) (lf 3391869) (lf 1044949475376562256) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 139650191573046) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 761883) (lf 9298239977124063477814) (lf 761883) (lf 761883)) (node (lf 66528306044981) (lf 93467883945996) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10551960965571011592206) (lf 107214597963804) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 581699) (lf 1134999473395925020) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 116008006967310) (lf 1925349) (lf 1925349)) (node (lf 1007723) (lf 9932570644) (lf 1007723) (lf 1007723))) (node (node (lf 31339370061861) (lf 1080962874132037667) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893197963) (lf 7379508364282998194206) (lf 13893197963) (lf 13893197963)) (node (lf 128108608430249) (lf 1310803) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326229) (lf 6567833613938326896676) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188989886728839172) (lf 3359063) (lf 1062953977476120624) (lf 1188989886728839172)) (node (lf 3691405331) (lf 16643981340) (lf 3691405331) (lf 3691405331)) (node (lf 1745107) (lf 9371954888128416448552) (lf 1745107) (lf 1745107)) (node (lf 1144045712696983758) (lf 127558315655272) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10182836931262867980292) (lf 10940039198) (lf 8781695128555888640080) (lf 10182836931262867980292)) (node (lf 35737953558569) (lf 138551887888456) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728715) (lf 8265069192104676802624) (lf 1728715) (lf 1728715)) (node (lf 136905641205941) (lf 747675607227482126) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15100813471) (lf 138551552344092) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172896167502018) (lf 1116992771199516700) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 950357387305697292) (lf 7047258181) (lf 7047258181)) (node (lf 139105067180221) (lf 104464611803172) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 97318121808009) (lf 1144021519950659638) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724082885) (lf 7600923336363444011038) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052578913616040) (lf 1098994318561935396) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3309861) (lf 12617809956) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 8781587017975575740452) (lf 90117)) (node (lf 1044931881915957412) (lf 1008911880586788928) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912724033677) (lf 9371810767442782191646) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742763) (lf 1004399485067329574) (lf 7315742763) (lf 7315742763))) (node (node (lf 13490004101) (lf 3391835) (lf 8707908134668730171440) (lf 13490004101)) (node (lf 133602945163411) (lf 100066161770526) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327403610133) (lf 7084369478396991160372) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856913489) (lf 1728702) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295408773) (lf 12214255651) (lf 129757942218856) (lf 14295408773)) (node (lf 66524279119913) (lf 131955086458956) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056347) (lf 9150539929242110165056) (lf 2056347) (lf 2056347)) (node (lf 134705544077493) (lf 93468018163726) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 319523) (lf 878294296917508126) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 1008911876090232860) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 1062965519932293132) (lf 7852564517) (lf 7852564517)) (node (lf 1139548161054703836) (lf 103365234393126) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1335443) (lf 3522871) (lf 97867675353126) (lf 1335443)) (node (lf 12684976269) (lf 927853686511222860) (lf 12684976269) (lf 12684976269)) (node (lf 100949364644900102929465358) (lf 9150593953745941037086) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623630630988) (lf 1062972119015325738) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476885643) (lf 3228009) (lf 127555295051826) (lf 11476885643)) (node (lf 64324987297813) (lf 113260972589096) (lf 64324987297813) (lf 64324987297813)) (node (lf 680007) (lf 9150539922645040398388) (lf 680007) (lf 680007)) (node (lf 132507191877809) (lf 1071984268823871592) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12282224791) (lf 15033172035) (lf 12282224791) (lf 12282224791)) (node (lf 106115691372703) (lf 136354475212896) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 9371864833728054919240) (lf 14832804045) (lf 14832804045)) (node (lf 16712130791) (lf 12751847438) (lf 16712130791) (lf 16712130791))) (node (node (lf 99517145063557) (lf 1134996726899245086) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485877828) (lf 1144027563506122780) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 116011094360078) (lf 7047274535) (lf 7047274535)) (node (lf 1148555360443547838) (lf 12751994936) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 846774597889441834) (lf 13221568645)) (node (lf 1062952877965000844) (lf 1117015860944044067) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 53331750412365) (lf 7600878305864728363048) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590605) (lf 950367285460631602) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2080497675) (lf 3342709) (lf 15570108472) (lf 2080497675)) (node (lf 1098981675319574676) (lf 138550545711156) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1630359) (lf 8265042165009354391606) (lf 1630359) (lf 1630359)) (node (lf 16577880243) (lf 9127264264) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671579275) (lf 17046683715) (lf 10671579275) (lf 10671579275)) (node (lf 175926222979120) (lf 1080950779503951900) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401457315920) (lf 9150666041026793046100) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905775554793) (lf 93468420816916) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1035927981061849222) (lf 1134999473396146216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 936859236700815496) (lf 7084306415907579953182) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500509225) (lf 1062965520469164052) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227913) (lf 15570567272) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134610055) (lf 3408207) (lf 855781797546836016) (lf 10134610055)) (node (lf 7583703081) (lf 10603446300) (lf 7583703081) (lf 7583703081)) (node (lf 132505178579145) (lf 8855364989270316662824) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192090831) (lf 14161526972) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013707411) (lf 3539325) (lf 15973449838) (lf 12013707411)) (node (lf 105015642742935) (lf 123158187999296) (lf 105015642742935) (lf 105015642742935)) (node (lf 614427) (lf 8265042170506912530496) (lf 614427) (lf 614427)) (node (lf 112434528969722038816768052) (lf 12617613324) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 105014166282395) (lf 112161125400604) (lf 105014166282395) (lf 105014166282395)) (node (lf 1613893) (lf 918833285130780700) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 1004399483054063624) (lf 1990887) (lf 1990887)) (node (lf 17114816747) (lf 107762072190996) (lf 17114816747) (lf 17114816747))) (node (node (lf 57727112224777) (lf 1135014320561684532) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162635) (lf 9150395795362336374814) (lf 59928820162635) (lf 59928820162635)) (node (lf 136904835899561) (lf 950357388916310052) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522845) (lf 801730897383931940) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3162419) (lf 130852890460196) (lf 1106053)) (node (lf 1400875) (lf 1135012670153392192) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 9298059819944828796958) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 116011094556710) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739467) (lf 3375457) (lf 129754184122416) (lf 1006739467)) (node (lf 1089970077883973778) (lf 113260301500446) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 102762974726248130400632852) (lf 9150404814656219037748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695729) (lf 1044957722250641476) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2080563219) (lf 12886237248) (lf 134156257230956) (lf 2080563219)) (node (lf 11511308769138242388008) (lf 116562057658446) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 6510321741) (lf 9150593972437638709312) (lf 6510321741) (lf 6510321741)) (node (lf 9150688575524852891828) (lf 96766553096206) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1368227) (lf 878301993499017246) (lf 1368227) (lf 1368227)) (node (lf 13893181639) (lf 1144019866924613660) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 14966423564) (lf 15638241477) (lf 15638241477)) (node (lf 9335178535360133824700) (lf 11409817642) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 104466222465062) (lf 1409359877)) (node (lf 11879620749) (lf 1135019267223158860) (lf 11879620749) (lf 11879620749)) (node (lf 114912858300559) (lf 9298239963929923944478) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788193594314358860) (lf 950357389721616432) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 42333143932939) (lf 3195245) (lf 107764756545592) (lf 42333143932939)) (node (lf 103915996995749) (lf 136350717116456) (lf 103915996995749) (lf 103915996995749)) (node (lf 778263) (lf 9371954894725486215220) (lf 778263) (lf 778263)) (node (lf 132506789224625) (lf 15839420524) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805764233) (lf 16107044931) (lf 10805764233) (lf 10805764233)) (node (lf 105565935550622) (lf 138554572243056) (lf 105565935550622) (lf 105565935550622)) (node (lf 778319) (lf 8855446071655795523656) (lf 778319) (lf 778319)) (node (lf 17114783975) (lf 134149948997646) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368103) (lf 819747502097350696) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 1135023662652096540) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 950367283044712462) (lf 15638257863) (lf 15638257863)) (node (lf 3162371) (lf 12752224416) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3211591) (lf 104466222497834) (lf 11074183301)) (node (lf 3288686607) (lf 1135030264486920288) (lf 3288686607) (lf 3288686607)) (node (lf 62128917192783) (lf 9297978760649094119464) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167116) (lf 14161428530) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 113810124955783) (lf 3424633) (lf 127556101046376) (lf 113810124955783)) (node (lf 31339772796967) (lf 112162400469046) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385289) (lf 8265069186607118663734) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867123) (lf 127552476479496) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1279038238836817932) (lf 86865915133980) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 869299194305052832) (lf 819747494782369820) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123709957996704) (lf 9298240000213807661152) (lf 123709957996704) (lf 123709957996704)) (node (lf 16712122600) (lf 801722101290909716) (lf 16712122600) (lf 16712122600))) (node (node (lf 22542605918217) (lf 878301994975412276) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 8264898036627138740254) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 122606687879206) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244301) (lf 16375873652) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3539279) (lf 1044931877552980016) (lf 13356032135)) (node (lf 12953460905) (lf 12885426204) (lf 12953460905) (lf 12953460905)) (node (lf 1008921229322191048) (lf 8855392010868080934952) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203773485263) (lf 134154580099188) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 8560226106682844512324) (lf 7748434236364146507923)) (node (lf 1107989974220161174) (lf 139650862661696) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810643) (lf 9371846814931498893376) (lf 1810643) (lf 1810643)) (node (lf 139104664576213) (lf 134149814779916) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 105014031999119) (lf 123156241842204) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115943859833552900) (lf 1116991671687872540) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 122608298295304) (lf 1925315) (lf 1925315)) (node (lf 1711436586065756268) (lf 129752305074196) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 57728185999369) (lf 900827140072210486) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710733) (lf 7379517371482252951582) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789159081) (lf 950367284521107492) (lf 132506789159081) (lf 132506789159081)) (node (lf 3473695) (lf 103365099323428) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 93469628776486) (lf 1597573)) (node (lf 128654337392778) (lf 927851487487967304) (lf 128654337392778) (lf 128654337392778)) (node (lf 8707854109071898132620) (lf 9298077834343338311710) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943787) (lf 950367284655325222) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 3490145) (lf 104465550475314) (lf 5033517067)) (node (lf 31339638579221) (lf 136350046027806) (lf 31339638579221) (lf 31339638579221)) (node (lf 990909030104334484) (lf 7822284277342989189172) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13577312605488510992432) (lf 1098994320709419076) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3691175943) (lf 13691805772) (lf 3691175943) (lf 3691175943)) (node (lf 172631513186330) (lf 138552290541646) (lf 172631513186330) (lf 172631513186330)) (node (lf 8389369941) (lf 9372026958916594040896) (lf 8389369941) (lf 8389369941)) (node (lf 8523817079) (lf 103363622928398) (lf 8523817079) (lf 8523817079))) (node (node (lf 10773132748219717271556) (lf 918841536971112478) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13893165191) (lf 1135017065582231580) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 950350790370050062) (lf 15906676901) (lf 15906676901)) (node (lf 1720444884832075870) (lf 1062946279820984368) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 12752044070) (lf 2483134469)) (node (lf 15906250893) (lf 1135020366734786638) (lf 15906250893) (lf 15906250893)) (node (lf 131405532684431) (lf 9372080983420424912926) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484331) (lf 116011228856368) (lf 16980484331) (lf 16980484331))) (node (node (lf 1207006482449645572) (lf 3162479) (lf 1540152) (lf 1207006482449645572)) (node (lf 134702322573477) (lf 105565196386356) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038938879508502) (lf 9372062981116543303732) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367650955440) (lf 16376389748) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10067542152) (lf 16643981379) (lf 10067542152) (lf 10067542152)) (node (lf 1144019871287656606) (lf 139654889193596) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1827023) (lf 8855446073854818779212) (lf 1827023) (lf 1827023)) (node (lf 2039929) (lf 10738630676) (lf 2039929) (lf 2039929))) (node (node (lf 88859811120682653817520134) (lf 954870334661230632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035271) (lf 1117024657037197340) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 1071972719321268238) (lf 16040911015) (lf 16040911015)) (node (lf 3260675) (lf 107764891516996) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3457353) (lf 107763548586026) (lf 1006706695)) (node (lf 7449485327) (lf 1117024657037197379) (lf 7449485327) (lf 7449485327)) (node (lf 62128917192777) (lf 7822284270745919422504) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574799) (lf 116011630624824) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113260302033034) (lf 3187075) (lf 1556668) (lf 113260302033034)) (node (lf 11437512781245968695334) (lf 131953610063926) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8120901705) (lf 9150593966940080570422) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867093) (lf 10738565132) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10478164980977407000588) (lf 98966985670684) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115489988768) (lf 1008898681950502940) (lf 106115489988768) (lf 106115489988768)) (node (lf 942187) (lf 9298276037806919712880) (lf 942187) (lf 942187)) (node (lf 1024123) (lf 103364025581588) (lf 1024123) (lf 1024123))) (node (node (lf 57727649128487) (lf 954870335466537012) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772262603) (lf 9371702681051725103134) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404841) (lf 122609506451536) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227925) (lf 91270471270436) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740205152082650513412) (lf 3473749) (lf 1071960077219250224) (lf 9740205152082650513412)) (node (lf 131954281685160) (lf 14227767324) (lf 131954281685160) (lf 131954281685160)) (node (lf 1080987069898653896) (lf 8855446054063609479208) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1080995317913796814) (lf 1827004) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 29139004465157) (lf 136352529055779) (lf 129755526299716) (lf 29139004465157)) (node (lf 35737953558581) (lf 123158724870216) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 9150503900445091135552) (lf 1827019) (lf 1827019)) (node (lf 139104933028053) (lf 846766899428884494) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8191210140627843072142) (lf 136350381572124) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111478853765) (lf 918834384642424860) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 1004380791624548364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1711436585663037532) (lf 801730904363253796) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 97318121824393) (lf 1008913531129298998) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551661581) (lf 9150404802561591132190) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855486620552901755048) (lf 1044957720103157796) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195173) (lf 104466222448676) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 8560081975002093977638) (lf 1597575)) (node (lf 15906250923) (lf 1117002671837872200) (lf 15906250923) (lf 15906250923)) (node (lf 44535523139599) (lf 8265096195010743402526) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941613) (lf 11140849702) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3228003) (lf 1071960077353467954) (lf 13624254603)) (node (lf 64324987412501) (lf 100066832859176) (lf 64324987412501) (lf 64324987412501)) (node (lf 729171) (lf 9298023803242437673012) (lf 729171) (lf 729171)) (node (lf 132507192107217) (lf 1062965524495695952) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1499287) (lf 14227767363) (lf 1499287) (lf 1499287)) (node (lf 139101174472885) (lf 136353669906516) (lf 139101174472885) (lf 139101174472885)) (node (lf 8389369885) (lf 7600977402648716738632) (lf 8389369885) (lf 8389369885)) (node (lf 8523800631) (lf 104466222268430) (lf 8523800631) (lf 8523800631))) (node (node (lf 10773348927598900822020) (lf 1008913529518686238) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874309) (lf 1135019264605519900) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 1004399483456716814) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 140204578889919) (lf 936846589766008882) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 127554489745446) (lf 4630814725)) (node (lf 15906349197) (lf 1135023667417153620) (lf 15906349197) (lf 15906349197)) (node (lf 8781650092566125265038) (lf 9150395800859894513704) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177957) (lf 14161412144) (lf 16175177957) (lf 16175177957))) (node (node (lf 13758472331) (lf 3482023) (lf 936856480001851448) (lf 13758472331)) (node (lf 134702859460757) (lf 116560312827956) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827015) (lf 7822284278442500816950) (lf 1827015) (lf 1827015)) (node (lf 8255332403) (lf 91268592222216) (lf 8255332403) (lf 8255332403))) (node (node (lf 2080612379) (lf 16912449603) (lf 2080612379) (lf 2080612379)) (node (lf 175926222979120) (lf 900806791724777500) (lf 175926222979120) (lf 175926222979120)) (node (lf 12986944728738600517712) (lf 9298276018015710412876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 13872496543863466164280) (lf 846766899831537684) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 819747502366670982) (lf 1008913530189774888) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912455598217) (lf 1144050653250650140) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129454243913) (lf 950349691261059092) (lf 62129454243913) (lf 62129454243913)) (node (lf 3350935) (lf 13154648132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3375437) (lf 129753781469226) (lf 4765048839)) (node (lf 7449403407) (lf 1144046259834699888) (lf 7449403407) (lf 7449403407)) (node (lf 123709085573321) (lf 9298023796645367906344) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523735143) (lf 129756532932664) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 3416479) (lf 13960183888) (lf 1812111379)) (node (lf 105015642841255) (lf 109964048269376) (lf 105015642841255) (lf 105015642841255)) (node (lf 680011) (lf 9298276005921082507318) (lf 680011) (lf 680011)) (node (lf 66528305913909) (lf 96766418878476) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1288081172555055126) (lf 105557411520540) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 614467) (lf 1144006672784883740) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 1004379691844468744) (lf 1990885) (lf 1990885)) (node (lf 17114833147) (lf 104466222317588) (lf 17114833147) (lf 17114833147))) (node (node (lf 26940786647049) (lf 1080962877555081268) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772246155) (lf 7527082316872943042590) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803301) (lf 1728672) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375389) (lf 792723698129174564) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11342520455) (lf 3424599) (lf 12752126000) (lf 11342520455)) (node (lf 7717969971) (lf 16912449564) (lf 7717969971) (lf 7717969971)) (node (lf 1728707) (lf 9298239969427482083368) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 129757338910828) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645083369476) (lf 13087522846) (lf 127557308317776) (lf 10182981059645083369476)) (node (lf 66524816023607) (lf 139651399532616) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056403) (lf 8855365002464456196160) (lf 2056403) (lf 2056403)) (node (lf 136905641074869) (lf 846767998940528654) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 123708011454623) (lf 139651063988252) (lf 123708011454623) (lf 123708011454623)) (node (lf 7822338331541218279556) (lf 1135007169977434140) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 116011228561420) (lf 7047258149) (lf 7047258149)) (node (lf 139104664527069) (lf 936838893184614436) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 128104984289445) (lf 900825489529700416) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724082829) (lf 7822284265248361283614) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 14161313828) (lf 1925227) (lf 1925227)) (node (lf 3326245) (lf 12752027684) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 114360215797796) (lf 90119)) (node (lf 1044928033423917192) (lf 1116998271643877440) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306960662733) (lf 7527172388865490616350) (lf 130306960662733) (lf 130306960662733)) (node (lf 7181262891) (lf 950357389050527782) (lf 7181262891) (lf 7181262891))) (node (node (lf 13490266249) (lf 3490139) (lf 8781695110963702595632) (lf 13490266249)) (node (lf 819754100241744018) (lf 105563719991326) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 64327135043605) (lf 7527091336166825705524) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913457) (lf 1827006) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295670933) (lf 12215148598) (lf 130857453863016) (lf 14295670933)) (node (lf 66524816023593) (lf 136353133035596) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956932425629850) (lf 9298113881832055013440) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9298276040563618513108) (lf 792711603501269006) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 352291) (lf 810737553727979550) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 1080969471201902620) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 1071979316256817164) (lf 6778560549) (lf 6778560549)) (node (lf 1139548161054703804) (lf 1044926383753330726) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597587) (lf 3178809) (lf 104464745168934) (lf 1597587)) (node (lf 15906349227) (lf 954875284275494988) (lf 15906349227) (lf 15906349227)) (node (lf 100949364644900102929432590) (lf 9298167906335885885470) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314408036) (lf 1071979318270083114) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624500363) (lf 3309929) (lf 129754318340146) (lf 13624500363)) (node (lf 11363446580124630417428) (lf 116559507521576) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 974931) (lf 8855446060660679245876) (lf 974931) (lf 974931)) (node (lf 132507057856721) (lf 15570985064) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282159239) (lf 15033983072) (lf 12282159239) (lf 12282159239)) (node (lf 140200686117047) (lf 138553498501216) (lf 140200686117047) (lf 140200686117047)) (node (lf 16980353237) (lf 8265069196502723313736) (lf 16980353237) (lf 16980353237)) (node (lf 16712130743) (lf 114358739402766) (lf 16712130743) (lf 16712130743))) (node (node (lf 12148056197) (lf 1135014319085289502) (lf 12148056197) (lf 12148056197)) (node (lf 99135164195684672269221896) (lf 1008922871206674460) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6912794663) (lf 122608164126734) (lf 6912794663) (lf 6912794663)) (node (lf 1148555359906676926) (lf 114359947362360) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 97867943788586) (lf 10000375941)) (node (lf 1062952877562298508) (lf 1117015860944044099) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 62127843434573) (lf 7822239234749645635624) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484325) (lf 950373882530496562) (lf 16980484325) (lf 16980484325))) (node (node (lf 2080497671) (lf 3252619) (lf 15838576696) (lf 2080497671)) (node (lf 1098977826827436180) (lf 139650057355316) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023575) (lf 9298059833138968330294) (lf 2023575) (lf 2023575)) (node (lf 16846315699) (lf 12617580552) (lf 16846315699) (lf 16846315699))) (node (node (lf 86871821664394) (lf 17047249022) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115691421873) (lf 1116979577059786780) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709958095056) (lf 9298239993616737894484) (lf 123709958095056) (lf 123709958095056)) (node (lf 136905708437736) (lf 846773496901402644) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1384489) (lf 1135014319756378152) (lf 1384489) (lf 1384489)) (node (lf 1044945627757707400) (lf 7379454321087469649950) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807751488355205487820872) (lf 1071972719723921428) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293449) (lf 1071986464424575084) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3440975) (lf 97868346441776) (lf 11208351879)) (node (lf 7583834161) (lf 11274616860) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353741) (lf 9298086847040151207976) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735783) (lf 12752224351) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403111059) (lf 3359103) (lf 16376103028) (lf 10403111059)) (node (lf 135802505322663) (lf 131954281152576) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007643) (lf 8855337980866691924032) (lf 1007643) (lf 1007643)) (node (lf 139104933028083) (lf 107761535320076) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 105014166282391) (lf 112163272884252) (lf 105014166282391) (lf 105014166282391)) (node (lf 46734412161093) (lf 927840484519739420) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 116007603994632) (lf 1892547) (lf 1892547)) (node (lf 1144052860663513322) (lf 8707800032884510294036) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 31339370061833) (lf 1144021519816441908) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388921869) (lf 9297969747952281223198) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108474212521) (lf 116009483042852) (lf 128108474212521) (lf 128108474212521)) (node (lf 3359007) (lf 855781796741529636) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3227955) (lf 134151425392676) (lf 1138821)) (node (lf 352267) (lf 1135014321366990912) (lf 352267) (lf 352267)) (node (lf 8707854109071898132676) (lf 8265060166213724373022) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 122608164323366) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 3408225) (lf 130853695766576) (lf 2885787659)) (node (lf 1089971177395601554) (lf 116558836432926) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134705007206549) (lf 9297978767246163886132) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722499121) (lf 1062965523690389572) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3691175955) (lf 13087801408) (lf 3691175955) (lf 3691175955)) (node (lf 172626681348122) (lf 123159127523406) (lf 172626681348122) (lf 172626681348122)) (node (lf 8389402717) (lf 9371954901322555981888) (lf 8389402717) (lf 8389402717)) (node (lf 9298262528114529304756) (lf 846774596010393614) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1400995) (lf 900809546275553310) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 918844280247222300) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 950340894765252622) (lf 15638241445) (lf 15638241445)) (node (lf 1139544861982818492) (lf 103365905481776) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 1062952877293404198) (lf 2483101701)) (node (lf 15906250917) (lf 1135019269370642508) (lf 15906250917) (lf 15906250917)) (node (lf 131405666967751) (lf 9372026940224896368670) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091627) (lf 116010288349232) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42333143932933) (lf 3244397) (lf 129754989428792) (lf 42333143932933)) (node (lf 103915996995733) (lf 138549740404776) (lf 103915996995733) (lf 103915996995733)) (node (lf 974919) (lf 9150666023434607001652) (lf 974919) (lf 974919)) (node (lf 1085498367919587536) (lf 15973638254) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10805747849) (lf 16107724912) (lf 10805747849) (lf 10805747849)) (node (lf 139650863194294) (lf 139654083887216) (lf 139650863194294) (lf 139650863194294)) (node (lf 1040479) (lf 9372062992111659581512) (lf 1040479) (lf 1040479)) (node (lf 17114783927) (lf 738678309751390228) (lf 17114783927) (lf 17114783927))) (node (node (lf 3691323431) (lf 878301994170105896) (lf 3691323431) (lf 3691323431)) (node (lf 114912455614661) (lf 1144030862041055260) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 1004417075643023374) (lf 15638257831) (lf 15638257831)) (node (lf 3195139) (lf 130854501482606) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3375433) (lf 1071960076816597034) (lf 13221666949)) (node (lf 7449485355) (lf 1144037461594194016) (lf 7449485355) (lf 7449485355)) (node (lf 53331750395977) (lf 9371765736944066543656) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 14966734898) (lf 1957999) (lf 1957999))) (node (node (lf 86871016292486) (lf 3449251) (lf 129755124301932) (lf 86871016292486)) (node (lf 31339772796951) (lf 113261912113206) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901717) (lf 9298086854736732602422) (lf 8120901717) (lf 8120901717)) (node (lf 66528306159701) (lf 134149546344456) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10478164980977407000588) (lf 107212987154460) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115624304816) (lf 864783491727163420) (lf 106115624304816) (lf 106115624304816)) (node (lf 843877) (lf 9298276029010826690656) (lf 843877) (lf 843877)) (node (lf 16712106216) (lf 8707664924895688933396) (lf 16712106216) (lf 16712106216))) (node (node (lf 57727112241189) (lf 864790095440904244) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302231115) (lf 8855193846986918133790) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205353373736) (lf 116010289201200) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3293453) (lf 6494001601647080685604) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7305658333200028598407) (lf 3375445) (lf 11811618864) (lf 7305658333200028598407)) (node (lf 16174686377) (lf 13422362652) (lf 16174686377) (lf 16174686377)) (node (lf 1080978823360118984) (lf 9150539916047970631720) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 140203773452495) (lf 1540179) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1220629) (lf 3473791) (lf 8707800059272789360708) (lf 1220629)) (node (lf 1107986125593821334) (lf 112163608428616) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810635) (lf 7822338327135587500096) (lf 1810635) (lf 1810635)) (node (lf 139104664576181) (lf 10738581518) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8191075032088930599054) (lf 123158389325852) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747322053) (lf 1144013269854748700) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 1044951121154342920) (lf 1925283) (lf 1925283)) (node (lf 1711436586065756252) (lf 130851816718356) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 97318121824421) (lf 918841538581725238) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928820162629) (lf 7527091324072197799966) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835670185) (lf 950373881590972452) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490079) (lf 1044925280483213348) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 792724797640802342) (lf 1138823)) (node (lf 11879669925) (lf 954873085252239432) (lf 11879669925) (lf 11879669925)) (node (lf 8707854107422429315212) (lf 9371864810638310735902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846250155) (lf 1062965521677123622) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3514795) (lf 1098976173398360114) (lf 9597722763)) (node (lf 64325255864371) (lf 138549069316126) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364884) (lf 8265006135112823734324) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13577312605488510795824) (lf 13154017348) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237139) (lf 13826023502) (lf 1237139) (lf 1237139)) (node (lf 1414197356559417370) (lf 139651802185806) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 6241820701) (lf 9298276011418640646208) (lf 6241820701) (lf 6241820701)) (node (lf 8121147447) (lf 104463134556174) (lf 8121147447) (lf 8121147447))) (node (node (lf 10773348927599102173218) (lf 927831144039825438) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 15503777927) (lf 1144024264971190300) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 1004393985898496014) (lf 16443547845) (lf 16443547845)) (node (lf 1720444884563640414) (lf 1071953479075741744) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 107763280150566) (lf 4630618117)) (node (lf 12684927117) (lf 1008922877850550356) (lf 12684927117) (lf 12684927117)) (node (lf 8781650092566125297862) (lf 6715425583125804515368) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726093) (lf 122608298623024) (lf 15906726093) (lf 15906726093))) (node (node (lf 1207006483456303114) (lf 3285391) (lf 107764890763320) (lf 1207006483456303114)) (node (lf 134702322573461) (lf 109963242962996) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728711) (lf 9372080995515052818484) (lf 1728711) (lf 1728711)) (node (lf 1085497268139327664) (lf 6124958618387998687240) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10738647176) (lf 16644595832) (lf 10738647176) (lf 10738647176)) (node (lf 139650796011678) (lf 756691601501437980) (lf 139650796011678) (lf 139650796011678)) (node (lf 2089183) (lf 9150593979034708475980) (lf 2089183) (lf 2089183)) (node (lf 66528306077753) (lf 6493992585651732906004) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 100616656707719) (lf 1008898681950502947) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455614601) (lf 1135039055815114780) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 1071979316391034894) (lf 16577781927) (lf 16577781927)) (node (lf 3293443) (lf 129755124072556) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3490121) (lf 8781587021274110623786) (lf 2617319431)) (node (lf 2886000655) (lf 1117024662070427760) (lf 2886000655) (lf 2886000655)) (node (lf 114912858317001) (lf 8265006128515753967656) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523751535) (lf 116012436029496) (lf 8523751535) (lf 8523751535))) (node (node (lf 113260302033030) (lf 3219847) (lf 1062957276816310340) (lf 113260302033030)) (node (lf 11437512781245968695318) (lf 136351656640566) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 761931) (lf 9298167919530025418806) (lf 761931) (lf 761931)) (node (lf 68727597867061) (lf 90169349013516) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1279072873654419468) (lf 107214463729692) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1597507) (lf 1080956277062172700) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 9372081028500401651824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1040507) (lf 1062930883168108564) (lf 1040507) (lf 1040507))) (node (node (lf 31338833174537) (lf 1008905283517022260) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758980235) (lf 6715425577628246376478) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 130856044986478) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277077) (lf 846770199440212004) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205152082650513412) (lf 3490133) (lf 1098981674983522352) (lf 9740205152082650513412)) (node (lf 1466419) (lf 15033171996) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 9150593959243499175976) (lf 696403) (lf 696403)) (node (lf 1144046262788374734) (lf 122608701390916) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 46731190509573) (lf 1335324) (lf 130855037943876) (lf 46731190509573)) (node (lf 31339772813353) (lf 131954818023496) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056415) (lf 9298077853035035983936) (lf 2056415) (lf 2056415)) (node (lf 139104933028021) (lf 90169483231246) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8191210140077751713934) (lf 136352529055772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 954863182198259740) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 950340894631034892) (lf 1876069) (lf 1876069)) (node (lf 139105067245805) (lf 90170691354660) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 128104984289447) (lf 1135007172595253302) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344827939109294114947140) (lf 9297978755151535980574) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150634525732254580904) (lf 1062965521542905892) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227941) (lf 1071960076413943844) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 96768163708966) (lf 1204363)) (node (lf 12684976293) (lf 1135017068199903304) (lf 12684976293) (lf 12684976293)) (node (lf 61028197556295) (lf 9150539910550412492830) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930667) (lf 14966636582) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10403045515) (lf 3309923) (lf 1098981675117740082) (lf 10403045515)) (node (lf 31339638464533) (lf 105564391079976) (lf 31339638464533) (lf 31339638464533)) (node (lf 729159) (lf 9371810779537410097204) (lf 729159) (lf 729159)) (node (lf 132507192107185) (lf 1071979320820219984) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671546515) (lf 14228676692) (lf 10671546515) (lf 10671546515)) (node (lf 16980123837) (lf 138552693194836) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 8265060189303468556360) (lf 15101305045) (lf 15101305045)) (node (lf 7986798647) (lf 1071960074937548814) (lf 7986798647) (lf 7986798647))) (node (node (lf 12148088997) (lf 1080953531370700830) (lf 12148088997) (lf 12148088997)) (node (lf 44535120437257) (lf 1144026463994478620) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 950357387439915022) (lf 1892455) (lf 1892455)) (node (lf 140204578824383) (lf 1098976176351641650) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 129753513033766) (lf 9463472261)) (node (lf 846773498378748044) (lf 1144030866671910996) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8781650092016033906830) (lf 9297969753449839362088) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091597) (lf 14966718512) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13758472325) (lf 3506545) (lf 13153894456) (lf 13758472325)) (node (lf 134702322458773) (lf 123157382692916) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023647) (lf 8265006136212335362102) (lf 2023647) (lf 2023647)) (node (lf 16577896691) (lf 96766150443016) (lf 16577896691) (lf 16577896691))) (node (node (lf 237595) (lf 16913031292) (lf 237595) (lf 237595)) (node (lf 21475369016) (lf 918821190502694940) (lf 21475369016) (lf 21475369016)) (node (lf 12986944728738600517712) (lf 9372062994310682837068) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 13872496543863466033208) (lf 8707601874500905631764) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1035927981128999074) (lf 1116999921246863400) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128106595131529) (lf 1144052852273938460) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 116011094409236) (lf 66528037642313) (lf 66528037642313)) (node (lf 3514795) (lf 13959954512) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 130853293113386) (lf 9597689991)) (node (lf 1360147563826954254) (lf 1135043458626453624) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 132505178595529) (lf 9371810772940340330536) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523735119) (lf 134154579509304) (lf 8523735119) (lf 8523735119))) (node (node (lf 3422724115) (lf 3441021) (lf 1062977068025610344) (lf 3422724115)) (node (lf 105015642841239) (lf 112163071557696) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007699) (lf 9372080996614564446262) (lf 1007699) (lf 1007699)) (node (lf 68727329300565) (lf 97865930522636) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1288081172555055118) (lf 105564055535644) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 1614019) (lf 819754091852234780) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 950337595827666952) (lf 1876163) (lf 1876163)) (node (lf 16980599027) (lf 1098981673104474132) (lf 16980599027) (lf 16980599027))) (node (node (lf 57727649128485) (lf 1080962874132160564) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634004080183119200394) (lf 7822230222052832739358) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388489) (lf 950350791846445092) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391773) (lf 846773497975144484) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13490004103) (lf 3490135) (lf 8560226095687728234544) (lf 13490004103)) (node (lf 92487031301390908245950482) (lf 17046683676) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1990867) (lf 9372026945722454507560) (lf 1990867) (lf 1990867)) (node (lf 62129856946281) (lf 130856045232238) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147925139) (lf 13087604776) (lf 129756331606096) (lf 12147925139)) (node (lf 66524279136297) (lf 113263388508236) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728667) (lf 9298086860234290741312) (lf 1728667) (lf 1728667)) (node (lf 139104664461525) (lf 8781397854696597929998) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15101075617) (lf 756691601501478942) (lf 15101075617) (lf 15101075617)) (node (lf 8412634141899923931268) (lf 900825483422728220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 122608298328076) (lf 7852630117) (lf 7852630117)) (node (lf 139104664527037) (lf 1044925284241702948) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 128104447385737) (lf 918839888039215168) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713566560397) (lf 8265006123018195828766) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 14966620196) (lf 7449976939) (lf 7449976939)) (node (lf 3162407) (lf 7674728330355460833316) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155655) (lf 3309873) (lf 127554355527716) (lf 155655)) (node (lf 1044931881915957384) (lf 1116998268757762112) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 121510062301325) (lf 8265042151815214858270) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960235) (lf 116009617260582) (lf 16040960235) (lf 16040960235))) (node (node (lf 900812293645844612) (lf 3539291) (lf 127555160834096) (lf 900812293645844612)) (node (lf 1089971177462849698) (lf 109961766567966) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 102762974726248130400632900) (lf 7822239241346715402292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856716849) (lf 950373883738456132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 954862087049461892) (lf 12214362166) (lf 134155988795496) (lf 954862087049461892)) (node (lf 11511056563710617616424) (lf 138552156323916) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1810525) (lf 9371900858127027437632) (lf 1810525) (lf 1810525)) (node (lf 9298276040563618513076) (lf 846773496498749454) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 417827) (lf 878300893987373086) (lf 417827) (lf 417827)) (node (lf 6912794631) (lf 1116998268757737500) (lf 6912794631) (lf 6912794631)) (node (lf 15906709733) (lf 1098994316951322636) (lf 15906709733) (lf 15906709733)) (node (lf 1139548161054572732) (lf 11141382182) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 7158066364012550996100) (lf 3211577) (lf 1044926379994841126) (lf 7158066364012550996100)) (node (lf 15906201741) (lf 1080976073842098252) (lf 15906201741) (lf 15906201741)) (node (lf 100949364644899552838074382) (lf 9371954882630858309662) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429734148749317144652) (lf 14161362986) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 134152364916786) (lf 7453250302387237781643)) (node (lf 11363716797751741530148) (lf 123156577386536) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 679959) (lf 9150593965840568942644) (lf 679959) (lf 679959)) (node (lf 132507057856689) (lf 15571083368) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805764245) (lf 16107044899) (lf 10805764245) (lf 10805764245)) (node (lf 140200686117023) (lf 139653010145376) (lf 140200686117023) (lf 140200686117023)) (node (lf 16980353229) (lf 8855365006862502707272) (lf 16980353229) (lf 16980353229)) (node (lf 17114783987) (lf 129751902421006) (lf 17114783987) (lf 17114783987))) (node (node (lf 15369412773) (lf 1144003926154002462) (lf 15369412773) (lf 15369412773)) (node (lf 99135754527523827993837576) (lf 1080980466318344220) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040927463) (lf 116011228577806) (lf 16040927463) (lf 16040927463)) (node (lf 1148553160883421374) (lf 127554087092280) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 103365501976618) (lf 11074117765)) (node (lf 1062952877964951692) (lf 1117015865977405536) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 53331750412361) (lf 8264961092519480180776) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676941) (lf 1062965522482430002) (lf 15906676941) (lf 15906676941))) (node (node (lf 5301854223) (lf 3375481) (lf 15972810808) (lf 5301854223)) (node (lf 1098981675319459988) (lf 105565330604086) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1108007568218308758) (lf 9371846809433940754486) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 9224480056519836713138) (lf 12751798280) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944730714125) (lf 86863767650332) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421857) (lf 1134993975837704220) (lf 106115691421857) (lf 106115691421857)) (node (lf 1013431976714698912) (lf 9298276022413756923988) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 16712122612) (lf 855780696156143636) (lf 16712122612) (lf 16712122612))) (node (node (lf 26940786663461) (lf 1144006675268616232) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044949476249747592) (lf 7527028273677414498334) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 108807751488355205487820840) (lf 14161182740) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326217) (lf 15839002732) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 103365904629808) (lf 13355835527)) (node (lf 62126769446953) (lf 12080021532) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353737) (lf 9371873823335123632168) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192058063) (lf 130856045215854) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013723795) (lf 3383707) (lf 13154893892) (lf 12013723795)) (node (lf 855784546461073558) (lf 136352327729216) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608356753915930) (lf 9150485886046581620800) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641320661) (lf 114358605185036) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 105014166282383) (lf 116559171977244) (lf 105014166282383) (lf 105014166282383)) (node (lf 46734412128261) (lf 1008905279020367900) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892515) (lf 122604673761288) (lf 1892515) (lf 1892515)) (node (lf 2072701) (lf 114359142055956) (lf 2072701) (lf 2072701))) (node (node (lf 57728186064937) (lf 864791194952532022) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928551710789) (lf 9371756724247253647390) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803273) (lf 122606552809508) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408159) (lf 9002812838871671652388) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 6494019617145101828134) (lf 1204357)) (node (lf 876587) (lf 918844280247222307) (lf 876587) (lf 876587)) (node (lf 8117504253868195217548) (lf 8855355976573503766558) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846282987) (lf 116011228774438) (lf 16846282987) (lf 16846282987))) (node (node (lf 2885804043) (lf 3440993) (lf 134152230699056) (lf 2885804043)) (node (lf 1482805) (lf 123155906297886) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 9371765743541136310324) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129454063665) (lf 1071972722945146948) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2080563207) (lf 13423370312) (lf 2080563207) (lf 2080563207)) (node (lf 172631513251882) (lf 131955220676686) (lf 172631513251882) (lf 172631513251882)) (node (lf 6510321693) (lf 9150666030031676768320) (lf 6510321693) (lf 6510321693)) (node (lf 9298276040562678857908) (lf 8781451897892126474254) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1466531) (lf 900827138461597726) (lf 1466531) (lf 1466531)) (node (lf 13490512007) (lf 954873077803057180) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 122606285078542) (lf 16443613413) (lf 16443613413)) (node (lf 2089087) (lf 104465417109552) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 1071960076548161574) (lf 4630585349)) (node (lf 12685025421) (lf 1144026468625399884) (lf 12685025421) (lf 12685025421)) (node (lf 114912858267791) (lf 9298275992726942973982) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057873101) (lf 122607358115888) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1206980094170578948) (lf 3309933) (lf 130854501072952) (lf 1206980094170578948)) (node (lf 134702859460787) (lf 139649252048936) (lf 134702859460787) (lf 134702859460787)) (node (lf 581655) (lf 9298239976024551850036) (lf 581655) (lf 581655)) (node (lf 1085498367919587504) (lf 15973736558) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 87970997764232) (lf 16643981347) (lf 87970997764232) (lf 87970997764232)) (node (lf 1144019871287656606) (lf 138555109113976) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 778271) (lf 8265069198701746569292) (lf 778271) (lf 778271)) (node (lf 16577781943) (lf 801728704534691860) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691307015) (lf 864783498371137576) (lf 3691307015) (lf 3691307015)) (node (lf 128106595147973) (lf 1117015860944044060) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 1044951121556996110) (lf 16577847527) (lf 16577847527)) (node (lf 3227907) (lf 134153036365940) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221798021) (lf 3408201) (lf 12617859114) (lf 13221798021)) (node (lf 3288653839) (lf 1144037463741677664) (lf 3288653839) (lf 3288653839)) (node (lf 62127843418185) (lf 7379562412976084877352) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211051) (lf 14161510456) (lf 7584211051) (lf 7584211051))) (node (node (lf 927828394254614662) (lf 3506553) (lf 130854635929710) (lf 927828394254614662)) (node (lf 65424767508531) (lf 116560447045686) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510288969) (lf 8265096208204882935862) (lf 6510288969) (lf 6510288969)) (node (lf 68727329415253) (lf 81373255860236) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1279072873654468628) (lf 92369915805724) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115624304800) (lf 918826688060915740) (lf 106115624304800) (lf 106115624304800)) (node (lf 942181) (lf 9372063005305799114848) (lf 942181) (lf 942181)) (node (lf 2056315) (lf 9002812830075578630164) (lf 2056315) (lf 2056315))) (node (node (lf 31339370061863) (lf 878307492533633076) (lf 31339370061863) (lf 31339370061863)) (node (lf 99740291179273090748661770) (lf 9150341752166807830558) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803303) (lf 122607358967856) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326221) (lf 747687701855387684) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3391829) (lf 104466222546992) (lf 1122313)) (node (lf 16174817457) (lf 13690830876) (lf 16174817457) (lf 16174817457)) (node (lf 1080987069898670284) (lf 9298113868637915480104) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9372026984762366017742) (lf 1728700) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 29139004465171) (lf 3506559) (lf 114362363281476) (lf 29139004465171)) (node (lf 1107989974220062870) (lf 113263120072776) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056413) (lf 8265060184905422045248) (lf 2056413) (lf 2056413)) (node (lf 134706483601589) (lf 6125057700878335901710) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8191210140627843104918) (lf 131952334995484) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840344261) (lf 864791188308672540) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 1044957718224109576) (lf 1990851) (lf 1990851)) (node (lf 1711436586065690716) (lf 134150351650836) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 92919941079177) (lf 954870335600754742) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 8264961087021922041886) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579048063176) (lf 1004417077119418404) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522847) (lf 1098968476816965668) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 846773498109362214) (lf 1204359)) (node (lf 12685025451) (lf 1008916280780783688) (lf 12685025451) (lf 12685025451)) (node (lf 8707854109071898083468) (lf 9150512888952648220702) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15772246187) (lf 11140751398) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3539297) (lf 11945836594) (lf 10403029131)) (node (lf 29140480991253) (lf 139648580960286) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098995421161226388) (lf 8855301945472603127860) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13577312605488242360368) (lf 14161576004) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1302679) (lf 14227767331) (lf 1302679) (lf 1302679)) (node (lf 1414197356559417370) (lf 123159530176596) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 8389369933) (lf 9372062987713613070400) (lf 8389369933) (lf 8389369933)) (node (lf 8523800691) (lf 1071934784022183950) (lf 8523800691) (lf 8523800691))) (node (node (lf 10773348921001831055364) (lf 954870333990141982) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486430125394151096454) (lf 1008918473160097820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 1004396184921784334) (lf 16443547813) (lf 16443547813)) (node (lf 14093884496544902529118) (lf 11812470832) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 8707800042780114944038) (lf 2483200005)) (node (lf 15906349221) (lf 1080980471888609364) (lf 15906349221) (lf 15906349221)) (node (lf 8191291231262545068174) (lf 7084360464600666636328) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091621) (lf 950373882396278832) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887797112474035109892) (lf 3375473) (lf 114361960628280) (lf 9887797112474035109892)) (node (lf 103915996881045) (lf 112162266251316) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023635) (lf 7379562420672666271798) (lf 2023635) (lf 2023635)) (node (lf 1990771) (lf 10738532360) (lf 1990771) (lf 1990771))) (node (node (lf 10738630792) (lf 16912449571) (lf 10738630792) (lf 10738630792)) (node (lf 1581121) (lf 810734797835190300) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 9371954907919625748556) (lf 1826975) (lf 1826975)) (node (lf 66528305946681) (lf 6567779561946705330196) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 127005875314855) (lf 1008898686447255592) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147913) (lf 1144046255204073500) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 14161133582) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 130854635700334) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 3244363) (lf 114360618450986) (lf 2617368583)) (node (lf 7449436199) (lf 1135039060579942512) (lf 7449436199) (lf 7449436199)) (node (lf 123709085573325) (lf 8855301938875533361192) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584211023) (lf 127557509644344) (lf 7584211023) (lf 7584211023))) (node (node (lf 927828394254614662) (lf 3375485) (lf 13154877508) (lf 927828394254614662)) (node (lf 11437512781245968597014) (lf 138550679928886) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1007709) (lf 9371954895824997842998) (lf 1007709) (lf 1007709)) (node (lf 66528306045013) (lf 91268860657676) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1302559) (lf 100066497314844) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 1116985074618007580) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 9372081032898448162936) (lf 1892581) (lf 1892581)) (node (lf 1007731) (lf 1098959680723943444) (lf 1007731) (lf 1007731))) (node (node (lf 57728185999399) (lf 1008913530995081268) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772278987) (lf 7084360459103108497438) (lf 15772278987) (lf 15772278987)) (node (lf 136904835915945) (lf 130856850292846) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293461) (lf 93469494558756) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1188989886728839174) (lf 3539285) (lf 12617908272) (lf 1188989886728839174)) (node (lf 3691421747) (lf 16107044892) (lf 3691421747) (lf 3691421747)) (node (lf 680003) (lf 9298167911833444024360) (lf 680003) (lf 680003)) (node (lf 1144046262788341966) (lf 122609506697296) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 46732801187861) (lf 1597468) (lf 134153572876356) (lf 46732801187861)) (node (lf 66524279136309) (lf 136352864600136) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826971) (lf 9371864829330008408128) (lf 1826971) (lf 1826971)) (node (lf 136905641205973) (lf 6494001589552452780046) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12953329823) (lf 138549404860444) (lf 12953329823) (lf 12953329823)) (node (lf 117111747289221) (lf 1008906378532012060) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 1004393985764278284) (lf 7315726437) (lf 7315726437)) (node (lf 139105067245757) (lf 103365100175396) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 128104447402121) (lf 1135014320695902262) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947084) (lf 9371765731446508404766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579047833768) (lf 1071972720797663268) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260709) (lf 1098981674178215972) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 801731996895559718) (lf 1335435)) (node (lf 11476967565) (lf 1135017070347386952) (lf 11476967565) (lf 11476967565)) (node (lf 100949364644900102929465414) (lf 9298113863140357341214) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930661) (lf 122608298573866) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476787339) (lf 3342691) (lf 12617924658) (lf 11476787339)) (node (lf 64325255864357) (lf 109962437656616) (lf 64325255864357) (lf 64325255864357)) (node (lf 974937) (lf 9150503893848021368884) (lf 974937) (lf 974937)) (node (lf 132507192074449) (lf 13959323728) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159251) (lf 15033172003) (lf 12282159251) (lf 12282159251)) (node (lf 16980091061) (lf 139652204838996) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 8855355999663247949896) (lf 15101305037) (lf 15101305037)) (node (lf 16712130803) (lf 12617629710) (lf 16712130803) (lf 16712130803))) (node (node (lf 11342749829) (lf 1080971123556745246) (lf 11342749829) (lf 11342749829)) (node (lf 57729259970569) (lf 1080977167783411740) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 116008006647822) (lf 7449944167) (lf 7449944167)) (node (lf 140204310388927) (lf 11946688562) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 846773498377797674) (lf 10000343173)) (node (lf 1062952877965000868) (lf 1080987066810892384) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1712209) (lf 9371756729744811786280) (lf 1712209) (lf 1712209)) (node (lf 16980517101) (lf 116010422566962) (lf 16980517101) (lf 16980517101))) (node (node (lf 112159649513604) (lf 3228021) (lf 1062963868517138488) (lf 112159649513604)) (node (lf 846776247694688404) (lf 131953475846196) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1826967) (lf 9150449851752004452406) (lf 1826967) (lf 1826967)) (node (lf 16846332147) (lf 801715504221143048) (lf 16846332147) (lf 16846332147))) (node (node (lf 253979) (lf 17046683683) (lf 253979) (lf 253979)) (node (lf 21475369008) (lf 954849988058529820) (lf 21475369008) (lf 21475369008)) (node (lf 1585320401457348696) (lf 8855446074954330406990) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 13872496543862660726840) (lf 9002749779680795328532) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1035920284480454790) (lf 1134999473395925027) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035209) (lf 6641584558137745408030) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642281) (lf 950367283447365652) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178761) (lf 1062977066146562152) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3490125) (lf 134151828045866) (lf 11208302727)) (node (lf 1450033) (lf 1144050657881211000) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 9150503887250951602216) (lf 132506252353743) (lf 132506252353743)) (node (lf 110621361578709332567834702) (lf 1728568) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10134659219) (lf 3473789) (lf 15570796648) (lf 10134659219)) (node (lf 135802505322675) (lf 113262583201856) (lf 135802505322675) (lf 135802505322675)) (node (lf 679963) (lf 7527172407557188288576) (lf 679963) (lf 679963)) (node (lf 68727329169461) (lf 103363488710668) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1288081172555022350) (lf 105557613084700) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1630403) (lf 864790088797028380) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 950340894362599432) (lf 1876131) (lf 1876131)) (node (lf 16980599019) (lf 12617678868) (lf 16980599019) (lf 16980599019))) (node (node (lf 31338833158153) (lf 1080971125033140276) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 8264952079822667284510) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 1004393987374891044) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440925) (lf 8560081973902582349860) (lf 3440925) (lf 3440925)))) (node (node (node (lf 110512261111943) (lf 3539287) (lf 8707800048277673082928) (lf 110512261111943)) (node (lf 100617462112403) (lf 92369580261406) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728659) (lf 9298275998224501112872) (lf 1728659) (lf 1728659)) (node (lf 62129856946257) (lf 130856850538606) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14295408787) (lf 12080930868) (lf 130855843250256) (lf 14295408787)) (node (lf 35737953542185) (lf 116561923440716) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056395) (lf 8265096213702441074752) (lf 2056395) (lf 2056395)) (node (lf 139104664461493) (lf 91268994875406) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 123158188531870) (lf 756694358199435294) (lf 123158188531870) (lf 123158188531870)) (node (lf 8412670170696942895236) (lf 918839882200645660) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 950367282910494732) (lf 7315693637) (lf 7315693637)) (node (lf 139104664395965) (lf 11007164452) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 128104984289417) (lf 927847087293972544) (lf 128104984289417) (lf 128104984289417)) (node (lf 121510062301381) (lf 9150449838557864919070) (lf 121510062301381) (lf 121510062301381)) (node (lf 8255283307) (lf 1004396186532397094) (lf 8255283307) (lf 8255283307)) (node (lf 3227943) (lf 107763145932836) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p41759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c38f8572a5731d5494d92b7a25e495a95ad20102b54ace3a89250a5631d5492852af906a20f447388950fca224c0ad84d90a7d49469289256a3fb47f447252ad8e421d1a955c66908694aa629a832702de140c3d1526fa4de1f92953c4310ce54a963b187610ae54a8e23e87610d8d4a8623c852309294a7e23c8494a53b0db4248529b822248f294cc50d0a5220d444588d7067e1504346876ea52f02a40a8529588f21242949c89511254a460718284a51f04f40a7528d8a421e1a90ac5db24294a2e3f288e7251320d419f51b98b4e161c8dc5287894214fa942d09f1ff24a0e14890b2a50316243a5527f84ee427a93ec6e90df215ca93dc265068149ce39085350dca1bc43ad9272a44311d49105279911a236c46c92778ea61db293ac277213149ce3d092718cc219942b952698a5a49a2937c8e71115488e2969222a4db14dc191926b824605ba934c53f1116239c911c7e511ca488a926c52d2499489628d9224a4ab14c492a48239082208a933d11524cb0cf4931c893112a20f2930c5e70e9521be913886ea4bf222c92ec8e711c9496e293863d0f11496607b922ea4af14b438d8790a4ab14742a452538f22494647288e7106a0cf2927c6550f25493628691f72456236424f88db111a14fa925c13f0ea614bc0888277062220b446d87e702b5492638d922aa48f14c4904524584ca0cfa921c38b078d49068a6876ca47f236c46c523d8a5e04fc0ad523b91ba21c42455239911a445291bc875112a23843b65235875648ce43788db109d48c63a9876d229a4452438c8cd10e148be28a922d88ea13242459159222948ae296875123ee1e44914c8d9244f236c47452258a5a1d448fb88d911b61f9c474922382b612c43c852218916487e43888cd0fbe053a90ec1772437045c09852198b4e1e8290bc76d0a7e45368a688d8a42b1c8429a85cf0ae61d8c33087a0a427046c098521188f21bdc8ad8572a41f1b9437885728fdb22543f6520d8e4a1d1a905c8db0fb948262908548a40f13143a35205912622544675203a242480619e91ff8fca47f64738834a3f7046c39682eaa3f314d439087a2a3ef1d443b651f5827644840a791f38fca47c647387daa30b14c48c251ef8e4247b637d8746a3d7050c0b741978076065a8f4c52306da124a2dac5b70b6a131a8f3c6130ce1479639687a2a2bb062c2db915c8adb15a42b680e90515478e2b6856100be06fa8f0c5890be1468e8d187f2a3bf028c28251d7831e475a8eec5950e0d476e2d681f5234947662d38670a3af038c15a9186a3ab059c19551d38faa22d43fb51d18a3a12528e7c7250bda1d22423c889108d47363018628a39716a42b951c18cfa47028e4c38f004d471e04680b6a38b063c2b085690386005c14651c3831e005400e81c30ac60a328e0c5fd0c4946fe04580aea37b16242f951bb809a123c08351b98d3217ca8aec06b0381230e026915c8f771eec46148a3918a228a3e4c8d50f9146de2b486708f571eac00447ad8f5a00220b5c16b019946d634285c6917f22fc8d9c8c511590e061ae840b070146c63e988c50f95202e469880a8f1b13fc20947858f0a13bc3c651af80ce131a8d6c35d070146ae03584c6a353169c2f951a78b4e17c2460c8b51181469603281bea347235440148b18f7622c23fec8d30ff946860c4804f0b3206a23ffc8a90c4d1ec63d887fe913f15543dd889ea33f0d7c03384330b620e5a305c6090c1614128cec12505dd466e3608706a333202c4698824a32f0d74027859906f9457e1ae804f0b320dfa3ebc0fb0f6f1edc3eb4007830e001c028827d0592070220bc18703ae0b2c8af800704f9104620b84ed082146563149193816e464645787cd91121f328c7c7cb231b2314422518b915a1fd646287f4a313160401b819aa30f1b04145489b8f62226c2aa51858a3a151a8c1c8e70fc946062c8878281ab12cc3f488cd10f5034e069801501a945fe36082b30e1545e68bf9179089e1104587517fa2f22bd42228aeea2fb2b0458d86df165d45d68ba839f21ed45ee8828735218d45e657e8b0308922bb28bbc0a50a0945d676187351d9945ce04f860d042545c62d986070cf1214e1a088cb119a20e22fcc8bb10a517de2fc85570bed45be298916d88f2131a8b5c5310a9110ee299843aa2d30ebc26351678c2619ca6bdcd7b1afa131a8b2c79f0ce9458e893817522c3050c013515f8b4606ca8aec35d091e16541c0515b8c22183c2825159911a173646d886e8b9717342a685caa2af050c05351558a2a12248a9c14d22a321c446687dea29f1f748a6c8db1119452e1ec843c90d314d4263879b0a091ef63de8868a29305f459c51478a62116c89f84ed0a8945160828132895712c42558790a28714cc1c583d108aa10da8a0c53108b610ee1c5843aa27f0e2c298845b086d44f628e8521183d44ee29884610a3e151289cc3d1081944de362828a8cef184c10946758cee158433a51358e5a0cc2899c52f027e1d540ae91318f2244be3f6889511dd44b63978572a25704f418851298c061892893c11d028205d2892c5890bdd448e180833ca24314bc09d9112a23f18cc3228572a23b0bcc88dc27705a9446626080850789445e13b82a8a22b14a426485090a7d444e088815a8137025c04d8504a223038c144510f8302065a886c045017d) (q (ReplayFast.packedGroup 6 0x62c0e041c38316070a2a3c5310a8d15162988544837f062c0df41bd831606f20ddc18b0375126623c8498892711e4249449788f2125a1eec36107b90dee1ae837a86fb0d741be44378a6610da2a5c5310a950e5e1af83968427063410944398a6610e221ac533086910f6299843c8f5314d43d447a18a6a1e823d2c5350f490a2e0c7828a851b063c1464289831e0a22142c18f05090a1e0c78286a223063c888540d823604d20b9c53702e505b629b816c82df14dc0b741718a6e05c23d1c5350f451e9e29a87a6a8171d6c8fc5409864a4c5a951c7272545476e0c591daa24f14dc8935407822a04ba969c7470e9a4d3438f92d2a80b1d8c3b08665242a49f43a641758a6e05d2a01c2810ae550061c684c6a7ff0f4420953fd8bce1d129fdd2f90e794fe6194926aa7ef158c2f8449188f21bf424852198e5648629fac6fd0dd649c29f9c75b23c918b631692f6a7e314cc1c584c6a7df1b243a44feb85420a8c7f553eda5fa1f9a9f5c3b7098d48ee36f923aa7d314c428f84610a8d4f9e29884670a954f9644688d991b623649f1c51b24ed14fe28d852927c214fa8d9c627108b46cc42253e1911a1f7646d87dd27bf146c94753d38dbe4f4a9eec13b256d217e44a885ea47711d428d923aa7b721d447052d58a624b529ecc58d0be548ee3b680f724754f5e0d69030a7ab1c843a3874b0dd248523f2c8e70fca444a9e9c51b26e54f46294853ea79f130c1e353cd8da64f229e5c2fd0e2a1cf29e4c753242d4f1e1e8851f08ae10329e2c7130ea2146c36a873d11924f0e46d88d90ed94f064648738a77f041490953bd8b7e4dfa9ddc0ed253d4ee60768130a76f4ad4250937ea587132496153b58ebe1d742b953b3907221464668850a763225c9d7d28f0fc721043f153ad8a424bca988c52d0eaa4c429d5c73f118e4cb6473852d26594cee17c933aa7531344961c13d0a1e14a43aa92c30a7d2036462880ca74f481439f48e591ce23949cd53a591164e8e47388e527431d54927539f8e4a4e7637a8746a7371d5492b52278e364e449c1882da44e20b29ccc50f0eaa4e5e09e9269a4d24e56250849f22614e4e392874aa7231d54970538f8dea1d329c6c4d10eaa49a29c5c2fd0e2a1cfa9c4c88d11b61f740a851e58a6e0ca48f253878dfe1e0a9c2c86110994e0e3aa87918a5a1e42244c47509114e06268850f25cb1c4c3aa852d25c94c3e297930ea6ff14bc1a088351072239c46687e51196056c258873ea6fb053c9bdd20b106d207e3f488cd103e4cf29bcc3850751488628a9220a6ef0be41338340a6eb1d2c2d584c6a6e703dc910537186ca0e8a9b7c0f7029d4db614d814ea6d71b249655369901e1ed600488890f6912563808494a6cf161c2b952cb88f24b2a9b2c47501da122a9b1c0a90299444e2979112a5570e2c9554875912a21d29b0c06701a121864738860a6bb14b4389935ca6bf14842a4c53102f215229aec6550d2e1e5492e88b6a6b71d149519214a6b3139426b814ea6af118c208534988f24d229aac4a1093e0b5a9a9c475099a03dc36d851509154a7623c929ca3d311e48f45351912e20fc1a148bb8a524ba49319122917322ec45c534f8a4e18f43c1534d8e46173c3a2534b8a4e1e0a248c37109214d0e37a878526861d1a9a4c6f325954d1e0d69018a68b096c785449588f2149424a53438c6e18b495d53418a4e1e2299fc30526754cf60d682d6a67709841a048019176200295ac52f25694ce623c8494a66f1c4c3a89252a66b1cf4174c2e911b14cce891931b266348fc41b532f8eaa44c62969130a4a714b4929532d91ca1e42995c6d5242d4ca626184c105d54c9e1e885049127224c44a883d24894c9607f8026a6471bac2b953218a5214343a892e4a63f03dc28a86db24410ba646d88c885cf0b9c26282e8a63b1f8444a88e0a6371d4c98cc6d50ed94b6696c8738a26344c40ad53178e5a4bbe29a92eea62b03b40a7531388ea1b4c24553118e26494a987c15b261b47fc1a0530b8862034a8fed1fd067d4c2629492e9111a236c3ee850f260f03b4947526b89e213a493553058da649da981c13d25914c0609a8131007e4b3297fc7132455485e29484d10a1a485a16ac2d5103b0c4440e92fd91b620b297dc47506ca121a40dc8e710354be692e88c690f3239c43c84b2a5ef1c9c3958572a403480494d52f589ca495a979c53108ce151241fc841107d4bc647688679176219a977c75b0f454bb638085250f0d4ade29792b6a2371c5417b911aa5d70c6c1a952e989a2143c29f52e78a521c543aa92e58f22497c29f52e385f614a4268850f24ca14fa970c277225543762de862121b912560828494a5bf134c2de873ea49f14b4927453b899e114c29d52dd8b5a17ca96dc09b004d375e33a8dd6a5b312b41d452d78ea2495a96ac51f08ca1512969c5db0ae64b46316875f0f05488e09d875123e3053c8f89222a59f47c447252cd8a6e0c8c966805d02e54b3629b832324da47ac0a08026a56f1d4495b9112a597149424a52c98eaa4b0a963c27505d54a1e41a883d11ce22543f28893250e056a962c52d0caa099419f883511ce1f94472815b09621e528e8c47923a14b0e29692c28fdf21043f752c39116224c47388951056239441e83130f26093419f52c18a061e1a95fc7e905aa4af6466881ea577) (ReplayFast.packedGroup 6 0x1d2c3d187a70df2553e2d392a4aa9b1e8c3d392ad0e961d8c3b0954b8b4e16242b95549827e1f963f2888aaa8f04fc0ae5545827e1d5493445e58e261cf22ecc5d90bca15caaa1c58f2a83181c2b9487f90fe211c1b4553f8bda1d2aa9ec325254a1e8aa9dc1db20d954e642487faaa6f19b43358572aa6b4a7c94a8783020654ce2c8837caa4b1e843269525084954c60a180c902d954be09d815aaa5b0e5c263552b91ae1da2a94c75310655426428885707520424a84552789621ce2a92c86b0fde0572a91c11125ae1c6c42b88eaa97752ec0ac552182b21fac32b88670849547e8c1815caa3b1b54872551b8b1244942b18706aa3316541bc55178622545641888e2aa2753fc8a7d14f27a1544694993d08d7f1afc383550f8232021aa86c5250de64b4aa85c2f70e7954260378134aa0f0e2c21a5505a76a1e0aa81c5232542124c36483632849540643d8851284953fe09d814ea9fb2384a7dd2930a8153e603d8119026553de33487a08c5b18dc31654f5879a20caa79d4e529e3131409854ef8bd24e3aa76c04929d716541bf54e9a52e1052a73c385283953962f4874aa8a71424264844d06ca514aa2cd4590915538e03281c2a9c3170c9c554df826613143a554dd88b244e23ffc5550ffd536e390874aa9b349bc29e54d78c361052a6ac75b29a71c843d054d181da533e0378136a99b03b49ef47b9898604ca004c7b90011532e2f18572a5b3214443d92d88e1f0e1438754c9810a04daa63c599235953160428132a987045c0bf54c1898a04d2a5fc867112152f608b8134a97712bc21054b988865072a5bc51f22d552d636493e2a9670ca40b754b18b4e19ca91ac3650a2248d424454af80920df2a56d3db0ed152ae20f92f1a5e21e5aa54c4c502dd529e22e946aa94b17a43a654a382461cb419482eaa94313fc20a549f8e5a0ca43d4549d8ea2524e3899492a9371e84326815f0846526643387eaa92f4ed428253658d924d92a4ac4b10e79524e3298796a923010c01e8410a91f14842a2548d87a615caa45c72905021b1aa44c4e10f2d521e2728790a5eb460c92e92f522255216364929ea90715cca40c3d70cc610d246cc8d911d151fe2fe85770b92189c44288a0a8fb1c4c3cb547b875648ce9198486a897047ca2554798f561fc2a3bd2f70f4151d62428738a8e71d54a38c7130f2151be32e8794a8db0d8c20853bb8d924eeaa35c38b086d51861b29460a8d31c4c9905467870a1082a32c04306f54b6636985bd25b1458e0929162a8c71d443b454618a121b4c88a945fa2b2121aa2ec7790a09516e28793d10276222c8c18158a8b3173444693d0a8af142436d943ea8ab10949788792a8a712242e6888d0a7922f643e88ee8f7b1ef445e5451823a009aa27c713289b1d443c8544b84fe03aaa24c59506f9511e1e88434a88b0e14212470f8cae1092384c70f0ab61c228d1d10f234609a2a21c3cd084151062718420a87f14f48ac848aa87b0474075543b8b66070aa1cc7f5221d50de0608420a86b1d6c3d254338f6a21faa18c72d0f4550be2c5837ca33b06d48ce5425a84a1ce2a16c51d0a8950ae3108690a85316f41d554278f561f42a12c4ad0745508e33494218eb61e82a0fd3f50f4150761e6841ea8370fd4270876ea83313043a5538d809a0df2966d2cd01654dce32a8794a5d31d4492752e78b160de2966c7af0f954abe3fc87cd01714aae3928748a50f0e2c1e0522d807e010c2495223824a484603084c6a3830dd494a518981da125a8b1c11f004d45563739210a29314549b948e782464b3246dc51b2445235629492ae91a714a494340078316001a466c53722c5232e23a9154918b04fc9c648b58e364cf2459c509245922ae26892e6914f0bcc88b489d88ba4aaa0cbc585032d226628d91f6912b14a497448898aee4702443c181231121060bc914882bb14bc0ae45438a52150a13ec18704f90da61ab836886d70d5c1b54195830206520cdc181033510862958420891711d4245448788ea121a2a0c5290a810566297815882bf14bc0af47938a5a1e4a3cbc52d0f2d109e2958426884b14ac212441f8a56107a211c52b084506660c08198832706040c94831908220c240cc841103121f644a887c9097225442547e1912a1f8242ac89510a91ebe46287ae8fa723143e947c3918a1f0a3d6c8d50f591fce46a87f2910b23544554857919a215a43dc8cd1195205e466881690b3236c42c485d91b6217240ac8db102920ce473887a9057239c41547b990661ee2441c833114d212641988488f8b22243e24829916a20a23eac8b50fa9155646985548f57234c3d5488191a622ca2aac8990aa921fe44e855489cf221c273487d910a139a43dc88109cd216644184e6896721fc259485790f612ca425c87d09650f3e42b83ce8f7321641e7438990960e22004c7b900111ece3d980088f5f1ebc00454178e261d5409f9130a82b168c0d9c183036514ee294853a82b714bc0ad453d8a5214f2a09c01d05154a76291929ca823045c0b747958a5a1e52248c5250921486629a9218a3d714dc8f55291831e4a42904c535241146960c591a4a2e706348b9517f8b2e45fa8c3c18f230d503e2d99166a29714cc8a55137831e44da33bc18d0ced06a60c481a886f30d741bc437f86ba0dfa363c47d0d8d03ae23f80ea8383))) (q (ReplayFast.packedGroup 6 0x167cb0781949baf1a146dcc59f0b91035e032809501ad362e71e8db90432362a6dcce3d1d0a14cc29a85372d4e09bc1a480d31bae38a412c8db8ad4f14d429b8330ad4b5a7c6fe46358c6a15cab4ec5330a6a184cb4e56a18276143c0a6569fad3e0674b5196a127322992b51c535155d5a8629b8a7ead3f06742988aa6acdf1becb37555d89925572b4ec5b30cf137fe1278dfe954701740674aa18a6614c45538aa308862a82b4dc5b323493fde01981929cb314cc29b809f00ca035a169c2d31cb238bc0ee8de69c7316fc13182fd20d537ce14e8ff685a70b4c71c81e11bc10b4e0ec81e71be50b4616984b105a15a6601a8369231e02c2b4bc02d221d5a560358065086d5a4e2c0968d2d23462c313568f8b3e15ecb07968ca54f181c2d9869b254d5a36019910e8aa30eec8cb454d8a9a154431347c790921f1ab45c65d0f255a261c28447084158de0be81309a6313143d087a30b660b8c0e142898d820a22693c03d2c6d347e6938d1f088e34c268dc4511a35347622284491a39346e22584531a35349e221844d1a4d5a1e303864aad0b3ccc7bf829d1f513d9e7b39005053a4302b41c5250de64a52b40c667072210d28abc0c922ad525e2939496acff0ef42c5804306fd59be08292a12cde125ab3ec5870b1e1d1204ec0e1013a009ab13c4cf2c4d59ee2678542acf31274257853d24de056aa80c4d30b7a5402b3bc44b0ca659dc3cb849f095a14f4a5f841eacef23b447788672526107c24e853caceb143c93293d0ace7133c22995b8ace3178c3a4566f8e4a046cb36c7491f8b04cc7e0c0430b160ef41be4f959f8a3e543458fc0acd725c42de8960acd322e444856678b2216543c25665858e038c1465663820e04ca0b0c161013a0332b30ca470b7a285ab2fc26b069957a611f82470c2657a2b2eca312cba28642288a10acbb114c2268a269463290450b8449146150fe264943eacb70c74869565982ee05baac5c4c92b153f9e17e8fe6acaf06b454c565588ae1512b29c17d248d594613b9096a303149437e918125294e9e09e9148a12b0a447bf4fe789a216fc9d393d09fc7329c13b8cd29e9f00740834f4ba52a041a79bcf4b1e9e3f9c1508f369e9f0a7c14e8f4e9e9742547a582a31fc5593e84b90a70e6a428ab26c4cd263d592e0228106a9c716cca714155ab9e443a0a5c14b09b20552b24c5a90e61591e26893d0ac8b23949e856438a4a18dc37e8782ac83108c26ac4d50a7958fe3d287a70e564a92b1ec50b0a7958ee28584510a7958e60249637812a02fab1ac6c9253958ce04c80beac631ad421886aeac5f012c0278492ac5b15942b58672ab4f044438a84d111ca569c9e848e591ca222a97ad2f527a118b63c4862d0f0d58ae231863d0d6958a645c8694ac4f143429e562589c2107ab11c87b25bd58862c78706ac3f148c24c561d8e0e16542495559aab24482b0dc00b017d130e2da81c28243449c0908175119a14041c984368243130c090843707b2009ab0cc0450092124ab0bc65d070a0f34a55541f8b7a4412316c75b0c5a507a8b0c11d02e605c40909160ac2b4bdc3d35613812a0342b08c45d0cd21acab07c5c911061feab06c7552b71582e04f8676ac13130c1e2555baab6444ab03c5690e15208e9cd88232235581638d9320ac074fb4188411d828204740b756018dbe22caa2cc50928b157fea9c8368a87b0504a1e55fd850e1b143608786abf704fc3a995e4abf3149c3248788abef192420a42a9a6a603dc13b82a8abeb172403987c5114957ce218846eabe300f405f55ef879a108aaf6c23f2bd7091caf4c0990425575e31f87889043575c410929aa8a30484a2855e799b61b7c64555e584ee2074aeb54a9a2d613c427783272952578e19387a2ab47147cad155e190f61cfaaefc6210ea61dbaaeec3650da643daaedc3651f7557661c280d4abaf044488d48218fda2082aeac6d527914cd62869334aba721f447055d18a261b4c91bd2370915573e3fa87caa66b1b5499a55cd8c7e091aae5c63f047d572602691acab8f135c9e855c58766131aae1c5ab0b52131aae0c509091555b62c4956cab7f09dc56855bda1ca56ee84f82991ff156e6ac8853cab6f14dc29a8334ab6b1c4c38a8ad8ab670d9424455b1a7b647daad7c6db15854fee36a875127f61e42ad6c73d240a14f2ad5c7130e2a335aad4c8dd0ee1569e26c84d72261569613582469047208c47855a388ca151aad0cc8b0da6323299ad3352635567e09e851b02a153fe28794feab3b044446a833caaf7143cabd8894ab370214a065599902222c43135597827a0542a6ec63d29b95656389875127c648a43c855938e4a4982ac8d32d1115563e0a7958d8fc220ba8acd15926a5562e937955ca473482c91c55898a4e18f420655878a2a4ec488a481989160aa643b881905515616369873cab0749749c155818bce0f02a02c7210f4650143d3557f8b5a070a9f0d3e1222955f628a91152af7223490594feaaf34f8cabbd23f0fcd55d689087ed11de55ce38d9372a65f1c6c9975571a74a4452ab7c09f004d55b62c38784aad71d4491d556989da1512ab3d11525eb4bd4445556588b210e2ab1c043235955861b08504aabf55249e8555d8a1214f2aadd26f222955668978794aaaf536494d55558bc61d32aa9c6df24ed554639292ad064a) (q (ReplayFast.packedGroup 6 0x119c33942ab84ea0c54105824305560902b65c11b2c6d5b2617d9202ad8f1334b44557d81ee55f2b62c311105e4bf43f688e92d455b0e945815cad8305f492a56bf8e561c9c95292710f495af68c1852f0ea648f409f84a71065451608d808522895aee03083b1072d5a269e984e5247542b61e69688a15711ec1af8721098d3b7e8568edf07e642aab5cc6f50f09278eb5c89d30da6278ab5cc6db0daa28eab5bc4bd0a0948de36f9236aba31324ae856b591d248fc3b456b391d248fc8fb56b18a3a4a52b57c6d3220d5aae18c8352ad530d742b7855d09264a5408287068ecb1d94282448b8da6122a7abc129098d3cfe79b8f5705223cfab52c67108795986b308a40878b0d741af83c4ad4704fcb4fc7912d3b12c40ad567784e20d4aac5c53508f60d7ca37c72d28dd562622c9588944710fca6595891427288c221844d1425288e5118447142156261ae83612b1156061ae83610a4e18f420a554d8c7e0c7c3c254cb86ba0d7cac053898a124e24aae54ad88f60d7c392946f8236131aa25d58b02b54a1e09182eea4bf0c948fd5171833a09ac1044ff581ee14548fa4e998dea4ab2748d09b215e0a447fa4e8b945e28841b28a3c8c135a1c32586090f413a26905923f26b21dc2245c513295a122a73fc45d250d123e28e8492861f123c1bf430d861e13941864e7b8bae532a307c5a70c1e15ca3b9c7212a991dae3b584d70ee539e608881589cef1504937815c9ceb1fbc478946e9cd3497c3c94381809216441c04e5983860812728c349066138d619b85350a6e0cc47424e2f8a6212fc29b8e2582fe04c26cdc3371b35388e2d681bc9ac307dc6b04e1f8ff21f140384e1180e638363e287f89bd30f343a896769bbf0efc0434d6f94c629a453c8a7d2b4e29d26b5c5ad038135862d6805f0381035e06b81c5097a14d425f85371ce60c641988e511ac208a46b78de91ad60bba6b0c4bd097e35846ef82ab05d535ae0f081df1cf237446b54d6f838a39446f481c903c2077c6b74e098b6606f2701c0fd2895379e03281ba9bc317f43134ddf838a38d472881cf03ca079c6b7cd6f1c21359e01f80869ac716b46ca4d6185a635846b38e2f0392077c6b14d6185a607146f08de7039e07946ef8dd11ac1359e0e281c703b2076c7048dd11acd358e0e282d31c0637446b14dff80be06fa6b7c1bd037616b402f8d6e9ba7017c0dd4dd180be36d62d681be98cf14cc29a8c6698c714cc29a8c7d0cba318a633c65718cd369689787969b3735ec6e84ce1899e338206bc0d71ce5319e32a8c669b2f573c0574d95837e006c2b94aa18f9a02ba25dc0c702b9035e06b831f0632067415582b9056e14d429b8aa1097635a659a8b5b16b22a8e09f87550a1a49a2550c4bd0a6a14c425f8537179631e495c8c4709d30cc417544bb89d24a7c25d85350a6e2a845e992c317912a869cc96a2897714d4298853718b62f0c62e8c55169a088e28d8753272d035e06b83190a6a14dc1988de881af035c054828f032200cc7fb87f90f8a12ec11196a91542090430d8aa31b16366a550d6a9044612ec14780d71fee1fe43e287cd00660c6429985350a6214dc1188d69011a05fc6c7805304b201cc059839907be11ac550826d0cea45e474e4aa19542374a6b4c5330a62388c6cb808b00a602cc03983df07e20e642358e2084470c6410b8d690445362e02980709ad30c6429a8537066235a473f86772d3a027c708824f1b5135a612982511b52396470844bb81ae0c646b484bb0112022c29a8537066236946d44d698a6a14dc1988d6a8977035c05481910976186c18c8033051e3fdc3fc87cd1b1635a41208db50a6a14dc6ff833101660f7c1f883f31cee39d41dd85370a6a0c6419885330a6211a473a8fc11b2937fe1478ff70ff21f3401980b307be0fc41f98dff1d123f040218e990d1638341cc837d0ab2084a706d68f0cee3a726ffc3f307be37fc1cc83bf07763a2c345968f0cee3a426ffc5330a6211aa6dac0d7063212ec6c58d69044536562998535001a08441be85570cf21aba6b4c2171ad1362e30d8191015214d429b820b04820cc46b596a91b52095412c8e111cfe36160f98d7d80be356e2d981be89770c646ad84ba9af714c429b817e9ab72a8c18c85310a6e08c40bf8dce95470c645518d5b097714d429b84ba9ab714d429b82251ab535a629a85371ab70cc470f4aa381ae2a8c054819104be082c120824d0a6614d473f824922e23842551c3192d4d12ee1988e7a81af2a8c18c84bb097a14d425f85371ad2035c5518319045e088eb538e3481af2a8c18c82231ab614d429b83310a6614dc70f824b049236a406b8e109ad30cc46bd42238446356e29a8537066235f2551cd8b2d562a8c14796a5005a064c3f887fd0fe6200cb4f8d5b0a6614d429b8d690c265a7433a86790cf6167413483371d0a0ccc1648e1d1aef01540d94d73874217226b4d6ab1d5d356e12f8d5a95475aac6c5825f2d3e2a8c6adc23f2d5214cc29a8d5b22e235a46cb82491b2935a61258dfe9ab738941258db495475aac6c58d69044e36146ad85330a6a14dc8b88d77049e35cc04f8aa29ad35aac6c5825f2d3e091c04c8d689b4b14cc29b8aa29ad314cc29b8e691ad25a74706824f15463692b56c5330a6a19d2b55cd8b04a63694b54c5330a6e034ab07c57b0d0a) (ReplayFast.packedGroup 6 0x31c21158098a2649dac03c8d32489601617d9200b0071d4cb82876cb00304ec0ad814f2fff04249dc5263a4c65fd2bfec265157d5fee22b8546aff303b491046bf89fe13bc94e836d0d7e163c20657f78a36053abfac50d27a156b626895ac8f7b1a5c3de8424afe714148ad83dcae1b1b54180833d107221eca4a970d09b24ad2a4ac4a1292955deabb92b4afe310b426357e99116225c8c1882b107e5fa2bf7c3eb0edd578625895e0a3bb124c8ee929ea837145ca0d57eda63a0542bf5cf971d6e076c7bf557790721284abb57e9827e5f9e3a997e582ba5f8e19f97e184960c4abefc33706423ec2beec3e30edd17e622785f8afb7133436d813b2291510e2219442afb30c141808c3cab3b134417d959caf5f0c0cbd757d78b7e16f46275783af065f42beac3652fa15f4e55982f7158d17e628883650b7a17e2be8c4cd0a22121aa00c72f28015c868c18111027e54a40ac83cb2e415f3e9168132a76f099c2df8305276d5f3629a811b0e5a45b41d881328bf3134c2fc57cb823604cabe4c75b2f8f0cac3d157c582365312be1c51724ed5f0637f86ed0ae55efe269851106ca121c39a83a2af7b0c0409f97bd09424ad2bdec13f0602448c95a957710715eee22f942caf7348642f757b7818e5492bdac30126215ece2dc86c90e715ec62279370af4f4c340ae542588b61512439d1972f4e0df22fcc48710e617342fc88c928495ebe2df873aaf5b185c1ee513f827e49dc46b91832d7a0f2c89f815caaef21eca4a4d45aaee4a6a650cd45194232babd5c38b08b60f0a8e4c35f23915ea655286d315595e9e2c8823eaf4b16442c383c0af471f243e057a188be1512bcfd2710f415e7639687a0a27f030489f579b86c61b24b585799a82e327239ec71505f61cf2bcbc5870bdd5e5613385bf276d5e4e1e69232af230674ae6578f8da61db2bc6c6fd253d5e2e2de844f0d2d5e263ad95d6af0f1d5445e9472ae1311140639708af0b1114063815929325c22bc1c86710e55e060239734aa2f545c93b4d4599421b6c6a2577f8aba15942f847318aca15bc39896f68ecb15bc2b583610ec95df62ae85650bdd5deeae185eead4b15941af856b06c25a922afc55f0ace17c2bbccdff02695dde04a9774999f57ec667577580ba0332bb9c2ef05ce1ca4145577184d60d4abb7c3bb07720824a63c04f298d5db61bd8379232e010c2c58208aed71a6c3d05769879a5d9e91988e8aecb599c1bc53ab8e261d549d55763809606a20c2c185030e0c5abb0c19d058d5996b3282c0aebf0254066575d81c60a2abadc72f0e52447abacd2b919115d5e0dd81bd00d216d2baad1d12892123aba9c3bb245a0df2ba8d163098d5d3e92e9572ae9b02941094c6398c63ababa5c189031a08f2ba4c3d70a0956960ce95a4a85f0ee4a175313899a4c4aba3c593035154ae1f4952aae8b1834109574384de0d4ab10c64b2c4150c61929430ae8315642b487049eab0b6c1464f4d85ce0bbc08f828a9e7b080cb8d820885bf3d5479e82911e990b7616f82dd098d5cfe39687a6aa571d4ca94952aae7b1b04383464b8ab615a432555298a5e54a2694c4cd09a634a2b9dc4432c795ce6a8888e0ae6f186c12157358b2e06a21f3c3e711d14fee38993faa8ef19a4a3b4393872610f2b99c75b0f115cc6299838b22d95cbe0da8026ac2316541e05477913a584427f83d70bba51dab96c4d10a161b6ca2f572b84de0d32643c6d30daa321ab94c32506995c9e3188572ae4b5454189572388862c2ab90c0c10879542e38a950aae3f017c04343e7a47e173428b84cd0da6121c1f39232a8bf11341b2945f0a791c1e2cb870699431b4c36a8ca087cf0f9c3b4571d8b1e57b2b8dc05f0385581e2ac9606ae33062415f5717889a2bd2b8ac61b0d921e2ab89d22d025d5c46132865706761a5c45c883aae1f16f42df8a9eae1b0cf495a883709ca48fc98c570b8cae5c243de8694ae13195caf757078a2e577cb82d331067d5c0e005800d01995c0622d9242a76f04fc9db56ffa9321082b7ec6d52df718843b545d38ba6177c9524c93adf61b543698c92adf7326c36d8d04adf3067410056f786be11ec263540781fe501ab7ad0bd218a0fcc77056f3831e062c17656f1896e11f414582ecaddf12147a256eda1923d6424290bc80db0e3c03656eb878e0f0c2c591acadd3017401e8086adcf11442228b0cadcb23a497e8310a46711d4288885892cf259c4b480268e8325644ab802680f348cc1d1407780ee000403c473b8e76127c3a056e3a4ba51caa94c13f2a51122e266848aadc30b1c15f86c105195b7e4c4898b004d5b762978acd15a62b5caef8753027e0f34ae956db9346269401356d98e261444369922aadaf116c2a356d58a2e1b4c1b2927727b6121ab69c653088a1a52ad9c5112b6536560c58d949ac7062c6b1560f83ba583a7f3c7151fcd579628b95dea8c304fcaf25457899e518291ac4d128ad319e265923498c7319c6314d1f9a36347a68ec44b1a39597e18c965ea87f1424a1f4df3854237ca1e7c35b079d0e261ac8388a44b04ec91250ab8a6a42aab68c31b2d710c3e2ca830eacab147cb2a5659822e5962698c0691a61455e1ec9156a967048ca59489d8a6a22720cbc181032d5b3e36185690ac619cc36287a8a95305eca5456cda2de50b4217919f0b62)))) (q (q (ReplayFast.packedGroup 6 0x12ae41a883d11aa497494995c70955634e3a882f324a163461219747047948de28684c9246d633e2ea874ab19b1d443b758cba97e10821c9c3d10725632622580c70cae59040af58c78a1a14246a358c5a9f623bab38d27d2ce1630e2ed874ca883057c0ae84af28816306195986ab17b0214c5e555f8a16557a36cc6d9286533262688cc8ae2b5f44b8a83f4b17f02142f598bc8ba317742e893b4b1731774c5c542986ca50a2c5ed6090265324698d8c90b177143498d58b98ba215cac5bc0c71615558623d9560b16b19a4ab258b3825a081ac52d8a515b562c61e998af8b6219cac56c75b0f4219a4332853508f24fd42638019072d62ae20a841107a211c2c54c44715bd629e08d84e8b14b114c5725175a2ea441ac51c50d23ed4d5e31e9356b14318f4231840cb13f11f4385589d90a221eca81589ba446021ab8cc18f2e316266574849515c1625e03e8132b12b0f4421c58938c921e2ac48d14d0edd623e2848486b11b11fc23e828cb1170f4422c8412aacb0f44ab253278a664c9aa5dc8612306139427094ba86ef0ddc2495889818e2c4aaa4d54915ad621e1e884552a0d13563f5918310ce222c26a8420b10b1e84326964102ba1364271853d297e108ac41c8210f421cb4563588189b214f2c3fc72d064a1e9ab20c7eb2306219c44596408fcb1f9429e58358a1e60d429e514f8a1e453cb50587d8db617e296dc4b902324b6a9aec26326b90e461c884c6a2b3456488a587ba25e0562a89c50f2a2561e629e9877a40a5eba951c75b2c864fd49519270b0eb16fc9c5533d8e2a0bf499e587381da1222c38c2a1029d61be3ad925ab0db0c7cbb0586b8eb6590cb5f45e58d921792b5fd6bf0f4561a62c891acb0cf494cc26833cb0cb038cc31c04b020d618609d92c4afc704eca398755226623a447892fd107e5f8ac2fc5810329617690c9797224a1e0abc5c8b92f150c3e026830eb0b7234c19f585988a6150a664c8c71992233ac2bd6e3111561562499449253d59ee22697bea9730e14b3d888b10c252e2af0d5e10679614ea88883cabc34ad4af08838a3a7474c0cd58519d6e3dfc0e58f86999349749498cc8b09f063c0c582f0b09b20dc9059358b097234c19e5849a4de2252c23d6690d2d611606396c2b0871b248e85841a41614640a7583f81ea50cac11d823112d01b60da806cb07b16fc1338696b07754dc3d45839a30648f29a7c75b269d60de27787a2a7871d4c28993c2b06b223490594feadfb5ebc464923f2df960ce1c2844107494cf6088933cb06316442c79294903f044440f91128f7b11241c280c70f7954862248385018e5482c17c443018e57ba2e1c5bd0b86315ac16c8eb10f61ce2c15d44f10de604ac14c513246d4fb69f68312ab0b1334ac258278da617e2c12c4cd3043144c369873d05d249daa70c4d329c1333621c8cccafff0cfc9bd8150af530ccc7d156dda8e61454967d2cf251d580e01681988e6f580c39b4cd9963a2be41b28b069993571ca384737af521cdcbef8cc919b20bec09f833f106a20dc8c1920b247a04240988b7b01da04140a7851519a1336619b815706563e8a664d6dd2f521cdcbef8fa9060a0bec62597f719923362bd4c73716663ea409f96dd0e6e5f7c9df921301da5ea409f833f106e482c53d814f0a2a2c72bd4d21301da503408d93bf0e5a0c1471a97a92b3601ecbff980184ca2caabffd16b1bb6152c27784c708be1e843328396af5331bc5ac84cd2f524882aedc24d06253326ad193e724aa33246628cd106f6576abfbc081020204da66cc26519b14c3e088930eadbb1cdc59296dd0e6e567456b57e986623ee2b6ec2c90e6e5f7c14796dd0276143c44a888b111a225c8c1882b241620fc91e928f02ba0cfc0a8810b021e00c404589371276092cbf3c7b506260c34407875704f95b7639b8a7aa36346c405956038f1e3ee419b8157066155de09f96c4a27f55dc19e47378e6e44fcb0196dd2d922b42bf2c1ad1f0d580ebef913f0e6e5b74bf29602adbb44fc39b8a74ac074efc58b47d7a322189a24cc0dd0fad0dd638183750931036606c80dd2c055b5693b95df91c64c4e41f9244a27f1344bf497f48e6f1cdc369851324ee235c470918310ea48f4bff93128e6f1cdcbef913f300a29a289fd3bf14e51cde39b86d32da91cde39b913f0a961194b6497df30422b3a89fd21301da5fdc90588370fb620ac8c1813b2fcd1cde28d97df227e1cdc36995de8e6f147c2a3843f27d25b2439b8acf020a4a8436496d58a36577e93b88d711c2460c3f098008e6f146c9df940d242601bc07697f70fb61f7c90587e32306214441b88e3067a49dc91e87370e6a12bc1d48af0a27f146cb64813b2bbe11d426686d3244203b49098acb2dba44fcb6a8ac8b04720fc19f55dfad925f7caef8acf230a608628e8105091e4a7c2ca9753026d577ebef93bf242603b4bfb87e311c62c6457f851b2bbd1f5e3eb880eb03f144c982581d81a63bb23dec6570f795e6e03280ccaf070d94bc194e6ac33586405f476987ea5e6c3b457e58da604ec3a993e311ae238c8c1882b107e5f92945d28b02b5606ebd0866908be13b4277843509821e82a73c44129cd580eb01923cb033031cc0bc2652d85605626897f4afef04ecbfb58138a264c4ac08c4490d2d603eafd8b76b01b237443d97aeb017) (q (ReplayFast.packedGroup 6 0x1c84cda8b1d28424ab437286f12a6e09945858339106a20f48c1929322422a349af8b170a1e635acdac1c115c20bcc147876733670c848595641912e20fc93d4d45a55a35142c493929a8b1b2408d81c115c229cc58e851b0e4214d438699130ac61b0426382ed00d606fcc7f96d51631070648e891929b64ab42c481c1159e5024aa8953d0ac61c320e0d2a9151a04fca6d92ad0b121b2448e89190222590458e875303822c646a28b1732de29cc27785070a3e534c57f86212f0a1dc458588d72a6e20ac37492e115750706b2082c929b64ab42c4891d12321c8429a93d531fe48542e78abb32262a940e086c13265351628687530d9235143b655178ea6545acd8c75304ee545ab20d2a9151a536c9568589123a2464390942124e61b94b29864d2a6e2c6458b8b0b0896031cb208e78a90f099458c51e3a81a484c08d87210eb64ab4a6993930dca1bc48eb85a70ae60bb40fb91e2a49f2c5c9278b1c884b1094445524f8ea24a6492e924ea5cb134497244ab906a12ac469925d093e521ab4ec6552d3916a63c3874d0e8e16a49da55d7823201f409a5395a72a636c44548bd8a424b542a2843f08be2c2c53988bd15762bfc1e693ad15e20e1409d85210c7e575c41884a72a5e1f9c3f592fd10ce0c4ca7382590841575e48e89190e9e1d543c18b1f24e62c6c4108acf0e5a5eda418c3cd0a3204ec29784e710b21fbc41888632a8e0c4c12c94e6917b2bfc1e68a73027614bc18f8a7315fe1464290863f2bae5e24c8d874f163e2c6ca398e6d117966beb4e9288b35b0bcc98759ab897204cacd4c25f04da5c1c58c46398c7215cacd3d22d30a9669628e922d2ea9668e2c3874c817b02ec05e8026b343110cb1e9919111521fe1ab887eb33f1c843d3599d8b5a4692ccdc3db0c32140c053437f8b160dfacccc3ed073a0da2ccbc3b906f1457608d9400838345740e08069098d66561de997ab3271cdc53c5991802a0034043598f8d023782cc6c67f1bc1662e01b803b1ec5662606e80fab30f1ae413e4e0d805e383403941998af60662cc2c1c90331660eb1c8d27078566067d88fb9068a3e5acbfc12325e265f62818174b2f7162c2fa5979a392009c03e83c2b2ef0c9cb2d42d5827e1d5413b82d4b2eb0174b0959738646048cb2c8177013965c62b1828ab2df05f48b556ff818e0574b3c96feaa1f04c4a878136b2db04fc9454f519ea20a7414b90969ea33d641488f50b2d7037407c5969852e3e7aadfd5bf1579659e7fc8f5f052e427acb2cec5073e435acb1c2b52221658600b801d01a1657ea7185b301a658b433a867323ca1564952595d8d0a1a2c884533d918e206c99e5745ae8a091acadc0e1028965661f99692979b2f445e68621178d655e38a881e9c1b38340cb5955847e1e2c3af8212b2a722342a056fd8daa5bf2c1ac4d13069516e268945ab2a348fcaf24e77827639daca7c0fb01f21454243594d864e05dc7dc520589a216f429d92050e71652e47092932ab94aa60bb81170e424aa204ec1350262017401f809cb2930104ca3c58d0351517623f8479020d1e063c0945cb28b09ac1a859438e261d54b3959418ade004c145810729e20baab89c1032e2564fe36082869cf304fc73c53238a4a590c9918782aec70af4bb1593d80a664ee0148072b273027c1095937801a0342c9ac27705ea407ac99c2f5035a09dc80f5857b0ae64c2963c88b10564b1c188532d8ea204ec945833f09624cb2c98c4d10a851096430925d084964be28d920b247e4f7cc219276b25b1f6c46b93df27c6610e0769842b2570c8c1a7561d8a46587495053e5a7ca445212ec1ad04b9630e391871f0ae6483cc6159298cd25352c93c015037d6496249870cb2470774b465921811602ca7f6cfdb1fda074c7e74f399e720a6c7f7591f8b6a54b2946c75b2519647608b81770269646e18f96b8b23314ac28594f4b22f47f4a3959158a4a1d6c3c14f6f9ede432414e900cb22711e423e870cae030cb4c8854898bda128e0429700883b128c20e8858a5e31cb43d44425884a108c25694888c2b1cb410986150f41137e26f815889c7057c0ae84af0962138c27292f1084d644608b817902e5643e014857707e664361cf8368b2170a1414380170ac6070ac84d8c52ae5641e08d940d24261c949c9920d23ae07fc6e882ecb20b47f496b59038222640609d928ab1ff1c84a7258fd893e48aa99ac4d1266949be94d926f302963ee09a834b31f3017c0f981beb1ef05dc08d81350106239ac7ac50f27a163ce3749536b1e3279cc77c11b0e4a5bcac76c2f3067163ae195940aa69f49cc9a758e98bc217549525395827e1d549ca8542b103057c0ae84a1310159063f5964110ce1274212588f8a1a1502ba6c019003e03328e0c6f72381570626495c0ab671324c474d2989a234a28e2c4cb2b65185e30b974ca3870b6c8e191c5042554262699508aa07134ca8152d989964b62a9ac5252a693a2628d8e88b1cf1104b0b55238a5a548aa3dc4cb28f554f6396953cb1cb1acc20086aeb1c70f4c30c52798a1a49e4bfa58e18566637e360870cb1bb1bcc90658db827e49748c187552d3d635632a98d4a3cf16cc8f3579b813e5e6ac6cc1f504e562160639884b1af112c2a0532da65a20d2c6ac88b2d3b460c92e87930f2a1394b4e55c7a4ba4a6246ac5970e19) (ReplayFast.packedGroup 6 0x4ddc1c58b1b154a17b404283c6a2af5d3c445491b815a455c58d891b1632036456788bd00122c5c132833f107220f494993d10942127c74c8abb257a44728abc91b1632036456788bd00122c5c26882fb2c824f4248dc0d9159e22f40048b1712361c848ab491b81b22b3c45e8009162e246c8abcb1b09a24f4444b883f3129246e0569423161650843268009162e247448c9273269e4ff457f8af12e4652e206cc0ad1236222c8c191571632036458f93f30e5a2a34a1198b72a8d47fe31f991a81b322f40048b1725ca036458d51579126246e45e8009162e4f4426884cf16362bc439292611632635c06c8b1e917b002458b850f14e5036639280d900122c5c539850f067e20d441e925d25264f4424f84cf26e62bc49308b1881b309941308b1929ca2a92056c0ad163e2c740048b17122e036458d88bd159d245e2689468917b002458b8b1d015a2c7c92686c9249e2c6428687250e9217a42f38aa515e209842678811b0a60cfa3ddc49f2a21036658e80ad163e1d440048b170e364b5cc69925105f64c844788abb05f22c6c267883f154a2bc4cdd833e815b02b458c8009162e2c7406c8b1b1126605206cc0d9015b002458e891d123202b454687bb336a47943b0921527251eee58d8009162e29cc44a8b1d015a2a34cda8753027a048c3968329258d02b6004833702ae02b458d817f0e6d02b60048157066e673c33480d31616031c0bf8eec8013455c54680ad163e4ae45678755027e0cdcb62827500122c6c39298a68013455c54680ad163e636c41a833f04be1d5409f96c504ea0cf495c8acf00122c7419b891d123251c4bda830511d22aec55292fd314e0c4c105831f033a5d6c11f40ad80122c742909157151a04fc53980ad0e5a508432687bb1636151445e843f1632099492298192d8620ec58580c11172451c34b85bd15e11eee8ab8a8d117a0366c6b8b18815b2b3c0048b1d22ae2a3419b96c931d62c6a004d157151a04fc0048acf290e47fc88940098ece036458f875322ae2a3409f89171236204455287bb16361cdcb868abb14e6002458c92d515fe66a40ce80ad247a1f9c90592fd247e4f7c188886ba7c603b413a86c9058902b63a9813f0a36042c087886b015a567c3ed8d45a30620ac3dfd7e12a8d02b605580ad0f561fc43df87d1032601c407d8f41025a3ae2435c10f02165b0cbff8fe1011602b4a3c8ff68013146c3a9813f04ca4914c0c99012d865ffc41a88370216043c045882b2d7a482c91f83130c0a4f7caf28031001120463b380d9163e1d4c8ab8a8d027e14bc3dd8b1b060a5e5419e92b514e62c6441b883f094e146c96a920b247e05443b784e707d62bfa3ddc91d12323514c6b93d5163103668ab8a8d0f1e671c164886b14e61d4c09f922511b6146cb6298db01b20a6ccc386b911ae2044c6687bb0afa1b8a435c78f338e0b243a99157151a04fc48b891b0e26513c89888e92d8a44ccb86810b021e482c91f8a7327be567c9f1803101164da4cc344df8a5e219443588570fde137a8abd15733955e2618f9788a4f70bec9885157a4f62c640bc95a315fe045c539851b33822c6c8ab8acf0e2a0bec8b5854b27ce13c421f845f15e204f43a9816d16160e14060852b079a1084431886510d64bf442c92bd107e0c4c25382d7338b092419d589585f60cf293dd15726be671458e517b85f649ea8b2c4573129455e0bc9157248e2c728abca730a36670458d8753027a05e4091891d12324d8458f871328e648ac47488f10daa482c97e923f107e2aec1898311319a5034909820b04ea186c07680fd0202054c05493f93386097c19d8305154a09b40ff807b03e62c6401382ed0caa455c8b2917ab387090c15b8240a7f305e4ce19910a6c305e409185310e5a0ca4a5993f9322247ac27e8547098e10bc9b059d18e36619ace0d9c133974d7c58e59c1b3962c7c3aa852d33821c9409199d711d21e4c3c8864d094a4e8458c92d50e961d1cce88aff14e617a42e786c911ae145c09e9517106609d41e583cd05da2c2c22f91a50871675ece08725247e6742cead3a126274c4c47859d18e8e1b24ce859d380d606face8d9cb163e226453959cb923a2464ce583290ee5672e9af99cab39f247448c99cdb392536ace5d9c11639672690a876129a56716ce48aff2bca671447159c9b392671446859c9959e670458d871505f666d496f8af127d205e49008a8cb38f671c56759c1959e6704ce3cb1f25ae23c4ce2c83f290d670e04e816eb383670441b9486b38329cccdfd23f27c666de36492aca90f66d4567833d067e0bcc17d8abb1636521c58f92b925ae2a34474811702f2482c09894cd14e5521e48e891927aa521acdacacf0ea62c5c28699b5157666dc19e833f05f60be412f8b1b154a66ec57884cf27a2222c446882b241648fc3b7861b14e604f4acf831301520674cdec20b048166ee12f99b98bda02140ce8208b36f143441a8837107a497491f9293273649dcc0a8b1f0d924ab458d59b5959e0bcccda8a72a66b1c5499a59b58ea64b8497e88370679635ec6b8abb1d322c74539851b255a1b2493b81c12bbe2b82c6bc1c114e6247448c8721051e635c5678d450eb6508495691e523c61b943788a8d027a05fca9b948f161610fc0639525095e0e14bc28af122762bfac6bc1c115c20bcc539891d1232))) (q (ReplayFast.packedGroup 6 0x20d441b925d24164d643c8548b8eba522ad04c519251d51663699458b40f1bec9505a05802a02fad01c17b0a9568060bd9246b3ff04f441959fda76214f2cfdc5250a094c7698e8898aa0b14842a286f32d064d2408187470e9a1c8ca17858b08025412cfcd1832a5d67de0a799f58fb6482c92e888d0f22127c9e859f3827605443ed918324ba67c6a9784b1289967be09b94f1077e1d2acddc74d0e8e16e4cdd59ed8e461c7c88f59eb810204cacf4c6fb26714d4644a830526a1679e1309198b3cb1d4c23a86d310fa2384c0459e3870a03044318420b3c311d441859df8c220f72ceec58b0e89676e2ab85a71631676608a8130abef149cafb59d7886219d29fcc11727f15d8e2cb9762b39f131c1db8134b06f1c84c1b916ab21b063c0c582e6a0ab15e4c865039a0aa095481c59cb8a460db420659c9a1c6413cce3c2572061466614a9198b38b144c36992feb1bf1c949c987470b12637ace1c0850269670608a80fd026166eea7894c101da01bc633530f82764c3acdac2fb24a163ae00c801f01a12f76c758bdcb35311f4145597380be359ac8dc11702d9642639b8a8297e32f8413b8bf0b2032ca439b8a90b15f63ac5f14bdd97ba2f924f1c9e3315d63de18082f315a963aec758c2f0dbe3072c75c6d50db6307ac1dd2a53075635e1cf969897bb1b4c5ee546f8a6a51bac5bc5c115ed484608c9210ab5f5f4c573517da2fa56bc0044c939926345468186df193101861da8061072d580e2c19602b15f28e44f086df14b9626e36986d517b932866508d53195a1b7c6a15853898e456cc5758398236045c19552db822a4b6aad7c6d32b5d60b609d875124a65fee25892b4afc3503408d8131007e1c94298916b29ca4f9c275989aaf2b17c439284c6a7b71b4c9f193db30255dc68598ff9039240c2badc6a133915d3e042991cae471c4cc169472a163003c1464feba1ca1cd486f4f539ea63fac85856e5864a1cb48fd91370f455b161b2947aac831d2c2c492acac570bcc9015511894260e43ed536f8a2a4dbaa5cc721022e14dc0bc916b09d613bc27884c729a6467c0b654b582f2152aa43c50f23e951e60b380d2a3330c248cc9986a1db1604b464ffda1da40042bf8ffca1db16142c090eca71f218492e941d26ef12b43cb534f8e4a0baa9a1c11b05d5493e17e881ea29b147cbfd4b1f88a2150258ed213281a00fc0834b1b8aae16b458cc70d0e912c5e0fa8db496174e8457fd2292bc92bc60be977095c305dc08b8aa52cb129ce13a8310801300245394abba29a58f2552c09d02e52a363aa9576923b046c3928531241a05f4b65996f0a961d2ca0691d709d657142c495c305da07dc2f9491b863a5caa48cc017230d1746277996e83831d5413b96e5273500260048ae115e22c6c0e08b1f0ba22aec48e817d02ee2c5c9cc8a8c8ba3174458e891912362a3248ecaf11636247406b800915c25dc473796ab154a641c567975727ad2bc609e85d1163a146c48e875300122b843998af1163e513c474920b25fa48fc45e831326364f8c3b7827504162aec364861b05860b04076819d034e054c55280a9338609bc58c86550b7e438c8d390de95e32c740048ae115e22b3c19290d295e300245708aff151a49bc58b817d2ee22bc48594aff80122b840bb8327069642a41358af1a49e2a9248ec5d1163a0024570831914e62aec28d813d12322a3448d8b1b26361b54afd88d72a2e2b3c92e827528e6497c58f491b8ba22c743a9800915c2070458f9399162e05f42a5891b11d24ba4b458b1908be2c2a48dc75325fa48fc9708acf0e4a246a48cc13d0a360024570891d123205dc08b8af1163607040988b1f026a00fc4738acf25ae20b49c84af18ea60024570931b0daa235ccd8951724ba2b3c13a9471064647ec58f45d180122b849a18b1b269e29cc18e800915c265dc58f875528e223a497e9653162e1344389850f2b724ddc57f85270ba24e3c58545d180122b8448e89190896111c58c8af124b609bc2e8962aa71f00245709977163e1d54a3888e925fa594c58b84d10e26143cadc937715fe192421f83d1082602a40048ae132ee2c7c3aa947111d2482cb298b170a1e04f40a980ed24394dde0048ae132ee2c7c0bb9653162e247448c8451089a2c6457898f7159e4e4455d826f25d54d3e0048ae12ca62c5c9a18b1b09a22a34539800915c2143c9cc93d1163e222ca04918325362b3a9a1c00915c2594c58b81c1163e4d3c9bb88ed117223a497e800915c2070458f891d123205dc08b8131026a00fc4738acf26862c6432a8a7327222aecb68938f25d6186c2dc825f0d254d0e48c891d022e00245708177026a04c401f88e7159e070458f934315764e44539534386364d0aa34ce832eae40ca9bbc00915c2070458f891d12324e6c567811b26ee0c8ccb9817702e54dde0048ae12ca62c5c58f934f951a4e64539524f80122b8417e81c11635246ea5a8746917b1d4c89548b5a1720d1483640d9861a6714168400981b22b3c48d8b1f11ca0022056c2f3067900269278b1901b202b4004891b163e2b3c539871b117a2c5c9e888950942133c58d8af10bce4e3c55d82f3067a619c901883501da2a3440d8117116a5314552524f81b2002448d8b1f159e29cc38d88bd162e4dccc8488ef11e210fc229844b252620fc5788b0b112a) (q (ReplayFast.packedGroup 6 0xd7c010801b0dc62694b418997222a222c92e88bf133e6abc4d4946f1d325b7c4c382f324cd22fe19b8013004a008400d88bf13521d543c8939b0e225b7ca7294ad273e260c73082ff130d22fe23d835f0e4251bcbe446e3922a259c35c833708f60d7c45f86e30e4242aca378109247a460c445911514465f244e94a238a1e6a9245fc91512ce1ae49ca95450896288c2849ab68dc704fc29c835d14c25a0c71a9aac8d731ccc3a9850d0dc623ec09f92690d72044471a89f88dc742ac084873311f61ae62868753027e4ad491e87e723064bf491f888b25320c44189876f24ee44542a086b9052a180c2be84430dc622fc3134967a996259aaa9c4433232222cc47496792ce14343a985370ade0094a568117051a5bdcac8888b111a225c92e920b247e20fcd54876d27361b24d558a3d2aa627944bd850d251e0cf407682f9058a06744e45aab86ba125c983897aab2314dc08b96f7295a14343a9835d222a6aac3ed87e3105649744719aa90eda4e6c3648a3d34da564497089e4b55714dca5695910a1a14dc08b96f70e220d7494780ed128a48acd5586c9092e27bad55d2490d92125c00455918a1a0d7400980250042006c4bd89690e8249243649a6d31a625524b3c53712ce2984a5689f7273623bc94989d329df143c2849aa493a724542a0844b14462caa4b3c9150a6e045cb7b8711295a0d74b41896713f227bc3aa95912229259e1ae968300260094010801b3572259cd55850f0eaa4e6c913925111de274c17c929313661504a779ab0b5734454445925d27362512a65c1172155288e48a8447087e288ca658a1eb56f0d7451b968314ad6ad623394cab567244c96a892ca2635a8c8988858b563112c51b5aaf8eaa194c3c95aad949e28f4aad89f8b5570d7451e968314c16a9e1ae9aa6b5531c44392879113f16a9e525968314696a961ae8013004a008400d89672d0625e2d51c13f2ab56a86194940ab5371c94d4d5a9fab0a1b4c9e188c891cb239488a5a9d8df669b271ace35295951662689458ab4b1474b544fef8eb6558279fc3192b490a5e79b8f3f05260a5c7f75a9b8a625bdaca4c1fd32916a66392853702465bdad4bc0ed24256a5626593d2b52713ec27a84c6a31717f42c0862523165a5ad48d62f328d6a3e29292d1252a0d742b95a8d8a4a4a52b93c63b2e4d580e14f9602a79f4f3c09a58e18b2e6382896c6c1327e461c7a6802522596a2e1a683533513059cbba5a878d1a09a2ca5c50d3296554ad42d2e101ee4d621fbc52b079a20cc1fb561b812a586cb095937820e002cc9b5a8380ba66440685385870a0d941e69833270a108246cd44f0da62362d40c105026169fe1ae9682b4fb5fd424f944cb4f7427c16590b2859f076480e42cd859e0b3443c557f840255fc1045a798a4e4c9a958c2f325616176329938e884b112c3298424a3fb09948fe562591da219ca73548b8eb661729bec13d248a03b49be547d870a1124329962528f941ae0e4906a8ddb1bb4a455a778e260c04c3357bf909a21b425797beb4e31954d385a758cea4232d39c72529c969c63aa91fcb4df4c1c0985a6d820a125a987c2fb261d69ae0829a06b4d34f44250923c9cd339a488a5a6782764ad2ce2d9c50011699622286210ea26334329938f11ad0fde42d83f6b4c71b2499c5a6188b6152aae9d5d32bc947f68fe8792b4bf117c2a55563a5e6119c2f392610a3a1d342609562b4bb0ca4b9f5a5b90f221b4bea5a598a3e65bad2bc18b0312080aab1c3c1078e1654ab1591f89821c7ca41558fa356647a03cc4cb06ca11041c28078a85f50b48e896b10b160134a1783b908ca17ca9c8c13d2b1e4e42d2ac13b29fe47cc0ad5a538e361d549c8882d0f2d69460fb8dd0a9bb149ca6e5a4f8236658e8eb82ec9f0b1b04cb14f719f0a07847b8577982365de22e7c7230b9e1d2ad26c7230e3e693288cc4c5223202144618132b49b1ad4aa186b2b497206c88e5a498ac61cbc14582ea85531b6c17b82a88fcb143c09d87e4b48f5e1422284af2a4941560179054b48b0c941775a438e4263a43a55027a04e077480a501f859206b417a8277347a407aaa7c721333e553c3d15a41a02e3c1c12a903eb47f45543a25a3d8a6a3824bab84fb29a568ee026837a903b20741685957827e655aaf1c1bd1c121caca1051618fda4a6a0b8c17302e2131428195e2837706f46f381bb0aca002c8b05561804200940a29560b4734e4409e882f0fc24dbad1bc46528590b5638d811105a903669b787db2416206c415883701b118b6292875b0c5968d6233942cb4671bdc3739270af435e843349a3189de534ad17c403285d68b62c594ae8b971a2439a83a103d6172a015c02b00e968aea78874ab453148c99c5a2783ea4b72d12c0432a65688e7e58fc30e6a3ea2d10c3ef15d9687e53386d514f568762428008b4374dec9225a1981da4f6ad0bc5e7071639fcb98948106e24aead0ac17924a9684e08291d0b42364bc41b5131894e1294898556988b655a4a8356a391d21f9c3aa96a2a883218c3f39440a58f04f49635a0f8e4a54faa9cd539032d683603280d0a8ab1c949c991bd0e8d4d6e39682eea513636c944530d85f64c3494d52638cba5152212c4252ab938b6390935a9c57498c19f4e019c5a38ac1658e009d471a043458ea2b41704ec945833f0962) (ReplayFast.packedGroup 6 0x43fc87786531d1523ce4b0854306aa149c1ae836108e23c3a2ddc56b0aca290448a8a4f0cde194c8824447878a24545238a551472112c449955c86ab25841e285432efa24541aa8a13088e28a452388f31436631c52e8a390896589c3a9994b111a2784905923f24ee1dbc36e86cf0c3a28d42e085bb0cfa26f42aa819d0fe20654b16900a946b0d74878848527be25d2514c56f0aba25841e2854314261c14bbe8a292cc2292cb578a349453258448a83c50a86284c223977d089628a450f85bd08e243ea514c915078a24342a189611426111c2258d290a1a224c29e4447943229545208a57146e111caae86d327862232509c3c5122a0d745098a1914aa290452b84470ea61434b13888d247e49dc98c86c934da277a509c3c5122a0d741b08a13148e286c52e844b2c4e1d4c286888d247e57943b78a290c36148c238840c94270f14509932f027a0f14bbe891508d2597474f90fb2cc216f450f8a110ea6554a509c3c52efa297c291896d2cd6284c23490fa94bf0f14b544961878a150cbbe890d122a258452f856f0aba3a74ad28705215a24d2924c7530a560f34ae950ad86be11eca378e9d215a287c4f59825142942b61af847b28de11242de92492d5e42b44f752498b7a11241af847b28de3a744fb90ad85f65c4252fc47b06be286452a84d31d3a51bcad28a5715a6608451b49618a8624b448683c5122a258452f9313355d25862b585430aca19bc1e2977d122a25844a24efd822e1cc24b0c653283e243a2a1c3c5122a150c48790ad12ea3bf44b2924912c225ea924cefd1d3a2594ad2897912ea0d742b7855d12d21c14aee50ad926a42b49248e9d2b4a14641e6813d0a560024cf2893ca4933bf448950ad9dfa24d4489894512c31d549244543921a0f1448a854312c2285c50d813d112a222c8c190ad0976263a856ca171436143c9728a21112a225c41f989513d61cb49f981230652287c3a992c68a8724341e28915124a133c2a188f7027a4f044a284cf2e76225c41f888b10c242b406094e70c9a24d4c4a94371e6e2422a1bd4370a1604f41e684472dfd50de267973b112e20fc49a989500260094010801b2b165b7a9e0d73b111649743aa8791094a66822a1c913122a0f144868925088e150c47b539586ba24d449e93c9279a1b24b0f80088a8704f428784cf0a86223490581510152560494780ed111e24d449e967527924f3439a989d00114cbe29196a8a01f1494249442188820f341c294e7201e108295ac4630c82672a174c2fd0da6561417493e2a4d31c4c3aa84d12b71403e12d825304b2403a924c71331cd44c63aa87130cba1e5a79cc13f2a413cde194997e9e2f1db491f93c09e1f19242064efd86ba0d8428f84650c82103274ec5350eb614849af95609c430ca48f2812332f9365686d83471f7927e63ad85350a4e5582371c4c928bd13561c2844709a90a5e14b8f37052a0a6479c46b991165cea1e2c6e3122a14ac1ae856b0ade0094010856500360f14164828d0d7227e46ca85372552045cb7b8711124a23dc4a2813d0eaa3a743cb9a5311d22404d4e800908ea132442c81c301a219e4710841b2b713a7695489450cba2452710cf0f1e2e0b2c77e4d9591f63654371892511ee4e644a24d958dc60f1448a94db1b2a179c47d88f7124a243c2678dad888e1f926cac01b0aca0f141648d95038615ac339856b0042084cce44d958d720f1418c831d11f62404925893c8d731ae44864a31b18a4e6a1e2c6b9121a1b8c48a856b08f60d7c010856500363654484946f295a1c94d4c94e5019e084c33c83c508e236b4518844708962bd21e2c0850bda0f126d6ce9d1b5a09647104fb78042006c0bb811701a205ca6cacfb7121215ac2b785650aba046c3928d9505dd3ede7db8347121239cca564fb7921215bc01285650036046ca568725242606fc176828b055a39ca71ad4d92a5d28be1ae8013004a008400d89972d065b6a511c72524265de4d27920c93f327e44b6851b0a2a6a9a4fcc50d29dd274e0f281d5203926a609f813d129922fe2258a2f14c222fc4bd813d3232579424d8aba8dc71ae4486996f0a3e244c48a817d32de13c437187652ca614c4a5688fb127a04fc1e6852b0ea648cc3f38987a53624223b2d6c100111b8e010801b022e03440b646b98dc61ae429894ad12111b8e3b286b90dc623ec49e81110a6204fc2909561265e1d6c4a249678e425f1a3b2c6b90dc623ec48a89670a6252b400980250042006c0a287410a361d9485581092a5e66fc3f347658ea61d9c298813f0a5611ec3b289f90a3e44c41e689ec92cf1ae437188fb122a259c09f98193565259e3a9813f0a560f344b392330fce444a4b3c51700120d7424780ed23ea23da35cc6b912491b8e35c89150dc6259c49249838dbe49224b3c537295a532c08b8013004a008400d8179248e259c4bd897112f21d0496a9ab522d6152c96b896512c213c421f88ed079a0e140b68867286d259ea658179248e22fc29b94ad0a5604f44a29ab3079a4954484893d00125d9c96b48bf8eaa1d4c53046e38cf61ae448a856b0aca532c337892502f2491c29b94ad022e532c19b88bf14c225ec3a9851b026203b49ef86e324161f8c41b88e3067e1a043b748bf82f214dca5694cb066e194c371c32d1f6d1ae648a89670d720d74009847b004a))))) (q (q (q (ReplayFast.packedGroup 6 0x287e267985880db01fc036436b80760daa50dc6972cd2557250cd5792535285eadb81c300d246aa50ac7230b5a1d2a509c7230bae1d2a508c17706a127e62878e3493df04fc286985a93db067c10449eb8b0a57fc0cb49e58092102c1e3953293c7160488749e193ae573c87649d780660fc405949d1855e03a48c3456d8ada456a1bbc52306ed272e23694b708e126f64e589bd1fda073c0eb8fde9397272c81381d903c2406a4e5cfcf1f9a079c7e849bd838e073483549b39d86072c7f8499f88862c3a4c9c5812d2d261e7ca89870d021a147df49879f2619f47c8497b882a11aa4bac1232ee525c65a481ad16b925a62ad93f6922b143c73b4913a03e31da487c6c90da669b400448cf899a11d4295838534b522fe1ae86c90daa1b4c4aa9a6d12d1219643288eb28f91cee94a82bd09251ae609d815c8cdf144c4c145bb8e363694890456b916e5b4a2aec4cf29ce218435c446f8a1637a21e2cdff05dd0d5692e92d682e30f1449a8355078a24540b8897509a211bc4b8844b0ad625e4286853d11162234447925d247e21ec2dd98bb12f62554ac58319002615bc01280210aba006c3a0987512a20674b3296e1020a1c122b5c44b0ad6222cc98456b80260094010801b230649742dd897b32ee50244a6929b0e8111be48a89750ad6143c268844b0a7a222c92e85bb111a48fc1e2890f08de298445f93e3265e19ba237c90f12ea143c48a835509a215ac225853d111e21ec4459183078a11ec1af891307be4cbc237946f119e4a6cc3a873b2e9e261a467c8cf13ed261e4e293cd136511be48a83c502e225d42b5844b121e11bc489932f0a725df423890d90b7a287c9e68a149227243c4ba850f122a13442b5844b0a7a223491f891288df243c4ba850f122a0d540b884d10ad6112c29e888d241604f429c83c5130e11bc0a780ed2729261e28784d10a7a223491f8913265e15bc2ae87050632278c8804913927a5794489490f922a25d42b5844b06aa05c429c890f2cb61c04293846f1b29243e48a89750ad6143c268844b0a7a222c92e85bb128923ce1ae835f07820f0c042977e8e0314d447945bb8eaa524a2b5c9750a1e24541aa817109a21c042dd88ef252615ac29e45bb8b76267ccbb913114b51c060b8891512ea0f1452b890f144e1c0452b490f89a20d74b9d890f11191c0699793cd146d16ee28784d106ba0d849cc98f514b6222c4469183241648fc94d8ad32812295c3a993c92b3e243c2dd876f01521c045134975924a05c41aa83c50ade15744ba96532b4a16ec4c3497586aa0f1448a89751325265e07686c90a85264eb2995a512d228ec09e851b2ca628ec0be996f0a3e37649248a2492eb0d54b29893d090215bc1e2855d06aa594c38286d312e9261e382897582fa3f2a4b2d2290edd243e91f920b0a1e04f43a9959f33421dbc1f98e9491e765dc7f747018a46535a0b8c70102e22492467d3cd13dd1cee4c989a5265e4f344cb417186aa0f14467891311e623ec0bb8171128a23dc28788ab0e7624220b8c021003605c2479c8f70a1e055c462894513f24cbc49e93cd0011233e3808915121e1c041aa83c5122a23dc47d8925027a14dc0bb88f309a2233c49e84f10ea65aa4cd084750011233e4678961864e59620b8c32701a205c2487c8f7124a143c2688443118a14f44a2888b2b16460c4c348f386aa0f1429b811732ee1cc439dc3231f6d1c061aa817d2d82568c9f387010e760022467d26d1df91cee1aa96c12ca615bc1e2855d0e0a0d7448795dd12791c061aa96c12ca625945088a25145a04f426986d32ff20d54b608a2512ca15bc1e2855d2ca61c140be8013004a5b2c14689ed0552274416281372a1e07f4d11466f947a1b4c53045bb946e1b4c52b456b889624b21aac56b06aa243448a85bb0cde23dc09e89250e0214ac4a2913b0eaa51ccbb489128e03562c74e8909304a24f2337c0090b760f1433795a5124919be48685bb0ad60d742928493252a1c0436480ed0e76251423d835f1d3a51bc33789f3102a232641b98948e775ed4480466f88f60d7c74e946f13ae229c4f945bb8ad60d742dd88f7112a143c446920b251e03b4337900f001119be2878895111a482c94780ed247e00241ae84970d924f8c49e45bb8ad6243447b850908f60d7c44a92e5112e20fcc4a894528de24222b5c3c51269150e28d93df088f1f8c471927686ab0f142a1896106aa111c292856b0b76291c50d84cf06ba25d4249850f01da4ec4c2c45bb922a0f14486854312c20d54223856b0a4a0d7424a8493252a03b436485bb09a2112c337873d0e7616f44f5958b30ae288239dc73d0e761ce4180871313ca562c4e5466f80260094010801b118e2324467925d102a4a4ca39889512f62554ac588a70e8116ee1aa84470a4a0d7494a86c9092603b424a83c5121a150c4b0977d2cc2275c2dd83012b161cec4f988c9102a229a2b5c52514aa29041ae89712612124a223c9610a8623ccb2e8469121a111c69483c52efa0d742b58a19148228dc513850906ca517c8758735217515ae4b0854311e6243422389150cde195c1e2965d08d25df42b585bd2c5a43e24c7d63b297e539a2b5d65d08d2285c50a8a112aba222c43089152bde15ac01085650036084c3399709207243a44c78329038519beb2e8469122a0d742b585650cde) (q (ReplayFast.packedGroup 6 0x367c7038e5b011616cc44386770ff200543e681bf01660f7c6ea83f31452394a312c24f1b6d166e0c88e27028e052610e8e4e828f051c0c88e27043a051c0c88e270c26063423e847b029216cc0d38572829306440a48e26828f097c0c88e27031a051c16380a9048e3e442d98149ac1636dc1278e0a828f064471381470292097c23c859b04065be4b3f84791d62371cd0e8e968b3706447138225028e0b140a48613031a097c23e847b0b66369c2b986250b3613ec23c84b70f4619c433c86b508b228a2312c613031a11ec23e85b30ae613ec25b85df0f4619c20a4c1490aa716cc0df8417802a19da0a4d60b1b6e093c70c41478322389cb05831f044a392c309818d04be0a3c1578e830c4a080c4de8ddd096e12e41768e27031a184c74186c92c163f7c3f887f90ff61ff440587cd1106051c04591bf016614640a48417049e38120a4c13d0291105e1ef8479059638541f98e130cee165400691ac8293312c3a9972524ed051e25b84b905da11e46ce8d8d1ab2364c6d88daf0596105c2c0868b0b462d2c6228c4b0aa6171c0a3814933ca0facb4946258322389c0c686131d060abcb0582251c960a3c23e847b0b6615cc33b85750b2a005404481bf038607141648deb1fbe1fc440586251b3a36346d88daf1b56037434583f304fa154cb4946259fbe1fe43e68e270c26063423d847d0ae6165436480b30d7618946e48e428d77370c1f98dbe8c4b3f7c3fc87cd237e02cc28c87fb11621fdc41487f110160b247138613031a11ec23e85730aea051c06e827d0aa61aec189882b11ae189413283068c4b49dc3128eaa9bd7392c6dd8df51bc637c46f580dd0d160fcc05987cb0f9e2034458827d0aa6189a6eecd91049e3772741c47d08f6552a0c8c19104923a0c6d38e189c9700cc0188dba9c1f15dc31340cd87de03326eace5b07e239520c8c1911c9537261ef83ef07e6391c722858f0efa1a6cb434da788fa11fc7aa41919baa064413a82bf1b92093425b84b90496383c1758da69c1f376c1258e0f1b6d3e4623e847b2a85383e6ea819104ea0afc1a384fb02ce3cec1a3816709d63e440bf4dc984ea12dc25c82ed0492092c6e44dd59bf609346ea8e0e9cfb07bc6ff4dd58312082c05484fd09f211ec23f824b1cfa3fbc6ea80a71b6616cc7f681a32e5d3fb625c8dff0265375613a84b709720bac27d8fed1baa0d1c0b38f3a9fdf399c7f68da29cfb369c7f78e6729c6368a6d3cda729c639f27f7cdb729c63fbc6ea4e0f84ea12dc25c82ed0492092c7058dc99c1e364c6e48fef868e47527f6d69b03de66aa7efc03303b2064a7e8c47d08f212dc2cb82b91f9f1d2c3854fcd88f211fcc314fbf8af607342d185c89f6f1a7caf94f958d3a3e4e30386729ea7014c0394ee98a9a171a61dc73518753b2e0f98dd09d1b0114a2e4e8788fa11fc156828a9c3f072c016829d1c3e6612728d1972ec64a5260ec3f31d0d17e62ab85590ce103361f88e8c8037006c01080cc80cf059c1a48efd02ce0d241958167069251e4033842f2616046cd498f3a86f7132c97d40679ca217e403381672e0651e4299834902fe523c7ca981b285a09ccb2a854518223b2c1bd84ed09de30743d0843328de131ca71812b040a0674649870915b645d45734ecb810a490a74ecaed08a22bca2fcc5f91ca2019c0b3970328f214cc1a4825f018205fca478f95303650b413996550a8a128c27684ef06f630447c98c1d0f4210cca3784c729c604ac102822904563ba47718ecb0736436a60ec4c10f3e10d22fcce5100ce059cb81834928f2097c060817f291e606ca1682732caa128c1bd85f918233a743a545f99ea63e4c7db85f91822113c5444c11a1de43ec2de8c1106ca30727dbcb2f0b7a336487845f99dce29bc0048a79121e17e27c9ca6d1dce2a1a7a9ca7715223b9e09d96c29dcb3b9c77290ef07e243ca765cecb21e243ec1ce9a209dd31c248be90f69dcf3b9c87e83ef1dd13b9e1f683f31dcd39460b38e509e770cacbce83309be73d4c6f98f3b053e3d72033c16728f20d24033817f30360cc2787cbb90dbe2ea2215d48f02fd019e1a4816706560cc40bf8f9302ce51e41a4970323b609cc0ff8f0f085605fc77e832b0a6660e417684c72f96038c03382ad226e0584083851d0a0910ae0b38349066251e427684f90a020f64066817f00c6019c2154869b15611ca215c869085615127cac4fb096e13ac1a4816702fe3e443d04f0f8692059c0bf827303f607fc8ed947906560cc4c1c97cb0e5a0bb48eb92ad1e1e3e4e27584fb2f3a3e4698585449e1f1cb4299946f27e2570c0339797019a025404f82449dfb44d41954e9f8a3e1484b434e9d8e4a1c841994e958e52472a745c2db321539de1328b209c6b0e6c4f54de986f25464cee4dd9aa6e53526d2c6d32fa9365604a8431341912a635195f2883b12a420e4d298316657a51ac44f146927ae01d89ea94c300a46c54a5f8a36633252ec09f351101e6288807885ab0bcc16a4a5b82364d6a52bc57f333129563909640949f0bdc99a4a478b024732371c50b0dc5289623f8a2486d716141b5412583be580a036c12500d91cde3b38736947b5a940b840a5814a5eb251dc523238128e6ac48170946f1444b8a4a35899a50a2516c4452e1528a6bb7976c944f0414be64a2589725bc2510c5273141) (ReplayFast.packedGroup 6 0x2b0428d82c900421d3c3dd920b25fa48fc45e93050eda4a3cacf849981ba00c424c99868f771d6c19b8321106e1eec19f4da38eb60cdc19090d30f3a37126b8c88721c63c7c12d9030910f16d450b40218eb60cdc1908d71110e00825d4c2931ebd221e390876109f614d4443879d1b8a0a1c5d481270e8e1d2c85595c30b124a940c4928497531d843ce8dc5050e1c843b1875b09de4ab43a58589324a0d74cb381891b45221e4438f5b175243446c6c2a121512ea63b0876309f614d4854829d05263fcc84c81890b2e0a1c89694ad023616d42b948878e421d843b1875b09f614d4bae812d024e36bc84c90a921566a4c1798295052243447f981892ec6165c73d98ff0e1a15cc8658ad31b1a16d486782070cfa08b4866402180421d6c19b8321110e120436f8df0910f221c010875b066e0c843b084ef21660bcc17f8dd516f22ea45ab872d02364774bae82ed0f764a140f690769bab42cc3ad874f0a3637543b688e10fc237ac6f8c70921c937ae3b0875b09de3776a6691dc9bab0a8414a8dc9a7be563445e4dc58a6a63bca568a289b831b542a14db39b661d226ddc749026636ceca48df29b631cb408d984f0a6a52b43b94daf82365d741754dab8ec2369e909975d23f5368e73d91a082df045c0bc816e9b3b538c8184d938a361d3c277920b247e053c9dd876c9acb46842cb9924983b012cca3459389de45aa010c5930f3a00822c9c75b066e0c8485987bb06020bcc60e87610ec641bc2c987991aca336c7a691fb03da5d747f9829d1eb535963cc87610ec61d6c3a585e903ea178c2eb8f4d0ce627d44fb95368e0f268c4d28c2f0c2b39ec3a54593a0de433c405902b03da3fcc14e82911eb65d7484c40218eb60cdc190859321661eec1808c1d0ec21d8c3cd8021327218540338fad1f12095c7c181ed1d16364a30ad073207e095c80b8e8b20c20a5414890751fba1c1c0f8874a80430cac3ad83210ec21d8c6b290731e0e096412d903f202e063430a82db036e00848308573052206847ee4d939eee0a447cc4d6586561d6c1908d9d1e3a364c8268d6503da0b6c7484d9d86561d6c19087611b3a369c77d82571e02185410a94131b45369e0f682db1b473bcc1488f0c9b3b0cac12c825b1b2640440f682db1faa0a448214d9386561d6c0c68615004228a459747bb8ec631fc871824d04a61eec8274c7f8f3a434a60ec593183a1d6c19b83210e9e31fc5e8813d05fe0984854879d215e419c8548fa10672019c41a8d931e2531fe09d87630eb63674132826118f631fc854879d215e0934129904732723c4a63fc75b138227143b08c7f1b3f4854a6d4d9d9b3a0bfc3ad8aac9b3b1d3c85497a706721e7441a90af1b2720ac12c83129acb095412c902e8b271d8c6b283290a06048c0ba99390e5a613c3ad833706421d846c982ef05d606dc89b975d004a15cc2c981331cfa07cc11f4d938e5a13ec29a82ef1b2301942da81be8b27164c2c78df298ff0bfcbec8c7e9acb1d6c6b88d930f3a36443b08287066e0c8413b8d652135364e3ad833706421d8414392751b231d6c56b4d8d8e42140c27785350b6268fa6b8c75b2fbd35b612d82571abb3c34c9c9042983b1d6c19b83210ec230741438b7b04ee42643ce909b1aba2d1c7cc8d6584ee42640b38f0d04a60964c76830d1abf20ac41a4d5d84ee1d3c09f83111ab345844174c1d8eb60cdc1908887183a2ee2635c79d23f530763ad897712f2434c3ce8a298ec21d8c27d853502364e4cd2199cd1cf6570ca2a488786021d6c19b99b29017096c12b8f1b3272412a3ddc213013e3c7a35dc47f335112e6ac782ee83371a0452f41938eaa0cf492987bb107903360668c1d1d3506460b3817e829312dc25c82ea828f39bc0c88e27044a202c0a3828f0292066c72586bb03261fec4588eab110e3a8c2c0825f051e11e47528ead2c1e17f423d83992d263a5c1ef976c90170a3c0a4819b1c961aec0c987fb110622c40a381911c4e0894405888788f23ab475585810d0217f423d86271d2e0f7c1f8858b332e3a82405c4fb096e1e8412f84790d5e3a947568eab0af6167c34288890bfa189c8da8c6b2db231f235dc19b1bf518961dd94648b371f5c05c419b8322389c10e8e6e8293066c0e381cf1bca066c0e781910292389a0cdc19b1c3111ee34085fd07e6189a0cdc1c5028e0644713828f08f2066c0188625101666742d6847b0b3607640ed86bb2cfe396c4438a290ff236cc74787cd01160fcc0594a2988f259fc1478581110e1a042fe87fb1162189c1f98e528d771aec6b8459b838a66746fb82531b2111ee0c6847d08f6166a405c625101607640ee8e56901737c40f38de48c4b189473e99aa8d77094c6ae467989f211e427594c722be0ee420946258b5a18940f281e91cad18962d686251ada079c6b246258322389c020847b08fe063402f8027013e08746d181911c4e08740a382531ccd066e0a381911c4e0634147847b08fe37140cd86790b5a37040f48d5f0082017c013809f0c4919e614781911c4e066c0a38dc5038a39f46af81e91b826674312c2531b19066e0e2818d08fa11ec23c8e4b1b7607740ed8dc11abe66742d6967f1b1a36fc045858503361fe43e680b30d76166e3069366828f371c0c88e272c1618942cd8e4b028e0644713825f051e11e472782251bca))) (q (ReplayFast.packedGroup 6 0x22344aa927f197a4cac65f49559932605464a49498eb60c840d0841b027a146c010876109de25542a4916b0a8a2acc4ab846108ae25bc8ee80ed029e1f8c471894926362ffc9258cbe929313bc3ad876123ba049c27d85350e5a25224b7cc931be1244e08d891292af2b943b0875b09de255c31090e115ce5884a8e49578a3633cc4ab96c711c233b43f08ddc92af324467949558eb60c840d0841b00422acc2778545087e4b542a4981b25e62a1409e851b0e9e14bc925895515be0f3406980c71b422164a2049558ec21d6c27d84ef0a6a337c65c9a950e5a046c6768949ab1e244e8ee85d3aeba0bb21afc35f02e2006c334843c8ba3307c37b874483431744489841b0ec2140c2e981a1050e25844a48a4912aa1c844d4895712de539480f894e94932564925894c9353536c3b087631cf648545aa901f15a52526281891312c21d840d082870ba6174420d876312aa4ab4a6d86c9129225b44b58b771cf6407c5a949498a1a49dc47092930a762524cd8895712b2690c5b84949827e26a44a49a43167525564aa8a4b149e492c5a24955975e603c5a049538daa6034c5d41a192260c940d085d88ba7068448985d316ba1ef619285d99bea61fa2e9c9130342254c4aa85d116ce1ef45b584d10bb22da42e98b490a0625845b582fd32ae2cda2e9c41b0a1a1d3c2e98271328a1e7435986af087e186c4fbd8910a7917662e88b6708361ef45b584d10a06244c4b08b370a1a25544a981a10ec21d8c4fb8a4916c21764042959b279e2d7421f95569493244c2e88b670836140c4b08b370a1a14ec44591831056292494d8b5c9493244c2818961166e04fc3a7832514e647ea4fbc7bd16d62d242df85d116ce1344281891312c22cdc0d0897116ba4cf49c549718ec20c946d347bd8a06244c4b08b37083617445b3850d12aa254c3b08763255a536cc7492150b72162473d84c316c22da4952860f1692358c19284cf08a6098c2d58b5d12e214f43de8e1711165c845b241a194ce27dc2e889130836492c5248a4b064a0682525cb792baa2dda0d0c72d02360bac89b8025002e1d6c20d89f72496292427787611b5e47743848a5b149617443b187a70b6615cc66281a1037d33166628baf0daa3dba662d5d51e1e3dba525c18b14b6255a524c7610eb613bc95694db0b121c347038a49098663bc4ab4a4989de244c95687610eb6536c2c4870d1c0e1d8c192834712ae39ec5a59a911c465dc24fbc503122625842e8841b0ec21d8c3ad84ef166e2d044a4894d2baa2d1495694db1cf616242618b350e1a358c1a39a912ee117462e88913804229aa3cdc7210ec21d6c29a828731be36ac514479984ee3332383d2812419130e3b0999f29b62954307441b8eb629ec281841b12c2130c010875b0642106c08b87990ec21d8c27d853534ba0a1c660827721361c1c3cd8d6d110e4082383c4c300421d6c3cc841b34ba330413b8761050e0c84ccf8d1505ee424220dc75b08360084261879915d21d843b1875b0e9e13bcc3f996f050e37dc66a8a4b1492536c73d89128837130c01087610eb6106c60089f7064a1e6c1438bf50eb609dc3b08763198a30bc383901f17a1333684d9061049a094c6ae49f789861d6c20d87990ec2667c61789f7050e2fd413b8cc585ee425a60fc58b0b124a524fbc75b333e30bc268813d0ec213bc396811b05d65d748ee931f183d106e3cc84c30ec21d6c277841b13ee667c662872d02360bac13a975d23ba1d6c6f998f5111620ac3a7912a998b27dc66287db2416460c44698f5094254ba662d99f0ec21d6c3a784ef19a127de3b087630eb613fc3a784fb09de14d41928ccd19a2536c52a8cfd13ea27dc70299cd0ae6331456995c3099e114c08489f899fb1d3c6ac4cd1827653fc9b780ed23ba351ca308cd0999b04ec28787db2416460c44686b92a5e444c06084a10a7a031c21f8ccc883704ec28785290f32130c01087610eb613fc3a784ef141628346ac8cc114523454268931f1a0a477407694ff306a69543ed843f094e460c41986b90836030421c8cfc9ab335649704dab8a0613bc3a3874b0b4e45523cccdeb1b621e7426187610eb6140c27785352cb21e6495694db14aa169c3868dab1c0e455452489a30312382cc7789f49c170b2414382770222424cd2a829d1fc9381e1ae90ab024e124a6d5d4db0b4e29543ce84c30ec21d6c6d58351050e1a8413585f31c0a381cc74901f1389381e3ad901f138138163ad89f513ee63a23ccc4c31b621e646f54df7984a3534a308cd49beb296cb7291fb06a2038c6b8cd85026d1e663ad8b250f3a140cb2c875b0f3235c26f9c4d10992351a6b8c009099235c23ccc7990f3a1d843ad874f09de47746d78a95165e518456b4deb80421d6c5744db18f321e7426180210ec21d6c27785d1064237cc6d88daf23ba341407b8dea9be70a1c93a8cc09bd71c241908c931eb935c609e8b2f263e002263fc00f010d130e3ad8ac280431d6c01084c31585202e16590308f77364c4464593ae0a1dba261c7bb0eb60cdc19084c306563eac3ad833706421eec2c9817f098731fc3b1850309f614d408b8d71219e05d4405902b00ca130a6ead5bf213d35c63cd8d711f61164e3dd875b066e0c8419b859302f2368e19590d29ae313ec29a90d318fe05940b38d708f7700845338da30042) (q (ReplayFast.packedGroup 6 0x292e2bd81e3221d290602a81cb00e528fe2938412945319ac90749e98b1a07ec2f9416b898e018c0b549df8a4e103a4d4c7890a4e02fa4cec1f12d3525c62d98e09037e01acbca496f8e064a7a4a4d1791f7924567cb834720ed207645a87dd9ff60a4485047bb827a146cbf693e28f371d843b192712c291e662cb8f3c8d7f1f6c2d5c4a133f1130e18980a9337910f617a82770f35106e83b8f1f071b093c81841a1818e24520acc6bf071a10f40ac8503004225840d0841b0ec20a1c26185ab149e1e64549479b835a20723ccc50312c21d8427f872129b653941af9215203e25fa2d5c4c30a0625843b089891316367c4a444c38a06258427f874f1ab24cac1af8ad50e9e35643b094db120a48521c6c41b03420084281896102b210f4261875b0d7e16ac5f1813d27920e34c0a45ab898614a409e851b0ec21d6c27f874f09de16ac94d811124de1f9cd2a920b01da567c8ee80a9194611d4a258859087e0f9464f864108251afe010815909f614d43968325023661fcb728a5b23f61994334801701c606fcbe2958e8b5704f464593c9302a1eec64344c38a0625843b084ff29b60d7c47f9214887b0084277996f157a00840ac84ef03421d843ad84c301da03dc5ae84ef32de140c4b0876109fe1c84a6d94e5087a0d7c90a818f203e26da261c15909de0084cb7850312c2068420d87610986266c4cc8d9f09de65bc2818961027a1d843ad8c230b562fbc396832502360bacbae91dd2c9a306a2d5c6d50e9e0bdc88b881310564b82261c41b249600840d0841b09861cb4192811b05d609d46e444c3804213bccb78ad0888f04f4b26443d89de65bc28189610ec213fca6d835f242a63bc4f841598042068420d844709861afc3cc879b12e21d84143843d14aa1d6c95694db09de65bc3b1815901da649409b835d00860ef492589f11cf6543a21ed4db09de65bc28189610ec21d8c4cd8bef133239ec80f8bca82b32954a6d872109de65bc09e876109fe13ec29a924b13e227ccc7492a50c1e330c9ba85ab02123ce4665843d018205643ee87e68f37106c0d0802109861afc22384ef32de140c4b087610eb625c4143879b23ba03b46e089e88f371c243cd86df01ee4f6c7f18f9c8f3735046678c1a8f33111c277996f0a0625843cc897113511e66277996f147e29043b0876329b625bc73d879b15a6407c63946bf8836068401084c30d7e111c28189610f3225c44a48a4f15252526aea8bf28f33106c0d080210986111c09e851b0ec21e623decff105263fa235fc447027a146c3b086bf0f334ab436489711f524f8c14388e11f3e1f84149814e8d7f1d3c995924b0f7a2b5230ac45115765792261c41b034200842238fb9083606840108447064a1e7426184ef32de140c4b0813d0a361d3c30a8bdf19124a6c3f392fd06266604343c24d1f911856cc08fc90d0e1a04c48854089871d84192844709de65bc28189610ec61d6c65289db17c2277c569811124de695465680ed255a536c52a9a43026e649473d80432a1d111e277996f088e0c943ce83470692130c55f813d0a361d3c87190770d021dbc46b882b2bb5130e3b082870ec618542618dd48c2b1e6456944c38a3642cc871909f20ee0a5434082930d0e3a24ca94447827a1d6c3a78447087e26744a4932b12ae185422984510012130c57b86bf1609130e28189610ec2130c0c498ef11f2382c48246159292267428189611452130cc77861494531d3c99587610eb613bc5258c2923ba492cbae91fb15a525264ce8a2909de65bc2818961098663bc4a4499d888e13bccb7850312c223fc2618abd027a1d6c27d899d149632b43dd9814933b114c2258ac115022ad455c926f071651bc55844c38ec21d6c27792ad14aa130c703870c888f13bccb7850312c204f43b0875b14e64ab452a870d1c0e130cc77899d088e27524cec13d133929ce5398a2989de65bc281896116461d843ad84ef157a28a4b638b5da3ba0022539c4ef027a146c3b0875b0a822234905923f029e49dc07691dd22f9292e09e8ca1279232b44ab8d429453146c3b080ed2eba4f7c8fd87e311c64c6c4f4cc232496334a4d4cd4915a657ec610499d888e25264cc924b13e11856569924b1339111e28d87bb0a810e364468d9317b9008651489a9088e1c843ad83210342106c09e80210ec21d8c277894931e225bc65e89e912ae32ec2e88573071a6a4c30a8c41240e28545249770871b1c842d5838d0e8a32dc36484cf24f125264a489a894935d8c6b24a299352111c20d802109de1524542890b249625bc5634a05850e427a4b7c535295a25ba4d4c021156525be3cd8c6b1451255e26493d292ab06dc17749498ec20b24143875b064249fa489c11b2b1e0bc2223c74f0eb6008420d81a11292244c3b084ef23ba5d7422349139926244c64c93c91929244e48993a709921334685491399fe4cac681444789de1d3c3ad87610042106c0d083211292255cac5811b0e5a04f428d84fb0a6a4774076814f241622344aa896f140a111c36489132529111e20d81a10eb6146c09e84ef0ec247740768447029d25be28d813d09de1d6c3b091dd01da053c905888d12aa1f8c471931a9227244c2da95bd0b324a924abc28712ae324c384909d12de4f2464a8277197925be64c8277197d255e143813d0a364774076814f2416) (ReplayFast.packedGroup 6 0x136e26d94aa9ccf1474a8d8c1f190d25963a8896524ad216e1c280c724c51da632987510a2e18841e6938f10b6235c3b44e51ac5e3944b9a929e9cb75884c188c86825f05e408b812e9caf147c993436baa720daa727c047328d392e7628ff903c6437a70cd20f0f09385616789bc999b333484b8fe9053e429a5d4cba9213d0a8e7bf8f9f327e4a447e582a31e6533366668ff10532432231bc6370c7a5a0c95d804d27fa54ca4f2ca3b27690f264f283c89c2701542d195f49c1713b427880a69c0b40cc12490509bef37dc8208f0b04aa40726fbcf1f1be7092c82742cf9bee37cc6b082cf20da071c81442cf83920b3a6fbcff11fc207940e78eb91ac23f4a6facdf31fe23f840f28eb89be737cc76181d91d7937ce0ef953a8a2314441bd475d8a4a1d7437587869be314acbc94deba0ce3d1414990609bc713fcb4093b48ae311e4cfd42838ae21ca401382830d8d37860088023020d37762e7920f31861d1a6e0d45d1ead36c600b800b020d36be07b851522a64d4a6d5cc7332b5369e95d87469b43028c0b64d9f85423b824efc0d12c260f544ef4d938c0e1a648ec47bd9ea21ef47a04d59810a17b41044c81a4164a5a638cc711bc931f6364920c98f7570c2fa4c73801a3d3a638cdf90d7631be14a8de298bf1aec62f4c6d82ee298a634cf6f18d20a7c1508f4098d33d641518ff098cb04fc9f6929a98c3046c9a74c5f93a214121bfc04906fd039600b80e52a59313638a9204989726e418c834e988b16b4bbc4a5b864a296a621cc431ee23e02621cc431f4e07247be4c43839a075c7ba4c3f81da236a61ec711226530d602e80d301a2050cb2c4bd39f720d147d84bcfaec665243a64bcd8ac646da5e4d6b525d12a96293989293933dec7d282911f35271e8548ff3138e0a7c14e90d123ae3d6a4e3d0a91fe60a4484c49c5827a545a270c05909c230f24e0c11d024605cc4ba9a49234926ee0ac943093731c840ac87a2936f0464c4b49b582b248624d7c6490a4e62aa3ffc57d0ffd1296a2687170e3212943a8852d0a3604ec91299f133e61f9c91f885914be18042be83eb0ffd26b657f939a935703b49f04957b3ea4f7a4a8c117154a504202cc05917962cd409e850d0ea62f043b380dd1b264f34971981527922f245e1888b111a1b24082882b241648fc4a892a12b3e1dbc054861b179a09bc155494f9126445213dc50d2bca1144a7e41a1a5c2357c05640dd979e03745e9813d0a1a06849568bbf0d9266c20d0c721255a47b436493e51791037609e850d0a521d4c38d944d14625814cfa88e90936133c26493df2b3e21645e28bc901da0f948f48bc680b32a6c3b3815701ba06845a98c751b265b2462a89b513720164634810504f5168697e88bc84f72864364929b0fce4bf445e827512a1016638a851b027e1d4c088852f08ea133436993db27c63c5ca8b80f501e2235c470827b230620aca94887910ea39e41898605012201642d084870af250ca0d0ca9b01ba49bc286813f02222d5cd2a929b2ab603b43f39183129e482c91f888b034205424a7d26f18d90686c0a850d0ea64f8cc47876f0d920fc49508c5e81bb03745a58c47135a26ac09d8223189a253c61a815912ae534c62292ad14aa1b9c938953715a6310c22581a0929f088c62691ef188a66dc9f240dd82ae253c06e89af136e1d4c09d8d591b3d26de09d89b7256e31e24dbc7530276146c088852f2536695495b87e723061fbc07689c9138e482c97e85cd247e222cacf88bd015209d44db8c7d0b9e26ec63884752896139c21f83e518c22544364927d2b6618bca3649bbb53a1becd03874d240e3f124dbd1152bca31c4d038c60935f4ab43648a1892a30c64161494f96a604fc4a7850d027e4ab436499b116921becaad8b50929f4adc5ad40dd938227144a88111129e03744db89bb18aa44843f788f125ae31e407d93d518e503ee8909183106a491206ec13b256e03744d889af18ba03ec9ea8c5681f74a6c8c1888b0fce48fc09d851b2bca287caad927718a2313cb1a8c5281bb0444d2a929b0fce4bf445e80dd2416567c018875302760c4c8c1888b247e146c94c988f2ab649dc3b783f101f615f430187d98c4e22c43ec4951938a2d2c62389ad1356310428d954513de31349ea826515a5253e4a8894f16a62d343a9850d2a8a48f45ad918327aa4a645aa49c5938230e4286954512ce30fa4e0d24b051e2d2c623851b2a8a31344b3c15912cd13865ac8bd118ee312c94d81111ab21fac270874f0eaa69544338c8101ee31bc4e289c129b64ab42c486e729a654dc90a864d18ca31ec225980a9b271ccc6c94d9fa56e30fa6c9caad15362a6455595fb14fd10de21a84370c9a0304c3d87969adb0a1cc9f86c30e8d3596cb099369ac7012c92a8107056e0d4a6aec677047d3526228942a9a8f49cc6524d438266530c09b4d41a9a228d267ec33f106a20f4676d25d252669f2668d58f05d921162bf8b5d108a18a2667c2fb10a61cfa666c291052a4032662cb6b194e2f8ca438c8a96f32d2c1828b78996f1494bc64cad827e612a652c72127f9328e36d88b2994312dc8ad92ba992352941389a4d0e95321eb58938d23a131ae0bc921a97bb03dc9b7915123892da602e843114e52d96159973496c319f46f04b5d8afe00d41b44abb8cfa51fa539c09f01a1)))) (q (q (ReplayFast.packedGroup 6 0x39944dc83371b221c8428a8a8101ee4a3c90588370656483413286c906724e9c17f84cb14fe54fc54350afacfa42ba3d7c721255a1d2c38689b50f5d1afe9b786bf229143465618ff515ad42be29086f10f0541be2b187ae9b8b1c843d394d31b8a0caa732c5150902364474c92ad0d92399409d906f30020cfcb61928b106e0304c4484a10b9a59548a38cd9090d41be95686c92da93996b6a8a949b231c8429a8117297252d42a484eb098e5714a0c488795223fd455f420f841e221c6c88e649f1b484c1954f6fa54a534a732c3370a2a2a44d518f6f1e662b4a6c8cd9109922afccdb93a69b233a6408b84c90e42145459597f51116223444b882b241648fc41f928f067e49dc076826110d61b2409990af1551275689080ad1501120e08b85350905221e4a7820e89073644177420f841e2c82166c33f106a433441b420f8e4214d419b8481041e39dc166817f0906046cc7794ad163a503490991e308fe038c17685b5064263e47c64483a1a20b3673b833700421c8408b82cd06524bc48fd82ef2816120cc6c8d850e92475c6a14483866e0c8483742cd95a21c8408b82cd281614d428a84830e42502c73b833f106e482c19b94d529961d1c3a586e50efe221c13981ff260e350a443c5351f2e41b471d816305e6433c8ad89d51cf50b363908535066e0c8459282cd090739bc44390311ada69ea166d245106a20ac73b851508ea399473184c7070642a48289803117a120c16650d1951e2af47fa8ad0a19f0be41798c389e6f2af47448ad0841f0cdc28a8f3702fe083c9be9212a19b20ac90590cba47e21aa79bc20f1c63045c3908535066e0ca41778e771c62364685d949f1e6e13ec6c850bb8652045c2d9969b037e05d403584fd28dd38c6390811706520bbcc7794cb036e38c4a4f87632ce24a92718d8ef29963c5c19491fb05021c8408b82ef0a6a42ec37c82af23ae54dc09997c52b1e07cc71850bb8e420bbc8fd87491f06473cc6c82ad233e38c4a37420f841e2b42857c1fd0e91083e74c8515164a248c48f875320a2164c10750ada75e21da853c249061942763a993df301204f4b3a833f062203c4cf3509ba416426697e923f205d425e27e816c902709dc45388191026128424f9a4aa12313c40b65075a0d62f7a839c1ad26a941ae09d8515029e5444910504ba096030c062810b01ea4b32833c0ed2f9540467a4929120c9386e02c8bd0913703dcb00484b84e641da3d7c5690ce51c76324934a841f03d407882650ea604f428a8475248a4044c018835107a120c36786dd10560c4c107820d01661f2c3d7889b00a2044c0d7859d0e3a0e1c0e18e1b109541869228d5f11794146d0d928ea09b0e84709504b8276053c2a18dc90fb6482c8c18837247a0cf419f810b04ce4662823c3cd018e5494257949aa08712ec6f887e6a07f031cd23503988a21a522c9c2650c42164a817c19d10d505be2a484f102dd409ea9880cb004d21ae45e886b27bd408638997e2a03f02a480dc31f2f211b6628f854882a704ecbff410d85f61c5413b81a1223a054c168830d0eae1d640868113292a03cc0d8820d0db10a960d6935530e9054e09e8277223a4b8415288a705a20c34086811309ae1d5c3ac8583036208340a980332865405ebd98208a02304f4bff500fa4ba4ba2806d5df2bc93fce0be834e9fdf1ca41754fed8b7e4d727f4c5e9033a3cf279fc19d1e7e3f96b19823e8233046409a4d71a95a2b822d0c5a111d1176608d872d064a69148fd973f0bb20d446b8834e8c7718ec2ee86b49fbf002cd02464384de26ec18c97288c131c84b3e860886370c6c29386f52da2190c2d44de388b25374b338de29fbb169c3a54fd58586090c07693629f8b0c8c1a54fa786460d321bfc6b5081a0dfc209479b8f365afa7d2c2ed34a24e4a473c323321a239a7d0d0771f3b0d248694f9b84165cda7ccc61b1e7d27de286875313ed3e0608d8f809f13357c1884f838e9204ccd2882ee9d433a84a594f81a73e28e429398ef0e4a3e027abcf8324164bf47ab4f83911a23a4d3e4f819bba173ca7287470ebe0f4c92d8c5f1de70bb47798017037d3dde3a9929910560c447bb83129efb1b2490247d986260c4430187d933113dee0428d429eef04f41329245041a5ffc41b920b251e00c48d899889ee3637c6684f6f8fb6482c8c1888d34d135c61568d709ebb0c747d84f0db1de562c7864a23a72617a42e78a22913f187444f4f5b912a3d66445888d1056482c7abd23f09313d562be8753027a22f41899987041e56627a8d42733113d3e293831d0c925cca7a6c31f30dd3d1640d9354856b0ad43a44f338a72055ca7f8f1d82fe6a5a78dc15929a53c5e194872d233a045c0ba88cd09fa020408087b928dd3c3ebb18c428e1f031c3874f0d864a55444dc46398ea266d2317c62f0c713c1e04082009de7173ca728ef29e031bd49694efba9f620f26ddd20b247e36ea779c1bf1bfe002cb314ec382fe3ec26ddc14f23ee03b43648dba9d5b06b417e90289d47455c44a4ea18a06479274dc88d31e93246a0289b889bb17a464844db89ba136a747c2f32cea0cf4250849f349620d2744c753034139e632a8265335d239e0bc940d11ce00fcb654499827a22f428d93e327be567c9b684988fff1ffcc664e518e763942172c2e305ca563a39dd1970e75) (q (ReplayFast.packedGroup 6 0x2a5c07d8152a3db4d9415f500f88ae511a6a5c43f2889239626385b533a51db6010851511ca1db48078d4b09926004408500f8eda403c8ecd11526062cca807d9d51aa11db690686c90a2a1d4c3b688e125264454590920d0d921454918920d0d922c9c44c900f11ad239601091d900422c9459988e515ad47668ec8ad316424454445925d25ae2cb28ecc94f18e22c9a1aad1d5222a088c44583551505475656893dd151d472e56c9121152d470617c9250a37b489c65451b78e4a1d5419b9577236b09d4c5351b1a3624e6495c8cd4a36330944728bf4a35b31f49265175aaee03c48cc419ba4ba238c0cd8792a2c31d1c8de874aa2af145436f98fd2ad543f613282dd309a0cfa87cd21f23893f662c39a269f5f1c6c296912101ab044406a4f3581ee0bccce84e65942a37fa638c6550ea247f216ec65523f9036613288108043008473290f902b243f406c8faf0a42523c9af8a931fea2b54396976b0f061b2435f40d9a1fa03dc0108e6521f2056429a848101b2055c09d936f241620dc7d78521291e455c98b979d21f60ce435f8295053e1b24946871d0f0608dc1188fd91e6a31c416e8c7332b610b4cef8780a2af008487e80d91fea2b527d7c0211cca43f406c848122fa1afa06cc02121f203649af8a9281b343f407b80211cca43e4240915726c2120401090fd1cca1c2419b832121f205e47d780d92bcd455ec578543185d43e687e90f922ab03dcac340d984ee04f417980d8a1fb00847328ac0a1b305648f24e65a1fa43649b08e650e5a482419b842b02365bccac586ed22ae4552224d13b2caa2bdc2248b10a2af1d6c3d085212f3e1a6c9c35155a1b2399490490fd0e5a00849b090fb067e20ec45c875b0f42193419b842b087e1484ac5811b2de62a4c594813d30321a54588861b0cd619b4be087828c0b18141894e65a1fa43649b08021027a455c8aa981b165e2c145498e65162145560109155165d455e01090d9165e4b548aacb29004224cc49790fd21b20b249b081531525454e7c4833ea1b3008428a90d9164613249e8888d112e482c41f959701520c7c922833f1652097cbc88f70a2a3092c1865149a30612ea898c31f2bf143f687e9131241205e4010875b0a6a1484ab0833712620c7c94687890dfe18cc97b97c8a263008456a80212262191a80cd757203144de17c9202a26b1d4c2c95131a1fa00848988179022e2cbc594813d0ea6606cad194b50a924f9c5888b05087e13c457b83cd1be2678c0b65131a1fa44b60bc81170a2a099419f8837241669ba865c7e72137482c97e90ca8c8f2a4c597912124061f9c84d90e88c6b191c31a4f0782f23ec24d4c63f063e067413695cb2b9a57b404c89a90ac2002c0e18f06a1fb43e4010851521b21d6c87e954d0d9222cc076863f063e1324408825f1ee20674ae595cd2dc2026400789a8a1fb00842648515102243ee1328b28a1b343640108b2ea1f3008459150e995aa0be455545df8aae177c79e50d98042145487490d8a1d709cc83642cd833a0b32874c0211ee2067428a8b2309924f44866c88b219a223286ccb23209713244084f7184c22aaa773c10133d511260638385089254920a9c51504ca5c1ccb6815320963b9a727d24518511c3e224870e945b18845164de18a3e115c9ff4d9184ca04ecc2d437f8e5a0ca4943420fa84218cc97b4021841e00841bf4c81807a664405f4021866e12046c88d990042534c33097a10e4214d464097c69b8b0bfc1798bc09b335e840b892d50e424f543a5801f002206240c68d991b8a1a8486c437f86fe083a6d0c6772c163682203c3fb080e14124fac23f1c9e090a1bfc37f090227d2640d2610e961d1c0b8811b31de37747418f7093eb1c8493083370042534c33286610cd226e4c7f853530721e9c00c80111bc2021c09947a78e961a8434c92610e8e05c46ee8e830642131c21c8417072d13fe00b81152a5910e611f978104850dfe21c837f1d321c843a386c902ae0d7c9ea87a7022213fa4dac17f2a1d1e9e4f893e513e913fe19b87210e9610e41bf815706be4f540c681890a2a371409d86990d4254bc3f38c81048110e629a98ef295a4f521bfd8ff1d3212041bf8e1b11f64f544cc89b513110dfe2e7872124c21d2cc7f94cb27aa006400f8011031206341bf83970cd2534c3d3808709fe52f40b39565087202fc35286ab04810dfea6593d5031a0624008801f022e1c84930874b0a6a131cd4984eb09f2534c34c86a10d3e0dfc86cc0bf048139963a990429b331a9434c9a310a893246195879a936b0be493344d5818e135425d435f86c20d7a443c72102460ca4c279a5d192219a40b8464ba4825fd2107c20f0c9636444da888715a648343648a910d7e2afa4dac4811b221c8419b85151d324ab452a874b152224a44968b2b0d921ba409d954f1b8a60e43a9906b0b4e54dc076927d161e04cc30386110976410cb3f87e71606482c28f94e88c97083c73289b90e420cdc01087a11b2214d486c864b291e14848579561065660e498598ef272648344da86c90dca483c6ec86070c225ccc62f82ed31b21afcbfe8ab9018e36644b8d5c52b1d1afe09d86be8f5f606455c464b841e1c8419b8e6500421e844dc84811b2214d4190832b30724e4c90698df14aa1ebc386991305da5954335864b31b225c40f895eca1b3) (ReplayFast.packedGroup 6 0x1fbc47892d715850d5696a8a8106aa4eb41e2920d0d924e9c2658a86878b4eb409e9a3917da2f745f54355950212041978a830cde2a52197da7331be0cba184c2b501ba19640a980210a2a0c24aa2830902760d541bdd36f0fb6460c415925d2a5e1ae43aa84b1062609643cb43558612145419b8355241a1b2478e907486ab0cdc644912123ea460c076883506aa4cec61c435582fe53ca184c3370612483436483551e3a48ba1aac309241a1b243929261066e0dec1e2811b09d20d521e2c51517962efc09e875501ee67da1bdc7250bd2629c3a486c106f35d7443b430986120de493382ff05f22f521bccbdf34722fba1aac51517be301c07b82ff09962062197c5cf02361c94779430986122f0479a8bbe86130cdca7294a50d9205fca7880ed245e2f7c5f782f32f510ad606e865902a6008415a91ff06120cbc08d920d0d9241ac076813334e61c9408d83370b9e0cc41e2432f8042054c32c80dd056a0cdc8ff830925aa558c240832f06aa0dec1bc874d2a3216ea1bcc4810bb60de42ddcad705f2336485a437ba44a4cb4c1686c903ca073c3a68ec71ac240ca1aac02102a6196406e82b523fe0c241aa8aad23fe173c2f494e50e3e1d5456b85bb0c9a24e449e826d2e4e1aba1aac0dd0042054c32c82b523fe3374184d2d52ac60c24d39920d27261b242dc8a950a5a14543a8889911c2238c43a883f06aa04f4c01833d03ca2a243f18a8686ab2f1c1bd8bc486130cdc197830921720be454143098a2a2a5453f94e5294a1c4463e42b581ba196401083550e4a4e748db80210cb20d5406e82b5066e0cc408d872505d609d41309152856b054c32c80dd06aa0cdc01082b505920a3c296851508ea25f44c08bd1179604f43aa84c92cea445492693210612222c36786dd0e32209441588330c0a155266ec75124350d5632c80dd02a60d548ff91b086ab19641aa80dc98fb1b249154a5f889a4dc206ec6590042037490a920d0d92487a43bc17f242503760a991ff0042054c32c80dd16664b54ab185cf152e297c08d920d0d924e4c2dc906b01da04cc037813b0a5e1d4c5848afb0fc7145423a836506f651ec436887710661f8c1f2815094bf0cdc1978b33027614bc96a851508ea1d4c7f48ad922421f9c905885902a22c246f883e5155e2c5417c845f216d037601081530cb2037452f8c7d222a223490583371e6531f652f8d51066e0ad463c851504c231f4c0142b582361c942f498a7056a389252fca5f0276145488a88d3067e556c4458cdd230620ac3a987be94bf354466b886ba2421f9c91f92fd2416480443582f9033a016206ec0210cb214546198c27222a223491f92770d9248340109115111a48fc905888b10562fdc933886b05f2067406e48b382fe3eaa3b6c7230e3e5c9a32cc02102a61db432c489ba19e311c17f8c888edb47fc9af81170a6e1454240876d1f021c94906926129ca1b24a8c889b222a22cc44680f70b9a2adc1bd8ab49137145455e8b0115e62a9c07b84cb06ca0bfc40c8e5304ea48c23b6c3371ada0cb43b695bf15a22af417990928edb4454445888d24ba482c3b6465982a6120432c889b022e05e42a484f102da52d422f93e71aca04bca799a829137045c0bc854909e205b49f38c6b297a01746b394a505763ec232cc153004219647aa867b23b2132444d97f51116223492e91c125ae297a7aacb25164e455c55e46599eaa4b0c32c4717867e297c41b46598cb22c9232dc1170a6e54c4813912d004d19667aa8755027a0a3c0a9867b205e0b24491891f14be20dc474833d067e1e4ca2682610cb2196c126871706120c4c412882b0aaa235c36e8898a05f2b4496b92b311d20be49058aa7273642644744f5580423d5459982c900422c9c26497f5112e20fc446923f2416222c415909c9eab00849208b33099200847aa97f5111a48fc905888b105640ba920c021164d4886b938240a3832ccc44d8ac4a0e31c8c7f4c26d1fd13d569338aaf05f22b62647c7512381297e09e87510a5a145423a920b25fa48fc42c959f27be49dc52f83eb1ea93116b77907082a7008419b8153248214c46229271066248845968abf1e6a49d45694c4582a64904010927133aa31141328531066e0cc464792758e4a046c906939305d60bbc37286bb2eba23940fb8132a4e349049af8152a48349c4010924125862cb2938d2411641498e55e922715a149064a79240a4a71c9408d8f82a4a31c6caac524180426754593523191ca0bb2914d3132ae513a613a84e8a4434d7c9cf8ad3165a4ae454851198bda4464a9f4c8f991e0cfc41a88371056482cd429220991f2f9cc818c8ea2a704f43aa9152a443323c09e936ea43f2b1435f8a96a42b2b1456c8ff5152d31169af8337273e0cbc18f90d28edb04f49b78ab127362b120a9c1531656054c010876d165a4854130932d067e6414548883715a605e4622521580421db40a98b2d22ae2afc3a98aa9242a2a4490dd3dd22e9485649689290ea60cdc08b817927f23b9c09a99c1065a01ec622802711d254c4b458b0e9eab03c47aa5175a44a60b48ba88da82a700840a999d51665054e6388152988b503408d872525fa48fc45e889904ea1b24176874903ee31128fec383074d44b684b921083371d443ed87e303350dbe31a841108260dbca4641538eda008449f8943225a))) (q (ReplayFast.packedGroup 6 0x1afc44d8dc512fa269cce8898892fb5a0c1ae950c91371afc9a480ed17ce2f545df871b05f2619a31bd34901da1bcc24a94a50d7e226c79b897d2d060d749a480ed0de64d3429292d119ae29348fa86370a324c8c4f28d369e6f5a0c1ae89992a193bee90698ef2b1649ca716c8d300423dec4bfd8dd001125f609d97fb30cd234e3d3802111a625f419b817f2fbd25f6b37800889d303b427448d38f4e00847bb8f7b12fe25f419b817f11a638b4b158f809c5b2b141118ac291a7143c09d98ff1e36382433480d31f0e234c776824f067d25fe4be8efb12fe47547b8497fb1fe3c6c44d866912fd25f671680090a1e3fa4c7f8f1b0cc219941af897c9c5b306c4cd8f3731fe38b478d4f7b8f4e3ddc7c48f7b1fe93e0656c822315ad3dee287813b1f02143c19b91212c5644dc8fa9183157e2a64076888b1ef6287c55a4ff59eee1e9c7c48ad11cee640a7f4ca83152e2a54c698a809f132a0c7c48e8f15013e2619b817f17be2fbc1798fa89f03601c5694f778f4e0cdc0bf8021001238c637d810534d66a7409b94f11c613dc666b962b1955176e37b85db0e893d564468f45899e4f4279bcbdf17de3094c698c269997468424b4bc58882519a4bfc13b24060cf46659149106925f64be8dc5067a20d441e881b25264f442678bc5194a1b9c37b8573131241cc4bf4bc597d641cc5e2497d97aa2efc17c897c9c5b2fbc5e5899911364cec0d6883510360b4413a9a331c5927e608884cf08a627e2398c50f0e61259e19b896686ef040c1bb4f3399124f746554efb995258ac66a4e9b8cae60425eec6fb17b9139e3a9813d0a1e14a4273833c97bb481c5ee4e25a9fe695490584a11d3536ee0d382408f4f1e9c0108179076b4954004406182f2045c28e9713230a323c23c85370e4a6a6cc779213281a45bc07f865b076a563c030997105d93376d089244991f04146354887b2c2449a3d3c0210f4e221c6478009269203b45194c8f8ece6a9c0048921269203b4a868efa910f1e9c0108cdd110e143c64781171eae2b0c09e8a3303264b2407682ff27a204cc55684cf010a2be2443c8870011323e6478e8f1585323e28783370ea2581464798d333ea133c54c93df1c4a2ad266ec0210f4e002466e8f33022e0cdc1908b2515a22af409e87550a361c946dd883711d20cfc3c9824d0626483441586c911ae2262799cf3319bb3374164902f16493cd636485430526545a799d66f15a13bee87e8b209b1b63bc4824cdd964a634c55e4887822e2f723d3c53700421e9c00486bf022e221c66e850f2d060d749a480ed0de611e44a08ad9251e1c9490584c72a1a1d244468b2d075e287c57d4cdd892a3a3c562488780121afc59348318342613405647a79ca61e9c4438831066e33741908b3315b22b14906939321661b2417f9279155e133c2f68afa99bb59bc56c48319ca61e9c443811710612f7637d8105353a69ac0998fc10e9920c62878e8f158a69ac5848bdd10623372443ce53164e1e9e29b80210e42363408b8ec71e6a3bec443815929a61994330866931fe1c8419b89050f4d3bee39081171d8e056419b83212996143c79b832923f64bc413a837f090606d47998f4530022cac583833f08a23bea7a2c13d0a1e418455f90a91b920a84a8b4d5f9abe44aa79bc13d15a62b5c558826530060cfc274875305363e2279ac721022e3b1c1648f3531fe68f419b832120623a3cb2b4f359d8e143c7478abf158609ec3f14f3388f214dc08b84c70b62613c7638a3b0a4615b4339857308661b9c46681031f053bce33494d29d8f1bec0828ec7353938c67e087489b1b0cdc592851b1de62b444438329164238c41908abd1cee13a46c698029de72c9439082c91e6e1bec0829a9d022e3b1ed35966c9ca700840044e2581da3dea66ec94512824f442a084cf087e110c57d9a17162920c61648897107e4cec55780ad158a1bec4184bdd8a322ccc3988b2c86e70dcc24b4bc18e3a54d2519c50f143b1d54cfa928e89731c9423c91cf0971265e23c8725098e683c9ba839693031974b12968a89cf59d441b883f0936482c91f84e72fde567a4bec33d035a098441a8f45102120c62f490710e911cc62288541111a482c42e923f0e61157650e855d1465206612a904e8fdb095481847e3827a3dda398d6fb0d9218843b7941b26b20d8c8c4437186e2125a38bc62120711b768f4899725391afe37992ac8cdf03b432cc6c9254113a628d9050856b145487c40dd899611049c240218042037415a84e915810ad601080dd056a19647b892888cb3037415a8515004204ec9628b29257207143aa98db251245d43ed825f165e407cacb42b5856a0a3c01080dd1526045c0bc875505ba2ca492395a3165e2c1432c8aab1ee2323c38b465981ba1454ce1813115ee03b485691c48c0b5d942ddc36521ad14ae29594f489d31d5407b8515251e1f6c415912b241620dc92e8791067a127c14a93a6878b63dc560435589e24b02197c731004d0c268f682c0856b008496180dd1645054e09d87552d464a2497e8313049a1e4c12588ef0fda551a010c021166203760a9865901ba0ad418492d506aa04ec1978ff50d7e455c364920d21a24eb45658bdd15910cbe1aa92d5065e523c22f93ad08ea2adc55a8ab90eaa20c2197c35509020f141978ab0886f117c21b43c5a242) (q (ReplayFast.packedGroup 6 0x2b407d8b311526606c09d8b110ea618dcc96444985a2068407d84a509ce1d4422482dd1a71139e6178e791aa5112628c80fb015a1d442c98a5114a6112461444a585a219ec0d080ad01f62cbc549892f12661126252992f11d10b46d0a80ac8343008400480ad01f64d7c16881a125aa1122241c4790a4214c43ad872d28de5e7428285b101ca05161cb80150289068605681a10a4232dc247811b0a8a5d4c09942d181f602b49af82d125aa120a168c0fb015a4d7c1688483965239e454942d1815a068408d8521275a669c09941a185a2068405680fb0906139c224cb3115262ca43ad872d02761122273c48305a2068407d8b3115262ca449a8b0512621d6c396813b207e0a9c588448385a2068407680fb21f603ec87e9a0b18510b4605681a10a4205e49f9854701f602b487d80ed05a2115c2308b3101f602b487d811b08f214c419f875522a620d413a925d0f221c4466842d181f62cc419f80fb106a20dc92e920b34124e8469c41a181da02b429097bb0a8a4b542a4843f01f62a4c5888b050276031cc20944081df489c66940ad8342008400482d1015a125407d80ee815b02b408b82d10906143c07d8ad5165e3a3c56086f7160a139c87494c5033a2bdc84d8f548def4a848f486c915ee49dc267973889070b44076810501f62b54241827715810f164b7857285a31bdc168872d01f602b41e282c9022e143c0108b2f1eb24f442a084cf15ee47a4b988b0508862c4237bc0ad05a20ca439683c501da4d0c13a848381f6372459742d1878a0b2416843c5815a4fcc1e2849501f6143c560848316621d540c9829305fe44ac555882f2f8a4a4c7a28af6878b03b424140ad8dee03ec0568a93078a03ec56a886b165d0f1607d850f0e620f1465646f7866e05fc05693bf2fbd02b63d3833702fe1d64be484c527721d6419b87a7015a5f2407d84950eb61c9cb21872b027a143c662928f0fb61f7c8c188170fc626845f986f7351d1f8e8898ad48f4f02b407d87592b1624c42e84759866e05fcbf4473181f62fcc7478be28def1b244534659849630f231bd1830a56129c91e44d5899e13521c8c5330e5e0e421eac3d523d20db423180ff32f1109e1c184268bb70f345e244278c9a109a2e8c72d28421994330875b0adb18fc99140f38c624bdcbb540ad81e603ec056856d21f669c22b6c0fb166113a656a8a932c562b02241c0fb14662cc2168c0fb00422cc47ab8b2e854f1d6cbce872d0236460423c93f12a6e08363758bc0815b02b4079c0fb165102b60108009015a046c39680f30342143c6c880fb0a1e008400484e904ca20f44089293099e1504604844b2e62305a0d0c0fb164503ced2e90d90e5a046c194984f08f251bcac581050266120c042919f1e2d02b607d8021001215b424a8525015a03be5608e8f15a902b607d8a451486329c6698fe305e602b441881a101de03cc1328835106e20ec07687570eb2206c415881511724a7c168830d0d9206c40d78257041a0a9ca1985810af61a4a2b6c0fb0ada43ec19f88351036174428788110942127c560911d15a9174607d8ca71a9a3a24669456d8042002414781050ba2143c07d80210ada2cbc1ef87e28ba303ec6a6851b0ea609942c998030cb234d22b6c0fb165e1cc458244e981f6393a25cc7552b8e4e6a1d7c7210bb61bec37383ae86fb2b4c55f922716590ccea8a88bc81f700843d386370a6203ec00484790a3a50b45ee92f308be0584199872502364e4c4b882ed0b9e13fc8c3433382c21bcc3648bdd06660df409d9225097217445618aad0e360bcc40f44b982c21bcca16845f066e17a460880d331123c8a1bec1610dee1b9c379942d08be05c45ee84b886670584379837d285a117c5ee80d3066e13a41998ad9158a2c5417980c71e290586a52816086fb50b422f817117ba0df40b086e70dee12e2274c15929a61a7ca6d44b99fd223e41d7c72102b25e7a1bed8ff152d05869a6942f0e9903ee31b87a71ca603ec274816106fa1bcc364922530c22caa1bec56d165a1bcc2b68b330d92146cb6a416181f61c947298637023645bcb37851d08f214c43d3833723a25ac49568749020603fc60f83af2b860df42f998a705161b141988bcd233a12e48b2914d02c2395a274c4e9152115b637b86e70ad913a6274920d0de61b9c37b856d33aa30ca2b6c725023645bc29894ad31de59bc28e847902b21e84a16939326ea54dc33983b32b1e15b417644e98e4a046c8b785310a3a11e427486c90a8603b42478133245a488c1d899a5010e14c4b2a899689d313a48e8419b8a36271207dc6371ca61e9c010896701f62b4c0cd9ab711a61474cf4898513b60b5452c49858a3a67a4a828caf05aa3552469cad302761474cf486bf195e6004cd6419b81f62b4c89087ef11e21474cf492d711a658ac65840fb81f6066c2e8cad71b1a2424a82419b81f6174428e99e915b22ac428d813b244a60b40cd98708ba304ec28e99e90e4205648b58e07255a1e842e886e71b1a54dc13298451599259e54889671312262c4c2950517e926164698c7117ed259e469851d33d2259c51789a70de654140c78189199a26124d3d2291865259e469851d33d21d9c7f448d38a3a67a44b3419b83364cb244dd1b5151918de3d388d31c5a394c379920d269203b431b8e25269203b43798495294a) (ReplayFast.packedGroup 6 0x121c17683630f76600c99f924500be051c53f8a9128de16d4c5f981b072d1e9601087a5304a2a0a3d2c0210eb3045c0bc93b927b51cf601084e70e7a2a5c0bc9a9727b51cf6010982515b118be17d88530e791796317840c89cf024400444478122008422380088907607c54a42a7a1221522048c09102a61792048c483012212542f2813b09ce2b1447f890113162ac415387ae89cf147404884950906151419b85e502ae2afc562890125aa139c3d245e5812212542419a151501139e3ac832a89070084bda80210602024424a851d08f220c409d84830a8a139c89f86c9252a4a7c9469915075a03fc11b946f050a3332273c09109061d6c010883102760c0489f86c91781120e01088310602120c27397bd0a321b2494e8a4a89070084241883106022bec8919a67107212c4b11448380421474418813b012211e424193ad0bca1d6c2a29425087e2c3c4108ad328de1cb41c197b68bcb120c010883102760c0489f84e70d92146494e8b088907008428e883102ae024423c85e50eb61514519875b02ae11e496a96551042120a519ca330eb251bcbce842d08d928ce5268021146602440ab83372f9214742a285310eb6558477e87a58eb661ac3d2801f0312063434d86a32c320902526c0910eb6055c23c92d52caa58ac241c48315a51796418813b02ae293458485e515f65eec58a85db8976031c2ed87ea949b20c40ab8a4c9467208456948318a3a11e45299a15152e04f42a2913b151214644188a8328de0eb424980ed146520c640f88351072206c43d883094a7024424a851d0a62008407d8a5314ae19ecd0a8a970eb6522c2a295612a6a2a1c47c846d0dd616f41538287214609dc5414a33829e4dec5194a5781220cdcd0a8a91152e23ec47c87593181294e01083010a3a4b545289a15150e16f42a29655087e5c445454a518a922a42418c021060220c488d80ed290a52523acc75b0eb1120ea37848331625e72526c09125aa125455f85e5952217945964a4b93ae2c22522c51734c9290ec7791e289d313a4be94a33a2460082517c57716c11c1e392870693c3022c4f049e5a6a200824edd9170041275e988802093ab4b8c01049c5805a292a4d3c3f316b92686159973c932f4b54ab1498f805e295a4c5d6c9004126262bd9922930b5f6c01048bb917600824b8c049345d259e44a802081f71ccc07d49338cca198433481710ae524c6a6a86610cca64a40b8920e925f0094ca048d38ac62c6a468ce8528d1232604f9a8a914f1c8cc8f44bf897e4b6a435c08b13ad20be267898e903f625401041bb831606ea26fc59f157502460489254894b14c49f4914d2b1d02460108179012212948108a94894b024425280210e26146c28e8c7d267112960488021015a05e426f8a808123024459981790122129454b47e3813658623efd1e905764a723dfd62f047918e626087292905137e1809336812318e428e833725aa68d40488179020a669c3df97cb065502460488639346a606c96a815902f21d6426f80208bb7219c2ed44df952a2b5c5838b1315f2622438a8111070a134c26f85da8eb368d4c0d92d50a3a14c423c946f2f3a19941cb800b002a5d54cad97f2812318e43ac81790a3a4ce496a9a35020a669cbe586c9051e0084240992d325e232404847bfb03605c4d1a92d50a3a25bcc2a80110f351d6631c942d346a11e40bc87bf0eb20084b64970d15611d660ac981b0a620cdc3ac47bf8c7268d4a168179066e11e43df802115062a0454386d509a61cf446388d1230620fc4ea47bf82b2606c29887598e5a046cbce83212b1e034c351841a8e633c7c12790768bcb00841809a772246699c07688390942474443d85e48c7318e4595863902f22a44252c13d0ea61294c9646398c721cc40bc8b3330c22a5231cc73102f21d6401086392d9202b456c4639952e18e454147a785f60c045ea47598e6250b421f81790a3a046c3ac9339020a1b24247813306c60eeccd2965500421e9c09d80ad30322c523d3ca97150e2a2ca8088648eb31cc40bc80210a3a1d64056970d15891d6628d802115022a5c18086d5278a47dc26988d7150e4974a12949d15151cc60bc8cdd0e62008454a8ad730024c3a398ccdd08f251bc1c18731020a123c3dc8363144e01bc0108af90c8e4ecc922473199ba05e40108a9515860c0489197bd09ce699c41c86c90a3212c443d96b1160e4b7c1b68af88123150c3dd80312306146c5418903120e48f4b5e95470336042c08780911ea11bde8918ab08c8f16f426983a689d30bec1808ab089cf008489197bd106e1b24905930723a112968c1882b0f7e1292010c0211ca511269138b3085a3044495f912083430ab415791d080430b4401084950341008601080fb15aa191c0d0c02101f613a2056c51b027648943a886c923a203b48f84021804200240d080fb165e112405680fb21f61296d08833e88931124d1b80ac889302b40d080fb0892129469d8cdd1a71129607d81a1165e139c224c4a50892068405680fb0e62355c37b8d3c8e63048c396832923ca697428187632d9a05d237bc0ad01f6146c598872d0652606c3d18e8116221d3c09e852b325912960d080fb165e03ec58284a509cf02b407d84e7165118dec9787e689cf099428d8593067e139441b920b247e053cc2196fa894b03ec58284490a36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23a447892fd107e0c4c99f820b154e0674010947311d248fc97e920b00b6276c15a825f1cee111c592463b8042016c93d8ad08c5f016c01097b51579169607e827f2879139e84d88e888cb5a6c04188cc86871b8c56442d1aa66091a086c1bb20550426086810908ca259c446920b0042275444b883f247e222c41584d1067e59d416882b50602139c9f9980106862ab2273d3f3158511964b3888d241600844ea8897107e48fc445882b09a259d492282d106022b4c55882b515ae119454d42b5856a0082232c75b13510d0e19481170e5a0bbc0db919d23f60a04c27819d04da69748f286690a060d0c0ba4109821a259c44b883f08ca139c084833e89cf0f14273850f12ce2234905959701520c7c44b883f067e0b4412f9791155d139e1648967111a48fc905888b1056008415a8b3288cb275456c43c591762b12086c0ab021a4fcc0a9410d815604340a9832923f609d40d791e50e9e016c73b8d5f067d06be19491fb050264341bf811734ba479433286691266140c0d381752c165a6c032826d035d0d0eb0581ae859b1d8c277958b020a0f120d7c1712c2648820a9c05b164d043605590d900b600846558d510a364cca055c46500b62b44055810d02a6008417d84950012133402d8e77068220dc905862f0d92145419b831f251e03b4c36884a82a7008417d805b1cee054c1668b2482a7016c73b833721d5043602d8e7700420bec1a1883910f620dc40a920b106a20ac40d805b021a2af2055c02102a60bec055415380b62b42055c4e701561d6caa6849513521b2402d8021054a18bc26680088157016c010871509ce0a3c33d9895106a20dc40d882b241648fc0d7891f12462c94d4f88bd27be567c0a98279006202ac7a84153827a008428d8753353e054a273c05b15a2016c55e8021312a20d441b8839103620ac905881510f6043602d891f12460432241c51b2635119619b832d0042016c66b82fb21710a961308aa6835f06bc1524447863e572a086c10d0041108eae285ee85a309844f242b5b03e1262152c11305ad054e9ef959f27c61dbc01886d10fb1016e02d81530549037628a800881ab117ca47409188ca523a02dc2a501ba0244a47875b0042016c33d813b0a42111c06a979d0c9a0ad4168831f1cde1e24a3786330b620e26216867285a319ecbfe8ab70f5e0cfca12883b2f162ad215ac45722621eba06ac2a51316111c558815701ba0cdc18f8da28123016c048800900420a949db8aaf04ca00844c58ad90a2a04ec19f928b106e20e425784b1241621ec428814f01da5f2cbe2806f0c8e2bea02dc2a50276055c06e8521088e0244298802101f6002406a875b291e558421f805b0e5a5e7498582d1157e24a437683891606411c58791470cd619b4216953715ea522cbe0946f056a1e0c7588ea501da164439a96ec871310fc22b84e72f6e2c3a168c64d01ba523c3ad8091001214842238021275a606c232976b0f061b24bc48ab515725e0c55b405b854a055c06e948f087e1484298875b2ac2024400485150042133423a813b0a5e111c2418ad3157e24ac49389290e2a0bec89082d102224c348fa87e70fd21fac13c885701ea482c2e692bd10ce054416b85a500b6139c58180ab0f5a0c7c94687890d921bfc1078511090e19341c483e9049e108a273d13b08ae2bd41c28b0e89070a940ab80dd066e14849d6981b2f921c44bc48021012200242668475054a14bc2238ab1156a2ae489081112bb1035604880090042133423a82a5027603742908447165a2b149d6948f15f610fc22f8465162a2c241e6838533c20ad41b2874f01da0354be5806f3066213c42e85cd063e28da06ac52f02ae0084ada91cb01aa2b62213c42d28dd0cee18293bc854b0ceccea82a48677109c54882a5084e037496a948f08be024400484750a2a14b40108a8b15120f3419d4427a6be037219dc13d2f0d04bea329a3b025d0a9606e852101220084152875b26be523c21f80090a2a0cec528842715065e74326924504ca20dc41d920b11724a3cc1e869701da29fc2de97c5150d109e01080910012145426680dd26be1d6c38a82fb103e1cf441b883914fe482c43d928f25be1cfc0768a870b7262f489d8085298a531c69882048677111c54080dd0a425e22152c0dd26be2a5a084c2651659037606e815302120a9454a8179023603740488021026203b4b6e8008854b042406e89d700420bec56b410981ba0244ce2802081bb120c06e813b09ce145401082a5165660049db924532064a2c556883710722b5c08484af0962482c43d8851251e03b4be594c500de191c57c42a5890603740108b330276139cc0d92d531122c4c583815d079a410c2ed87eb0e9e2be4433846725e613ac152979d084e51ba152c939127a055c19b8ad706564c343cd825f0c75037604884e70042133428a848301ba2ccc54a8b2b3002045c0bc936115ae1c5417d833b106a20e440d887b054a4b7c55699c315f103765998a9530364b5408b817916261524a5a8b0727ce13c421f83cd15f233640b680c128ce0374431806f0b9a61cc0974647899a16f4a3a86468e7b1c542df8267199d120e27384830276008436985150ea6607cc018d4511ad120e273873d0f4a046c9b0872d00421b4c28a84cd088e14c42418a8127b6238447180ed033621d441f813304ea) (q (ReplayFast.packedGroup 6 0x5dc08b864706460474d248975063a63ea323c64701df353c0778ca68c8f191c9318caa8c8f56ac37b831d02ee045c29297130c8e1cd43aa922715a6330c9d0849111d223ac97e887b2256670c13a8c47035256ecbd747358eaa489c56993a111d223ac97e887b088e44aa37bc31d02ee5d0a323c31d19ae09dc31cc75d140918be03084a50609174622e86392e61136e9138ac6893f1c4c329849f070a136a252d65300424d7c542449f8e2614b42de8865070a5422241d38310de4d4a223c4d325be16f414a8738878b046c8ee929f0e521b0417543b59956335c1548d4e86731b7c36d8d5684fb00844f392271399018613e806102360c1419c8bdf184a309c28d8751056a308c3928357281a288c61093a111d24bf491f912b23ee09d436482ed34a21d221abc72502360d5c9a790b904ea3724150819a86af04f428d83470e8e3cd4859433982ee0c8cca289c0861b0c8cc8685371ae10276b54809c860b00845714061860a0184b65830d067603b45f2833917c501860108bd7193632740bc80611932565492a8c92860b0c14b6580ed061a0cec1ab83b5185e1c4c3aa879111d217349a9913d32dd0ed68ab876486af30cc19c8c30867705f4511891c86734f6c3b2430d82fa046c19188e7353656944974305823614c40108321060a300460183311cc60ad45ff934f0e4a09d417789c7033623940f893ee860b00840bc830500c20c3468a875528e223a42e6935324aa3412186c061060a0ad4186406182f20c8408d85310e4a0184a069213163a00fc639847f01c60bb491888d3094a07cc73e80bf2e8a08f2186c1790042455c92a8d02860b05e408d8531004234643a983051a2e1c9403092131a0e2c7491d847f01c6132c918959b19d50c160108d1902f2120c470887526a64954683427d84fa0c14186833917de335464489f113e6146c09e82b519a64874c8e8ae101da00fca2e833b15a64b3c9d0433ba5221d44137833b0b9e1b248fb88d710564974189944d0f261c441268257142e407219cc30d237a1c6c9138bdf06724e0a19dd4a5179e3332186cc271aa232ac66b8277243a03b46e4430584fa008464a8cbd244e343213ec27d02fa0c1419a830d06760d5c5f98bd51ada0d441a7825f045220721abc30502fa0c3419d8335244e2f945f194b71ada0d445ed90a104de26b45f8433b86762fd49138be486775654b60989a861b30cc5fb8be70a3604f4cd886df07690c160be8305061a0cec5698ad706ae4e84a5b88e932a232121abc17d0a361d4490e925501da0024c1486df093e5acc9b9433b861a489c56192d7067323a490594cd24390c3656c8ac51666146c18680090dbe04f4cd8430d8ea64b84415992c860b045c0be996f34be5b04278816d1aca58da15ac6d52b2909f6010818717d2300c9138bd6830f0cb40b7410982fa3ec207dc72f12a902ae8718d9d1e3d016e36486d326720022010c0210156143c4b3888b111a173419d830523061ae40c3805b092a0024268819d063e0c2413a8967112e20fc445882b22a20cfa02dc27d060a04ec055850f0212016c07d833702fe601cc80427d860a061c13e80ab0276259c445918302b612c415a427d84fa0cec0c380ab12ce222c8c183050d72030409d815b095e223c428888d0b9a0084268810900b60cdc0bf93bf2b361cdc0048af931124e64b3a8b332cf662d4583427d830e02ac4b3888b23060c1409d815b096209f415ac33b0156259c447887b111a482c01084d10212016c19b819d04da406c18f95cb01525a84076986d057e1b2439c85b90406470c459427d8156259c4459183060a0084890810900b60ce20c3c3050156259c44591830d72030c09d815b021e042c44b883f0042448419d828f111a1734905882b0a1e134415a831f2b2e4a3c19f803101da092c189830d0eae09d40c3827d0586203c36487b70f6a0d5cca742b58156259c44591830d72030c09d815b021e042c0108897107e4cfc890833b051e223491f920b1056143cacb928f067e0ad4018824b137e270cbf34305860a02ac4b38897107e04249228a90860b02ac4b38897107e008419f825f09a259d418289d5111a482c91f888b10560ad419d850f2b2e02a40848a7f20362a5219dc3c50ba204ec223833b059202ac4b38897107e2234905888b1056460c287815b0d72042c08780c32b2e4a3c19f92450062092c4ec89dd2fcd0f162e8813b0156259c4459183097618bc223810900b60cdc0bf8ab91c4a4e6407683c529e2508a317c05b021217442238021066e05fc39b8ac28ba3111c0848a80867702ac4b38897107e222c8c180210676448437b4447917602aa19dc0ab12ce225c41f802102121e9c19e4339866e05fcc8440ab888e02aa152cbef244e2f7a0a9c71326e64be4c3a40ab8e6a02ac31781530276042402d8021066e05fc152959b15e6134c19c8b211cee16f4945833f2bc212bc258883710720c04905887b10a22af424a80090a2a053c07694cf0c8d0ce602d8921124a1cb409d85d12846002458689850bb62af47a68b00854b016c396813b00422a9c18282a506725e9c41a80c723062c340ad942309420cec590473daa4e056a39ac10900b60084317833702fe1cdc592462f80b62a3c084c1090c5e4ea4010463ba37a3352317c109088f016c317863b0592008409e875528e6) (ReplayFast.packedGroup 6 0x22bc2bf81090a725a64517808b21c612a478f4a53931207743fc87fb0f9a220c8df8a519bae3c7c8718a4d8d3657ca171ce6f1ce6095c81881f3234a379c86982e30b69292e2548d8512a9283e0f488a30f86375c0398f5321c6015478f92a72061279e1249031049616b40f891a51e3d229601a83f3134e463c05c48819dc641dc01a8ff903b6065c70687f9000a2a8243fc1df216521261f7969883973fe4762803507e6269c4f588491c96072c3e79031237e476c78f46679ff2065c0ec90b288f73b8c01a9077021214e47fc847b0ff21f34333847321b5199e4ec80b888f7065c4c481c5038e437c818858725b911ae870857f20ee00d4084853908d621fc78f91bf0f9e22c423d90e30cce39f41c6487f80820174b1881fd010d210e0f78d7c8cbf169c0fe93d882ab3b8c01490771ff2076c2c28155017117164f384512e2d166e05c91913319106633d8ec5021214e42cd90db0d561a8c87185c5083211aa311c57707e6635a2e2c5fd21be167c2bb8ec50212171486b91971ff2392c4c996930fe21fec28588811106197c93485c68b8b17f42cf857700520fcc1cf990f141e210c423887f110222bc452865f0c4617242e287130a1a07ac36595ac8b370fc42cd8aec946f0754859459b87e219ec01483a1073a437c86b86a1232e438c7fc85fd0b02166a519c08d0436413a502c53908e6436c1f889e79606114c57649e58b2252ba4eec3a1073a437cd1690d693b7094c87149d987e20fbc8709a2521ad275e35390de93ab096487149cd8f6e413a4e3ca5d21a5259e05490e1048e0fcc4b349c394e2197453e49c187e20fcc86d89bf8776435a4cdc27306922f4a4ccc3f114dd262e82781f903e609148188d27130b095478f4967a32e435a4aac7ed1e3d24f62189166925f019c7d8492b99de33fc1b28ce2821304247838a74925302fc04c8df2882f105ca1d492784a240c248ec5212e65239e1328a6a91c7113c53648538caa214a153c117054d1f8e68e8d25089e34ba1c4c44f160104261c481090fc6042476148bb849a413a3f1c8bb0fc5234e54280c715bd22ee531981b01a63c7c459c0c714e1226e0638afc9133019c78f4865950e2a4c2de8a9090c7096478f4853976e195c5d1484b973a0d945ca483b9b0a40c2418cfa101570924125824d015518363068617103b477c109438990621f8c418881d0eb620ec290948f0f1239bc6d1979d28de16c41c4483b9d8620c640e881faca629d240ec81d0213042453a481d94ee29ec5378517226a29aa1c4c6070711206e3698008902b145cc66480f8d925f0a3f1c33121a51f6632a8a7c8f7f42cc7fc977103be361476247b7849a438a329c0210a32146c67a441f879a194c222841e84fb09f4af245a18b424e6a273c4e72735107e296885910c623a49bb841e8f6b3e847d847ad85ee42ca31dc6c901da4b2a25dce7509750dee0108ae486af038cb25414b80422a12056c177022e4c02030c14b0f5a02b4030863b164e0d5cc6e800906f62af21abcb2506ae30fc909435786ae2af231dc14b0f5a02b403087b70f6a18ec8598d6d213e5d6414a90e50de60dec004463b8c761eda3dac061015a1eb40a587b7063a18ea3d2c2cf09c118ee31d87a50f691ede6558cd704ee1edc6a8831d1ada427a3dbccd7249632aa39fd1d516490ad66a091c482971eb40568061157a2c8c15a8b27063a04ec3aa947331b62a3485988e90fb61cfc149830325fa14640a583130152082c553826b0486192458042b5964e0ad43d28d4c856b2c9c15a8b248f6b3ccc65447af860642ca1bdc13b06f51eb605683048f4b236cc6d8a8d11ae0a6c44c427db1b6235a056c061015a594c13e44478f7e634213ec1570eae09f422387251135111e3ab8021156600842238ae70276008456e94730eaa146447492fd06221cfea3988eb10f623a4905813b282e4db4252928e888f04ec010809115ce2b9438994730eaa23a447592fd10f60c44223913b15b512961499494854b11e43f1427d8eae0084152827d2572320a13ec13b004209f419c922706f632ea19cda7f2a090a9601082a5190632640889798854b1d5c01084da815b01840568339054a05f492a87a7094a0ecc56144a582fa4954004915709490a9603096c100120a94b6580ed11b62cbc3d28ac2854b002409d873f0f5a5934152473f82761cfc9ee8c8b2b4256523d6d2b919191e969a996e310d90ce65628061015a0ce40be96c10f4a1e9e08d8725281a637c7d247a596665b04004996f0a0e04ec36f99b115b10ce603080ad00c204ecb60800901ee0ce4b2685431aad02b6056879b80422aca056c0210eae2ba4056813b0e7e00223b4c51d190e307c3a4476580422ba23abc02115d51cfe36f931d26dd1cd61258f1e8e0f195432e8cfa8def02a47cd4647a062093c12482511e3e413c317d60b21c512963a89255001252dc5588ab7027a26b49cd8abf11d2697c6f88ab88767489c56b42a5a44e336a077c4450ed1018603084a501de18bc18e8e6f1ce6191c4cc8bdf1336309c152811b0e4a63749c9920d0e0e131c9ba8c1b0dca4ed407b911f2bf23d7c8708c0d1186435c1b283ed180e0ecc86d464782ee0ed65e9835284bb098c12e40ef80c212943178a8f02ee03bc191831d069609ac4e040ef8c8e002407783b52b5600242418abc8c8f))) (q (ReplayFast.packedGroup 6 0xfbc86b835d1f821644d12804321be0e641d8857b0d1e26240ee968f0ff21fec87187cd1106181c8df80af1f7e172478f8089206216740c594e30ae61ca4ba843ef9ff200cc1f780b90f961fd433343a5a0ee00146938f1f0092089c6f9439f9ff241dc0028049021214e45df8ee300660e7c1cc83bf21be15ec529439f9ff204240028049177e3b8c0199077344a435c333847b0ff21a6c3e690e3237e3c7c1268181a09e271c7d8400580920014116818083971f6453b4181800a012408481cb21b60e7c0c090df14820e9220cc58510910606762839f1dc600140248a3303023fe21d2c6a70b890e7e00282330091072e00280490466290400280490d52042429c8472830300b46cb89c4800b3b1483b800503023b8c0e590db0832437c0f483a5073200a4024839f0f9611ae3e1807688333b1400281811dc6072c86d83a520ee0424537845114ee17ac53283c983ca42ca1d2d19721ae0fbc1ce8b8c83973b1483b800503023b8c0e583a521be07a41cc8049021214e41108abf1576413a1d2c04914ba41da0e5cec520ee06047718029009200148cb90d70396437ccb28579141e1f2c1cfc221015e023482741cba0ee012408485390d4a0884234904f049a438c8dc843103e225520c0c00504720122002cec520ee3fe40ed8049021214e40c08ee314de29941cf83991102435c0e590db000a11443fc8a77131217ac86f41cb87320ee40e5439f821229bc28580490c3614e4536844d099e436c29e8473111a1a9431f885d247e437c53d839f2835060683b8ec5009204240c08399074a436c537844308a229c453b838b14a20f221d2cff920ee14e452681cba1be27944e241819d8a0124084818121b6277453641819d8a14e452688a121bd012687080491dc624a423580491dc64384084853903962d8486f81811ff207e4020855121ae0fcc5a783a50732295a1d2c08700be0d6681881d783ae42ca0c0c1090a7211ac0e58b6121be012477190e103020e644e083bb14ae435a0c0c53916c2437c21f84730cf61a8c8718b950b3e17f40c0857700de43b4b47969332b21fc43fd84cf21ae22c4441963d0086512444485c7111e439442886cb074a0d642aa41cb80923b8c76290e108320e640e58f1f14de0fcc86b83b921be275455f41cb9d8a166c86f81cb13ab07ac85941cba1c2166c86f846b021214e425490e30cfa072c4ea8b55042a07b4ce449d588d609b4532441988d6012477190e1021214e420c84728b37072c762846b00923b8c870810903f61aac8ed8a0520620ee486b83f3146e2d3a0e5c0491dc611ac87081090396106450241cb88d6012477190e10732166c0e590d69333093c78f465f8d3e197a235c0491dc6438423589299332436a235c9291d8a012477190e1021214e4123855121ae229423584729253012477190e120ee00a44cc8a6f21b60fcc4b3824321ae0e641dc90df0d1615dc0f48e1314ee2afc818845d1e3e1fb60328a728093012487081090a720864115904f1ff201d4693898b0b9629943f690df039a20ec4ea47eda1b63f0486b83ed14dd172e5d187ec80eb08ac7fc8219209e14e476285cb005a436c58d89930ff21f144948f1f00a6096487186a308e60e6403a492984563fe44c987fb1106160410c904f2c7212a486b90e3160a095c23990310732476c58990de809301246938f1f007a24a483b4049a0ee012410f80471782413a5edc7352d361eda5eac99d17891ede3db907697832f0405f40499d8a438483b8ff903b6264c3fd88830ff21f14423802d021214e411f8099017e01140248f5f21ae263c86d8bd521c62f6c86f868b32ca3efc7a990311b2a3c7a5edc69f1f6e11cc78f83991ea52f5676281db13261fdc3ea8251206200b4859829d32d6434c8e1909e93ab275478f4bc5849240c25dfcbbf20ed2f0604a8734977f14e4113904f049a438c34d95f30e69294634c8bbe93cb15ec0ed802d0ff21fec3e288831ea62942450cff90af63b1483b81db08e61a6c87189e521ae65946eb88a10fe6065a526cff920ee25c486b85850a721a94239839903b600b4b4b87f90f8a3d4c78f8a4d177f438c1268227209d2e8e5b090df172b078485947ed8432413c2c08b6121be1fb41cc83bb21ae292c0cb90e30ff6220c58947ed807a0864827847304da5ba40438f1f00be1fb25b0c6ab077e11ca58ed077043e413c58e873496bb00f46ef4b0387da27aa4cfc99f16052c7683b821f209e09248188d950f6d2c6e7fc887f1d892c4e33e8db8960b19ec35586a321be438c1cf8db88b973fe47628b0521ae21fc21f8ec5005a264c3fc87fb0f8a220c589858b0b2a437c87285cb21652c4e76294af073201cc028805300aa3c7c81891db2486584a582cff91d8a0e741f6887f13d52bb612690e315c3092c1248f1f206207bcb4d40058052001255fc029237e5e8c7a94a419d8a0e647718a331ff200a405787cb0fea1f0c4e290df157e3c7c8ed8a4120612afe7fc8ee310fe64f22cdcec500520e647fc859b20ee076c4c987f9000b1f343e280af000a01ca2cdcff91d8a00a41cc81090a72166c86d83b921be392c4e287f90f9a46fc78f84a921c619f4b47459b9ff21604762802907e2166c05c90e30f961fd43df910e95773c7c52687b69543437c52ec22114b3279c82748a58732229252bc9a7108e) (q (ReplayFast.packedGroup 6 0x3e44c2403b805e169c00386a11cde39cc0fa8e09037e01ac03497950bf21cb4472402f800e00bc116803a83cf437c00283df1d8a392c01583a132ca100486d41818212573cb4640db800a0f7c4e287f90f9a211c084905521ae102c771403b9ff200bc8718007000a0f7c119821b1dc6413c08487cb0fea0964ce48f1f23b60e92017d0e321c2001c01790df0076036c762815503f239bc7398215209e096478f91a51ba6046c2da40db8076438c00283df145e22bc3e680da82ab0854ce440db800e00141ef8215209e08ac771808d005202da01dd0e3000a0f7c51788af0f9a22b43fa80071ff22714762803b209e096478f81091dc6036cce341098066471a06dc1f300ba584cc4396e8807719f42fe8ff9000e00141ef82191dc62e54b49402f805e001c8718215007500be87180070076001400390e321c200bc7628ecb206206040ff805d013e5dd453998871ace021ca4886ab243a09ca017d0e3005e3b8c08480db20610426003825b1e3e03e649790d281b73fe4016800723b63c7c8df87cb0fea21fc876402fa1c6001c017803ba09e67248ed8862805f0864003d077005e036c01d800704422b84827402f9ff241dc07c90df03ba00bc86d803b000a0f7c08440dba0ee438c45d81e7005e436c01d9077000a0f7c7fc80db21be0774084c1551dc6102c71a90d681b741dc0848f1f01b60e32084d07721c6249c08480068303096c78f402f80760604003800508123b8c20090d7080a41dc1ef802f21c61a6c1cf90df0af20b8c827808d2d320e644219031049e3c7c21884710a924c2a171c18103cf088401d402f807606040179076830300ec00284091dc6100486b8035000e41dc1ef86670ff21f348df80b71e3e02340c0410983ee667201dd07721c20b8c86f868b00761ad453b403ba0ee00ec00381e721c6210c084903083cf4384002800700760b8c0f38ee309be41dc493804100be07bc04344df800e22944df41e787be079c83b884320621066124821f209d079e86f907721c6249c02090e120ee017c0f780870732137c0f390b285c700ec0c48007000a16340fe82e3048610642d3839f0c2610441ae967f332a15cc3738da688330b8c01d8007329207f42c680051cde39cc20c86b1082259fc1de85f30bee570c0949a06883341dc003803b03fa01041df84192062266423dc05d010d10661df971e873f0efc32f42e3a0ee00ec003821f209e07f46e88bc482ab00cc957898880773fe407c803b21c257a40aa41db82ce5dda0aad07721be077486d868d0b0200141ef90e3331a137c2cf88ad07320e6c3fa88a321ae278c2e390b3006e3fac1878f5e81f341dc06d8646807700ec12340dbb4a2001a01dd0e120ee3fe42c08007000a0f7c7368e710806435c01d804921be1a2c0ee89e306d61fdc3fd84810faa22c4441854d0c56189c2e387670a2617fc30087330da65e3c87288d711c21c244198875051e604c06d80f880933fe401d90e120ee16040249031038e278c3fd88b1331e438c084c15501632da44cc404980be07dc5ae402b8052022cc9e97a30161001e00380491d8a41dc00283df0056436c11c8ee3005202e43e587c30212437c0f483a100ed0426024907714b2001c1108048805f088445d402b800a0f7c200840921ae3b8c01780b90f96463482a8aa0800f01247629077000a0f7c87081091dc600a405c87cb0f9e203445187c311620b8c82781db21b610443468599009e1534003802b21be15dc0f48d7280573b8c014800507be02e43e788b10f961f0c171904f005640c402a81d100e100ae30985a703e2649c1094007a1b6438483b90e30d6266341288a2f0a9e15f481890df21ca16b40f897632e6a2d942f990b31ebe0a3c84f839903ca001c01542e38c06279c86f868b1c1d076e1ef81db21c60b8c86f81e9073d0fbe127960b1e3d0e7eb058a611e3d0b8e34f85a7127a3c7c1c685a70b1a503c0f891430be5076ecc78251145e15fc2be903121be435c87285ad03e2013c1dc997b2e6a1beca754109a0ee042486d90e10d1a012410f8a77209e1ac435a873500922f5483b4109821243820aac249209d0426002840321ae15fc0248ec520ee0f7c10f904f0c06042486f868b23664152084c049043e413c83b8ec50792012483b8a6503e22f12024cec520ee00141ef8ff9005a076c02481091dc6055486b80b90f961fd44c496971fee437c2c190e506ba41dc0848ff92e9608f417190e30b4e18d43609283213d0b8e12991731e3d042683b8ff903b60f7c204840b21b6435c1ce89ea80933b1483b8ff903b600b400283df21c2278c3fc87cd009202e47714049800a0f7c83b90e11ff21604762802d03b6278c3fd88b10092436c34686270bf6180caf5904e8093012476240af978a413a024c00507be41dc8708ff90b0200b40ed89e30ff622c4cc790e30ff2211c20190d720aa437c2d380490f8a08fc49e8d8b1e3d012633d869f0c4e17f4871400580920e7c11682e321b604241cc8ff9009200141cf82331dc600cc51980af0f961fd420c90d71f820e9686f857b172a5a32084c049000a0e7c1198ee3021268944ec90d7171a114c1cd89d717310b8e00281090a720e7c024821b209e292c87182e310c50e7e1cf8005009241dc1108aed209d0e7e83b8005009239bc7398ff9073e436c1d28ee30066) (ReplayFast.packedGroup 6 0x97c3da4001800209ac0244001a062000483b805700ee090a02bc001206217ec038800104060122000d0e100e2437c2bb90310b46060c0028021009207140008ee3016e07e47fc90b321da1fc43fb87fb04da09143fe88c1011219f434490e321b62da478f805703660b24165909f0cee0074142828d051e1adc36090e50e9a3fac503889f0dc102de8188ec5045602dc12a847284570004771807121be438402481c51ff209b4122838d1e3e582c871867d0111000603890df21c20124115821913160004ce4422b845608121f7c3df12cd076e6f9907680e30014010903121c201240e281db20ee0fbc121825121c6169c0388805350e09a486d867b080101c60ed903107de3b8c02481c5048e07f4762802900aa01c21f7c1db206217ec8189077049e3c7c11f960b07dd02c634f80b083b7438402481c503f607fc7fc8ec503b63b8c136838d08e73c7c20cd0d303223ec21c6d0ed0ff21f143e6802d13c2022c86d41db871a40c20ebc505014619da0aac7a131c64bda045c08b327a02cc1cc83df08e502c62d3893c81130dec53b404982aa40c4044804921be41dc0e990e10d162aa203bc24f04a218bc78f404982aa40c4044907721c20014010859b00ee3b1402480b118ae075c12188c91331075e0108c57069a0d4c10f81db1bed02c6346868121b60e7c871404980ee3b1487090770b363fe412380b121b60efc4b88c8121ae0f7c02440b18a9a0e641de8b0321ad01de044800520ee166c87080b100ee436c12890e306b20e641dc90d708323b8c0eb87c7134d01de2cd80210d1a094413490e3100a0d643e1839900ed02c687090770b363fe411f80b113260e643fc884704a2438c2d391a90b16435c4c790db080324f44cc43ef84a2438a058c05521c23fe40168e111325022683b90e10cf6022439980b121be168c2bb81d30b8e220c404907703a600140108268816341dc87080050042179c0588ec5080217241f782428b9341dc2a6d6e9133102c62f3859b0cf60944871869f21b609a440288030fea1ec48c688851326263c7fc90d7232e457c8d083df0df64a842a682b134f635da044d07701121ad435785c90bfe2c7405882428bff41dc058823e8b9319ec04490df20ee074c2e48ec500aa001401085fb1dc600a4134880500e31f0c03845fb883241da2e4cec521c215dc83b800500423fe42cfc02d2345022683b90e1000a00842cf80891d8a093c78f80050a9e0d4c1a688c903b6090a200d0770d620efc1278f1f08f65ba40208246811319ec02a825121c609a440287f513263fe4044840108323b8a2cfd0770b37073c859459980825cd22c8c74327d600ba205cfa117a5075e02a993a82ab102c0aa81d68af300142a7c0211539075e002802104de2a720aac40b2ee240c40aa81d721bd0556350815489bf13bc3c6447189de528222ec6212059115662b802116a9102e4cd90d2881301a4bca439388e20e4c23943598b1a46a2171d6e908ba65d2153c61329610986a9f845d02e24aea0f3c12b098d07364738a76832b1b9c3a34169814a2072084ca6b04c2299206dcaa904c22b9205cc56333b502d629a82012afe34c48d540898b4e16342fa4063a2c60bb2001c0b5000602e2015c0cf005646ba01dc4b709f61e82019c179054d00be90880868057018c06740078b025a444c94005800e00ac116802f000e1efc7fc802b005e001c00283df00763b14044904f04663b8c01981090f961fd488781970af6435c86f81ff077a46e201dc007007640c417180898056086c003403b9ff201bc017802b000e00142d98f9507a200ecb4a81bf03ea437c10d80db209d00ee003802b005e16cc7ca869d000a102495384551dc63c7c7ec81e6805700bc003803b21be00ac0448194811f189c8c891c6811300ac01d89d521bd00ae0448005000e00bc870803b21be15dc1ef802b1d8a36140fc80412062168c04790db0d120854827860304aa189c78f88ad00ba228c04383990b91023e6c2903103f205a435184312616675c1398327186900ae0028007005e438401d90df00023b8c2bb8029005640c404790db0d124132047c02b2062001c044808f02d33c7c12a80b7842a413a047c007005e1a8c00290e10076437c0008ee3005202241ef8e6f1ce64c2cceb8215209e471c3e5918d20aa435c86983f907fe05a43ce850480570014003802f21c200ec86f80011dc600a4044857707be07b4b4d8e09042a3c7c827808f237e180c311802b0f9e435c1cc88b12342457c313966f0b7a2aaa044c03b21be00bc0038ff90112392c0e6883a81130014003802f21c200ec86f80011dc600cc1ef90ed0ff21f3408480b7209e022433b41959d8a36141ac4001800208ac7fc40018432413c30183df074a3b146c29031039a361481885a30432413c301857704aa3c7c02e96130862436c3448627115222b43fe87f51146278c0ca85c700021eb4a0a43a58aee0f7c4e287f90ff6211c45890550c4e435c344840321b500ee0178007000a1a842d3803b20620e341d2840b13d228dc26f440b874a001c3df802e874b0014003802f007640c41c68ee30b4e1a841d28ff913d20854827840b09bf3b141cf83bd0821102e00283df00aa00a420087cb238d10061cc87c332750e960028007007640c41c68ee321c20f7c01992af21d90e3610c82e3a09e)))) (q (q (ReplayFast.packedGroup 6 0xab456344058a3a67a2200c40d0476103a1f7cb3925722dba1f4c9fd0042258a1e4cbfb00422cfa1d2ca850042298a1d0cadb004229b21c6c43f10b50dee1f49528855b4a6c50c91830da664b4004423995d62b744d68ac683d307a41198021312a29a2119c02114f107a60108835106e460c91f81e900424a6caf28b72843757949989894841f07840108337039a0cfc41b923f0042579453741ed8042403459e41e9abca2cf20f0c3370111076e15682ea833300841338a648307099428b859309ca4a2a092ca7d12ca29a207cc621102902de010931114f9022e0bc94bc80e7235c8fb40698ffe47da029d9c515d10016289978e80030004002804904e500b62288adc800b000407c8001000a40c40fa90df03da3fe42bd8ec5005a42cc78f8053038a01a486d83a100e61f043f98199024a0a7414890e521a63d7c84f82db1f0901a600081c501163b12002cf1f04360006034907700923b140028021000202dc818969b21c6060c86f81e90d0a315a0c1c00100d202dccce9030816f01a483b80491d8a001401081d115390006034907700923b1400280211e3e106c00090df03d2315c34290e30aa637ca000c0690002161c20d8e6f1ce602da034c06900921062034c0691e3e00040ed8221041101a678f907713b63c7c024800500421cc481881f100d2436c0ed940f15ca2b8cc52845122862b72034d0b31ff2062c2d380010c0e161c00280211ce639bc0ed91e7281e10a486991c303ae1e743cf909f080a34c4148968708461dec10782c1139d01260248068811700b400082331dc65a343fc87cd0f8a022a034cec520ee0f240f0838d00d23c7c1a9969b21c608e40c190d2847322ec83b406980d241dc76289db00a619ec002802100021a6c34c90db21be0e841d2823883c30dec871840903c10dee0e280690cf641dc76280050042000434d869921b6437c1d0826908d620120f0c06920ee3b1478f89db1e3e41dc0f090df038a19ec002802100021a6c86d83a106f6413c1138ee3327a0e963e2880704d10dee78f824b20ed07860008699080101a61c683a51d8a01a486f907700020dec871868503d20014010824d209e08840f08ff886f70dec1a643a5a0ee3c7c4ed90771e3e0e3400086070b66092c33883a521a501a61c683ef21c601a4204d077000245cc45d4069a1c601a478f440180d2438a1f7d07700020d346c98325082e02ac82743a5a09e0c9420b4239800264ec0398ee3005a08e47fc438d80920e348189077000209248b9904e871b40c420d8f1f0437000410d881886f7181c2d98671064a538a171c99f1641083e95d920f041d06ce0d9896a850b11f43b081d70f4508ae68780211765086668f8d2b1a66110469f4215ae3249f20ebc5350f3a075a107d3b50d8e447a0f9cd1b0fc507862bd859e8367008450140718bd2179c04340578b1e668a003c645041d0006000800521c200840038057042a41dc03881c503e207bc86f8ec50d1606cc10f8ee304d2201440187c30f92582c78f8029327a64841cc83ee8367015c0008007042a41dc87181b306a60d3412981831e3d06ce02b800100e207c486f90e1000e085435790770d160dec00240718002001c2a9800100ae001c87180711e3e46942b0993880e30854034c25320ed015e02b8007048e026433b805720ee091c00090e304a6434c78f81b31f61015e7fc805721c2001c03482191dc600040f98ec5038a09b4b05838d1e3d01a6135800103ea437c87090e30cfa17f40e28007000a00841368d0904323b8cb49968f07be0e6450240578002001c2a98ff921c2438c034805700e2437c33e826f155101c6000800721c2476c7658f1f1d8a09bc10c838d1dc501a602b8578800f43847398e6f0002001c33d806900e241dc34590df00eb07c40f0407180d2001c33d800104be102c0f6827280d308fc034826b1ff2000403481f31d8a413c87081f521be180c0028021048a0e9403a8ae280d3097c205806880af3fe402b800080d3001c33d8272800f413c002802121c200040038071038a01a40f681ef20ee3b141a9834d03b63c7c0b381b31dc60234014824d04d2438c40187c901660fc498590da80e301c4827800117b641da038c069000e00041378aa91ce639bc85981e121be07ac7628dd300e237fa0f0c58d016f02dc7114069847e01240034057a166077c0f08056800f413c00280210002001c03481ed03e2076c1218f1f0f6e365435a8ae480d3001c870904f0c06001401080011ff2091411f81f503e609b486f8ec51a120e9403a4007a09e0004003907700d25a6c39a4069800e273483b4057a1be37447624007800e000411585b31b0a06fc0de806b00d242cc7628005004239cc73782e318ae015c14242e39d8a001401086a121be07ac54e422b8456413a142c1eb21bd08ae8718fb104b222648694007a1c2413c30180011ff2091411f822b0b6636140df8ec50f7e001a115d04f21c23fe411f82450b02180c000822b0c4e0f7c859828504e5001e00383df1fbd0a16002802121c200047ef8db521be1ab40f085cb00ea3152115d0e3115a1fd412c8f1f23b609cc86f86ad05c6271476241b380ca059cbaf418382ce5e6a05bc5ad1b6a01ac20440af94de01de0108adc80e3010402f915d010d015e2c69794800340c4000907700ee000405790768093) (q (ReplayFast.packedGroup 6 0x606c01b80f302ae22ccc0e4037863e00da0bdcb7905f20bec5ab403782fa06840bd85c9051e01e427281e10e4247bc6f486090e8e0abc15c82bb14f629dc3108f6b214a4024879803732d616148e941e181e6055c0d0807909ca0784107851d020a4ce42c995a530aa25bc37797cb002254dc195963e841f05ec53d81a10b9208940bd8a7b09ca083a112cb8516fa2e1cc13800883d308cc0ab81e9174e1b4c20441e182f603cc0ab81a109ca11b48bc80d311663c920d0c17d02f603cc0ab85c900f2139429881a10e42536c8f7953f0c1217843a382b9057626dc0f081cd04e636d41129425228e0e2c22d84eb2e06079cb75422582ae034c4598f091e0a3bdc778862103922d520f0c0790e421d1c15794db01e6055c4bb89792a9e36d4195983905d90686079815702f601e42728531034250948a395690716116c33584eb0a3a5c0ccc1974d2dd623ccbba808503ce027c13992f72f4a36ea0d0c17b01e629ec2e481cd1166061c5c28a2d1701061e07988b3039a055c0698a7b0b923c2c1188f270c4207820bdc079303605c40bd88f527a905ee0be80f300f2606c459815701a605ec2e48225030e046c03c872d0a6229e46db958f05da0abc0d0881b1e5508965d08b93031704fc2ed418786563c8a0bdc079303603cc0ab80d302fa04bc19588b31e4504be97984f109de13ac2338079303605c4298872d02365e74a378e032de6198409291c9025e05ec705823b045e1ad20bdc217044a1ad2097d6f30bd662e41409230824b046c0808083026503ce079812514c605ec03c94a9039a49542e484e51f2e15e409782311f760fcc7e3417b80f252a40e6808b1f2e021413940f3824a03cc531416f9f0e09247cb40f380f23a849f380d180f2606c0b884e5296a00cc2a4808b31d601742778d2714e60344cc8819d04da177c0798240824b05e4531406580f2606c0b8837f23ca6974710818b0b6601943f691a50ec2584c0ce826d244101e629c83b900f229f2077c6210ee101e61f780ef02de01e4272831d14f629bc531827d14ed03be092852d02de03bc03c84e514da29bc53196c102fa5f84004854b34be29a423a84cb087e29c438d811133760e1443c86c905a904960778539024a061c19c854a824b05ec03c80ef09ca29bc53b96c12ca665bc0be8a7b0a0e152c11c86210f4e049219cc061047367bc15d81f78e9a1d1c1df94c0830f05f403c417b932e03ba0b7c43703ee01e40bd80ef22d613c493692550012680c21f9a010a6208e42c68187323a05bc019921d007e01746b38345085e3704391871f06722bea2c6c23900f205ec92a9a031396168c11c859f01dd117e3a999fe886f07dc2728b0883ef07dc1f7c5390773061c03041f780f205ec92a80093402061c0fb823914ce29ec2e38a6c867366ec3a187990e1908e60c3807902f64954d01845b0b4507de0c3807902f645ac278926d0a0e49540049a0109ca2e6c5b9898316c5061e18c807882c300842728adc80f301e429c8061063e01e40108aeb00f214e403080ef00f205840c3823909ca07da11cc40509ca265c004807702961d943a8813b08ea14b401082390e36044489083a10fce1fa42658df12466215c56f83cb070610da11cc021158d07de0108ae9047202220b0c0ef0e4a1d2c3a382af0576046cbe582ed03ee399203cca7d00f2257407785fb248e17249af8339108200241dc83ef31b648340b0886d0d9216321dcd39f07dd01e603c99d501110b56436851082c3523c2989393241a1c9408d83b9077e57143be81331d1a3a5c75583f31b1101e653e80ef0bf6523c22f8171275a14842e48a6b11ea0e84538935f02c23c041d2800914ce01e416a8a6882c31bcc0b045fb8b9217ec53d8a7d16160222311c725065917ee2e480ef14fa188c5389a5f08be265c0bc942d07420e9400492b931b629a443685fb2419188e53d875109ca188c233862a80f34e4c90685b90d9201e2315c9810741188ea1694b5074a265c004847507420e1422084cb06ca548c8778a6925ce4e4a2ffd51925ce1d322e3c5170b8d17ee36485108b931394537459f806631ac045805d057652946b340ef81de167c29c831900c103be077859f01f3008457340ef8a72167c030831f0a72167c03083190a72167c030802109ca2bac56e8ae90e261724004942d0a3a17ec04480ef01f22b7c46e845b10f60e8426985bd00b61ce22fdd42d087e1d4438984e515ba117c2338adf2c2e0e822e4c0210902014a2cfc59f14f1171e1b284cb0dbe56c4243459f8b8e594c2e396c10b8e002453e859f14f5171e2e385c88b974d7c19045c994d6299c05bc301016d171e53c85c909ca171c28e8a6f14fa145cd3192fe8b8f171c2e4c31f14f5171ece28a7c8b4705f401981171aca04c22cfc6d332de141c97f459b892a01822c9c12d334d16362888b7c8af3139401981790116349c76944e5a276147cd2c854925aa59542bc80210742022456f83a511a613922c5c7250b0f046c176457b8e2612ea2bcc57934b229aa2bcd65525aa69642bc808914e204fcc0c45798a3e1524d2c83a48aa72ee40108d148a9b34440108bb489cb1c3ca4c954688e769747108d2906fd11ae3aa83128837147440793388813008420444198b7a2dc2205cac730ea2a721d8c531091e66941d8916c88130734c0142ad874a) (ReplayFast.packedGroup 6 0x557444888b90ea6132416f895b12be2e140e692790d2e187c30e86cf0ca215543f8882530be0c2c7ed42dfaaba222c415813d09864e2216ac749059b1b2493c42b9831a55bc46642ad80a22b9a13ec50d0c9509e623c88e4847742ecd2e42398896195c50d4225831e062416241e1a19a4452028c05103c202d601080b483c300dc18c8ae300a30784028802114f5083e17d926683d31cb408b85352f8a26dc47281bf09f616cca4f41e180a206c618c8ae880a306c40288319006e05fc39b83a483630144010850d302a223444b923f107e6254c0f92770d9222fc0b8837f00120616194990d0e5a045c29a847934da2394513812082e300845344121836e0ca48fd82810e5a045c29a8479059a51bcac78ee7293e467c216812082d30b240b44051863201445354113822e6a02028d815279a222c446882b241648fc24c85290a1a60544458171111a482c9ef813d02a200c441593c90da21b2c3a98065279a134414782c90e2a061445e831304f26624301808d0fa215543d5859d03620e1c02881130386385c43c417186b611dc22f4169b02a222c8c18ac702974a6c0a58b3882c311d4289885880ab041402a412f81da04149ed800882531344aa498f481bb03b408294ff01a348e400440b5806e29d203cc0ed020a122c00440778a2e4922032d891302901562918374806f015418e805500f203443908065006e1394298860900ee05644dc943129a60d1c1a2925522d6152c956874b14aa037400484eb087e1b24c9f85b924321c342b4867308b610b48d484c7016a04dc037994902525b1457c8af50c422ad407b82de82531ef455b40b5822a50c40948d630169034602a831d01a103be560924b15a9034602a96c100ee1c240be917d1f9501de18c805581a201dc03c86bf00f2015406885cb13720cac02a8079006e01dc06885cb02b21c8485780212b1663bc906879b0dca3764469814b03c20022068c077006e01e402a815900ca008427285cb01a203bc097816101f220845634161806e01542e5814a825f11e4a47843f0a420084298979d28de19341c1842d0b6211b44698673075a456c247813901da2b7428c814f0fb6460c43086b9283a2fe2077c03700aa1e6a068c0210012052c09d80f92c9a2aca03bc32100ab0c7c0688065006e01e427280ef01f21c84a6d91ef255a1ba415c82bb00ee04bc6f48009255a1b240448a550ca6008402a890b121a2ba456d95370c421444a6988710e9e56a202aca550c121c84298846d22f2152c2a28ffd09d613bca699219235253e41cb81e728de1d94a1d8621206e42fc8008f651d92015470f412fa55a055c04485d5025e55a48a3866b00365d3493e412f8e4204ec010817112162b7cd21903e81df01e407792ad057631ac1d240ef81a203e401b40d181de002424a803701de002428e942d01a2055c01084e5020a123c4b797532f960ab43b240ef863e058401b87650da6133401b851501a2019404486210ed6235c47087e110ea121c28a847502760dec0a840d181a2002464783a481a30e9401b935f00421d645744065806e01e4272981b00ca04bca54831d02d25b040be80dd00124f9c23a80ef152614bc0f48b2f15821b7c5888af7079a034428841e98276327c69d9a951a4103be097817d27ce00dcb60800900f201940ac9431063a606c27281e90276083cb26800915861b4c55c8ab101de2ad2107c13b2c9a2ada0f4c12f006e5b04004807900ca0564a1894a903172a041548a8282d3062c097c03700f201940ac981b09ca14c42e5812f03d2002423c942d0a3a68d415280f90e423c6cc7f976b0cc21a8c7288169048107a63cd981b00420e9446981e182764dbc0c3d1f30d7104be03285cb00f200dc0108159303605c4272812f0f360024d1a83a5064254d448593f5310504be03285cb006e1e6cbed814a80cb0c6403c981b006e0084272831f00ca536c8f781870b72179c1f48a0b13f627fc500838506ca1104265813d0ea637c442783a280cb00dc07c84e500f2606c0b8806502ae04bc00492550a3a0414d1a859312de5d54be58011192104be03c803700ca008418f84e502c21d94329981b025e2b7c23a8021079a2b6ca94886d1b4904be03c803700ca008418f87650da612040ab981b08ce4bcc27788d301a604bcbe3832b09821c9c79087050bba58420b0c161006d019603283a483431f6c43688d7090e1dc41f9959e81a3117c4364065a96a019423380d0831705f40f0418780f2606c0b893d481e73ceca1a40ef8e2a04444674037806e01e40ac84e501e6061ca549431063a29bc53d8a7914ce298c53485170e4226e4a69813f04ee1d4c1a383110a964ab43a5882b0d921a7c46b80ef14ed061e079803700f205642728531030e14849af948f2ac210fc53788f514f2298c39089b929a604fc19590472726483453892191451061e01b832081e700dc03c815901e652a4a18831d14f6299c53195fb14d103ce01b807902b21394190852114de29ac5338301030e03cc53197bd0d921e0c0e6823120d9061ec0d93ad14e20e849af818b14c503ce2e5803780f200dc904831914d600dc079815700f2061c39098370e8e0aec7c64187834200dc92a80f300f213948b5854b14f613ac2778507030e07a4213979c830f06840c341e180f245aca6d854b09de1a7ca6941a180f2))) (q (ReplayFast.packedGroup 6 0xc6401b80510609014e65e802116ed014602980510476014c18c805115d5014e28680db004255140a88053122e2d12029c15101b60c64029850d2a8a00dc0bf81e11c6213241e44053acde1c940a8850d01b6551401083190ea6014c33d894712960f24264819319fa0aec92682d5222a4c84c6692610d9e16e42f4888b111e12b438c8b3b166a497442881e50f260e9c1d485fd07da01a20a8c15101b60896010850d067d054608b80db00420c642868053032633f4926825f0d9205440f084c9099e08940828a6d298a0422112c02116ea2e3c17c99b916a10786010960514d1054601092ab0bd2042206dc31914d60c6411180db02a2245c5ff415181b6088c18c803702fe38c41e484c9222a14fc44580ed24ba484c9cd81e081b70c640a8822501b60dd4bfa4225844a002406d82b989020b247ac97f4844b4f345734151822e0c640298051056e0dec1c08009020a69accf48ec7353a1bec099822506e60dc44db84ed09de1c441ae83bb2576229c3b69321093604f43a9850d0a520cb444382b90c3219343cb88e9241648fc42c8151319a0fac56e43818bce132488a82d511161c44ac1437b86f669acd4e919709ce2b1a1bdc009222a0dd6445925d06b74e6c56342b7acde0adc004433fa5ca29e219cc6d324f10c2e85c88d103923fea0dec1bd1c290b7e3698b308577235c67688e080a7014401b805305762c9a162cbfd00422d0215dc03700a62c8401b831900a64e84478883f248a2b8a133c33f045720d4255918324ba136426b969e816b635444a405380a20c6402980b51a3200845de40b58632014c2a6805306321d943aa82dd1711014e13380b500a6143418c91ad0456591c445925d28e608aa133c05304ce46b405a42b7899209f2156d3a50a75099e05a875105ba0c6405a891715cd02d60288b2d00a6014405a802104ce59bc4a78bac84fb0b3490642678ea600845dd84d10c2a2c2490b86c90da668a45d640b580a602d4b37831900a61c940288b8b1a0e1d1c36493e4816b014418c80b480a70144029823b04ce2b4c9cd88ef2526008419b891704562f7488a8ba684cf014c028823b004212e4534423b804229f2029c31900a507b65ee800883c32fa49cc8b6e80a701440298aeb03c22b4c9cd88ef17ba4a4c88a8d0083c32bac5358ac7051e00c6286939b11d248fcc66813d25fa11ac30188ef2526482c4d685a10ea614a4b028a3102a2053c88a849b08960234018998910b21f4c1e7405380a60c6456340538632014a0edc1130011014e286805100a608ac4558d1280a7014405a939b11d223bc91f92932bca014c286853d01b713445734053b14a2b9c56e87df00a502d668b84d10c2a33dc268875304fa4f34004852300b5014602880b501b5061637c9554828f00dc5d7405180a21c8406d8337006e051c0c298ff00261d1c93082bb1369061606d8021066e051c0288185168e153409f81db16f659bc5d58509300d076e0109aa325362eac8c19a6b33d2222c5cd8507163d06160c28021066e07344f741858a1a008419b8b4303da69ac132904b079105862868cad13de04fc3a9929904ce460c415923d25360c44250810b233249e20a3c05101b600840a3816114f5051e3908339028d05862868721022e3b1c0108337039a2044087c4c90011014606d802100a229e206dc31901b5024e09e87530a523894c7a9279111622347ac91831056058407a80f12a5e0c4c45e8093330e043c9b440db81b600dc15698ff0e421d1c93082bb028e26d4009c01100264f520a3c72124c263fc08b94cb02664f5400c8011010d036e01b818501b601440a38d0a830b061406d8147828e1cb401b833910ed061606d814700a22ffc5c380371e3a389206dcae9028e061401b817f00b20cac1398f8f04c6036a0d2c4c919c106160a3832b0309065eba484fe830b06140e2814700a200dc147817f033a38c47d18f790616209c3f98ff7032e617c7688fb307023ed20c2c14700a2345465f8bff033a2e1c865929a828f051c1bf823b028e528c1578329022e1cb40ed837f00a200dcbe28f8319ce342c68a8a091a1e69745c384cf08a6061430a91e51c4211cc09e800913ee33cc21893890c3602a426f4147806e2b8c15687210a6a0b7c1628ae9022e3b1c0048a6b04e614242648475022e06941ad8147056e07820a3c43f04e60b5471185291d8e04cc098967f076e079c27584f908025fd423f847d051a04f4445888d08be482c0a8814707ca380465c41a5827a132416a8753022e00dcc52955d2712222c44680a91056482c18993df13ee082c076861b048204cc09881a506b2059c0178087028e0e4c71b42c585be14d41628c5b198234440d6826304e638cc80c42c585be0ab408b87211d8e002426482d51c4609cc1628b6f169a04249a342c593561c8416284c905aa04cc1db9a930f450d6e09e84c905aa142429484751d8e55749c4888b111a02a422f920b27be27dc076861b07d604cc1df967f08222b72162c13d0e42132416a87530a1214a423a8ec7314a55749c4888b111a223c054882b08be482c42893df13ee03b430d83eb02660aac037967f24f203b42dc86c9090a0b141d5835919be11c43d442df855a045c3908ec700122ba40ce81c509921c84028828f05aa16e42f698a513ee0b7c0ff813306730aec3a342df8c36) (q (ReplayFast.packedGroup 6 0x42ac390832923f663bc1bf81e902b21aec3d4946f00d608ec9f882712d9e5d72138c1172f8a119409941e9822e0dfc390813d1d8e08ec1dc81e8847701f409e850f004262942a0888d241648fc98a83293542008492986c901a34f8c5744031827a01f42878021047600c422080d1269203b4138814e81a304f4287802101a2002426480f7193a59146414441806204f408b85370e4a112422080ed01a211e4379968322d21d22224c07d0a1e0084c528541111a482c983844180fa00c49a4842f8042094609e80d1001203dc559403180fa14e40108321000239bc1288fb1025a42cc6b68ba9192e327464d80311905109626d8aea84a3045c29b872527264fac03e850f004262942a0888b111a497491f825084e309c43ed43b981da03421bec18f03120b021aac88b04e34974197423b84e2143c11d8bdd0012132488a964511164e8c569427186aa09c21adcfe5048d034628780d1029d0d5629b812500a2045c29c920d2726683c0008e6f0b2109c603e850f004262942a0888b24ba09c4197c35b15d50a3609982c7058601040438017051a11f438f921084e301f42878021314a1504445925d111a48fc9cf82518042483436493e3080108ee03e8756845b14ec22985c1308d06ee5e78e1480fb653403e416da12a3e7a03ec13d02ee045c28781bb00fa2254446920b02d905469e68cb480fb10bc03e8151166106ee3aa813d02ee045c28799f502db4ee40a7415182ee045cc8e85cf2e363e1c1378f9704a209247e48da11f15020e13885e934ae045c0bb99c3243a59dc50985e929ca1374a528f3d0e3e0c3c2cb876d046a15cc38686af0c221234331897a80fb10bc0bb81170a1e08ec0a8807d06fa0ecc04199c3045a06ec197991d00f6020409880ed25220d5400480ff004e050ca98816d0cea12641dc834503f23a421dcc177063a0d4a1aac50f09920d5422983b915910d5629e923508ee222a197cac51582650c55a422d888224020ddc08302a709ac508408388be10bc03e823b02a60df40a88177022e14dc21281bb068a374c19780830262517423883550b3208b43c2435582ee310a197c5f7089211cc861903b02da07241aa8599200d06ee22f842f00fa08ec1d98177022e14dc08e817323d601740dd8083065d06ee22f8177022e05cc03e842f0476054c0dd847380ba17dc0438041188511c64b49649339d117e29c80fd02a11126b8798b6884b10bc03e815306fa05dc1318f9687730aa4224415395322a6c9138aae81fb0c74024407d8476143c217815102ee045cd40800908be01f45968ad30992591203ec06f099205dc08b9a8100a201f4ce197f704d6067407e888b111e497442883b9090a56d457d84530b7a28d4902937916121b2458a85270c9254c4caa40fd8a7a14ec21f844b0b8a2bbc29386492a620f44239995480fb05dc5e98dd302ee01f45578ad91662098c0d682fd202901f6264847100a2045c0a9807d010604c407680fd090a23a447784250b9a4a4c0b695c12c76140c0a186c9154a24440134485877256d49b944258182109426488e911de173494984890a7a58ec1b1843f090a409c1c5855f078112164ef8afc82a717dc242845315922a7c0a98af68933195432b8941204e2c52242c53d111649741dc95b509324dcc2428aae893351cc59644859c723fb456c4477a4ba0ee2239d4eb081911c64a2892d121224d40a988fc88bf014429c8048888b19f484043a98a6e379c84b975685975d8c8d0804b1e9508ee217921d02ee64740a883a9252203b408b85371bb63ea411d8f9f0a1e5c6c7c382cb143a2b621d9c44511fd054690e8151085e4a44076845f0766487407681771f523e7c14a854288bf143c5628ac30eaa255a0a8d21d01da10bc0bb81173502002488a888b24ba132429f8151165511164a0922712090ece1d98b32888325149138908886f185c28243a9a5d64e74b6886f50e3e08b41d4443195824f34561442f822e05dc079c32302e604740798351349225d413591a4885b09ac7d34427a44e3d5a03bc07709361852208d26915d51026010855328e63462200cd1127423462168d19705a10a061408fee87df382471186ae87d73fac859434d864e0d321f4c1a3058d0ee61dc8b3083631d4c0d89470862b1344028850f279214fc18a83d58d9203b413a82c2879f567c3a9876f01523e6218ac13d2b3e1d4c3b786f706290f2607682c687734e6c56a40658a1a01921d5c44530b90e761ce884886c3132cbd8431986c20c62182c30524b5039627b80e487530144b324219aea618920f9c1f304310e9e028806087470144bb04393806e3fca1c3c0511f890e0601b9742832b1c7c0ca437b80a24bb2161c05105850b1e02882c68583014416042bf80a20afa190c05106410dd60288e8c86e700dc946437180a25c621aec0511e7d0a8e14782a2867f147472d431f851e36ca18cc37707a90c260288308860b28e46f142f988fe13fa15dc03f1b810abe1578c5e81cb11fc0724283897a328211dc72326e907962b7828283c30fcc422417b804205ea0d8c8e924164bf491f81938ea2014409e88bd23ee633418982750d92186c1058fd482a32b5cab98b3281e764ac028c31f00a1036e2de84c90a1e54bcb3c84b10746121490240698eb603ca028c0690042014453d40698362014601b805114ea) (ReplayFast.packedGroup 6 0x2a42035c10107d100c603e8021121614dc018806b00ee032c07c81a500fa143c0108ab315ba07a456384e9149e1c54913827715d22bac2928159054a18fcc8a86c9327e56b476e83f1214907a603e80210a6e00c403580770196069456e890d08f2045c287940103d22ba424893f30ba22b7c221841083d3008403e80f91566575403b41a586324ad207cc0cb00d604148f4849500a2120403b84d1006204f403e850f00422ba456e875301f209c456386c90e2a4ce427681a5113a2b7c73699a0834b2ba43a9852915d60cbc73688e92c1a48fcbee885881f301f401080cb092a2ba403b84d10571032e07c80cb00ee01f41468008819703e4065807709a200c403e850f00422b1c44a9645111e2bac43d875b2a9a26a436493cb15390486078983e81f3032c03b807d0a1e00849f992e515d5032e03b807d004207a400440c988c6148c1b6929d06321b9c2f24077806201f408b85370042242c57380c9001201dc56380f90476626437d810515d60b0c13a85a0819301f40108ae7121600c428784c900ee2b1c8aa9645156608ec57540778062564c035c07d0042242c090806b019200c403e81170a1e00844868ab3158e13a40659227149e1c545758ae902b2460431f99150d9262b4ad684c125ee10fca408076824301ac064807d00422acc44a95d511162ba492e93f328e62baa065c4d1027a008455983a1001236bcb96968901ee02a456e8ae9246a149c31e988b00ed01ae064803100fa045c29b80cb00d603e60108ab315ce2b1c9138aeb31fe1afc3908279153a0c849eb406b804214dc03e806b01960324018811715662b9c1d08725099e54341908ae924f214fc36480ed063e04ca065c07d00420944064c07d0042242c15480c90196048403e8105034a03e426884810a1e00841d08ac715ba09c422686c90a7a223c1d1887b29c22a72154c0c900fa04140d280f909024a84364827180fa00849e49898824311e408b85370e5a562c1bf812111c9032e08282710d9269b495080ca84e301f424a81a501f22254445925d279210220d2c1050df66a74d3580cba32e0b1a064c07d0192032c02880210742002456e860500420e840048add28ae2ba2065c07d004200c411d807d0042069428780cb06aa4f42064c07d004201440188009019261bc0f4803100fa008411dc90d27aa2b9a0f4d3cd15d1032603e8021034a143c9e8888b24ba0cbc03e8021034a143c9e8888d0b9a222c92e80090062032c39993cd01920f4422c84090c7a537451f836322be53b41e48488819701f40108ae7273e01f401082b715d10326010807d047601dec548ada80d752b4504403180fa0084572807d027a00c406581e900d6143c26880210e6601dc29e888d2416223c43d8271247e4c6c5638ae90192542a035c06b0062002403e81e9051b008455982a9158d07a6065803109a21ccc03e850f004207a400480770a7a2234905828d260e5f12146c50f00621344010807d0e66032c0f4800900ee14f4447887b111a48fc905813d04e24c6c98a807d00422a74574936b2f5d09c6010807d00d62aca03bc02d23d20ddc07f807683d301ac03e802122aa2aca068c3210001032e287803109a2008403e98a50a7a223c428887b111a48fc2e6920b00d6045c559931b26a6002406885bd260e0084065852515d10346010807d15b5032e09881332a06164a064c63b029d01ae03e802115ca04f40688495077201aa03bc90b089600b40648adf0196450a035c06b022e01dca62803109a201f40108895111e21ec205406b822e01dca6280310e6601f428780210b4a04944db8371019207a42df89b100d649a462e41e9804201f4018873300ee169409289b706e2032444a88911172045ca6280d103d208ee03e850f00421042064c43f089600b44798adf004e03248a140d180ee014429c80d1010a0002068c03100fa008406880ed020a00249ed8ae881a301dc01884d100fa143c01080d1047600248f4802d0a7a223c43d827130ea2b1a138c02118b61854628423b80fa143c01093cd18b63f9c66040d180ee00c403e8021112a222c446882b24ba482c91f80d104e60c52068c371141a01ac200407780ee03b4018850f09a2008403e98a533f901de03e802115ca00c403e80d100ee1b242878021074231345634077874601da068c23b27e6034211dc0770a1e00c4268802100fa629429e888d247e0344028853904762b9403e850f00420e8c36493e319d23134660423b8a6e1cb4d2e91e51c423a8427d919f03ce000203bc031004201f4028873300ed07a608b83290e5a69748fd82ef2d3605d427881430c9a1d6c02886970d22097c30d878b05663572068c07d00620084c52850f082101de2fb90df2fae170c672403180fa00840188ae680d7045c194872d34ba0bbc4db8270806300c439080d100d608ec03e813d022e00845598ae515d2455400486dd2e622b7403b8ade80d7034403581e9047701f406886bf085d07a6287802100fa62942a0888b105600845598ac715d209dc45e40d1822e1c8409e8ec70772034474c8721022e3b1c00494c50266014403e802104e613245728ae9153a0b5493c8263077a3112068c1170e423b1c09e83b9022e1c847638e9900d614dc0f486c900fa008428798a5034a14f4446923f01a107a609982c70e9207f4146406b822e))))) (q (q (q (ReplayFast.packedGroup 6 0xc428781a5099e14ec30a888b274630520d2c031152e046c0098479006206949f88a8908de2a2a0d2cb0b1809068e0188a8082bb00c40ae8a89152e2a444d68a8282bb59bc009415b9ee60a4c7ba40c98a6a0dc4192872d28de296cbe592230b6e60ec1cb4059875e4ab202ac01300b21ccc268850f01924e64c7a815d111622348c1920b2536148c599893915ae0c9402a93070789015652d847928de16dc99780552a7903260188a9500260164268815c80b314e40188013019201640ad91ef02b23c6ca188377255a536cc7f97350d421e9202cc0c900b2056e59780130dba05742678af680b3004c23c91ef13720564a18872129b6486450b92ad0d9235b40ca80310a4614d4ab094d3147601640ad8ac312722b5ca9b82773112034c788415b8026286493c86dd099e2b2202cc6c900260ddc51d8031152a04f4018850f0a72545c9f18bf111c24a4c29d815b2a7e01640d49771068a06f20adcbd933622faa064c15b01922cc40ad80c90062062e9cc8a928193004c01881a50b9e2a5c5998941128a03240d1818b15f5069600985cf0a4667a40189399152a23ec47c8a810192489c5438a830317133c13e415b8026056c0d28d570dba062c69641a582b64e6401880130a1e30bc36e81a482b7056c59980130dba062c57d41a38dba389407692a10d92286493c84cf198d062e267815d8a7e19bc93c415ba73200c454a80130a4667a42408031084e2a020a8c1c505fa06b4af190288217005c63f40f98e8e67b43c240ddae821c148bf971c8187030c1a499068187046c3928c6105de030c065d1d72419030e08d8e65026501f61928c4a80ef040403b813680d7068c040901700d501de020803f058d01c656992f51659004e004807100ee004c0f49409027a4554aad8ab0802701dc0388013001201f40ac9431031501f69cc915502a232ca03bc0f900e301dc004807100fa030c018835f28120144c37813d222a556c44589051596460c0ae80c72a9a09bc56686c928ee0d0a061c07700fa01c4009800900a204f426491152732222c446888f12822cc48c185cd10f6551c0ad80c709622c541828b092a9a1b2437195b30e722bec1b185b91cfd01f6038801300ee002403e91151116460c94d80c315ae61fc33498892a8d030e88a888b23064a6c02885350a724f949e680dd009239bc7d886c915aa04ac1638a5b0b6a39f203ec071002600249cc80c305be2cca038c01300ee00c40388a9327022a5c3ad9409150618fc13789a907de3ab453f40718216004e03b8009099201f400980710e423c6c9568f0d24c219a436493a715622ad46d68ab880e3004c03e81e90011004e03e8077001200c429c805123fe032ca6d801306be4f5400c80710091032e11c813d2732032a11cd20d0d92030e9cc93e5166501f600480c300f90486bb18599026d03d69138a828187002406184c90062143c07a8251152d03d626480310e4a4e7490682cd1529036e22887e480ef01dc00480db01ea4454445915523064a6c090940915610486004807701b603d48aa91151116460c94d81210861062e88a888b23064a6c8aa95a127ca3232090cf0d156103d60188a9101b601dc004803101ea0484a04818b152504860048031152a13240189689150103d603b80db02b2002401892ad14aa536c78694d31ada1b242dc921927ca03c43728a8111f623e4541920f2a6e09dc3098a8b01a6411411c824b1e2103c60188a9481b701dc00480db01e203d488a888b23064a6c569940916564f3459440f580622a42078c13d1e1a030caad8ad281b701dc0048121222a222c8c1929b01b65024481890701e9036e0908009222a222c8c1929b01b603c456b93cd15a903c603b81210012445406e888b1056497c13a88bd127624dc07892128243036c0288077006214e4090940915062a4c3ad804921660bf453f808510ca437cab697b88243036c085c00900622a4c9e68a9481eb01440788fb081b701dc00492ad1d323c3436480c3222a4f94aa440c3a55a1b2478694db1d32014409e80310a1e14e454a8a83009242cca8b9a51101501de03b8009018607a40188a97018a00c438980db09062f8206dc0c500622a049a9886f274103160188a92818701dc004823b222a4e64445918325362cc45968ad901b604940909115112222e4447887b111a173444591832732132428795470186031c06280c12a5e2c54258810b22861ce458486d708a203d2090c5b90b7e2abc042917081eb2c244a1893f0e721b3407a86970d22098c30d8aaf04be0d7207ac6510c9e048206dd39916622cb457d845327324f345999115111e214444685cd1116460c09e84c90a1e551c06380db01ea2c548a7848916120f4405483632bed08ee0188a9700ee08ea128d645150508ee01893811525069661482ad18110486090943306ce122207ad115111e2144445918301b6514a078d115111a482c4459183004253fc07a80f1253601441479547018603147d090b30f66098c414830680ef01dc00481a503d34e648aa8ac4834b01dc07cc00900fb00c48aa8a8080ef00242648031027a01dc9ce939f0e2201f454b80cbaab62b6203ec6f506fa00c4287939911f62a4418d8a8908a2583203bc009006201dc5998a9727ca445406e86c911160b0c4158275117901de004803127324454445925d2742) (q (ReplayFast.packedGroup 6 0x69841df8d650e9a0af462140c38c420fda017c07901de01f4061812f018601e4077807d2e86015403080f1005d030e03c80ef00fa0c340618a2314ea29ec0e7805114c629f453b8a670ea604fc9d088b511d24bf491f831101af0a54c5140c394ea01e4077974300fa0c340e79213281a00fc392811b022600be06b80c31b9a484ca06803f0e4a046c4729231005e673c15889bc8227517453d87530a1a073c5318a7d14ee299c3ec813f25d208b44748a6d25fa48fc9f883113146034c45982951e2503be0778fb100aa0e9c7d8805100f24ab462594db02420d1416740ef94f6043403c811300a203bc13785cf06a206f419a921d179e6472077c05101de045c90e991d075204a41a281ba82530144b2c811d09e20b2c1854113ae860434077811707525f9453440ef81de29f2086c079255a312cd1e810d00a20d140908e14821b01e4d1e93d714d103be3a881cf14c629a453a8a770e364b5c28686552ce623b453688011172097438b80c11166450c537407980f22aac03c8bd3021a0d4419280ef0a725b2c5328113155903be07780f380aa2a9a077cb5316b2245c5ad4079821a03bcb6580ed00f20e4c191832514f22cbc59888db152501e608680ef2d9603b41c0839306460c94094800900f268640798a9480f30e4c19296cb14f603b4c1580788253495407740798ea600dc0ed807934b204a20edc7af16d903ce09e852f16661d54a3988e90b9a2cac7f6843f230a151c00485070a3e11d4266885909120f8458340ef821a03bc0798323064a0ab40d8cbaf17722d145518bba81e703bc08680f300aa17641d3834e81e7043408d8baf177214342ec8bbb2a8a03cc5a2412f80aa0e9a077c10d025e03bc02a8325074e3ec2077ca7b14ea0c9408d8a7d01de4efc0c9c009277260aa097c12f032601541d38faa825f064c53d812f14ea14340d8826f06a103be533830301dd06c69728bb6825f0d3c028812e83271764086412f94ea254c533410d821a00dc1da4113825e0182086c251021a386c0628a6500aa31dc28d8bd306a20c9c0d88c78821b09441548055021a33545f78cd302260c9c66b806111b2076a089c9f113e62542086c2a900aa09440898c231a9a04f43a9851b035a10f46538051021a0c9c6a7939b11d2482c97e923f032609bc0008dd32061044e154805504a20ae454782ab064e0024089806085730bf485c42a994d229e412882fd14c6045c0d683a92051094612882a8856f00dc1a941b183620182159c51b03610ab602a8b2285532f4c0ab82a900aa5aac0d242ab95a22c9438a82e88553055cb558238851b04ec38a924e83a73c6477f81c91de906960d28b22838f01540304049a0ee012481881c703a63fe4ca490de84fb4a4cc98427b949e29e213cc03100c109c67a7875b0a6a0c7423c8525054a5ccc306844684a300dc7d8423b803e00440c4818d2e9602fc320823e847307a45344223904612849fd41e994f6298c53c95fb14cd03be53d8a7d14f203bc53341cf84c629da0d2cb25157a2a3cafd8ad0834701341684129973a2edc3108bbc81e3098c59040ef89a24fea062cc7500622d5a049c44b14e101662868fe68037006c51e405580aa00c454a809300aa04a402c409380aa00c454a805500b2143c462809313762cca049c50f00b2231402a801301922cca02cc05500b22cba02ac055012600c406295d5150101563a9813d0126015406284d127920194c0a853f0d92186c445888d01da20ac905959f015203c40778031034609ec54841a380626054447887b111a48fc90584d10a1e303c5f69875079e2f1a078c0c500a2134429f80ed27921b2402a801334da0694be540ef84de068a062c09300b20312049c09300b2004c24080ef302a49bc7ac40ef81de004c24082c91eb6088c4dd8b308127016402a853900a2024c3a9804901e24f24364890f034b3f041f540f19f622b544188c6481270a3c02c8013059203241118b31128624fc04940c9820a5f2c08d84790a6a562c396832514b6488c14085b5037e39f48a282c70e060322049c4d10125016602a801308f200c407891ef02b226e439094d3286219340d281cf1826268c4d28bf517ca536c52a8d6d00b2065490c95371856285c60c993317a254fc4178c0a839f069400980f123de0564a69864d0e42015401881cf06be53dc02c92610aba28aa0e7c1a5002603c48f78159286201545838b2b0a1e1144aa48540834b03c402a8753027a004c8f7815929a619344dc94310e4211e401881a5255a536c36485b924324f8c50b88d710562184189820b039e0d7ca7b805924c21a844c88995084226320e7d3e311be22e40cd803117e2352454441a5b36e4f8c93c85ab11ad05768eb9187021604ca078c15d01e24e6459940f181e205760ae9399002601540d28bdd158a492c56c41a5a7321d4c09e850f0a520694ac9920d0d924f8c3dd927911c2126c267929310fa348c1f28540834b4e64584827b1659068e15582c282bb0154018815d034606945408a97006203d20d2c0312b2648343649279099e2a1a0d1c013006214e402886fb2cde529402490b30e9a386c6b0972b04de40c40e7891482bb00c40ae81a3034a07a45699227185907a601881e9182a2fdcaf28277066507a6018922725d22bfc5f641a58026120401882c9034a3d5c61641a58e4a) (ReplayFast.packedGroup 6 0x374017831d0a6a596c3ad8f4f069203c4039c013000f11e429284950eba46043c4870104e20a94319974b25ee15cc003921900e503c65348a7914de1344aaf409d95262a445318a831d462a5a038cd6f0a1e02740388b2881df018453a40eb805e0c7447d88f914c603e4379801281bb3d7401740db94fa004c59340c9ac0e084a045c3cb1242248c48f87130caa1e5447688b911d21734017831d0ece03c42df8fed0d265c8c21f83e30c361804364857d0d9a2c043148527154a1034454875f06c61554244859d01da022a05ac13b2572444cc248b2680e31344038409d81ba02d404e80eb02ae569c26880c901b62c2204ec09d01d72c9caba8a74813b04440ab95a709a20324a2d809d319203048a18b1481bb2cc453c957515a902d65348ad1016a2b6206bc2e111c902b621f844f28d63a72045c2c70586069ca0140558bda670c6ac8085298e5822024d0291d76077c7e9402f805e012453d80551649020e2b185d70e462c62024c02f009101f603d811880f303fc075402f806e2bc40174049809201e4041802f1e1a01f40e34083805e02b40ce8049010603b404540ad815a012402a8079005e035c077806081af01541938060815b012402a8ad1151e492c55e409d80622b645968a9713f22bea03cc04900f200bc03ec19d011603b403e408b9b92150c13a86c9058101f615f807d058d020e0ce83a3057e01f63648275033501e602481c7137601240e3994d009201540d240738b6616c40f38206809300bc135804900e601e4028819d00fa17a4a52818522e2080c37d86e900be002404193932875020ea5286c904d617a4101823b0d5e1acc30d86410c6210fc130808312da2854b9340838a26557444685cd247e56cca31884a80fb29d4039802f00f2022c286808300f9022e13581772d55020e97281b080fb01cc53e407980fa01e4186802f009201e403e88f7010501e603e807300f225b44b58bb116ce022c0568b7681172ebc17b822280f301f40ab8079011601f4191812300e649b40b9926b321a02740048a7d0ea2484c07692372ba22daa03ec07300f903265318a6914fa569c53c4073809200bc1358643019201441a698ff00e50326017826b0192055c19380ef00f20d42045c08b14e903260248643005e63fc11c408b94d209ec5334049809200bc0648a7514fa29dc28692e9011623bcacd92930a7629b2064c02f00920c9407780c9064a048c07d94a30e5a4674135817712c20e1c1a5811d2b3647ac28189d10516156c0f285ef010227b2064ca6314ea14340178049064a03bc53c826b023647ec13a813f01ae0144064828100120374a2c80ed0745035ed0f95168093035c024802f14ea29f45348a770a1a1d4438d96732e9e29b206bc0d7009103beb2f89b881af0c9c0a9802e8093298c077802f04d6012453e875114ea29a453b850d02221c6c96b967311d223ac536923f257a02146ac85ed033a081c53381ab05ae035c16c40ef94c601cc01787212a7e4ab4a6d8a550bae1b2447a88f714ea29a453b8a6d1ede1434088813f1e7266c453898f314cd01ce531804994f229d49378a68805f00bc0be8073009203ca039ca65009300bc0248037068e014403989b9038e022a039c04900e600ba03cc17716822d1c59b95d5168901ce0bb8051006e01cc0f4807900fa190c534407380a200dc02a83a713760692024c02f02fa048402440598e46633a024c10d00b2044c0248f0d00c259bc0048515164a48343648b27151e636c03940498226043401780591f3a04a429a92ad29b668f407782cf01e206241af93d5009104a639f8b26821b0434090c177005d04360178f9d022601640868b2300c22c941598b26821b044c086802f0c8603c47d0411380aa0162086c05900aa2b44547828d16450166017817d00b1030e0e48eb880b30164017808b82ee01f202cc02f02fa016401781770c863c345318a7b14ea29dc53c8079027e1344c0a85bf0192222c4478009230621ec369873c80f329d453c84d100f10166017817d14f600bc0bb805904de08ec1af808b27aa68f4024408b94c629a40458a7880b300bc29a8059255a536c52a8e23039e03bc1a491f9333e030c3b0896d12d6183a077d06d059e38ec4e98ebd025601042c840c394aa536c956872102ee47e4ccf89b909f61d8c2d391a923de19cc00493f1222a049c44582152306253494d895881170bf4cab405994d229d453b805914f101f65318a7b14ea2a8c53e407994f629d453b8a7914ce5fd4d0f9876805f01e40178bd3056e022c186807d242603b4061805518ee2f2c46d8c78818735a45a9408b805e2f4c03c83b500a2138490e92a901da022c02a8c4718ee31e461c851b2721022e02884e1243a4a4407692a9022e2d645a58b5b16921c6ca268277075223a4808902325fa429a017c079005e0cec017803700f20d3c92a800908ea152c8b584eb0a625d5c07780c3066a31ac0458033007e017404381f7077e3c3a061d16b09d614c401b97570a9610fc28384ef296e0e0452a94a9255a536ca698609243217cc9859a6133de0efc8b39763048a02a40618a9515ae62240d68ef91dde077c75a40c3821a2a445448a8b027a1d4c061410d83a6226c0638acd161e06b422e40ef80f200bc8b584eb0a6200dcbab834f0a964954086833518d6022c019803f08f6))) (q (ReplayFast.packedGroup 6 0x32546858c5519f25ebc063951f118d03a62928e2501da124cb5d83ad085604da06dc02117fa2f5c5fc8bff1786143c22584d130f102b6396958b004a50243ad91e5014e05fcacd40918ce60e2c04840a78eb6149401b87890eba4604aa0942081234604106857280f3562c012872d02365bcc0349409011101a63ad940927e601a4330856c804b001c0128479023650041c885350a6e0cc40698da91b36234a012c0250ac602b424a852501d2036c03c80a72eba0a2cc2a810b280e05fc0488272814f02b408d84790e5e14dc263839501d2021c03c84950ac65d740994079804a11e408d83910e5e159c2b280ad01f2244c178853709e613dc0dc80d300f2009c079822f042e029a079c0e9004a036c08d872f01f209cc31f8479072203cc48940f981b61cbc08d847905da5a9c2da40db81d200943978563015a046c24a80fb069203e4a0680db2a1d03eeb2980e902361cbc05682ef2e3e03f207cc3492eba543a074c0250e5e158c08d8495036e03ec17680e906925d7490940e9823603e424a85630e5e06dc17680e906f103e601284950ac6046c39781b705da03e40fc826d08f20e441bf975d04f219d453389c32016431c14e8f6c81f35d74be540e9804a1cbc08d81b705da158c24a916f01d207e4bae87b881d3155c23c811b0722009413680e90e5e45bc2d885312b8606dc17680fb0ace15942b18561092a149410280f92eba0a2c635801d0662084c3ad815481f311b42c9918481d31924236948e814b1cbc2b185d281172f0c0108b34804b0094397811b092a149423c80a50b6a16cc0db85ad01160b4c07487491cc23acc6fe8ea7053e30ea074c77d0d5e318a052c02502361cbc2b1849505de0bb4bae9213068e5a9c012872f02360bbc2b1849505da5d7490983470a4a124c01b8479072202b4a0095c3098e61542d898e5284221dc0b38279039a69d49a2901c804b0294292802509ea1e2205dcdcb1b9e093c6c74025814a11e408d872f2b86131c2d886af014a1584af684790236500439784c7072a16d405280070722159c2b28563092a149404580fb05da043401280f9039a5d74010811b08f21cbc26383952802001c2b38565015a1494249985507fa02f407485050eb60cc4a16803115c5009623680bb017a100c012849281f311e408d872f098e16c4ae180f90227001c044410d823611e42da872f05da02942b18561092a090ca09821281f303e483e90830cfe421207cc0f90d121a0c84440f9888a41fa052c47902360e4405684950a4a18fc32480a5011608840db80f92802570cc2a98b308da252207cce3d1c52092470e40a58c9202b408d852508f20294113810d252a03e4439410d814a192431f80ad0236149423c8775021a026ca00910d30a904361138e3d1c525ab41268eae814b192411e80a50c92046c292847925964a540d180f9a80213d43c340a5815a14943ba8e7308f2046c1c880a50e5e159c2b29401098e1414c2a839501464c92056c525023602b2079c4f50a4a1e22078c56107220f72077c2ff06022d5a075c29f1f95037633a861881b765cc17640ad82065f3a04ec2492051018eb4e886c804b003c01280e300c501c6287939680d711fc08f827f246100be2e28af307122c8200dc7231fb9004e08a8288800f00bcb29802f00d60c740038725002614dc9cf8323024610b417782eb0d762392009d8dd001250249cf80ef00261424038400781ba05dc035800701d62a3a003c02f00d60c7400383351236006c04e86f3092a03e41d988f4800f00bc03580dd063a3a640038d6d001202b40098dd4815b29a4d518a74813b002406d809d00262b44aba8b20813b29a4ab38a7480d700bcb2980dd02ee01aa045d1a12c5e5cd494a407194c6551453e406b80e2022c591802f00d650240c58b30811701c403580f101e61c4c296802f28120c74547892101de04ec24a98db28e6505c3aa91330976002443688ef094e0304586851510fa0f2c045954d060a529c364809d1601022e296875528e623bca0b84a710fa0f2c47492fd0e2612ec586913301821284c6d88b710da2494017831d1642022c32a8aa704d606741848275062e082c125823f0c36192434a80ad160103ce017806b281201c459380f180d600bc287940925ca037444a888d2416222c4159183002600bc24a850f063a2a5c5629547251e42cc7d0829322a101c6017806b281229e453a802f063a1344078826f0c7e1e143648a7d0e26332439c85b90d5e1ad4326843f00e21e52078ca7d09a200bc5318a772d3a222c88a99312c76591c50f8009087e024c537850714da0db43249138816b29a40188ad080e729e40188b2280e309f4477406b80e201ac06e8177005e594c547406b80e200bcb298ad100e200bcb298b2300e601ac0179653016902762888af280d701c4017965300d62b42003c02f2cb60d247a7875b0a6a0c74003406b8a5e0444039813b22261fbc3f385cd0fd221ec95e80dd005e596c1a480712ca63d3c29a8073063a2c8c492892116021c540a887ad0a322a9c55e8495033a002423a84cd09660c24035838304ea62341ad82d90c8a18cc0d592f703ce5be2039c071103e00ba038c0dd02ee00bc038807301e60272039c0dd005e0c7429a965b0eb63d3c1a4807301ba31b4038c0dd02ee00bcb2980f100e203ce19a891a81e3) (q (ReplayFast.packedGroup 6 0x944652411586020bdc07fccbd00622dba06fcae3006229aa001c3f101be09a401080030f961f3c45188b11dd1037e40288031146221477440cb8b1231ea05dd18311161fac433973b093a510a005c00706421bc43798051017664fc00986c9051a032c11497630b3206a4a6f800b1ad60cac06f906320d20a4c7a340df819e0a3406f81771d82074481240df851a00dc06f80f701fe145426482c523ea014a07fd3a70519037e1468acf05ea09dcc9a81d11d7d032e02880bb327e032a067c28d02ae0524010925918a5032e003832b21721f7414640bb8026001c19086e50de6099c9c9872500a2484cbae8db11b6a161a041d7630b3204ca009c05104ce004c04180cb27260a247c299d88107099c14680df022a04c4071816d01be099c08a813101fe038409a99c3003a01f4136801301d601442cb81ef026e033c0cf88d501061af405d82f8833f047c3bf94e504721aba09bc0eb023e061411e86630d5d037e133807d04da004c028811f000e04dc104808101bd04de133807d00a2047c003819f01bf009c190811f12fa31cca7940cb8026099c07580cb0452165cd1580df130e044a06fc051023e001c19086f30efe36ac11c874a8197099c0b6828c8027099c06f8051019604c4909801281bf099c028828d026e061437980de826f0a34028813732921ef206fc0df02db05b47d440df833e652408380df026909d629a915b29a5099e01b8237800e05fa118c00915b60d9456e41a58f7a0a32075c0eb0c7e06120adc28d006e05fc0ad417380a264fa0abcb3501e62d32075c0eb0309054635d815082571b0cbae40eb846e08c41468051006e001c3be87790c9218cc6348ccd025e1aecbae92910e52046c26380eb351a54d49f883ad003e04aa075c28d0efa31a40288ccd2eba158c94887290e8e046c35d80e3025e03ac6398107007e37d40ab93f120de0f74a10878132b609e40e64157af2e082422a8265034a31620a3c5332fe104ae09590c0805b051c0168172828f2b8c2288ae4805b055c0a39887005a33c20a3c14715c9055e5908cef310e051a0a4c037179603cc62a414795c6112c56f40f381e60a940a38337064201a40a492670011052619b832101e604fc0a382a500d20a340ab811f05fe0c040a44157b00e14240044149804229e43968021066e3bec9c9920d08aa1624372953f04562e4426a8b9e81e7008453e833702ae0cc41528147027e0a3407982672d462a3497e827505264ca423581491f723a147b081270cb2131a152c2a502e103be01080ee828f051c09f82a502ae008419b8051006e014c39282ad17620cc43aa811b18c20bbc13a82b306220aac59042b38e4a48349c994e5123236d2156c147066e0c8401b82a500a6055c0bf81e8828f0a340a3803700420cdcbde86db054a014c19082ad00d22e92156c14700420a3401b97b517610aae41693a0828f00840a342a981fe009a152c28d05e64802146c051051a0a660038ab2851f0084533428d8042014453342218e5a14d408d811f31fe0884a6d8661241a4984741828382ba48c2140c1b70f4509fe2bf91cc83a715841e981d28197032c948427d839a0d0213dc5210f1509c613b8a6884df2a9c0188a64812f025cc8d426b8c2606aa07ec0fd06dd02f607e80bc84c303f44a8425d81fa3dba128c0fd075d093607e865a848b03f470c423d81fa377211dc0fd1a8d08e607e8282845b03f474a422b81fa3762113c0fd2a9d088e07e862c844303f4ce6421581fa4fe2106c0fd2f81082e07e9450840b03f4bad41f781fa12fa0f4c0fd1485079607e92a283b703f473d41d581fa1dca0e9c0fd292d073e07e9536838f03f49ea41bb81fa49f20dcc0fd241d06de07e92f6836303f495241ad81fa23320d5c0fd0ae5009e07e8026834f33349488c68834b313c629987d18a1068e17a8303197d066e1478060831700bc7b3415b831665a40ad418b9e5e3cc41488f2c830b001c190417da2223332097c12f1cc1054e0bf81531f5105de0bb8b4d05ea2dba0bbc2ff05e62d2a0b9d8a515c505567f0906d052241920a9c17f02d905460a88de51cba0a6471f415182a231bc6fc415185220a7c72441459cc237f41488e4c825f37f414f8eb28257401414f910082430a7c87b8eeb1d9a440482f8585011a0e72075cfe120da0a7c84740c39f5203ac7bf4049809226cc0ea80c2804737b46f78504803f0b8cb73801f08962c0200fd6e715f9006639086228023008c008801f003204843a04129a07a095c8844121b1de25ca08fc11d004223d208ec0071215015e07e878500ae14842d441198a425092086c1591de503f6003890d004223da056c277015a0cf207dc4d1312a09dc056c835107a20ac94980ad27a103e693297f481e708ac19e40e9b1b6236c54688d707aa4f8a06dc63d2d7102b626c84d70621029eb45912f09c501a6396811b2de601a2048ccef00422e5a03ccc9506063152034d58b004a01a43ad852508f251bc396853523ca5084048915b0cd601e417c814480f31d6c292872d2842562c23c946f004a502403480910a6a456c09c866b23ca63740538079015a036c1d288b3302d036e5c18b8716722e04268844b310902b63ad85250e5a5084ac5847928de0094a0480690122181c3c186c90a6a456c09c866b23ca63740538079015a125406d802101d2) (ReplayFast.packedGroup 6 0x27c076810515661b54b7e8a9d0162566c56d833f1cce4372058cab3158e56bc88b409f887e474424786c906c654041fa83a1079a116c56f40998c421334245982701da0e8490994c90815019653595e511c221d43f088d724ba460c09e85170c420f7c3a9959f00ca053c57180ed02f22a14a39929b15d62b1c3968099001211d4369952b2fa1026608d83b102650226012870a80eb29ec0668a7c809f013c17f830105e63122027c1a318b20bdc620404782fe00ce0cf8c54805701c4575401b800e1c8400d80f504e60afc08f8033008e534c33592ad0cda06ec0ea82212caa00dc52a874b039e063cc6c85ed032a37a4015854b009e0bb40bc8075004202c203ac08914d500ae390811f003603d4139804729a600cc52a81cf032a59543a585ed1bd24ab4335866d037607541109913031e0afc0158037028e013c0fc803732ce31cca06910d011229ac5348a6f05e63b7a027c12732ce07e2019c0f5023e006c139804723f24ab4390804f00ce00cc139802b06565f2c9c9811b31b2658a027c54b2a7e272a023c7210ec21d8c0ed874a805707fc3a5401ba55a047c07a8037003600ac27584ef0a3e534c02386e90df2073caf487210a6a1d2c153807503da090a023c02b09de534c00d92ad006e013c02397350872003433b40478e42013c015851d0a3e531c00d822109de534c05c91f909d6001c07a80370a6a011c1219167013e451c04c80898042022457440e5b2921d2a044c02101122b74118862121a9026600d8221005613bca69851d006e011c07a804f000e4ab40e68098816302241d28a7b14d229bc0888182813f10cc04f816a81330ab412198e10cee31cc6f540478e421d2c02781f10056147c0278047017e025401b821f1bed013e00d802b09de08aca69402b803600dc01595e9003600dc015823f048e0264a698763042500ae390874b255a165c027916b0a8a006c1108007023e03d439080370a6a089c05885d703e217b412e81b1033a090c05480470136075c23683fb0a0a04e40b180e50056009ca7c80ed029a00840e69a40829b234c785829b039a2a1428d81870299075eb2a80be833b0a9c21481d6816306749568597023e151400d822101ea1c8401b8a4913ea158c12e9161054e02c48a3419da55a047c2cb86e9006e001c00d8545009e0af40ce81ab044e14d4112419d8ac21d8c12e839f0292090c02381f70265013e00d8221255a047c07a80370076536c2c48e833226081c0ce804f06b108ae01b95e8844300dc48e401b80360756390967d255a047c07a96550c121b94115401b80361c84b3e8007023e14d43a581d5044206c4112d8392b850886390874b01ea534c90c8f9280374ab408f803b00363e42103c6130c0e08fa0fcc28f156507b6b0d8df6831325dc0108a0a81eb001c07a94b9031226e4110832a8383234c01088b28313071c0038d99295223d4010890a81eb119c2f392f309de47e4a5a8c10819b03340108a6931a6581448b828f099207b453c40cda35a0892038c071051a00dc3c780cd01ea02d400392b10479033603880cd051a04fc9cc81c114d103d607a8a6280e301c400380cd006e062453580df03c34e645424189800e0c844bf8755019a14242648e69004203343c787d9022669cc084881080e3001c03880cd00620a3401b80df2f6a29e2038c007051a01c454297b5152501c63aa80cd01e601c453540cd806e1e3c1d38a7480ff03346bf8d8307da3602027c1e1009e0b148d0404f83c211e4a6384b5009e07ec0fc83c708c611841148000809f013c23c81e1298e0624737823501d601fc33c820680ff13e423f84eb077601fc05e8412809f07840f7804f33560b14a2e429bb0022ba20f0c2c505820a6cca482c3043a389c7e88fcd07320782161c29b329211f423c84b70586165c7e742c38536010416180852e8d0b0e27d84eb0f163f34003829b329211e425b8745058e11fc23e828b05850a6e7e699aa83c303ac003828d08fa11fc190828b0ece0b2c166829b0c06078214dcd751b0e0a6c6bc42cd9b863aa414d8e4685973a4c6df829b1c850b0e161828e858f324c75842c580a239ba161cdbd1cd60a6c72042c1846a39ba15fc1fb0e950ae62288a6e856f041424942b3887e007c21d802e8127024c53a42ad851e2d7a0afc28f053102ee1e68443018e02ec0af9881095e632a155c36d253a288424886eb07a606aa13ac76304e9074e2678a5e831b15640e940f189f203c2052c051014905260c6814884f700dc13d418f831e1b040d541e58eb6047c0f296430d8224ca0dec1c503790a163938284854b0bcc40940b98b5e02e2144c8530225064e19b828908ce0e8401092d514de064c01b82a514ce101400485ff0b750a960c98021006e42cc17f82f314ca69cc5344289a5aa008453781930f1e0cdca16800905120e841b294b50bfe0a92144c9970325029e063865d014d064e1448021066e0e9453c935f0a92045c0bc8a7b0a3a064a152c33121cd0a26119802125aa29bc3aa813f31b65a8cbda88d714ce0a9453d841b05110a9696a802114de125406a80091be229c2144c021338a29ea0e8c10503a2147439d85932eaa0afcbe590b084d7018453542698ea214b456e8a8514d6513c09d83e6847b109453541d18dde684a0cfc031169905de5c380311a1505262d3826a826f)))) (q (q (ReplayFast.packedGroup 6 0x85c0aa80c9014903a607380e323ae162436480ed000e014438586bd05da0b3c05040c980ce032410b828d01ce061407191d7028a1ddc3bf80eb00a2047c100803f28ba02c4074807b004d03a6028803f28ba1ddc3bf80e1086d032614680e7030a038c8eb821702aa00dc028800700da05143bb877f01d6047c052801701d231cc06440e988f202c40814017838a00dc028828d000e039c07191d700da005400b8db1036a46ec24080f102210296003810880cf038c2c480e701d6014412080670b5a07d48f085f5162e37fc3558017071e46ec1e14067806e01441468007030a039c07191d700da1d9c0758067014a0524077830302ed02967f890c520923b842c0808d0c0603a485e88c3061e0ef41ef8049030101b60108279006205dca518053022a5942033c0eb048209b40e2828d01ce061407191d7028a1dfc00380671fe243148248ee10b0206041ef88c32de9019e0ff91d70b12014408f828d01e2048c51280a505da0b9ca0691250d7a08b4033816300da1c2c8ad999b0205038e0c280e701d6001c1468051006e3334080812f2522038c095975d0ab6158c2b486c50f064d2c29295c91b6231cc1ab8107023600fc09e812704f2084c1208135162e25d4024806702620524136977b08462f349f8812105660a248014149851a00dc0778032827b039c1468ccd00a25d743629291000e00dc8f28126827350840a48617050904c68648ff120923b84b7a85830301049e0bf80c28207040c154411181d63fc485e836b07be4434b7a40e7851a31a4038c007034a27442c4805123361b04143870b0d760a2c073877f023e00dc012849302663f040c6853710ed00ae0388021005503d607a828c814f2e1c0538d028163026c05840bd826604c41db8d7b03cd02c6058824080fb047c070816300fa02f2080c28d00a2054207ac3a501e6018a078d8f7170e0bdc5b740e9806a15fc1f99194814f0084146803702ee029c5ff40df851a00dc0bf89c881ab00dc5a9803324ce2d42066c19314f902e601099928163028c8bb40258dfa1bac01281aa814f55f4685407180e229f2050c28d006e027c5a58b4d16a21424152409f98aa00845a9405982364e4c02c85d70b5a05742c5409980c60a3402d8ec280c72b1c0318ae900b6492c542406380b62a14563806310422b9a032c607036d018e02b8ac700362b8c35f800914d6016c07b94871509015e02b8ae315d629ac02d81e080af016c54280a100ae02640044057816211d402d8a8514d62bac57384cd00ae2b1c9288faf0c9a0e0c0318adb070a2b7c06a900f15ca019456e406394d6015c563805b150a4eb40538ae480af2bac573805b150a29ac04f93ad00ae2b94559806326a5027e5758ae70e2629ac240805b150a04ec04f8ae501aa12ec56f40b194d614e40588ac7273e066c55940b180b62a1495c8aea814314e45748a6b03362acc0748aea80af29ac02d8a850276028456f80b115ce026400484cd0172015c0668de122864f1c054977706c6419c46540cd81724eb4572805701622b9c04c800901422b7c1c5845b14d6016c542813b024a2bac56e96eb010a2a742df84cd0e2614b4b4e865526e63fb413188c7116e23a4349873907c61b24919874f04f502e60588ae70132002402d8aeb15d244ec13440b181422b7c08d872527e213aca1240a194d6016c542813b15d602849cf8997080a2ba457280090ea2146c89d8475083e2b72050ca6b00b62a1409d8aeb0af62b9a02bc52115d6015c37a8ae70a9250943898a6b150a2b7c09d80b080af4eb45728aeb0056242c02b913b15ce1c4c24a8a6b00b62a1409d80a7158e0494c3480b115be116c1c597ab01425e941e08085234d02c625d8aea8143046c22d838b2282541cbd597a50782028407880850be1029eaba8aea813f016c542800915ce1334575802b15b616f4b91941731b61b24257884d06c22b743248784813314e4535859b0a3a016c29c8a8514d62bac574826b0ea24f742a2810512de0adc56397cb0432115c0538ade80cb113c2de84d300b62a14a0b93ab31b65efa02dc90b01be016c03282c9065a0852032c0df02f2491c02d8aeb14d6026406f8179158e484c080940d0b4a242c01b800515ce1c94bf0824d0cea1c1c7d6405b81be4d7c06f801b15ce001604f8ac715d21d4c0028ae301be05fc99593cd00124efc5594005813e2b1c5358ae90a3604f40029a15150a02c402d8ab326361b5446b88dd230621eca8b8543094a54ba02dcae500ca2b7428e847914d6146c08282b700b65f2c8f480e906c649dc0378adb15d623842de84d328de21548fe40b194d6027c5638005342a2a1409e92d501624954d1a81d081634b5456e853904d60564396981b285a2b7c21f9046800b027c5638a6b15d2002426686d3000a2b9405c88d915d5001636984cd08ea1d4c28d806527b6001456e80ed11ae238446e851f2f961f8443a806f090e31ac1b18a852b3e54a405483cb081e10fc23092d915b5027e574875314d602c404f800927b6001407688d718d6460c0a540b9801211d43a9851b027a4b54c0d8add15be14ac0d040b195c6037c0b4409f95d229ac92a8179150a18dc94d40998f1e09e2032d5e511c24a4c0328a6b112a2b8a032c7672bca237443d881711c2217c03281850a2e18843a983df0e6619ec04c8009230a) (q (ReplayFast.packedGroup 6 0x642019c04100a25cd4019812d009600d41f991930c4d012e14690f705423d8a024c00d00a241b482480eb0482010402481a90aae09246ff9028809307bc04e4047851a367c76740158a4a669a006c00d000e00aa006c00b043a085c01b806d001a005410189bd018a001c028801521b20874006821700da012408b8da1040600dc4de80470042012c2ab8061051a045406a4015801a012c2ab806100da087410b8015137a01fa00ac00d00da087410b8202801b012c2ab80610ab601b40c280492c161d6c028811f1a6219dc00a800d282631cc0e18d5b014a1cb403c82ea809701b40c280492c16184c3ad853500a2047c02686170cee005400680a30ae231cc0258d5b014a01e4a1d404b81020874041804b00a2061402486770c2e1d6c29a80a30ae231cc309804d00da436403c807e810701b410e8217137902060c280490cee1d6c29a800b043a03ac10b80510efe019c058407f8016001c146808b02ae03cc09d8c592c9a314a03cc21d042e001c10182db02b501b6005821d002d01860248613030a03ac08f80e73229013e5908031170901260c2875b2f3a1e84395800b043a03ac10b8007002e06f435780491e7a1152024c049220a440c3409086809b014408f81590501012e1468051034d0126cae908b0cfa1a2c846403f8096002c0258021009e00fc019811b01061ef402484930efe0612024d213006e16548cd806904f205fa019c04b007e0a340198ccb18d100fe1468021014e0184181803e80670084027811b00960a3401b80ed009a3334097806108f200cc62c80c3025a035c024403380420c0c03c84d10066544c5e14061851a00dc01080a7060601e46518c52809b012c14680370042468460e8185351a038c053806d2c9e0c0c14a80ce80970084859804d009e046c0af804b010643941508f5f183a437c1f58c5903d63b140968fb080970134859815f1ff20a740258f5e809b013429c80311d8501367378e7321660084030801b0e42325404f82f500a6483408d808300fd012e7fc8e6f1ce642cc010804b00c2013c396811b009a439414f8c3700ff2394bb8404f809e320c61b82fd193101367378e7302361cb48eb9230809700840188fb1025a3b140ef8c592af62f0a022c45b074100be02b80210fb1008e20c8ad280270a348eb96848017002c0288013004600bc08b800702e61c949c986c12eba1aec05e815c807f03dc629402f807e012c02285cf00461b240098051006e0614003800b0de6350c04d8db101da06fc2c5802f00920282025c0450046047c4988184808b001c0098273002600dc01f8d4300465d8c00594bd051a00dc0898df502aa0664023400b8016008a01fc02300260a340288599000e002c3de81170a6e008c0288013023e04b401f945d04c2164400c874a805f0a3401b8021006203fc6869a3919fd008e009920d00a20a343a3874d240e1c7c0118c1d02f9008e146805102666524143829680270a3401180130e9a481c09981fd18d1004e0c28023005e004c29b80eb01020214a7c8a1300a2047c3bf81b90eee1bc43728045287a009c0a183db042218640d2823901c90116028828705160abc39283d705f100be01180ef0265008e0178023030900be022828d00a248343a3874d0e3e07ec0be4023808a014401b86f30efe1df43788db1045e008c28080e113a246ec0838415009600fc88c804d29ca1d2c003802f10d201fa017c77f0efa008c28080450de608bc02880e1237610546d88107009600fc02694e5223200dc017407f823e037ca5e8163044e00aa026ca130e4a1d0c72c4023808a1dfc3bb822f0efa284c028811f0372008c1e98415061e0134a9f945d2d6d008e022877f0de61ddc11780511b621df4509811f03721b24076828d006e230c88c80e903f617a43a1800700fe0e5c23481f301ba03c401182751d0e39141488e5480ff14cc1eb850510d201fc0488009005e50fa06ed119008a284c1cb80f1042e0372078c4f909e6131c077c117002503a63bf86f30eee284c028811f03724e4c3a594db098a12dc25e850507ae001c009832d1aca05d2022c045030a1c8418e802a808b0614a9f8747061e53945098051023e5a0c3bf81b90efa1ddc63980e92c960dd402281f701c203bc09a831d1af6063488640efabe204b499383d313961032074c0512a7e1d1c18796830eee284c08f81b90efe1d2c2f1831d001614dc074804b1f9a041c0a0819681d31d1c3be877f0e96090409c802a81cf1bac37e81aa81c70ac4c3240c9a87222b2052d43b0652048c0d6409b822e020a03dc83f22f5019e23c989e802f005c07380e3000e00dc0bf828d23ae05b200bc0a5051a039c0c280e323ae019c1178375028a1dfc3bb809b023e0324081801700f60802064c0a501ce019c1ba828d030a038c8eb81450efe1ddc04d822f0b120144385964b0ac61af407080c9040257c40429a7905f10326073806706ea0614071877f051a475c0a2877700a202941178155013600dc003806d2c9603842c4870b0d7a047c022820b000e0322065d64b01c24434d3c8d64819344340e69a790bd6563a052c051023e039c0338375051a061407191d7028a1dfc3bb809b008a082c1178037000e01b40528db11b6a03a2052c0450416040cae180cb1fbe0aac8f0406780a2039c071828d23ae00dc003806d00ce) (ReplayFast.packedGroup 6 0x7447183a1003e00a45348725004a1da400440298042006c53e8193022600541d2801714de0074471924714f618843a8925711da00bc0e69628804b503490992ab00de03b42dc8c66803f00849238a7b003629f40c98113002a0e9400b8a6f0a2e18843a88024803b00849238a7b003629f40c98113002a0e9400b8a6f0a2e18843a88531003e0074012c6c91791007e28b8621004225945228a6914e25034909872507160aea00ed5d70042491c53d801b14fa064c0898015074a005c53786210ea223d420299c100ee0074013801f14e20eac2b5401f8732006c02296d729120e2c1ec84350bf23a7c198827320f1007612f80550331005e010924714f61d4428f914d27d2151c538838d074100560108a7d0326044c2988179005e073400b88ed10ce22e400e8a6f0a3e45349f480150a8e29c41d080c1087e3a6c24f991b32225c042dc8a7909fa0b94909858b23ae4aaa00ec179248e008453e8193022605e400b88e9247e579453d401780424ba49238a7a802b147c8a693e90a8e29c46a583a08027000c737400f80061e12006c0031f61002e0db98528007001c0158003006e05fc02890d900160a3402d8073016a008407d8a748007001c0c2800d1f160a340018eed0056092c7cb822904aa3e1c007805b1d42008413882a2801f01440158159051a00dc07a872d0f463a2c0a940038ece00347c580131da6003c1148f9700561a1c0018eb704523e5c0758fc70ece00a40068f8b006e00541ef83f307e23eec7de94c72be60794c8a40158c06023405987cf116209243148f870aee26747e1400f81d63f1c0018eb7001a3e2c0098ed3001e3dfc00a8fc9002e0f7c52388ad0fea43b40e2969b30a1005e0098ed3006e12a47de83f1015d005612b8f8723b63f0c0f1867d2315004e001800d006e08d40098185045e03ac3b38f8b1d6e3dfc7cb97eb1f8e264c2c087fb1162092c8948a471dda1a2c340868d07be3f0c7e48fb71f79004e1178007006e05fc0058003002e37d4104826e800700540968013051a030c0098007002a0a3401b800323ae054a001c003002a04b400e8095012d00760018015025a047c13080130016005c117803d006e443400e814100fa009c02f89bd04dd00760018015025a014408f800b06ea646c02e81030e121ddc0654015802a001c7174015851a004c63480eb000608bc006801d2092397c7f8906d218a180c0c28777002a077400f90c2803b03ac009828d003a402414e8f6a803b001c00e832100263d04001822f1bf600347eb828d18d21ef44e880eb007a1d9c3bf8777055e02c405f83df080e0ff47b38fff007215fc13f88ad231a0da41cd9007003f002c038401d80260a346348003045e003414e8f491e86371c0ec8603030a1ddc00ac581051a004c3de8c6901d6000c117803d0ece1dfc15780b1017e0f7c1fe862933160322009c2350007000c00680511db2005411480411db6092476b81ef2e6a3bac0098046802b000c770828d1daa0a747678013825a3b4a007c00d0065000e001828d001e1ef4096816c801f00d400680a901d6000c1208007002a0144009812d04ce14dc00581850efe1ddc8c382af003a003c085801f0926581c13993571cfe0f7200fc03500a20614c9f8013006e1b0409682670a6e045c35d9187001e042ca00877f0eee0abc0758015000602a408f828d0b2a0eec0c78f6701fa18441eb86ad003d003e0288035030a461c007993f0d761dfc009812d04ce14dc4e8800d015203ac0018241023e09b4042803f29d651240c68024807f03ac1468037135e21a40c54013806a000c009403580060a34634812d0185005600180a9001a001c075824103fe00543508272802b003405480eb000609040ff803f00ba005402183bd010d005600680a901d6000c12080490d5619ec01f91db006a416c7eb905d2026414c2fe801532b100d607580a91dca03ac0258129011a180c01a404ba1ea095c81a40358afe00d431388af0f9a02ca024c00d015203ac001824103fe001c139403f801a02a40758003048200fc765804b0092417412d9012809700347818f2904ae3bfa024c00d015203ac0018241000e07fc13986ab0cf6012412c90fe8093180c1f88259201616043eb886a807f03ac006905b22120964793403381d6090200ac1c92091000e028800323420104b9a80a90452652401f812d002a002c0198049009a012c24b868b211e68747a4404d851a441c1508f688067013400a8603007e02340208051000606a42ba91a1015208a40038033009100560548229008200fc096805100065cd4075828d221600547b5403f809a08a40289949008203ac00191a1035215d401f8f971f8e3f0c7dd86030d1600d41f9808e807f0134114804100a2000c0d4803f0aae37fc0b7403f800602a41148007051a0144096803f0091013600680510082000cb9a905f045202a41468f8b025a3d0c00ac2a10091000e054822901d6001c0289949001a0a340e28049009a416482d8e27208238a434585771f1604b47a182a10526417c82286c113a2005403090570d6a000c1808ae4802b04b4005808500da45fc00a89a080db002c8bf852309250186028855107760ffc1fc915f0a0a002c3bb961c809b08a40f78061203a0954785907b009a3e5a030c24903de00341258e051dfe3e1c026c007006e))) (q (ReplayFast.packedGroup 6 0x42005c00100a6000c0108a7d14ea002c537850b2a8a012c08b8537001a044c01c801300f24834d3980192b260a0a006c00100a60084cea8a7c80170004029802111ea29f4001800b00220034cea8112801b00cc31e875f001e01e402c805c801700040298003016e0a3a001c00b0002014c0108a75092a002453e800d000655c4089400d8002014c0108a75092a00242848a7d25ca0042005c00100a600845378a75092a0024264850914fa1d5488a964525ca222c4478a690022497442886f50f261e44256800b010e074c2dc874c80171c940008053004249840e54001800208dc025800b007e008c09d800d002a010402b82991c62556c00440158016008c01f8001046e012c90980ed1c4900360058023007e0474000804b0a5e08dc29a8011001a044c44a888b111e460c00a872d000a01a4004847522b20a6437695472a5e030402284af0962005c0e786ff0092688a00bc02d002e566c09295d7071601ac8a58026802f021c2de9508802b002c01f8023000222544459183009604ec8898040801b002c01f80010096014426880230276143c002872d009a508c01b805f0051002e00082370096008447a8a750016020400880b92b3a01343ad8a692f3a29bc33480bb14e1002e0108a75000208dc02581130016021c50f888b2306003494d8a68801b021c010800d0e6607a40b08a7a801b287c4478851111a173444591830042004405c875b00d2002428482b5247a29bc2588f7d0e39002e0898021001629a4acd807f033200349db8010801b00840f489ef14f5002e08980212b3a00440b09aa314f61afc0044001801a1d6c8f28031004229a4006800b022629d447a8001002e004400a84d101260ae4039801d051d005e01886bf021e011a00ac031004229a4008993100f6225a006c0310016044c000804f010a0664017400b8062008453a88f50002002c0048055026e29ec00884d124f2045c00884d10062008453d86c9343e69b40828a27298a05ec07c400b8062008453a88f50002002c9f9823b14d2083c008400b8062008453a8a7b0062132401088f501020ce4008400780420094089800b14f605e400a80070db24d840088a6f043629a2005c025004223d400a851d0a6e11e4006801704421d6c904849102c605943058119001600ea015c13f004a00ac79c9785010e44ec01b405fae76222c44688610886031cc1794432976107202dc071002f08841b9858f25de0194a1a4007800e005a00ac0070029015e0038062800b001c0024053800e015a028c007013100b6003802c8033001c00c404f800e0342025c0070749011600388d28087001c0e64041800e2b1a01fc00715c500de0038adc806b001c542402b800e2b92014c00715bd008e0038a6a803f001c02b8021003d00763ad988700ea1c72008c233000e2b9a006c001001a4d840b8400d807e0072000c0010022021c0068031003a001c12f8023007e014a011c02109a638ac53d400d804600e402081670019008e000802b00be094c1278035006e105c0144001800206bc86c40018a6a000400980230e5a69747108ea1233e079a011c031003a000401f873300422b4c011804304ca17dc0ff802a8063001c02d402f800e020a008c00700624d7c3ad808723ca004435f852506f60144017806d0096008400e8043008a0182025c00701fe013c0bb82770b7a428a008c0070ece012c008805a80971d6c8f2803126be021c025802100de16f40118009041e2c82037c73300a2010a025c0310e6601449af875b010e013c2de804b0c9201ba025c087009601dc8788365001101463ad80492f71011613b802280634d7c0038767006200440bb811f00f900c602680550096021c0288045001200c49f9804d06ca01dc1078b7280ab047c02a4051800e021c02681b300aa012c028892b0089014600381b300aa0134048802100a22e9200ec233003600440108a750a1a021c47a808114ee224c29d40118042004400e8bb926be2eba00ec021003629d2008c011003901cec7b80ac803b14e40394011810e007426780210022020404486bf35422dd4569850901b10226003808130021534c118a1e803b001c3908089003a02049ce81888113021c267802114f6011e74c804705e60a3a023c0070eb6008405682ad0dea011c28393d1112e20fc13e4087800e0e82041c273005502060e3801c80ff001c2a78a6480a30d94022403f85f600fa027c007009d007603f811f0e42006c29a815f021a3c6c332866124c2536c3a385e90d3209443a3801d05f202043de964b00a102060038c1d01ca350a03fc11f0e4208143a5407d8c7e24c40074079800e0cb401c4077800e2dfc0188090807714d401d87a10c1606da03ac66b0cda0832038c0070655000e00180da80df000c9a0406d800657f2030c0030c71017e00180aa80bb000c12240558006088a028c003048d0136001986e8097000cbb24049800655b2023c0030f0d011600190d68087000c86f404180063c7a01fc003216500f62ab8563011100e600190d2806f000c87140358006413a019c00324b500be156828f00623252000c00300010096003802500ae0084066402b800641da014c0032061009601280031e0d0096001981b000e034c78f81c10749007e03a8a74803b16240c740178036008453e8193022600541d2801714de) (q (ReplayFast.packedGroup 3 0x523c21f80090dda073c014802b095e5eda004c0010006014ca47875b000e5e741b982210b1e1cb400d802500ce046c01e81471f25001e001800100a6006c0088031023a016c00240038002000c0108a7d0eaa009416e81128007008400080250226006c008800702f2012c09f93b700fe010c922996d2d8620dc41c84a1096222cc91f887b00064dfc39c83010d920a3c1b99a1314f6607c0044007800200840038a690036482405c93610095001e000801b0022008438a82fb0016482453d80b9353e012c0038008801700040bc98050095000e2dc85bd0946021a000c001003e0004029802114fa000c147800b2f6a) (ReplayFast.packedGroup 1 0x380010006014c00d80050021001e0018053000e1cb40188035004604ec08e800106e608843ad858f2f3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41759 : (runProg 6 (evenMask 217) (s41759,get4 s41759 0) p41759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6399 := (m.poolC false [18, 63] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h31 h64 h72 h76 h78 h86 h87 h92 h93 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41759 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,Z7475,(R u1 Z3 1)⟩,⟨(R Z1036 u92 92),Z4566,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1981,Z5275,Z1981,Z1981⟩,⟨(R u49 Z2687 49),Z6354,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3733,Z7675,(R u76 Z181 76)⟩,⟨Z1284,(R (R Z4771 u8 8) u72 72),Z1284,Z1284⟩,⟨Z2155,Z5417,Z2155,Z2155⟩,⟨Z2844,(R (R (R Z6625 u31 31) u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4000 u8 8) u72 72),(R (R Z7842 u64 64) u128 128),(R u76 Z499 76)⟩,⟨Z1426,(R (R Z4878 u8 8) u72 72),Z1426,Z1426⟩,⟨(R u109 Z2326 109),Z5775,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2991,(R Z7098 u30 30),Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4191,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1782,(R Z5150 u78 78),Z1782,Z1782⟩,⟨(R u49 Z2529 49),Z6078,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3204,(R (R Z7310 u16 16) u92 92),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R Z7513 u30 30),(R u65 Z30 65)⟩,⟨(R u86 Z1128 86),Z4620,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2018,Z5303,Z2018,Z2018⟩,⟨Z2748,Z6428,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z233 65),Z3794,(R (R (R Z7711 u31 31) u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1323,(R (R Z4791 u8 8) u72 72),Z1323,Z1323⟩,⟨(R u43 Z2214 43),Z5639,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2873,(R (R Z6670 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4030 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z4894 u8 8) u72 72),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2358 109),Z5793,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u107 Z3031 107),(R Z7150 u31 31),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u86 Z922 86),Z4242,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1856,(R Z5176 u78 78),Z1856,Z1856⟩,⟨(R u49 Z2578 49),(R Z6133 u30 30),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3258 u128 128),(R (R (R Z7353 u16 16) u30 30) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R (R Z7577 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u86 Z1144 86),Z4696,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2050,Z5353,Z2050,Z2050⟩,⟨(R u86 Z2776 86),(R Z6498 u30 30),(R u86 Z2776 86),(R u86 Z2776 86)⟩⟩,⟨⟨Z300,Z3847,(R (R (R Z7758 u64 64) u92 92) u128 128),Z300⟩,⟨(R Z1355 u92 92),(R (R Z4835 u8 8) u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2238 107),Z5670,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2928 113),(R (R Z6840 u31 31) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4046 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z5068 u78 78),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5854,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3078 u64 64),(R (R Z7201 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z986,Z4306,Z986,Z986⟩,⟨(R Z1884 u108 108),Z5196,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2647,Z6214,Z2647,Z2647⟩,⟨Z3352,(R Z7389 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R Z7634 u30 30),(R u65 Z118 65)⟩,⟨(R u23 Z1206 23),Z4732,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2086,Z5396,Z2086,Z2086⟩,⟨Z2815,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z437 65),Z3878,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z437 65)⟩,⟨Z1401,(R (R Z4862 u8 8) u72 72),Z1401,Z1401⟩,⟨(R u45 Z2309 45),Z5755,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2968,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2968,Z2968⟩⟩,⟨⟨Z752,(R Z4156 u78 78),Z752,Z752⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5118 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),Z5972,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 Z3143 109),(R (R (R Z7271 u31 31) u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1004,Z4460,Z1004,Z1004⟩,⟨Z1944,Z5243,Z1944,Z1944⟩,⟨Z2668,Z6304,Z2668,Z2668⟩,⟨Z3456,(R (R Z7433 u64 64) u128 128),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3551,(R (R Z7485 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R Z1041 u92 92),Z4580,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1985,Z5282,Z1985,Z1985⟩,⟨(R u113 Z2712 113),(R Z6364 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z194,Z3756,Z7682,Z194⟩,⟨Z1304,(R (R Z4776 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2177,Z5593,Z2177,Z2177⟩,⟨Z2852,Z6632,Z2852,Z2852⟩⟩,⟨⟨Z512,(R (R Z4004 u8 8) u72 72),(R (R Z7850 u64 64) u128 128),Z512⟩,⟨(R Z1437 u12 12),(R (R Z4882 u8 8) u72 72),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2330 45),Z5779,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2995,Z7114,Z2995,Z2995⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4206,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1807,(R Z5155 u78 78),Z1807,Z1807⟩,⟨(R u113 Z2550 113),(R (R Z6098 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3208 u128 128),(R (R Z7323 u16 16) u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3585,(R (R (R Z7530 u64 64) u92 92) u128 128),(R u1 Z36 1)⟩,⟨(R u86 Z1132 86),Z4640,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z2025,Z5307,Z2025,Z2025⟩,⟨(R Z2759 u22 22),(R (R Z6448 u64 64) u128 128),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z247,Z3810,(R (R (R Z7733 u30 30) u31 31) u92 92),Z247⟩,⟨(R Z1330 u30 30),(R (R Z4795 u8 8) u72 72),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2219 43),Z5645,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2882,Z6694,Z2882,Z2882⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4034 u8 8) u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1617,(R (R Z4898 u8 8) u72 72),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5802,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u107 Z3041 107),(R (R Z7171 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z933,Z4252,Z933,Z933⟩,⟨Z1862,(R Z5180 u78 78),Z1862,Z1862⟩,⟨(R u113 Z2603 113),(R Z6140 u31 31),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3263,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R (R (R Z7596 u64 64) u92 92) u128 128),(R u65 Z68 65)⟩,⟨(R u23 Z1149 23),Z4702,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2055,Z5360,Z2055,Z2055⟩,⟨(R u86 Z2780 86),Z6526,(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨Z341,Z3859,(R (R (R Z7768 u64 64) u92 92) u128 128),Z341⟩,⟨Z1360,(R (R Z4840 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u43 Z2243 43),Z5685,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2946,Z6870,Z2946,Z2946⟩⟩,⟨⟨Z689,(R Z4122 u78 78),Z689,Z689⟩,⟨Z1659,(R Z5075 u78 78),Z1659,Z1659⟩,⟨(R (R Z2484 u108 108) u128 128),Z5863,(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7237 u64 64) u128 128),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z991,Z4312,Z991,Z991⟩,⟨(R Z1889 u108 108),Z5202,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2651,(R Z6238 u16 16),Z2651,Z2651⟩,⟨Z3373,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,(R (R Z7644 u31 31) u92 92),(R u65 Z128 65)⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R (R Z4756 u8 8) u72 72) u78 78),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2096,Z5403,Z2096,Z2096⟩,⟨Z2821,(R Z6592 u30 30),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z449 65),Z3882,(R Z7805 u31 31),(R u65 Z449 65)⟩,⟨(R Z1408 u92 92),(R (R Z4866 u8 8) u72 72),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2313 109),Z5759,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2976,(R (R Z7033 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z764,(R Z4168 u78 78),Z764,Z764⟩,⟨Z1754,(R Z5123 u78 78),Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R Z5996 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3179 u64 64),(R (R Z7286 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1008,Z4476,Z1008,Z1008⟩,⟨Z1950,Z5248,Z1950,Z1950⟩,⟨Z2672,(R Z6320 u31 31),Z2672,Z2672⟩,⟨Z3463,(R (R Z7443 u64 64) u128 128),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3561,(R Z7492 u30 30),(R u65 Z22 65)⟩,⟨(R u86 Z1078 86),Z4592,(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨Z1992,Z5289,Z1992,Z1992⟩,⟨(R u113 Z2719 113),(R Z6372 u31 31),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3761,(R (R Z7688 u30 30) u92 92),(R u1 Z207 1)⟩,⟨Z1309,(R (R Z4780 u8 8) u72 72),Z1309,Z1309⟩,⟨(R Z2202 u108 108),Z5609,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R Z2861 u64 64),Z6644,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4018 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R u29 Z1489 29) u30 30) u31 31),(R (R Z4886 u8 8) u72 72),(R (R (R u29 Z1489 29) u30 30) u31 31),(R (R (R u29 Z1489 29) u30 30) u31 31)⟩,⟨(R u45 Z2334 45),Z5784,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2999,(R (R Z7127 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z883,Z4222,Z883,Z883⟩,⟨(R u107 Z1827 107),(R Z5161 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),Z6110,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7338 u16 16),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R u86 Z1136 86),Z4656,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z2032,Z5311,Z2032,Z2032⟩,⟨(R u86 Z2764 86),(R Z6458 u30 30),(R u86 Z2764 86),(R u86 Z2764 86)⟩⟩,⟨⟨(R Z269 u8 8),Z3817,(R (R Z7739 u30 30) u92 92),(R Z269 u8 8)⟩,⟨Z1341,(R (R Z4826 u8 8) u72 72),Z1341,Z1341⟩,⟨(R u43 Z2224 43),Z5649,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2890 u128 128),(R (R Z6710 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R (R Z4038 u8 8) u72 72),(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z4902 u8 8) u72 72),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5819,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3047,(R (R Z7178 u16 16) u92 92),Z3047,Z3047⟩⟩,⟨⟨(R u23 Z954 23),Z4276,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1867,(R Z5186 u78 78),Z1867,Z1867⟩,⟨(R u113 Z2613 113),Z6154,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3322,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3654,(R (R (R Z7611 u31 31) u64 64) u128 128),Z88⟩,⟨(R u23 Z1155 23),Z4709,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2063,Z5374,Z2063,Z2063⟩,⟨(R u23 Z2794 23),(R (R Z6540 u31 31) u92 92),(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3864,(R (R Z7774 u30 30) u31 31),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1381 u31 31),(R (R Z4844 u8 8) u72 72),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u43 Z2248 43),Z5696,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2957,(R (R Z6924 u16 16) u31 31),Z2957,Z2957⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4128 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5082 u78 78),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2495 49),Z5868,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u45 Z3108 45),(R (R Z7247 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z995,Z4440,Z995,Z995⟩,⟨(R u109 Z1918 109),Z5206,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2660,(R (R Z6264 u16 16) u31 31),Z2660,Z2660⟩,⟨Z3412,Z7406,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3710,(R Z7653 u30 30),(R (R Z162 u8 8) u12 12)⟩,⟨Z1245,(R (R (R Z4761 u8 8) u72 72) u78 78),Z1245,Z1245⟩,⟨(R Z2100 u72 72),Z5407,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2835 u87 87),(R (R (R Z6599 u30 30) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z466,Z3886,(R (R Z7826 u64 64) u128 128),Z466⟩,⟨Z1412,(R (R Z4870 u8 8) u72 72),Z1412,Z1412⟩,⟨(R u109 Z2317 109),Z5764,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2983,Z7070,Z2983,Z2983⟩⟩,⟨⟨Z774,(R Z4176 u78 78),Z774,Z774⟩,⟨Z1771,(R Z5129 u78 78),Z1771,Z1771⟩,⟨(R u113 Z2519 113),Z6018,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3183 u30 30),(R Z7293 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z1019,Z4494,Z1019,Z1019⟩,⟨Z1959,Z5254,Z1959,Z1959⟩,⟨Z2676,Z6330,Z2676,Z2676⟩,⟨Z3488,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R Z7504 u31 31),(R u65 Z26 65)⟩,⟨(R u86 Z1124 86),Z4608,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1996,Z5296,Z1996,Z1996⟩,⟨Z2731,(R (R Z6398 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z226 65),Z3765,(R (R Z7697 u30 30) u31 31),(R u65 Z226 65)⟩,⟨Z1316,(R (R Z4786 u8 8) u72 72),Z1316,Z1316⟩,⟨Z2206,Z5614,Z2206,Z2206⟩,⟨Z2867,Z6656,Z2867,Z2867⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4026 u8 8) u72 72),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u86 Z1556 86),(R (R Z4890 u8 8) u72 72),(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R u45 Z2338 45),Z5788,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u43 Z3016 43),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z907,Z4234,Z907,Z907⟩,⟨Z1837,(R Z5168 u78 78),Z1837,Z1837⟩,⟨(R u113 Z2558 113),Z6122,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3248,(R (R Z7344 u16 16) u30 30),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,Z7554,(R u1 Z44 1)⟩,⟨(R u86 Z1140 86),Z4684,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2046,Z5347,Z2046,Z2046⟩,⟨Z2772,Z6476,Z2772,Z2772⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),Z3829,(R (R (R (R Z7747 u31 31) u64 64) u92 92) u128 128),(R (R Z273 u8 8) u22 22)⟩,⟨Z1351,(R (R Z4831 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u107 Z2234 107),Z5664,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2902 49),(R (R Z6792 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z618,(R (R Z4042 u8 8) u72 72),Z618,Z618⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),(R Z5063 u78 78),(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨Z2435,Z5832,Z2435,Z2435⟩,⟨(R Z3073 u64 64),(R Z7192 u92 92),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z982,Z4295,Z982,Z982⟩,⟨Z1875,(R Z5190 u78 78),Z1875,Z1875⟩,⟨Z2628,(R (R Z6168 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3327,(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3670,(R (R Z7626 u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R u23 Z1164 23),Z4718,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2078,Z5379,Z2078,Z2078⟩,⟨(R u23 Z2802 23),(R Z6552 u92 92),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u1 Z408 1),Z3874,(R Z7782 u30 30),(R u1 Z408 1)⟩,⟨(R Z1386 u31 31),(R (R Z4848 u8 8) u72 72),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u45 Z2301 45),Z5703,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2961,(R (R Z6970 u64 64) u128 128),Z2961,Z2961⟩⟩,⟨⟨(R Z746 u16 16),(R Z4144 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5086 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2507 113),Z5883,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1000,Z4453,Z1000,Z1000⟩,⟨(R u109 Z1931 109),Z5238,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2664,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2664,Z2664⟩,⟨Z3420,Z7423,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3716,(R Z7663 u31 31),(R (R Z167 u8 8) u12 12)⟩,⟨(R u29 Z1266 29),(R (R (R Z4765 u8 8) u72 72) u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5411,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2839 u87 87),(R Z6612 u31 31),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z3982 u8 8) u72 72),Z7834,(R Z480 u12 12)⟩,⟨Z1418,(R (R Z4874 u8 8) u72 72),Z1418,Z1418⟩,⟨(R u109 Z2322 109),Z5769,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2987,(R Z7085 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z810 76),(R Z4184 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1778,(R Z5135 u78 78),Z1778,Z1778⟩,⟨(R u49 Z2525 49),Z6058,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3193,(R (R Z7299 u16 16) u31 31),Z3193,Z3193⟩⟩,⟨⟨Z1027,Z4512,Z1027,Z1027⟩,⟨Z1970,Z5270,Z1970,Z1970⟩,⟨Z2680,Z6342,Z2680,Z2680⟩,⟨Z3495,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,Z7476,(R u1 Z4 1)⟩,⟨(R Z1037 u92 92),Z4570,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1982,Z5276,Z1982,Z1982⟩,⟨(R u49 Z2688 49),Z6356,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3735,Z7678,(R u76 Z182 76)⟩,⟨Z1296,(R (R Z4772 u8 8) u72 72),Z1296,Z1296⟩,⟨Z2171,Z5588,Z2171,Z2171⟩,⟨Z2846,(R (R (R Z6626 u31 31) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4001 u8 8) u72 72),(R (R Z7845 u64 64) u128 128),(R u76 Z500 76)⟩,⟨Z1428,(R (R Z4879 u8 8) u72 72),Z1428,Z1428⟩,⟨(R u109 Z2327 109),Z5776,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z2992,(R (R Z7106 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4192,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,(R Z5152 u78 78),Z1784,Z1784⟩,⟨(R u49 Z2531 49),Z6086,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3205 u128 128),(R (R Z7311 u16 16) u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R (R Z7521 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u86 Z1129 86),Z4624,(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z2020,Z5304,Z2020,Z2020⟩,⟨Z2755,Z6436,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z237 65),Z3795,(R (R Z7726 u64 64) u128 128),(R u65 Z237 65)⟩,⟨Z1327,(R (R Z4792 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u43 Z2216 43),Z5640,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2876,Z6678,Z2876,Z2876⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4031 u8 8) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1604,(R (R Z4895 u8 8) u72 72),Z1604,Z1604⟩,⟨(R u109 Z2360 109),Z5795,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u107 Z3033 107),(R (R (R Z7151 u31 31) u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z923,Z4246,Z923,Z923⟩,⟨Z1858,(R Z5177 u78 78),Z1858,Z1858⟩,⟨(R u49 Z2579 49),(R Z6134 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3260 u128 128),(R (R (R Z7354 u16 16) u31 31) u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R Z7579 u30 30),(R u65 Z65 65)⟩,⟨(R u86 Z1145 86),Z4697,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z2051,Z5356,Z2051,Z2051⟩,⟨Z2777,Z6506,Z2777,Z2777⟩⟩,⟨⟨(R u23 Z314 23),Z3849,(R (R (R Z7762 u64 64) u92 92) u128 128),(R u23 Z314 23)⟩,⟨(R Z1356 u92 92),(R (R Z4836 u8 8) u72 72),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2239 107),Z5675,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2934 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4047 u8 8) u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5069 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5857,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3080,(R (R Z7226 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R Z988 u87 87),Z4307,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1885 u108 108),Z5198,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2648,Z6218,Z2648,Z2648⟩,⟨Z3353,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3682,(R Z7635 u31 31),(R u65 Z125 65)⟩,⟨(R u23 Z1208 23),(R (R (R Z4751 u8 8) u72 72) u78 78),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2087,Z5399,Z2087,Z2087⟩,⟨Z2816,(R (R Z6570 u30 30) u31 31),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z440 65),Z3879,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1403,(R (R Z4863 u8 8) u72 72),Z1403,Z1403⟩,⟨(R u45 Z2310 45),Z5756,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2970,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z753,(R Z4158 u78 78),Z753,Z753⟩,⟨Z1731,(R Z5119 u78 78),Z1731,Z1731⟩,⟨(R u113 Z2512 113),Z5984,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 Z3145 109),(R (R Z7277 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1005,Z4464,Z1005,Z1005⟩,⟨Z1946,Z5244,Z1946,Z1946⟩,⟨Z2669,Z6306,Z2669,Z2669⟩,⟨Z3458,(R Z7434 u92 92),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3553,(R (R Z7487 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1042,Z4582,Z1042,Z1042⟩,⟨Z1988,Z5283,Z1988,Z1988⟩,⟨(R u113 Z2713 113),(R Z6366 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R (R Z7684 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R Z1305 u93 93),(R (R Z4777 u8 8) u72 72),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2178,Z5595,Z2178,Z2178⟩,⟨Z2853,Z6636,Z2853,Z2853⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4010 u8 8) u72 72),(R (R Z7851 u64 64) u128 128),(R u43 Z525 43)⟩,⟨(R Z1439 u12 12),(R (R Z4883 u8 8) u72 72),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2331 45),Z5780,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2996,(R (R Z7117 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4208,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1815 107),(R Z5156 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3209,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R (R Z7531 u30 30) u31 31),(R u1 Z37 1)⟩,⟨(R u86 Z1133 86),Z4642,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2026,Z5308,Z2026,Z2026⟩,⟨(R Z2760 u22 22),Z6450,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z256,Z3811,(R (R Z7734 u30 30) u92 92),Z256⟩,⟨Z1338,(R (R Z4796 u8 8) u72 72),Z1338,Z1338⟩,⟨(R u43 Z2221 43),Z5646,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2885,(R (R Z6698 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4035 u8 8) u72 72),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z4899 u8 8) u72 72),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5807,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u107 Z3042 107),(R (R Z7172 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z936,Z4266,Z936,Z936⟩,⟨Z1863,(R Z5181 u78 78),Z1863,Z1863⟩,⟨(R u113 Z2604 113),Z6142,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3317,(R (R (R Z7362 u16 16) u30 30) u31 31),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,(R (R Z7597 u30 30) u31 31),(R u65 Z69 65)⟩,⟨(R u23 Z1151 23),Z4704,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2057,Z5361,Z2057,Z2057⟩,⟨Z2781,(R (R Z6530 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨Z344,Z3860,(R (R Z7771 u30 30) u31 31),Z344⟩,⟨Z1362,(R (R Z4841 u8 8) u72 72),Z1362,Z1362⟩,⟨(R u43 Z2244 43),Z5688,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2947,(R (R Z6877 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4123 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1672 u92 92),(R Z5076 u78 78),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R (R Z2486 u108 108) u128 128),Z5864,(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R Z7238 u92 92),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z992,Z4424,Z992,Z992⟩,⟨Z1890,Z5203,Z1890,Z1890⟩,⟨Z2653,(R Z6240 u16 16),Z2653,Z2653⟩,⟨Z3375,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3688,(R Z7647 u92 92),(R u65 Z130 65)⟩,⟨(R u86 Z1238 86),(R (R (R Z4758 u8 8) u72 72) u78 78),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R Z2097 u72 72),Z5404,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2827,(R Z6594 u30 30),Z2827,Z2827⟩⟩,⟨⟨Z455,Z3883,Z7818,Z455⟩,⟨(R Z1409 u92 92),(R (R Z4867 u8 8) u72 72),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2314 109),Z5760,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2978,(R (R Z7036 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z767,(R Z4170 u78 78),Z767,Z767⟩,⟨Z1756,(R Z5124 u78 78),Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R Z6000 u31 31),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7289 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z1009,Z4480,Z1009,Z1009⟩,⟨Z1953,Z5249,Z1953,Z1953⟩,⟨Z2673,Z6322,Z2673,Z2673⟩,⟨Z3464,(R (R Z7444 u30 30) u92 92),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R (R Z7500 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4596,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1993,Z5290,Z1993,Z1993⟩,⟨(R u113 Z2720 113),Z6374,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3762,(R (R Z7689 u31 31) u92 92),(R u1 Z213 1)⟩,⟨Z1310,(R (R Z4781 u8 8) u72 72),Z1310,Z1310⟩,⟨(R Z2203 u108 108),Z5611,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R Z2862 u64 64),Z6646,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4020 u8 8) u72 72),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R (R u29 Z1490 29) u30 30) u31 31),(R (R Z4887 u8 8) u72 72),(R (R (R u29 Z1490 29) u30 30) u31 31),(R (R (R u29 Z1490 29) u30 30) u31 31)⟩,⟨(R u45 Z2335 45),Z5785,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u43 Z3005 43),(R (R Z7128 u30 30) u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z904 u22 22),Z4224,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u107 Z1828 107),(R Z5163 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),Z6114,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7339 u16 16),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R (R (R Z7545 u31 31) u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u86 Z1137 86),Z4666,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2041,Z5312,Z2041,Z2041⟩,⟨(R u86 Z2769 86),(R Z6462 u31 31),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3818,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R (R Z270 u8 8) u22 22)⟩,⟨Z1342,(R (R Z4828 u8 8) u72 72),Z1342,Z1342⟩,⟨(R u43 Z2225 43),Z5651,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2891 u128 128),(R (R Z6712 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4039 u8 8) u72 72),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R Z1623 u87 87),(R (R Z4903 u8 8) u72 72),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5828,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3052,(R (R (R Z7187 u16 16) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z960,Z4292,Z960,Z960⟩,⟨Z1869,(R Z5187 u78 78),Z1869,Z1869⟩,⟨(R u113 Z2614 113),Z6158,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3323,(R (R Z7370 u16 16) u31 31),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3656,(R (R Z7617 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u23 Z1158 23),Z4711,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2066,Z5376,Z2066,Z2066⟩,⟨Z2795,(R Z6542 u92 92),Z2795,Z2795⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3866,(R (R (R (R Z7775 u30 30) u31 31) u64 64) u128 128),(R (R Z350 u72 72) u87 87)⟩,⟨(R Z1382 u31 31),(R (R Z4845 u8 8) u72 72),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u43 Z2250 43),Z5699,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2958,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R Z696 u30 30),(R Z4138 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5083 u78 78),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2499 49),Z5869,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7248 u30 30) u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z996,Z4448,Z996,Z996⟩,⟨(R u109 Z1924 109),Z5207,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2661,(R Z6272 u16 16),Z2661,Z2661⟩,⟨Z3415,(R (R Z7410 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3712,(R Z7657 u30 30),(R Z164 u8 8)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R (R Z4762 u8 8) u72 72) u78 78),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R Z2101 u72 72),Z5408,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2836 u87 87),(R (R (R Z6600 u30 30) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z476,Z3962,(R (R Z7829 u64 64) u128 128),Z476⟩,⟨Z1414,(R (R Z4871 u8 8) u72 72),Z1414,Z1414⟩,⟨(R u109 Z2319 109),Z5765,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2984,(R Z7073 u30 30),Z2984,Z2984⟩⟩,⟨⟨Z775,(R Z4178 u78 78),Z775,Z775⟩,⟨Z1772,(R Z5130 u78 78),Z1772,Z1772⟩,⟨(R u113 Z2521 113),Z6032,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7296 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z1021,Z4496,Z1021,Z1021⟩,⟨Z1962,Z5255,Z1962,Z1962⟩,⟨Z2677,Z6332,Z2677,Z2677⟩,⟨Z3489,(R (R Z7453 u30 30) u31 31),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,Z7507,(R u65 Z27 65)⟩,⟨(R u86 Z1125 86),Z4612,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2000,Z5298,Z2000,Z2000⟩,⟨Z2734,(R (R Z6399 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),Z3769,(R Z7702 u30 30),(R u65 Z227 65)⟩,⟨Z1317,(R (R Z4787 u8 8) u72 72),Z1317,Z1317⟩,⟨(R u43 Z2210 43),Z5615,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2869,Z6658,Z2869,Z2869⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z4027 u8 8) u72 72),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1558,(R (R Z4891 u8 8) u72 72),Z1558,Z1558⟩,⟨(R u45 Z2339 45),Z5789,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u43 Z3018 43),(R (R Z7137 u30 30) u31 31),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z908 u22 22),Z4236,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1849,(R Z5170 u78 78),Z1849,Z1849⟩,⟨Z2574,Z6124,Z2574,Z2574⟩,⟨Z3250,(R Z7347 u16 16),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R (R Z7560 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u86 Z1141 86),Z4688,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2047,Z5349,Z2047,Z2047⟩,⟨(R u86 Z2773 86),(R (R Z6490 u64 64) u128 128),(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨(R u86 Z283 86),Z3830,(R Z7748 u92 92),(R u86 Z283 86)⟩,⟨Z1352,(R (R Z4832 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u107 Z2235 107),Z5666,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u49 Z2911 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4043 u8 8) u72 72),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),(R Z5064 u78 78),(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨(R Z2456 u64 64),Z5835,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3074 u64 64),(R Z7193 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z983 u87 87),Z4296,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1876,(R Z5191 u78 78),Z1876,Z1876⟩,⟨Z2634,Z6174,Z2634,Z2634⟩,⟨Z3328,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3671,(R (R Z7629 u64 64) u128 128),(R u1 Z104 1)⟩,⟨(R u23 Z1167 23),Z4720,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2080,Z5380,Z2080,Z2080⟩,⟨(R u23 Z2805 23),(R Z6554 u92 92),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u1 Z411 1),Z3875,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u1 Z411 1)⟩,⟨Z1397,(R (R Z4859 u8 8) u72 72),Z1397,Z1397⟩,⟨(R u45 Z2306 45),Z5705,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2962,(R (R Z6981 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z4149 u78 78),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5087 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2508 113),Z5956,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 Z3134 109),(R (R Z7257 u30 30) u31 31),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z1001,Z4454,Z1001,Z1001⟩,⟨(R u109 Z1936 109),Z5239,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2665,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2665,Z2665⟩,⟨Z3451,(R Z7424 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3719,(R (R (R Z7666 u31 31) u64 64) u128 128),(R u76 Z175 76)⟩,⟨(R u29 Z1267 29),(R (R (R Z4766 u8 8) u72 72) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5413,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2840,(R Z6616 u31 31),Z2840,Z2840⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z3984 u8 8) u72 72),(R (R Z7836 u64 64) u128 128),(R Z483 u12 12)⟩,⟨Z1420,(R (R Z4875 u8 8) u72 72),Z1420,Z1420⟩,⟨(R u109 Z2323 109),Z5770,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2988,(R Z7086 u30 30),Z2988,Z2988⟩⟩,⟨⟨Z813,(R Z4188 u78 78),Z813,Z813⟩,⟨Z1779,(R Z5136 u78 78),Z1779,Z1779⟩,⟨(R u49 Z2526 49),(R Z6070 u31 31),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3201,(R Z7301 u16 16),Z3201,Z3201⟩⟩,⟨⟨Z1028,Z4554,Z1028,Z1028⟩,⟨Z1973,Z5271,Z1973,Z1973⟩,⟨Z2681,(R (R Z6346 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3496,(R (R (R Z7467 u31 31) u64 64) u128 128),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R (R Z7478 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R Z1039 u92 92),Z4578,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1983,Z5277,Z1983,Z1983⟩,⟨(R u49 Z2700 49),Z6358,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3739,Z7679,(R u76 Z187 76)⟩,⟨(R Z1301 u93 93),(R (R Z4774 u8 8) u72 72),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2175,Z5590,Z2175,Z2175⟩,⟨Z2847,(R (R (R Z6628 u31 31) u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4002 u8 8) u72 72),(R (R Z7847 u64 64) u128 128),(R u76 Z501 76)⟩,⟨Z1431,(R (R Z4880 u8 8) u72 72),Z1431,Z1431⟩,⟨(R u109 Z2328 109),Z5777,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2993,(R Z7108 u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4202,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),(R Z5153 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),Z6092,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3206 u128 128),(R Z7315 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3581,(R (R Z7523 u31 31) u92 92),(R u65 Z32 65)⟩,⟨(R u86 Z1130 86),Z4628,(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z2021,Z5305,Z2021,Z2021⟩,⟨(R Z2756 u22 22),Z6440,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3799,(R (R Z7729 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R Z1328 u30 30),(R (R Z4793 u8 8) u72 72),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u43 Z2217 43),Z5643,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2878,(R (R Z6686 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4032 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1605,(R (R Z4896 u8 8) u72 72),Z1605,Z1605⟩,⟨(R u109 Z2361 109),Z5797,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u107 Z3035 107),(R (R Z7162 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u86 Z926 86),Z4248,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1859,(R Z5178 u78 78),Z1859,Z1859⟩,⟨(R u49 Z2591 49),(R Z6136 u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R Z3261 u128 128),(R (R Z7356 u16 16) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R (R Z7587 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u86 Z1146 86),Z4699,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2052,Z5357,Z2052,Z2052⟩,⟨(R u86 Z2778 86),Z6510,(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R u23 Z317 23),Z3854,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u23 Z317 23)⟩,⟨(R Z1357 u92 92),(R (R Z4837 u8 8) u72 72),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2240 107),Z5678,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2937 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4048 u8 8) u72 72),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1653,(R Z5070 u78 78),Z1653,Z1653⟩,⟨(R (R Z2482 u108 108) u128 128),Z5858,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7229 u30 30),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z989,Z4308,Z989,Z989⟩,⟨(R Z1887 u108 108),Z5199,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2649,Z6222,Z2649,Z2649⟩,⟨Z3357,(R Z7392 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3683,(R (R Z7642 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R u23 Z1210 23),(R (R (R Z4752 u8 8) u72 72) u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2089,Z5401,Z2089,Z2089⟩,⟨Z2818,(R (R Z6571 u30 30) u31 31),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z443 65),Z3880,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z443 65)⟩,⟨Z1404,(R (R Z4864 u8 8) u72 72),Z1404,Z1404⟩,⟨(R u45 Z2311 45),Z5757,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2973,(R (R Z7021 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z756,(R Z4160 u78 78),Z756,Z756⟩,⟨Z1742,(R Z5120 u78 78),Z1742,Z1742⟩,⟨(R u113 Z2513 113),(R Z5990 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3153 u93 93),Z7279,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z1006,Z4468,Z1006,Z1006⟩,⟨Z1947,Z5245,Z1947,Z1947⟩,⟨Z2670,(R Z6310 u92 92),Z2670,Z2670⟩,⟨Z3460,(R Z7436 u31 31),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3557,(R (R Z7488 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u29 (R u23 Z1056 23) 29),Z4584,(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z1990,Z5287,Z1990,Z1990⟩,⟨(R u113 Z2714 113),(R Z6368 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R (R Z7686 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R Z1306 u93 93),(R (R Z4778 u8 8) u72 72),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2200,Z5596,Z2200,Z2200⟩,⟨Z2856,Z6638,Z2856,Z2856⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4012 u8 8) u72 72),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R (R (R u29 Z1487 29) u30 30) u31 31),(R (R Z4884 u8 8) u72 72),(R (R (R u29 Z1487 29) u30 30) u31 31),(R (R (R u29 Z1487 29) u30 30) u31 31)⟩,⟨(R u45 Z2332 45),Z5782,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2997,(R Z7119 u30 30),Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4218,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1818 107),(R Z5157 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),Z6102,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3210 u128 128),(R (R Z7334 u16 16) u30 30),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R Z7535 u30 30),(R u1 Z38 1)⟩,⟨(R u86 Z1134 86),Z4644,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2028,Z5309,Z2028,Z2028⟩,⟨Z2762,(R Z6454 u92 92),Z2762,Z2762⟩⟩,⟨⟨Z265,Z3813,(R (R Z7737 u30 30) u92 92),Z265⟩,⟨Z1339,(R (R Z4797 u8 8) u72 72),Z1339,Z1339⟩,⟨(R u43 Z2222 43),Z5647,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2887 u128 128),(R (R Z6706 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4036 u8 8) u72 72),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z4900 u8 8) u72 72),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5815,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u107 Z3044 107),(R Z7173 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u23 Z941 23),Z4268,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1864,(R Z5182 u78 78),Z1864,Z1864⟩,⟨(R u113 Z2605 113),Z6148,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3319,(R (R Z7367 u16 16) u30 30),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3652,(R Z7602 u30 30),(R u65 Z70 65)⟩,⟨(R u23 Z1152 23),Z4706,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2060,Z5362,Z2060,Z2060⟩,⟨Z2787,(R (R Z6532 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3861,(R (R Z7772 u30 30) u31 31),(R (R Z347 u72 72) u87 87)⟩,⟨Z1363,(R (R Z4842 u8 8) u72 72),Z1363,Z1363⟩,⟨(R u43 Z2245 43),Z5691,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2949,(R (R Z6883 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R Z693 u16 16),(R Z4124 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5078 u78 78),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2490 49),Z5866,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),Z7244,(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z993,Z4430,Z993,Z993⟩,⟨(R u45 Z1892 45),Z5204,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2654,(R Z6246 u16 16),Z2654,Z2654⟩,⟨Z3378,Z7399,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z139,Z3707,(R (R (R Z7651 u64 64) u92 92) u128 128),Z139⟩,⟨(R u86 Z1240 86),(R (R (R Z4759 u8 8) u72 72) u78 78),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R Z2098 u72 72),Z5405,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2830,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z459,Z3884,Z7819,Z459⟩,⟨(R Z1410 u92 92),(R (R Z4868 u8 8) u72 72),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2315 109),Z5762,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2979,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z772,(R Z4172 u78 78),Z772,Z772⟩,⟨Z1768,(R Z5126 u78 78),Z1768,Z1768⟩,⟨(R u113 Z2517 113),Z6010,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7291 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z1016,Z4484,Z1016,Z1016⟩,⟨Z1955,Z5250,Z1955,Z1955⟩,⟨Z2674,Z6326,Z2674,Z2674⟩,⟨Z3465,(R Z7448 u92 92),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R Z7502 u92 92),(R u65 Z24 65)⟩,⟨(R u86 Z1122 86),Z4600,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1994,Z5291,Z1994,Z1994⟩,⟨(R u113 Z2725 113),Z6386,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R Z7695 u92 92),(R u65 Z221 65)⟩,⟨Z1311,(R (R Z4782 u8 8) u72 72),Z1311,Z1311⟩,⟨(R Z2204 u108 108),Z5612,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R Z2864 u64 64),(R (R Z6649 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4024 u8 8) u72 72),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R u29 Z1491 29) u30 30),(R (R Z4888 u8 8) u72 72),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u45 Z2336 45),Z5786,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u43 Z3009 43),(R (R Z7129 u31 31) u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z905 u22 22),Z4226,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u107 Z1830 107),(R Z5164 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2556 113),Z6116,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R (R Z3236 u31 31) u64 64),(R Z7340 u16 16),(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R (R Z7551 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R u86 Z1138 86),Z4676,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2043,Z5340,Z2043,Z2043⟩,⟨(R u86 Z2770 86),(R Z6464 u31 31),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),Z3823,(R (R Z7741 u31 31) u92 92),(R (R Z271 u8 8) u22 22)⟩,⟨Z1343,(R (R Z4829 u8 8) u72 72),Z1343,Z1343⟩,⟨(R u107 Z2232 107),Z5652,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2892 u128 128),Z6734,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R (R Z4040 u8 8) u72 72),(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5057 u78 78),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5829,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3067,Z7190,Z3067,Z3067⟩⟩,⟨⟨Z970,Z4293,Z970,Z970⟩,⟨Z1870,(R Z5188 u78 78),Z1870,Z1870⟩,⟨(R u113 Z2616 113),Z6160,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3325,(R (R Z7373 u16 16) u31 31),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3658,Z7620,(R u1 Z91 1)⟩,⟨(R u23 Z1160 23),Z4712,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2076,Z5377,Z2076,Z2076⟩,⟨(R u23 Z2796 23),(R Z6546 u92 92),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3868,(R Z7778 u30 30),(R (R Z351 u72 72) u87 87)⟩,⟨(R Z1383 u31 31),(R (R Z4846 u8 8) u72 72),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u45 Z2299 45),Z5700,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2959,(R (R Z6945 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4140 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1678,(R Z5084 u78 78),Z1678,Z1678⟩,⟨(R u49 Z2505 49),Z5871,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7253 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z997,Z4450,Z997,Z997⟩,⟨(R u109 Z1925 109),Z5235,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2662,(R Z6282 u16 16),Z2662,Z2662⟩,⟨Z3417,(R Z7414 u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3713,(R Z7658 u30 30),(R Z165 u12 12)⟩,⟨Z1254,(R (R (R Z4763 u8 8) u72 72) u78 78),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5409,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2837 u87 87),(R Z6604 u31 31),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z477,(R (R (R Z3978 u8 8) u72 72) u78 78),(R (R Z7831 u64 64) u128 128),Z477⟩,⟨Z1415,(R (R Z4872 u8 8) u72 72),Z1415,Z1415⟩,⟨(R u109 Z2320 109),Z5766,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2985,(R (R Z7081 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z776,(R Z4180 u78 78),Z776,Z776⟩,⟨Z1774,(R Z5132 u78 78),Z1774,Z1774⟩,⟨Z2522,Z6034,Z2522,Z2522⟩,⟨Z3189,(R (R Z7297 u16 16) u92 92),Z3189,Z3189⟩⟩,⟨⟨Z1022,Z4506,Z1022,Z1022⟩,⟨Z1964,Z5256,Z1964,Z1964⟩,⟨Z2678,Z6334,Z2678,Z2678⟩,⟨Z3491,(R Z7458 u30 30),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,(R (R Z7511 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u86 Z1126 86),Z4614,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2008,Z5300,Z2008,Z2008⟩,⟨Z2736,(R (R Z6400 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z231 65),Z3773,(R Z7703 u30 30),(R u65 Z231 65)⟩,⟨Z1321,(R (R Z4789 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u43 Z2212 43),Z5616,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2870,Z6664,Z2870,Z2870⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4028 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u86 Z1560 86),(R (R Z4892 u8 8) u72 72),(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨(R u109 Z2356 109),Z5791,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u43 Z3019 43),(R Z7142 u30 30),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u86 Z920 86),Z4238,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1850,(R Z5171 u78 78),Z1850,Z1850⟩,⟨Z2575,Z6126,Z2575,Z2575⟩,⟨Z3252,(R Z7351 u16 16),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R (R Z7563 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u86 Z1142 86),Z4692,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2048,Z5350,Z2048,Z2048⟩,⟨Z2774,(R (R Z6492 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u86 Z292 86),Z3831,(R (R (R Z7753 u64 64) u92 92) u128 128),(R u86 Z292 86)⟩,⟨Z1353,(R (R Z4833 u8 8) u72 72),Z1353,Z1353⟩,⟨(R u107 Z2236 107),Z5667,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2921 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4044 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R Z5065 u78 78),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R Z2457 u16 16),Z5836,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3075 u64 64),Z7198,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z984 u87 87),Z4304,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1879,(R Z5192 u78 78),Z1879,Z1879⟩,⟨Z2645,(R Z6198 u30 30),Z2645,Z2645⟩,⟨Z3337,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R (R Z7631 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R (R u23 Z1173 23) u31 31),Z4724,(R (R u23 Z1173 23) u31 31),(R (R u23 Z1173 23) u31 31)⟩,⟨Z2081,Z5381,Z2081,Z2081⟩,⟨(R u23 Z2807 23),(R Z6562 u92 92),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u1 Z414 1),Z3876,(R Z7787 u30 30),(R u1 Z414 1)⟩,⟨Z1398,(R (R Z4860 u8 8) u72 72),Z1398,Z1398⟩,⟨(R u45 Z2307 45),Z5707,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2963,(R (R Z6991 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z4150 u78 78),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5115 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),Z5958,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 Z3137 109),(R Z7263 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1002,Z4455,Z1002,Z1002⟩,⟨Z1939,Z5241,Z1939,Z1939⟩,⟨Z2666,Z6294,Z2666,Z2666⟩,⟨Z3452,(R Z7425 u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3722,Z7673,(R u76 Z176 76)⟩,⟨Z1278,(R (R (R Z4767 u8 8) u72 72) u78 78),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5414,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2841,(R Z6618 u31 31),Z2841,Z2841⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z3988 u8 8) u72 72),(R (R Z7839 u64 64) u128 128),(R u76 Z488 76)⟩,⟨Z1422,(R (R Z4876 u8 8) u72 72),Z1422,Z1422⟩,⟨(R u109 Z2324 109),Z5772,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2989,Z7092,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z822 76),Z4189,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1780,(R Z5148 u78 78),Z1780,Z1780⟩,⟨(R u49 Z2527 49),(R Z6072 u31 31),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3202,(R Z7302 u16 16),Z3202,Z3202⟩⟩,⟨⟨Z1031,Z4558,Z1031,Z1031⟩,⟨Z1976,Z5272,Z1976,Z1976⟩,⟨(R u49 Z2682 49),(R (R Z6348 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3498,Z7468,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R (R Z7482 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R Z1040 u92 92),Z4579,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1984,Z5280,Z1984,Z1984⟩,⟨(R u113 Z2708 113),(R Z6362 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3741,(R (R Z7681 u64 64) u128 128),(R Z190 u72 72)⟩,⟨(R Z1302 u93 93),(R (R Z4775 u8 8) u72 72),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2176,Z5592,Z2176,Z2176⟩,⟨Z2850,Z6630,Z2850,Z2850⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4003 u8 8) u72 72),(R (R Z7848 u64 64) u128 128),(R Z510 u78 78)⟩,⟨(R Z1434 u12 12),(R (R Z4881 u8 8) u72 72),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2329,Z5778,Z2329,Z2329⟩,⟨Z2994,(R Z7109 u30 30),Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4204,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1804 43),(R Z5154 u78 78),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2549 113),Z6094,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3207 u128 128),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3582,(R Z7526 u92 92),(R u65 Z34 65)⟩,⟨(R u86 Z1131 86),Z4636,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z2022,Z5306,Z2022,Z2022⟩,⟨(R Z2757 u22 22),(R (R Z6446 u64 64) u128 128),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z244,Z3800,(R (R Z7732 u64 64) u128 128),Z244⟩,⟨(R Z1329 u30 30),(R (R Z4794 u8 8) u72 72),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u43 Z2218 43),Z5644,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2879,(R (R Z6688 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4033 u8 8) u72 72),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1608,(R (R Z4897 u8 8) u72 72),Z1608,Z1608⟩,⟨(R u109 Z2363 109),Z5798,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u107 Z3037 107),(R (R Z7169 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u86 Z927 86),Z4250,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1861,(R Z5179 u78 78),Z1861,Z1861⟩,⟨(R u113 Z2602 113),(R Z6138 u31 31),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3262 u128 128),(R (R Z7357 u16 16) u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R (R Z7588 u30 30) u92 92),(R u65 Z67 65)⟩,⟨(R u86 Z1147 86),Z4700,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2054,Z5358,Z2054,Z2054⟩,⟨(R u86 Z2779 86),Z6518,(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨(R u23 Z320 23),Z3858,(R (R (R Z7767 u64 64) u92 92) u128 128),(R u23 Z320 23)⟩,⟨(R Z1359 u92 92),(R (R Z4839 u8 8) u72 72),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R u107 Z2241 107) u108 108),Z5679,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨Z2942,(R (R (R Z6862 u31 31) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z676,(R Z4121 u78 78),Z676,Z676⟩,⟨Z1654,(R Z5071 u78 78),Z1654,Z1654⟩,⟨(R Z2483 u108 108),Z5860,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z7230 u31 31),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z990,Z4310,Z990,Z990⟩,⟨(R Z1888 u108 108),Z5200,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2650,(R (R Z6230 u64 64) u128 128),Z2650,Z2650⟩,⟨Z3359,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R (R Z7643 u30 30) u92 92),(R u65 Z127 65)⟩,⟨Z1219,(R (R (R Z4755 u8 8) u72 72) u78 78),Z1219,Z1219⟩,⟨Z2092,Z5402,Z2092,Z2092⟩,⟨Z2819,(R Z6590 u30 30),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z446 65),Z3881,(R (R (R Z7802 u31 31) u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R Z1407 u92 92),(R (R Z4865 u8 8) u72 72),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2312 45),Z5758,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2975,(R (R Z7026 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z758,(R Z4166 u78 78),Z758,Z758⟩,⟨Z1749,(R Z5122 u78 78),Z1749,Z1749⟩,⟨(R u113 Z2514 113),(R Z5992 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3158,(R (R Z7282 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z1007,Z4474,Z1007,Z1007⟩,⟨Z1949,Z5246,Z1949,Z1949⟩,⟨Z2671,(R Z6312 u92 92),Z2671,Z2671⟩,⟨Z3462,Z7442,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,Z7489,(R u65 Z21 65)⟩,⟨(R u29 (R u23 Z1057 23) 29),Z4589,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1991,Z5288,Z1991,Z1991⟩,⟨(R u113 Z2718 113),(R Z6370 u31 31),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3760,(R (R Z7687 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1307,(R (R Z4779 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2201,Z5597,Z2201,Z2201⟩,⟨Z2859,Z6642,Z2859,Z2859⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4016 u8 8) u72 72),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R u29 Z1488 29) u30 30) u31 31),(R (R Z4885 u8 8) u72 72),(R (R (R u29 Z1488 29) u30 30) u31 31),(R (R (R u29 Z1488 29) u30 30) u31 31)⟩,⟨(R u45 Z2333 45),Z5783,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2998,Z7125,Z2998,Z2998⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4220,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1819 107),(R Z5159 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),(R Z6108 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3211,(R (R Z7335 u16 16) u31 31),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R Z7536 u30 30),(R u1 Z39 1)⟩,⟨(R u86 Z1135 86),Z4648,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2029,Z5310,Z2029,Z2029⟩,⟨Z2763,(R Z6456 u92 92),Z2763,Z2763⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z3816,(R (R Z7738 u30 30) u92 92),(R (R Z268 u8 8) u22 22)⟩,⟨Z1340,(R (R Z4798 u8 8) u72 72),Z1340,Z1340⟩,⟨(R u43 Z2223 43),Z5648,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2888 u128 128),(R (R Z6708 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R Z4037 u8 8) u72 72),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R Z1621 u93 93),(R (R Z4901 u8 8) u72 72),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5818,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u107 Z3045 107),(R Z7177 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u23 Z953 23),Z4274,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1866,(R Z5184 u78 78),Z1866,Z1866⟩,⟨(R u113 Z2612 113),Z6150,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3321,(R (R Z7368 u16 16) u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u23 Z1154 23),Z4708,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2061,Z5373,Z2061,Z2061⟩,⟨(R u23 Z2791 23),(R (R Z6534 u30 30) u92 92),(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨(R Z348 u72 72),Z3863,(R (R Z7773 u30 30) u31 31),(R Z348 u72 72)⟩,⟨Z1364,(R (R Z4843 u8 8) u72 72),Z1364,Z1364⟩,⟨(R u43 Z2247 43),Z5693,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2952,(R (R Z6916 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4126 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5080 u78 78),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2492 49),Z5867,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3105,Z7246,Z3105,Z3105⟩⟩,⟨⟨Z994,Z4432,Z994,Z994⟩,⟨Z1913,Z5205,Z1913,Z1913⟩,⟨Z2659,(R Z6248 u16 16),Z2659,Z2659⟩,⟨Z3380,(R Z7401 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3708,(R (R Z7652 u30 30) u31 31),Z141⟩,⟨(R u86 Z1242 86),(R (R (R Z4760 u8 8) u72 72) u78 78),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R Z2099 u72 72),Z5406,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2834,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z465,Z3885,(R (R Z7822 u64 64) u128 128),Z465⟩,⟨(R Z1411 u92 92),(R (R Z4869 u8 8) u72 72),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2316 109),Z5763,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2982,Z7068,Z2982,Z2982⟩⟩,⟨⟨Z773,(R Z4174 u78 78),Z773,Z773⟩,⟨Z1769,(R Z5128 u78 78),Z1769,Z1769⟩,⟨(R u113 Z2518 113),Z6012,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7292 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z1018,Z4492,Z1018,Z1018⟩,⟨Z1956,Z5253,Z1956,Z1956⟩,⟨Z2675,Z6328,Z2675,Z2675⟩,⟨Z3467,(R Z7451 u92 92),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R Z7503 u30 30),(R u65 Z25 65)⟩,⟨(R u86 Z1123 86),Z4604,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1995,Z5295,Z1995,Z1995⟩,⟨(R u113 Z2726 113),(R (R Z6397 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3764,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u65 Z225 65)⟩,⟨Z1315,(R (R Z4783 u8 8) u72 72),Z1315,Z1315⟩,⟨(R Z2205 u108 108),Z5613,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R Z2865 u64 64),(R (R Z6650 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4025 u8 8) u72 72),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R (R u29 Z1492 29) u31 31),(R (R Z4889 u8 8) u72 72),(R (R u29 Z1492 29) u31 31),(R (R u29 Z1492 29) u31 31)⟩,⟨(R u45 Z2337 45),Z5787,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u43 Z3011 43),(R Z7134 u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z906 u22 22),Z4232,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1833,(R Z5167 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z6120,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3237 u31 31),(R (R (R Z7342 u16 16) u64 64) u128 128),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,Z7553,(R u1 Z43 1)⟩,⟨(R u86 Z1139 86),Z4680,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2044,Z5342,Z2044,Z2044⟩,⟨Z2771,Z6470,Z2771,Z2771⟩⟩,⟨⟨(R Z272 u22 22),Z3826,(R (R Z7742 u31 31) u92 92),(R Z272 u22 22)⟩,⟨Z1350,(R (R Z4830 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u107 Z2233 107),Z5663,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2893,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R (R Z4041 u8 8) u72 72),(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z1625,(R Z5060 u78 78),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5831,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3068,Z7191,Z3068,Z3068⟩⟩,⟨⟨Z971,Z4294,Z971,Z971⟩,⟨Z1873,(R Z5189 u78 78),Z1873,Z1873⟩,⟨(R u113 Z2617 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3326,(R (R Z7374 u16 16) u31 31),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3665,(R (R Z7622 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u23 Z1161 23),Z4716,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2077,Z5378,Z2077,Z2077⟩,⟨(R u23 Z2797 23),(R Z6550 u92 92),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z352 u87 87),Z3873,(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z352 u87 87)⟩,⟨(R Z1385 u31 31),(R (R Z4847 u8 8) u72 72),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u45 Z2300 45),Z5701,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2960,(R (R Z6958 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨Z724,(R Z4142 u78 78),Z724,Z724⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5085 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),Z5872,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7255 u92 92),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z998,Z4452,Z998,Z998⟩,⟨(R u109 Z1930 109),Z5237,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2663,(R Z6284 u16 16),Z2663,Z2663⟩,⟨Z3418,(R (R Z7422 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3715,(R (R (R Z7659 u30 30) u64 64) u128 128),(R (R Z166 u8 8) u12 12)⟩,⟨(R u29 Z1255 29),(R (R (R Z4764 u8 8) u72 72) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5410,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z2838 u87 87),(R Z6608 u31 31),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z478,(R (R (R Z3980 u8 8) u72 72) u78 78),(R (R Z7832 u64 64) u128 128),Z478⟩,⟨Z1417,(R (R Z4873 u8 8) u72 72),Z1417,Z1417⟩,⟨(R u109 Z2321 109),Z5767,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2986,Z7083,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z809 76),(R Z4182 u78 78),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1775,(R Z5133 u78 78),Z1775,Z1775⟩,⟨(R u49 Z2523 49),Z6048,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3191,(R (R Z7298 u16 16) u30 30),Z3191,Z3191⟩⟩,⟨⟨Z1025,Z4508,Z1025,Z1025⟩,⟨Z1967,Z5257,Z1967,Z1967⟩,⟨Z2679,Z6338,Z2679,Z2679⟩,⟨Z3493,(R Z7459 u30 30),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,(R Z7512 u92 92),(R u65 Z29 65)⟩,⟨(R u86 Z1127 86),Z4616,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2017,Z5301,Z2017,Z2017⟩,⟨Z2745,(R Z6420 u31 31),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1322,(R (R Z4790 u8 8) u72 72),Z1322,Z1322⟩,⟨(R u43 Z2213 43),Z5629,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2872,(R (R Z6669 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4029 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u86 Z1563 86),(R (R Z4893 u8 8) u72 72),(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u109 Z2357 109),Z5792,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u107 Z3028 107),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u86 Z921 86),Z4240,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1853,(R Z5174 u78 78),Z1853,Z1853⟩,⟨(R u49 Z2576 49),(R Z6130 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3255,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R Z7569 u30 30),(R u65 Z63 65)⟩,⟨(R u86 Z1143 86),Z4694,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2049,Z5351,Z2049,Z2049⟩,⟨(R u86 Z2775 86),(R Z6494 u92 92),(R u86 Z2775 86),(R u86 Z2775 86)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3845,(R Z7755 u92 92),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1354 u92 92),(R (R Z4834 u8 8) u72 72),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2237 107),Z5669,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2924 113),(R Z6829 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4045 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R Z5067 u78 78),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5843,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3077 u64 64),Z7200,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z985 u87 87),Z4305,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1882,Z5195,Z1882,Z1882⟩,⟨Z2646,Z6206,Z2646,Z2646⟩,⟨Z3351,(R Z7388 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3677,(R (R Z7632 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1201,Z4728,Z1201,Z1201⟩,⟨Z2083,Z5394,Z2083,Z2083⟩,⟨Z2808,(R (R (R Z6566 u64 64) u92 92) u128 128),Z2808,Z2808⟩⟩,⟨⟨(R u65 Z434 65),Z3877,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z434 65)⟩,⟨Z1399,(R (R Z4861 u8 8) u72 72),Z1399,Z1399⟩,⟨(R u45 Z2308 45),Z5753,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2965,(R (R Z6992 u30 30) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z4151 u78 78),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5117 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),Z5962,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 Z3139 109),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1003,Z4456,Z1003,Z1003⟩,⟨Z1943,Z5242,Z1943,Z1943⟩,⟨Z2667,Z6296,Z2667,Z2667⟩,⟨Z3454,Z7429,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z177,Z3724,Z7674,Z177⟩,⟨Z1283,(R (R Z4768 u8 8) u72 72),Z1283,Z1283⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5415,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2843,(R Z6620 u31 31),Z2843,Z2843⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z3998 u8 8) u72 72),(R (R Z7841 u64 64) u128 128),(R u76 Z489 76)⟩,⟨Z1424,(R (R Z4877 u8 8) u72 72),Z1424,Z1424⟩,⟨(R u109 Z2325 109),Z5774,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2990,(R (R Z7094 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4190,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1781,(R Z5149 u78 78),Z1781,Z1781⟩,⟨(R u49 Z2528 49),Z6074,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3203,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z1034,Z4562,Z1034,Z1034⟩,⟨Z1980,Z5274,Z1980,Z1980⟩,⟨(R u49 Z2686 49),Z6352,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3501,(R (R Z7473 u64 64) u128 128),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41759 ok41759)
