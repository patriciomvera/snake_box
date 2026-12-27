import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s33586 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 7010555471708161441828) (lf 57349)) (node (lf 123708011454623) (lf 9150449830861283524624) (lf 123708011454623) (lf 123708011454623)) (node (lf 7046995977) (lf 116560447045686) (lf 7046995977) (lf 7046995977)) (node (lf 15906676901) (lf 1062965523690389572) (lf 15906676901) (lf 15906676901))) (node (node (lf 684626317392527492) (lf 3162467) (lf 9003074054247129382960) (lf 684626317392527492)) (node (lf 59926403964965) (lf 86864103194652) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465229) (lf 9150666026733141884986) (lf 5436465229) (lf 5436465229)) (node (lf 1080994218402152652) (lf 90169080578056) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9346855575561) (lf 1335324) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466517) (lf 954876376337989660) (lf 1466517) (lf 1466517)) (node (lf 1827033) (lf 1004399483322499084) (lf 1827033) (lf 1827033)) (node (lf 8121131123) (lf 7010555458514021908492) (lf 8121131123) (lf 8121131123))) (node (node (lf 12282175639) (lf 1080980471888609364) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244511) (lf 17046683688) (lf 35738356244511) (lf 35738356244511)) (node (lf 761933) (lf 1310815) (lf 761933) (lf 761933)) (node (lf 140204578824383) (lf 1044925284241702948) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1597579) (lf 3178813) (lf 127554355527716) (lf 1597579)) (node (lf 1368227) (lf 1116976278524887064) (lf 1368227) (lf 1368227)) (node (lf 8634004080183119200394) (lf 123158187999296) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 1062977069569114216) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3441009) (lf 8781587035567761784900) (lf 11476787339)) (node (lf 95119232770189) (lf 112155286634524) (lf 95119232770189) (lf 95119232770189)) (node (lf 7584096337) (lf 9372062987713613070400) (lf 7584096337) (lf 7584096337)) (node (lf 140203773485263) (lf 7231979435594699227144) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 97316511015053) (lf 1597480) (lf 97316511015053) (lf 97316511015053)) (node (lf 12282388647) (lf 927828389891735582) (lf 12282388647) (lf 12282388647)) (node (lf 8120901717) (lf 950350790370050062) (lf 8120901717) (lf 8120901717)) (node (lf 8121147495) (lf 114358605185036) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780631) (lf 9663905808) (lf 10805780631) (lf 10805780631)) (node (lf 140200551866551) (lf 1144016568389681192) (lf 140200551866551) (lf 140200551866551)) (node (lf 12986944728738600517712) (lf 1098994318561935396) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3514795) (lf 1062942981286101034) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3375437) (lf 8560081977201117233194) (lf 13221568645)) (node (lf 126455045701766) (lf 1143997876691861528) (lf 126455045701766) (lf 126455045701766)) (node (lf 112713566560397) (lf 139652204838996) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355549880550) (lf 720652915320127496) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 112709673787531) (lf 3441021) (lf 134156257230956) (lf 112709673787531)) (node (lf 35737416572945) (lf 13825064988) (lf 35737416572945) (lf 35737416572945)) (node (lf 8855446076609906966672) (lf 950340894362599432) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129722499121) (lf 134149546344456) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114910844690577) (lf 14227767363) (lf 114910844690577) (lf 114910844690577)) (node (lf 2039961) (lf 139648580960286) (lf 2039961) (lf 2039961)) (node (lf 1007709) (lf 1004396185324437524) (lf 1007709) (lf 1007709)) (node (lf 1693419988264583256) (lf 8781415869095107444750) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10671579283) (lf 9664004112) (lf 10671579283) (lf 10671579283)) (node (lf 106115624206496) (lf 1080980466318344232) (lf 106115624206496) (lf 106115624206496)) (node (lf 876647) (lf 14966636582) (lf 876647) (lf 876647)) (node (lf 3293461) (lf 1044939577892864062) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 97868346441776) (lf 11208302727)) (node (lf 10994736881380184383522) (lf 7600896311467144855576) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1695823) (lf 9150449851752004452406) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 765699906710355976) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961376916589078724614) (lf 918841536031588368) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 131954281685136) (lf 1080966172666970140) (lf 131954281685136) (lf 131954281685136)) (node (lf 134704470204565) (lf 1004417075240370184) (lf 134704470204565) (lf 134704470204565)) (node (lf 132506789224625) (lf 10738565132) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182728842672787832836) (lf 954870335869190202) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126004372998078634) (lf 8855392005370522796062) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826971) (lf 122607358967856) (lf 1826971) (lf 1826971)) (node (lf 17114816747) (lf 93468420816916) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357615247) (lf 112159850332176) (lf 88521357615247) (lf 88521357615247)) (node (lf 1026937276495052932) (lf 139649520484396) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990819) (lf 950363986925699122) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 15570567272) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155659) (lf 3244337) (lf 8707655926492527198244) (lf 155659)) (node (lf 123708011454609) (lf 9372062961325334003728) (lf 123708011454609) (lf 123708011454609)) (node (lf 12101532535097922191368) (lf 139650191573046) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 9003074085041038983332) (lf 14161576004) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 83572548509830) (lf 3211625) (lf 104465550524466) (lf 83572548509830)) (node (lf 3288703013) (lf 837756396002066460) (lf 3288703013) (lf 3288703013)) (node (lf 6510223439) (lf 8855355995265201438784) (lf 6510223439) (lf 6510223439)) (node (lf 1080994217999302828) (lf 8707610875103090622472) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 44531361898505) (lf 102265520603164) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443138197) (lf 1008922871206674460) (lf 16443138197) (lf 16443138197)) (node (lf 1728711) (lf 1004410478438940684) (lf 1728711) (lf 1728711)) (node (lf 7852564565) (lf 8707655913298387664908) (lf 7852564565) (lf 7852564565))) (node (node (lf 12282224791) (lf 83572547584016) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956063) (lf 927841584031383592) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305037) (lf 1004396186398179364) (lf 15101305037) (lf 15101305037)) (node (lf 1148555359906676926) (lf 765703206855852070) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 872488965) (lf 3375425) (lf 8560054953404329705510) (lf 872488965)) (node (lf 10773096719422698307588) (lf 6862900447727854010392) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 59928820162629) (lf 116561923440716) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 15570985064) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 129755526299716) (lf 7453250302387237781643)) (node (lf 130304007577765) (lf 131948911853596) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573325) (lf 8855392031758801862734) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144046262788374734) (lf 8560172030501967134728) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 97317584773263) (lf 131954482479144) (lf 97317584773263) (lf 97317584773263)) (node (lf 16577388711) (lf 1116979577059868702) (lf 16577388711) (lf 16577388711)) (node (lf 6510288921) (lf 950363984509779982) (lf 6510288921) (lf 6510288921)) (node (lf 17114800375) (lf 9003074034455920082956) (lf 17114800375) (lf 17114800375))) (node (node (lf 10268876937) (lf 918813493921284112) (lf 10268876937) (lf 10268876937)) (node (lf 1144019871287689398) (lf 1008911876090232872) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1585320401457315920) (lf 950357389050527782) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260685) (lf 882802294725836848) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074183301) (lf 3359055) (lf 8707718980185845383210) (lf 11074183301)) (node (lf 22542605918217) (lf 105563317338136) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301325) (lf 136355548954736) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742795) (lf 76974940848136) (lf 7315742795) (lf 7315742795))) (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132547092496) (lf 16643981340) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1745107) (lf 950349690455752712) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510795824) (lf 8559928838321111941132) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7674638256168252850316) (lf 16644595832) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228341811) (lf 8264961087021922041886) (lf 4228341811) (lf 4228341811)) (node (lf 679963) (lf 1004410478975811604) (lf 679963) (lf 679963)) (node (lf 16712130805) (lf 104463134605326) (lf 16712130805) (lf 16712130805))) (node (node (lf 12550627467) (lf 918813493921382416) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 1144037459110920232) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1044957720505810986) (lf 1925349) (lf 1925349)) (node (lf 3473689) (lf 936856485370658884) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 104465416306736) (lf 13355835527)) (node (lf 129205167038635) (lf 9150422813661565763608) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929465358) (lf 9150539923744552026166) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194637) (lf 936836692550746120) (lf 7584194637) (lf 7584194637))) (node (node (lf 87420906365063) (lf 13087473688) (lf 87420906365063) (lf 87420906365063)) (node (lf 11289920813158002606098) (lf 927847081589604380) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9002984002601856041108) (lf 1062972116733624328) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919390896) (lf 7674584201973245181964) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10268876933) (lf 1080971125435793466) (lf 10268876933) (lf 10268876933)) (node (lf 9224227823600260169882) (lf 9150666011339979096094) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056395) (lf 122608298491966) (lf 2056395) (lf 2056395)) (node (lf 1144052310303654074) (lf 9002893894868871446548) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 105014166282383) (lf 131951059927056) (lf 105014166282383) (lf 105014166282383)) (node (lf 843847) (lf 9371765739143089799212) (lf 843847) (lf 843847)) (node (lf 7047258149) (lf 1071972721737187378) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 16375873652) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 8560172045895129923620) (lf 1204357)) (node (lf 1008911880453079184) (lf 819738698689249304) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5302231115) (lf 116560715481146) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 1044949469739343952) (lf 7449927719) (lf 7449927719))) (node (node (lf 1812045835) (lf 3244397) (lf 107764890763326) (lf 1812045835)) (node (lf 59926672416781) (lf 1008893184392282140) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412305) (lf 9371873836529263165504) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826572574799) (lf 7231889363602151653384) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44533509398541) (lf 112161125400604) (lf 44533509398541) (lf 44533509398541)) (node (lf 16443023509) (lf 1080987063388209180) (lf 16443023509) (lf 16443023509)) (node (lf 1826967) (lf 1098994316951322636) (lf 1826967) (lf 1826967)) (node (lf 136905641205973) (lf 8707718963693170966540) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573011789929414664) (lf 7600743184681767469072) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216672799) (lf 1144014369366392872) (lf 69823216672799) (lf 69823216672799)) (node (lf 778319) (lf 950363985986175012) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 1062940782262845478) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 8560226090190170095654) (lf 2483134469)) (node (lf 11611185285) (lf 8855148807692109463576) (lf 11611185285) (lf 11611185285)) (node (lf 100344827939109294114947140) (lf 139651667968076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121032745) (lf 1099008065611399276) (lf 8121032745) (lf 8121032745))) (node (node (lf 42334217707533) (lf 3449251) (lf 8781713142954398154832) (lf 42334217707533)) (node (lf 1062946280693907620) (lf 819749693805658140) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085573265) (lf 9150593983432754987092) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946281) (lf 8707800026287440527368) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 97316510998665) (lf 13087752250) (lf 97316510998665) (lf 97316510998665)) (node (lf 1581239) (lf 102265185058846) (lf 1581239) (lf 1581239)) (node (lf 15101272277) (lf 1044957718626762766) (lf 15101272277) (lf 15101272277)) (node (lf 16577880247) (lf 792721504877281294) (lf 16577880247) (lf 16577880247))) (node (node (lf 14563877001) (lf 1143993478645252112) (lf 14563877001) (lf 14563877001)) (node (lf 1144019321196298398) (lf 927853678659469352) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1013431976714764496) (lf 1004417077253636134) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375377) (lf 1071953479075741744) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1105927) (lf 3490127) (lf 8560226092389193351210) (lf 1105927)) (node (lf 57727112241161) (lf 131951596797976) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886822541) (lf 8264979114614571089974) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846266603) (lf 720657313366704136) (lf 16846266603) (lf 16846266603))) (node (node (lf 7527046280383705464964) (lf 3539327) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 927841584031383580) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 1004396184519131144) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 81373255860236) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013707411) (lf 954870335600754742) (lf 12013707411) (lf 12013707411)) (node (lf 8254873651) (lf 7527136360068471586846) (lf 8254873651) (lf 8254873651)) (node (lf 104576584825608356753915930) (lf 1071972719723921428) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712016089) (lf 9003056021156922195982) (lf 16712016089) (lf 16712016089))) (node (node (lf 1946329101) (lf 1116971880478474256) (lf 1946329101) (lf 1946329101)) (node (lf 6778691653) (lf 102266124582956) (lf 6778691653) (lf 6778691653)) (node (lf 1925351) (lf 14966669354) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 13154648132) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3318163) (lf 8560226095687728234544) (lf 1122313)) (node (lf 8633913990596238000266) (lf 7822284261949826400280) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532717199) (lf 7822284280641524072506) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016382146554406048989228) (lf 10738532360) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113810124955783) (lf 878307490654584856) (lf 113810124955783) (lf 113810124955783)) (node (lf 16308953267) (lf 1116998268757737500) (lf 16308953267) (lf 16308953267)) (node (lf 729111) (lf 14966390792) (lf 729111) (lf 729111)) (node (lf 7986896947) (lf 8560036924712169029644) (lf 7986896947) (lf 7986896947))) (node (node (lf 954846693886673028) (lf 954868685058244672) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 483373) (lf 12482723880) (lf 483373) (lf 483373)) (node (lf 1810525) (lf 127558315409512) (lf 1810525) (lf 1810525)) (node (lf 893021) (lf 130851816718356) (lf 893021) (lf 893021))) (node (node (lf 8191210140627843104910) (lf 7084387473004291375120) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503777927) (lf 8855392013067104190508) (lf 15503777927) (lf 15503777927)) (node (lf 7852564517) (lf 1004417078864248894) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 8560036937906308562980) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3326259) (lf 114360215797796) (lf 1204359)) (node (lf 319523) (lf 927825091356753944) (lf 319523) (lf 319523)) (node (lf 15772262603) (lf 139650460008506) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 1098994321514725456) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403029131) (lf 3285391) (lf 129755123646526) (lf 10403029131)) (node (lf 7315234829) (lf 327708) (lf 7315234829) (lf 7315234829)) (node (lf 5436448785) (lf 9371900858127027437632) (lf 5436448785) (lf 5436448785)) (node (lf 132507192090831) (lf 8560081958509419560968) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10035389090457605750792) (lf 139651063988252) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11437512784544503578646) (lf 819741997224230942) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002143725928598) (lf 950340894765252622) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1117027414004498644) (lf 107761535320076) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1261056275853246472) (lf 9150269686876188377104) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 106115691372703) (lf 954865381221548072) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827023) (lf 1044951123033391140) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 792727003643379754) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3424585) (lf 130853024677926) (lf 4630814725)) (node (lf 10847144912192706764834) (lf 954846689523728408) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 100344827939109294114897932) (lf 139651802185806) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117024664621465828) (lf 1099009165123027054) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 81000834017453136398098442) (lf 3187075) (lf 129757942218856) (lf 81000834017453136398098442)) (node (lf 1450033) (lf 12214255644) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 9372062998708729348180) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856913457) (lf 9003056017858387312648) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114910844559501) (lf 13087801408) (lf 114910844559501) (lf 114910844559501)) (node (lf 16711688375) (lf 116558836432926) (lf 16711688375) (lf 16711688375)) (node (lf 15101272217) (lf 14966439950) (lf 15101272217) (lf 15101272217)) (node (lf 9372063017957968363702) (lf 10738581518) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3959660571) (lf 8264852992934283558928) (lf 3959660571) (lf 3959660571)) (node (lf 12953575601) (lf 1008919572671741992) (lf 12953575601) (lf 12953575601)) (node (lf 1013431976446263456) (lf 1062972118746890278) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522833) (lf 1044932980823097394) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764852231) (lf 3473749) (lf 8781695107665167712298) (lf 4764852231)) (node (lf 57727649128457) (lf 7084369463003828371480) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707800064226900869260) (lf 7600923349557583544374) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 8781316786604770230280) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 837759150552727568) (lf 1171471) (lf 1171471)) (node (lf 105564995944592) (lf 864793387331960860) (lf 105564995944592) (lf 105564995944592)) (node (lf 102762974726248130400632852) (lf 950363984107126792) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507191877809) (lf 792721504743063564) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46730922074131) (lf 1116999922186387510) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001528610987) (lf 9150449838557864919070) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056413) (lf 116009483894820) (lf 2056413) (lf 2056413)) (node (lf 1007723) (lf 792721505279934484) (lf 1007723) (lf 1007723))) (node (node (lf 10551960982613777399830) (lf 9150359758868735950864) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377182341) (lf 116559775957036) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990891) (lf 1062965522348212272) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 13959954512) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2751602697) (lf 3473761) (lf 8707908134668730171440) (lf 2751602697)) (node (lf 3288703019) (lf 8265096191712208519192) (lf 3288703019) (lf 3288703019)) (node (lf 8781650092566125297806) (lf 7822347331036307374138) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823949) (lf 7231862342004387381256) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 927828394321764490) (lf 1144021517937393688) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 133603213631667) (lf 1008918473160097820) (lf 133603213631667) (lf 133603213631667)) (node (lf 581655) (lf 116009215295500) (lf 581655) (lf 581655)) (node (lf 16577880243) (lf 7674611223571009454092) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691241495) (lf 927853686511222860) (lf 3691241495) (lf 3691241495)) (node (lf 368669) (lf 14227767336) (lf 368669) (lf 368669)) (node (lf 6510321693) (lf 134151156957267) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902398014) (lf 792723705108496420) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 106113677910169) (lf 8855274904083629555728) (lf 106113677910169) (lf 106113677910169)) (node (lf 4765294601) (lf 102266795671606) (lf 4765294601) (lf 4765294601)) (node (lf 15638241477) (lf 14161526846) (lf 15638241477) (lf 15638241477)) (node (lf 3162411) (lf 7674611236765148987428) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 7231916400593078714404) (lf 90117)) (node (lf 106113677861009) (lf 9371810759746200797200) (lf 106113677861009) (lf 106113677861009)) (node (lf 7047094281) (lf 123157516910646) (lf 7047094281) (lf 7047094281)) (node (lf 16443547845) (lf 1062972120760156228) (lf 16443547845) (lf 16443547845))) (node (node (lf 684626317392527492) (lf 3228003) (lf 129754184122416) (lf 684626317392527492)) (node (lf 3020251149) (lf 774706000279355420) (lf 3020251149) (lf 3020251149)) (node (lf 53331750412365) (lf 7600977398250670227520) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994218402152620) (lf 6272640657369000624136) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 26939175854093) (lf 1597468) (lf 26939175854093) (lf 26939175854093)) (node (lf 2007219) (lf 1008919572671741980) (lf 2007219) (lf 2007219)) (node (lf 1777863) (lf 950357387305697292) (lf 1777863) (lf 1777863)) (node (lf 7852679253) (lf 7231916387398939181068) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671546515) (lf 1144030866671910996) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956091) (lf 837769590141796392) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241755165) (lf 1826976) (lf 6241755165) (lf 6241755165)) (node (lf 140204310388927) (lf 1062939682751217700) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597587) (lf 3277117) (lf 129753378816036) (lf 1597587)) (node (lf 1400995) (lf 1143997876691763224) (lf 1400995) (lf 1400995)) (node (lf 1679437) (lf 131954281152576) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 1062977070374420584) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3457393) (lf 114362363281476) (lf 13624270987)) (node (lf 130303739125925) (lf 113254932480028) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223377) (lf 8265069198701746569292) (lf 6510223377) (lf 6510223377)) (node (lf 140203773452495) (lf 7674701293364533772296) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88520417992841) (lf 102265520603176) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819292327) (lf 954849988058611742) (lf 12819292327) (lf 12819292327)) (node (lf 5973385241) (lf 1004393985898496014) (lf 5973385241) (lf 5973385241)) (node (lf 8121147447) (lf 8707908114877520871436) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893321) (lf 819734300642738192) (lf 10268893321) (lf 10268893321)) (node (lf 140200551866527) (lf 918839882200645672) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738600517712) (lf 14161313828) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 11409817642) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 8707655929791062081578) (lf 10000375941)) (node (lf 1035927981061849222) (lf 94568200896536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301381) (lf 131956428636256) (lf 121510062301381) (lf 121510062301381)) (node (lf 136355549880548) (lf 6493884492663606050824) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 112711552835723) (lf 3506557) (lf 134156391448686) (lf 112711552835723)) (node (lf 62126769446953) (lf 14227767324) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898670224) (lf 87970057707528) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129454063665) (lf 720654015100207116) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6493974569610265067656) (lf 14228676692) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16711688345) (lf 6863008537417445982238) (lf 16711688345) (lf 16711688345)) (node (lf 761883) (lf 950357387842568212) (lf 761883) (lf 761883)) (node (lf 13872496543863466164312) (lf 7674638246268285353998) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671579275) (lf 819734300642836496) (lf 10671579275) (lf 10671579275)) (node (lf 565315) (lf 1117009263874179112) (lf 565315) (lf 565315)) (node (lf 942187) (lf 1004399485335765034) (lf 942187) (lf 942187)) (node (lf 3375385) (lf 1062953976402378814) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 7674701315354766327856) (lf 13355786375)) (node (lf 10994736873683535806474) (lf 7822257240352062128152) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 61028331806735) (lf 9371810780636921724982) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 792721504474628104) (lf 1941613) (lf 1941613))) (node (node (lf 9961593089371192508422) (lf 1080971122617221136) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466419) (lf 1116994970222805020) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 1044951121154342920) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919587536) (lf 6272631652368769122316) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10182981046450943836164) (lf 1008908577555300387) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1126004372998078618) (lf 9150539910550412492830) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728715) (lf 116010423418930) (lf 1728715) (lf 1728715)) (node (lf 17114816699) (lf 8560081965106489327636) (lf 17114816699) (lf 17114816699))) (node (node (lf 105014166282395) (lf 113259361976336) (lf 105014166282395) (lf 105014166282395)) (node (lf 8412670172895966150788) (lf 6863008545114027376684) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 1004410480989077554) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 1071986464424575084) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260721) (lf 96768029491236) (lf 77978150488493595035746308)) (node (lf 864779649745617040) (lf 711652306021744664) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12101532535098593296392) (lf 105565599039546) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1892455) (lf 14966882372) (lf 1892455) (lf 1892455))) (node (node (lf 83572548509828) (lf 3342697) (lf 127555295051826) (lf 83572548509828)) (node (lf 26941055082509) (lf 864777994168942620) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965263) (lf 9371864829330008408128) (lf 7583965263) (lf 7583965263)) (node (lf 1957999) (lf 8781397851398063046664) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398543) (lf 107214866432028) (lf 44533509398543) (lf 44533509398543)) (node (lf 1351829) (lf 1080980466318344220) (lf 1351829) (lf 1351829)) (node (lf 2023635) (lf 1044957718492545036) (lf 2023635) (lf 2023635)) (node (lf 136905641320661) (lf 9002803818478277361676) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 6715326495144419672198) (lf 6862873421732043227152) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576148511) (lf 954863182198259752) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832804045) (lf 950356289404665892) (lf 14832804045) (lf 14832804045)) (node (lf 1148553160883421374) (lf 792724804620124198) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 8560081975002093977638) (lf 1409359877)) (node (lf 10773348923201055662114) (lf 7084261376612771282968) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 44535388872717) (lf 123158993305676) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121098345) (lf 15571083368) (lf 8121098345) (lf 8121098345))) (node (node (lf 1155085) (lf 3375481) (lf 8707908152260916215888) (lf 1155085)) (node (lf 130304007577741) (lf 136347495235612) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178595533) (lf 9150539936938691559502) (lf 132505178595533) (lf 132505178595533)) (node (lf 1144046262788341966) (lf 8707745983091911983112) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 114909770817679) (lf 13087637548) (lf 114909770817679) (lf 114909770817679)) (node (lf 105015642841255) (lf 1144001175226744862) (lf 105015642841255) (lf 105015642841255)) (node (lf 991321) (lf 1004407180038225934) (lf 991321) (lf 991321)) (node (lf 16712130791) (lf 129751768203276) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780617) (lf 954842291477118992) (lf 10805780617) (lf 10805780617)) (node (lf 9371810785588751548574) (lf 1080969471201902632) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123709890961569) (lf 950363986120392742) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293453) (lf 936845490254381104) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221666949) (lf 3408207) (lf 104465013653546) (lf 13221666949)) (node (lf 57727112241189) (lf 113259898847256) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323533) (lf 139654083887216) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742763) (lf 720654014831771656) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552835717) (lf 3441023) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124835161333661736) (lf 17046683676) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1728707) (lf 1004392885984198664) (lf 1728707) (lf 1728707)) (node (lf 13577312605488242360368) (lf 78074720927756) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7674638256168252850312) (lf 17047249022) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341803) (lf 9371765731446508404766) (lf 4228341803) (lf 4228341803)) (node (lf 1007691) (lf 1044951121959649300) (lf 1007691) (lf 1007691)) (node (lf 16712130793) (lf 107761669537806) (lf 16712130793) (lf 16712130793))) (node (node (lf 837756402512576650) (lf 927820693310341136) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1663171) (lf 1117024657037197352) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1071979318270083114) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 1044942876427747396) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 8560172052492199690288) (lf 11208417415)) (node (lf 837764100167843978) (lf 9371783742546483036184) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100949364644900102929432590) (lf 9371900852629469298742) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194605) (lf 1044923083607834632) (lf 7584194605) (lf 7584194605))) (node (node (lf 113809185431687) (lf 878301993096364056) (lf 113809185431687) (lf 113809185431687)) (node (lf 11289920815357025861650) (lf 954868679756480540) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9003002017000365523092) (lf 1071979315988381704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367650955440) (lf 8560027917512914272268) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 117108257235077) (lf 918839888039215168) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362559517) (lf 9372062969021915398174) (lf 4362559517) (lf 4362559517)) (node (lf 1663131) (lf 116011631378500) (lf 1663131) (lf 1663131)) (node (lf 1007733) (lf 107762072190996) (lf 1007733) (lf 1007733))) (node (node (lf 105014032031887) (lf 136349106503696) (lf 105014032031887) (lf 105014032031887)) (node (lf 581639) (lf 8855274919476792344620) (lf 581639) (lf 581639)) (node (lf 7315693637) (lf 1098994319501459506) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 6272640672762163413028) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3227955) (lf 8560226089090658467876) (lf 1335429)) (node (lf 8265006124671624741008) (lf 837753097467166744) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7181279307) (lf 123157785346106) (lf 7181279307) (lf 7181279307)) (node (lf 6912794663) (lf 1062965524495695952) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885787659) (lf 3309933) (lf 8560226103384309628990) (lf 2885787659)) (node (lf 3020201997) (lf 1080950779503951900) (lf 3020201997) (lf 3020201997)) (node (lf 62127843434513) (lf 8265096213702441074752) (lf 62127843434513) (lf 62127843434513)) (node (lf 13503584177088541573222) (lf 8560054936911655288840) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 44533509398537) (lf 116561319460892) (lf 44533509398537) (lf 44533509398537)) (node (lf 134152365310100) (lf 1117024657037197340) (lf 134152365310100) (lf 134152365310100)) (node (lf 2023623) (lf 1099000914021089292) (lf 2023623) (lf 2023623)) (node (lf 16712114405) (lf 104463000387596) (lf 16712114405) (lf 16712114405))) (node (node (lf 1261056275853262868) (lf 7822104113566684741648) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115691405495) (lf 864793387331960872) (lf 106115691405495) (lf 106115691405495)) (node (lf 1040479) (lf 1004407181514620964) (lf 1040479) (lf 1040479)) (node (lf 3227907) (lf 1071947981517602854) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 8781695105466144456742) (lf 4630618117)) (node (lf 15369347237) (lf 10200875032) (lf 15369347237) (lf 15369347237)) (node (lf 100344237589254090412032012) (lf 116562057658446) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751488355205487820840) (lf 1099008066416705644) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 42334217805837) (lf 3473785) (lf 129756331606096) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 918828887084204060) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178595473) (lf 9371954912317672259668) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946257) (lf 114358336749576) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114908697043081) (lf 12885426211) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499289) (lf 105563719991326) (lf 1499289) (lf 1499289)) (node (lf 16711885013) (lf 1071979316391034894) (lf 16711885013) (lf 16711885013)) (node (lf 17114783975) (lf 801728704132038670) (lf 17114783975) (lf 17114783975))) (node (node (lf 7969714099905612644488) (lf 711647908646338576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581121) (lf 1008918473160097832) (lf 1581121) (lf 1581121)) (node (lf 8302034753247350751392) (lf 1044951123167608870) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3440913) (lf 1098975076840013872) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1006706695) (lf 3375445) (lf 8707800044979138199594) (lf 1006706695)) (node (lf 26940786647049) (lf 136349643374616) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306960629901) (lf 9150422830154240180278) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726091) (lf 6051198663690790535176) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891648401546) (lf 878285499884830736) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 132504104607917) (lf 954863182198259740) (lf 132504104607917) (lf 132504104607917)) (node (lf 64327135043605) (lf 950356287525617672) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107185) (lf 738678309214519308) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7748434236364146507923) (lf 1008913531129298998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 7600923336363444011038) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827037) (lf 1098994317488193556) (lf 1827037) (lf 1827037)) (node (lf 1121531563521933528) (lf 127552879132686) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10478164980977407000588) (lf 1143993478645350416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377247941) (lf 105564659515436) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 1004400585250062384) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 1044949473497514064) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2751537157) (lf 3375457) (lf 8707800048277673082928) (lf 2751537157)) (node (lf 1053944578863022218) (lf 9371810764144247308312) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532684431) (lf 8265006138411358617658) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873101) (lf 6125057697579801018376) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 711647915559436422) (lf 918841536568459288) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12550824083) (lf 1144019866924613660) (lf 12550824083) (lf 12550824083)) (node (lf 974931) (lf 1004380791624548364) (lf 974931) (lf 974931)) (node (lf 16577896691) (lf 91268860657676) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 954870336271843392) (lf 1237015) (lf 1237015)) (node (lf 483357) (lf 12885426216) (lf 483357) (lf 483357)) (node (lf 6510321749) (lf 129756533358700) (lf 6510321749) (lf 6510321749)) (node (lf 1711434936395595868) (lf 134150351650836) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 8191210140627843072142) (lf 7600896307069098344464) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1035941177349128326) (lf 9150539918246993887276) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6778560549) (lf 1044951124778221630) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 8781397866791225835556) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 8707908128071660404772) (lf 1597575)) (node (lf 352291) (lf 954846689523630104) (lf 352291) (lf 352291)) (node (lf 13758980235) (lf 112163071557696) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 13959323728) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 3342703) (lf 130854635290686) (lf 11476770955)) (node (lf 97318390292645) (lf 100059182333980) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 8855446067257749012544) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 8707655911099364409352) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10035389090457605734408) (lf 13087522846) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11437512780695877238806) (lf 837756396002148382) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777753) (lf 122606285078542) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 8560226075896518934540) (lf 2023543) (lf 2023543))) (node (node (lf 88520954929301) (lf 9371630615761105649680) (lf 88520954929301) (lf 88520954929301)) (node (lf 140200686117047) (lf 1008908577555300392) (lf 140200686117047) (lf 140200686117047)) (node (lf 2089183) (lf 1044957720103157796) (lf 2089183) (lf 2089183)) (node (lf 3293443) (lf 801734202898137130) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 134151559610406) (lf 9463472261)) (node (lf 10847144904496058220550) (lf 1008889885857480728) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082885) (lf 123159530176596) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117024664621465828) (lf 15973736558) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 81000834017453136196747268) (lf 3219847) (lf 130857453863016) (lf 81000834017453136196747268)) (node (lf 26941055115281) (lf 12482723868) (lf 26941055115281) (lf 26941055115281)) (node (lf 132506252353681) (lf 1004379691844468744) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856716849) (lf 127552476479496) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 97317584773257) (lf 13691805772) (lf 97317584773257) (lf 97317584773257)) (node (lf 16711606425) (lf 123155906297886) (lf 16711606425) (lf 16711606425)) (node (lf 16711884953) (lf 116009215361044) (lf 16711884953) (lf 16711884953)) (node (lf 2039929) (lf 8560027918612425900046) (lf 2039929) (lf 2039929))) (node (node (lf 2080595987) (lf 8855148803294062952464) (lf 2080595987) (lf 2080595987)) (node (lf 12953575585) (lf 1117005965339246632) (lf 12953575585) (lf 12953575585)) (node (lf 843877) (lf 1071979318001647654) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 1062947379332612146) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4765048839) (lf 3490133) (lf 127554758180906) (lf 4765048839)) (node (lf 10920940892388331913224) (lf 7822239225953552613400) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 8707854109071898132620) (lf 7822284278442500816950) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943787) (lf 81372987424776) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789811215) (lf 837748700024881168) (lf 43432789811215) (lf 43432789811215)) (node (lf 131954281685164) (lf 918836583665713180) (lf 131954281685164) (lf 131954281685164)) (node (lf 134704738771141) (lf 1004407179635572744) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057856721) (lf 936836692819181580) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15944596496389) (lf 1144021519950659638) (lf 15944596496389) (lf 15944596496389)) (node (lf 102816351084699) (lf 9371810767442782191646) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810587) (lf 122606553661476) (lf 1810587) (lf 1810587)) (node (lf 1007675) (lf 1044923084413141012) (lf 1007675) (lf 1007675))) (node (node (lf 10551960982613777399822) (lf 100065222246416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026937276964839618) (lf 123156845821996) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925315) (lf 1062972119417978928) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 1062977066146562152) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2751668233) (lf 3490145) (lf 8781695110963702595632) (lf 2751668233)) (node (lf 26941055131661) (lf 8855392002071987912728) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125265038) (lf 9150539925943575281722) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823917) (lf 8560027915313891016712) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927828394321764486) (lf 2684641308) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 133603213598867) (lf 1080976068271767580) (lf 133603213598867) (lf 133603213598867)) (node (lf 974871) (lf 122606285062156) (lf 974871) (lf 974871)) (node (lf 16846315699) (lf 8560054939110678544396) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893331) (lf 954875284275494988) (lf 10268893331) (lf 10268893331)) (node (lf 1423172670513840156) (lf 15033172008) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 6241820749) (lf 134155385176180) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544365527102) (lf 801730904363253796) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 123705863954585) (lf 9150422809263519252496) (lf 123705863954585) (lf 123705863954585)) (node (lf 7047012361) (lf 105565330604086) (lf 7047012361) (lf 7047012361)) (node (lf 15638241445) (lf 14966833214) (lf 15638241445) (lf 15638241445)) (node (lf 3195179) (lf 8560054952304818077732) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 7674638258362913259556) (lf 155653)) (node (lf 123705863905425) (lf 9371873810140984098832) (lf 123705863905425) (lf 123705863905425)) (node (lf 12101532535098593296452) (lf 131953610063926) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16443547813) (lf 1098994320709419076) (lf 16443547813) (lf 16443547813))) (node (node (lf 79174032212100) (lf 3309923) (lf 130853695766576) (lf 79174032212100)) (node (lf 7315234859) (lf 10603446300) (lf 7315234859) (lf 7315234859)) (node (lf 62127843434573) (lf 7822338327135587500096) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080994218401956012) (lf 6494001586253917896712) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 44531361898509) (lf 100066497314844) (lf 44531361898509) (lf 44531361898509)) (node (lf 12013838485) (lf 1080977167783411740) (lf 12013838485) (lf 12013838485)) (node (lf 2023641) (lf 1004407179904008204) (lf 2023641) (lf 2023641)) (node (lf 8121131109) (lf 7674638245168773726220) (lf 8121131109) (lf 8121131109))) (node (node (lf 12282159251) (lf 1144037463741677664) (lf 12282159251) (lf 12282159251)) (node (lf 35738356211743) (lf 864791188308672552) (lf 35738356211743) (lf 35738356211743)) (node (lf 761885) (lf 950350791846445092) (lf 761885) (lf 761885)) (node (lf 1148555360443678942) (lf 1071946882005975076) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7158066364012550996100) (lf 3309885) (lf 130852890460196) (lf 7158066364012550996100)) (node (lf 1466531) (lf 711652306692849688) (lf 1466531) (lf 1466531)) (node (lf 59928551710789) (lf 136352327729216) (lf 59928551710789) (lf 59928551710789)) (node (lf 15503777959) (lf 1071984268823871592) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3482023) (lf 8707908145663846449220) (lf 11476885643)) (node (lf 130303739125901) (lf 116553870016540) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583965201) (lf 8855365009061525962828) (lf 7583965201) (lf 7583965201)) (node (lf 1144046262788374758) (lf 8560145008904202862600) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 97316511015049) (lf 107214866432040) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819292311) (lf 1008893184392364062) (lf 12819292311) (lf 12819292311)) (node (lf 794713) (lf 1004399483456716814) (lf 794713) (lf 794713)) (node (lf 8523800631) (lf 8781695091172493295628) (lf 8523800631) (lf 8523800631))) (node (node (lf 88520954912905) (lf 837748699420655632) (lf 88520954912905) (lf 88520954912905)) (node (lf 140200551833759) (lf 927847081589604392) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348696) (lf 14966620196) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178765) (lf 801737501433020464) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3440973) (lf 96768432144426) (lf 11074117765)) (node (lf 1035927981061849222) (lf 100065759117336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 136354475212896) (lf 130306155323589) (lf 130306155323589)) (node (lf 1925227) (lf 7231754255613330292744) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 3359103) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695639569) (lf 15033171996) (lf 62125695639569) (lf 62125695639569)) (node (lf 1080987069898653840) (lf 116009215262728) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 13577312605488510992464) (lf 6493893502061884063756) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7674566190327676371080) (lf 15033983072) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 136352328237208) (lf 7084369466302363254814) (lf 136352328237208) (lf 136352328237208)) (node (lf 680011) (lf 950363984912433172) (lf 680011) (lf 680011)) (node (lf 1693419988264484952) (lf 8560081961807954444302) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12550660251) (lf 837748699420753936) (lf 12550660251) (lf 12550660251)) (node (lf 581699) (lf 1144030862041055272) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1004410480452206634) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408153) (lf 1098982773421408318) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134610055) (lf 3473751) (lf 8560145030894435418160) (lf 10134610055)) (node (lf 90068884532266470469812234) (lf 8264979098121896673304) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465414) (lf 7822347328837284118582) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194667) (lf 801728703729385480) (lf 7584194667) (lf 7584194667))) (node (node (lf 87420906365067) (lf 1144021517400522768) (lf 87420906365067) (lf 87420906365067)) (node (lf 11289668611578869858322) (lf 1144016568389681180) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8117540287063797563540) (lf 1044957718224109576) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587504) (lf 6493992581253686394892) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10268876947) (lf 1008913531397734458) (lf 10268876947) (lf 10268876947)) (node (lf 1126004372998013082) (lf 9371900839435329765406) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056403) (lf 122607493185586) (lf 2056403) (lf 2056403)) (node (lf 16846315707) (lf 8707655917696434176020) (lf 16846315707) (lf 16846315707))) (node (node (lf 88521357582479) (lf 116557896908816) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630279) (lf 7822239236948668891180) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1044951123972915250) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 15839002732) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 8707718976887310499876) (lf 1106053)) (node (lf 1008894837821472912) (lf 83565568294936) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12101532535098593280008) (lf 112162668904506) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 7449944167) (lf 1044949469739245648) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 3178861) (lf 7674728344649111994430) (lf 1138699)) (node (lf 3288702989) (lf 918821190502694940) (lf 3288702989) (lf 3288702989)) (node (lf 5436465169) (lf 7822347334334842257472) (lf 5436465169) (lf 5436465169)) (node (lf 69826572574827) (lf 91268592222216) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 26939175837705) (lf 105564055535644) (lf 26939175837705) (lf 26939175837705)) (node (lf 2007205) (lf 1117009263874179100) (lf 2007205) (lf 2007205)) (node (lf 1728663) (lf 1062965519932293132) (lf 1728663) (lf 1728663)) (node (lf 16712114419) (lf 96766418878476) (lf 16712114419) (lf 16712114419))) (node (node (lf 1253401) (lf 7084234350616960499728) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 1008906378532012072) (lf 69823216705591) (lf 69823216705591)) (node (lf 123160135106764) (lf 1004399484933111844) (lf 123160135106764) (lf 123160135106764)) (node (lf 9408965512754617893054) (lf 801732003874881574) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 96768163708966) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 7822131139562495524888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928820162573) (lf 131955086458956) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528037642281) (lf 1071986467847127148) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 24740957921293) (lf 3408249) (lf 8781695128555888640080) (lf 24740957921293)) (node (lf 130303739076749) (lf 139646432772124) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858316945) (lf 9371900865823608832078) (lf 114912858316945) (lf 114912858316945)) (node (lf 1144045712696983758) (lf 107761266884616) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114910844559503) (lf 13087719478) (lf 114910844559503) (lf 114910844559503)) (node (lf 135802505322663) (lf 94568603549726) (lf 135802505322663) (lf 135802505322663)) (node (lf 729113) (lf 1004410478573158414) (lf 729113) (lf 729113)) (node (lf 16712130743) (lf 130851279847436) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307817394313) (lf 1080943082922541072) (lf 119307817394313) (lf 119307817394313)) (node (lf 1144019871287689374) (lf 1116998268757737512) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 123709890896033) (lf 950367284655325222) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162383) (lf 1044931881311469616) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3440975) (lf 8560172049193664806954) (lf 13221798021)) (node (lf 26940786663433) (lf 116558433779736) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306960629957) (lf 139654620758136) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960491) (lf 6493893499862860808200) (lf 7449960491) (lf 7449960491))) (node (node (lf 774698310208405636) (lf 3473791) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11216124826914660876304) (lf 837769590141796380) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1990867) (lf 950350789967396872) (lf 1990867) (lf 1990867)) (node (lf 13577312604388730732592) (lf 6493920523659648335884) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7674638256168252833928) (lf 837769597188259894) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959840811) (lf 7084387480700872769566) (lf 3959840811) (lf 3959840811)) (node (lf 614427) (lf 1062965520469164052) (lf 614427) (lf 614427)) (node (lf 16712114409) (lf 114358739402766) (lf 16712114409) (lf 16712114409))) (node (node (lf 1946378261) (lf 954842291477217296) (lf 1946378261) (lf 1946378261)) (node (lf 1613893) (lf 1144050653250650152) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1099000916034355242) (lf 1876163) (lf 1876163)) (node (lf 3522841) (lf 1062957274937262148) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13356032135) (lf 3440987) (lf 8707746005082144538672) (lf 13356032135)) (node (lf 1053944578930204834) (lf 7527136356769936703512) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 131405666967695) (lf 7527136375461634375738) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722466349) (lf 1062937482117349384) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113810124972175) (lf 878304192119652376) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550856883) (lf 1008911876090232860) (lf 12550856883) (lf 12550856883)) (node (lf 729159) (lf 1098994316682887176) (lf 729159) (lf 729159)) (node (lf 1085497268139327664) (lf 8707601870102859120652) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14295441557) (lf 918841539252813888) (lf 14295441557) (lf 14295441557)) (node (lf 532539) (lf 11543085096) (lf 532539) (lf 532539)) (node (lf 2056347) (lf 122609506451536) (lf 2056347) (lf 2056347)) (node (lf 958573) (lf 9003056024455457079316) (lf 958573) (lf 958573))) (node (node (lf 8191075032088930599054) (lf 139647641436176) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503843527) (lf 8265060173910305767468) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 14161428530) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 6494001601647080685604) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 8707800041680603316260) (lf 1597573)) (node (lf 1008911880453030032) (lf 864774695634042904) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5167996939) (lf 131953878499386) (lf 5167996939) (lf 5167996939)) (node (lf 16040927463) (lf 1062972121565462608) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885804043) (lf 3342701) (lf 114361960628286) (lf 2885804043)) (node (lf 7315234853) (lf 1116979577059786780) (lf 7315234853) (lf 7315234853)) (node (lf 6510223437) (lf 8855392024062220468288) (lf 6510223437) (lf 6510223437)) (node (lf 13503521126143666995278) (lf 8707628889501600137224) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10035389073414974177288) (lf 131952334995484) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1499191) (lf 1144046255204073500) (lf 1499191) (lf 1499191)) (node (lf 1630359) (lf 14161117196) (lf 1630359) (lf 1630359)) (node (lf 16712114389) (lf 8560172032700990390284) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330573011789929414664) (lf 8264825971336519286800) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691405471) (lf 918836583665713192) (lf 106115691405471) (lf 106115691405471)) (node (lf 778271) (lf 950367284521107492) (lf 778271) (lf 778271)) (node (lf 3252619) (lf 1098969579281874982) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 3375433) (lf 9003056034351061729318) (lf 2483200005)) (node (lf 1026915284114751620) (lf 837753097467265048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827885064449117683724) (lf 131955220676686) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803303) (lf 15839420524) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 130855843250256) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 954857684640038940) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353741) (lf 9150666041026793046100) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946225) (lf 8707908112678497615880) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 97317584773261) (lf 12886237248) (lf 97317584773261) (lf 97317584773261)) (node (lf 2039991) (lf 112160789856286) (lf 2039991) (lf 2039991)) (node (lf 14564368537) (lf 1098994317085540366) (lf 14564368537) (lf 14564368537)) (node (lf 17114783927) (lf 882793497424855054) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 86871082516496) (lf 1269787) (lf 1269787)) (node (lf 4362592305) (lf 1117004865827602472) (lf 4362592305) (lf 4362592305)) (node (lf 1013431976714764448) (lf 1044957720237375526) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457297) (lf 11812470832) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 8781587021274110623786) (lf 2617319431)) (node (lf 57727649128485) (lf 139648178307096) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854109071898132676) (lf 9371783759039157452854) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 6124985639985762959368) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891447050372) (lf 13087408144) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030833297) (lf 1116992771199516700) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762974726248130400632900) (lf 1004399483054063624) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074449) (lf 747685508469276684) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220629) (lf 1080971125167358006) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 7822284265248361283614) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810643) (lf 14161182740) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 738678309751390228) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 94567664025616) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 112161729380396) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 1004417077924724784) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 1062963872007028816) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 8781587024572645507120) (lf 22541666230281)) (node (lf 1417261) (lf 7822347312344609701912) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 9150449853951027707962) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873069) (lf 6272631650169745866760) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7600770206283894702214) (lf 954870333587488792) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16308986035) (lf 927853678659469340) (lf 16308986035) (lf 16308986035)) (node (lf 778263) (lf 950340894631034892) (lf 778263) (lf 778263)) (node (lf 16846332147) (lf 6494019602851450667020) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080579607) (lf 1080969474624847936) (lf 2080579607) (lf 2080579607)) (node (lf 532525) (lf 13690830888) (lf 532525) (lf 532525)) (node (lf 6510321741) (lf 129757338665068) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 747687708834709540) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140077751713934) (lf 7822257235954015617040) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5436399685) (lf 9371900847131911159852) (lf 5436399685) (lf 5436399685)) (node (lf 15906709733) (lf 1071972722542493758) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 91270471270436) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 8781695104366632828964) (lf 1204363)) (node (lf 417827) (lf 1008889885857382424) (lf 417827) (lf 417827)) (node (lf 15772278987) (lf 113262583201856) (lf 15772278987) (lf 15772278987)) (node (lf 16577847527) (lf 14161674320) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 3375473) (lf 8560226106682844512324) (lf 13624254603)) (node (lf 97318390292621) (lf 102258474024988) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395921) (lf 9371954901322555981888) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192058063) (lf 9002803816279254106120) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 79724190736521) (lf 864780749256523806) (lf 79724190736521) (lf 79724190736521)) (node (lf 11437512784544503480342) (lf 864777994169024542) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288981) (lf 950349690858405902) (lf 6510288981) (lf 6510288981)) (node (lf 8121147507) (lf 8707800028486463782924) (lf 8121147507) (lf 8121147507))) (node (node (lf 84122774184073) (lf 711647907975233552) (lf 84122774184073) (lf 84122774184073)) (node (lf 140200686117023) (lf 1080966172666970152) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826975) (lf 1062965521542905892) (lf 1826975) (lf 1826975)) (node (lf 3318163) (lf 882798996190953514) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3490121) (lf 7010555475006696325162) (lf 10000343173)) (node (lf 100066766635142) (lf 1080947480969150488) (lf 100066766635142) (lf 100066766635142)) (node (lf 114912724082829) (lf 131955623329876) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957033582820) (lf 16376389748) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 81000834017453136398098436) (lf 3391869) (lf 134155988795496) (lf 81000834017453136398098436)) (node (lf 62125695672361) (lf 12885426204) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069898670284) (lf 950337595827666952) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129722695761) (lf 129751499767816) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114909770817673) (lf 13826023502) (lf 114909770817673) (lf 114909770817673)) (node (lf 1581209) (lf 131951999451166) (lf 1581209) (lf 1581209)) (node (lf 1117015867454554264) (lf 950349691261059092) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 13872496543863466164312) (lf 7674611224670521081870) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2080595979) (lf 9150296708473952649232) (lf 2080595979) (lf 2080595979)) (node (lf 106115691323553) (lf 1144027563506122792) (lf 106115691323553) (lf 106115691323553)) (node (lf 876645) (lf 1098994318696153126) (lf 876645) (lf 876645)) (node (lf 3227925) (lf 1071954578587369522) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9597689991) (lf 3539285) (lf 129753781469226) (lf 9597689991)) (node (lf 1400875) (lf 7084387477402337886232) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 8265006136212335362102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846250155) (lf 738678308946083848) (lf 16846250155) (lf 16846250155))) (node (node (lf 43432789794827) (lf 864780748316999696) (lf 43432789794827) (lf 43432789794827)) (node (lf 131953275011216) (lf 927843783054671900) (lf 131953275011216) (lf 131953275011216)) (node (lf 119311307415701) (lf 950367282642059272) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057856689) (lf 1044923083876270092) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46731190542357) (lf 864793393975787578) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260109995) (lf 7822347315643144585246) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827019) (lf 122606687879206) (lf 1827019) (lf 1827019)) (node (lf 8523833403) (lf 1098966279941685268) (lf 8523833403) (lf 8523833403))) (node (node (lf 10551960982613777367054) (lf 102264245534736) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 954875284410613892) (lf 131952938975276) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925283) (lf 14161412144) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 1071984265401319528) (lf 3473695) (lf 3473695)))) (node (node (node (lf 84122371432583) (lf 3514795) (lf 127555160834096) (lf 84122371432583)) (node (lf 3020251173) (lf 9150539907251877609496) (lf 3020251173) (lf 3020251173)) (node (lf 8781650092016033906830) (lf 8855446063959214129210) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057627309) (lf 8707601867903835865096) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 927828394254614662) (lf 4496621596) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8929061901273685835922) (lf 1117004865827602460) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038938879508502) (lf 1004392886252634124) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9224480056519836713138) (lf 8707628891700623392780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671562903) (lf 1144026468625399884) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 16107044904) (lf 1564735) (lf 1564735)) (node (lf 761941) (lf 1310803) (lf 761941) (lf 761941)) (node (lf 14093884494345342271550) (lf 855774099891798052) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 106113677910161) (lf 7527136352371890192400) (lf 106113677910161) (lf 106113677910161)) (node (lf 7047094341) (lf 112162400469046) (lf 7047094341) (lf 7047094341)) (node (lf 16443613413) (lf 950373883738456132) (lf 16443613413) (lf 16443613413)) (node (lf 3244331) (lf 8707628904894762926116) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90119) (lf 3211569) (lf 8560081973902582349860) (lf 90119)) (node (lf 123708011454617) (lf 8855446040869469945872) (lf 123708011454617) (lf 123708011454617)) (node (lf 12101460473105837752328) (lf 136351656640566) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 15369543845) (lf 1099000917779185732) (lf 15369543845) (lf 15369543845))) (node (node (lf 83572078723204) (lf 3342691) (lf 134152230699056) (lf 83572078723204)) (node (lf 59926403964941) (lf 819741997224149020) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523155985) (lf 8265060184905422045248) (lf 44535523155985) (lf 44535523155985)) (node (lf 1067481769849749676) (lf 8560036922513145774088) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 26939175854089) (lf 107214597963804) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443138213) (lf 1117005965339246620) (lf 16443138213) (lf 16443138213)) (node (lf 1777815) (lf 950367282910494732) (lf 1777815) (lf 1777815)) (node (lf 8121131093) (lf 8560081960708442816524) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546503) (lf 684626310076760080) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956087) (lf 918834384642424872) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305045) (lf 1004393987374891044) (lf 15101305045) (lf 15101305045)) (node (lf 1148555360443547838) (lf 11007164452) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1089541) (lf 3350935) (lf 134151425392676) (lf 1089541)) (node (lf 1351717) (lf 86871619387416) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 139650862661696) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 1099005866588143720) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 3506545) (lf 127556503011396) (lf 13624500363)) (node (lf 97318390243469) (lf 123151745089564) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192721) (lf 8855446073854818779212) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080995317913796814) (lf 104462731952136) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 114908697059465) (lf 107215269134376) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282290327) (lf 1080950779504033822) (lf 12282290327) (lf 12282290327)) (node (lf 8120967257) (lf 950357387439915022) (lf 8120967257) (lf 8120967257)) (node (lf 16712130803) (lf 127552744914956) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805780629) (lf 864770297587531792) (lf 10805780629) (lf 10805780629)) (node (lf 864796144299327646) (lf 954868679756480552) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1585320401457348688) (lf 1004399485067329574) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244301) (lf 855780696961564720) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 97867943788586) (lf 13221601413)) (node (lf 26940786663461) (lf 102264782405656) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 139653010145376) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976939) (lf 8559919828922833928200) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787525) (lf 3383707) (lf 112709673787525) (lf 112709673787525)) (node (lf 62126769446929) (lf 16107044892) (lf 62126769446929) (lf 62126769446929)) (node (lf 696403) (lf 87970057805832) (lf 696403) (lf 696403)) (node (lf 13577312605488510992432) (lf 7674485122781442850828) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7674638247921714299016) (lf 16107724912) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1531963) (lf 7822239229252087496734) (lf 1531963) (lf 1531963)) (node (lf 1007699) (lf 950367283447365652) (lf 1007699) (lf 1007699)) (node (lf 1693419988130267224) (lf 96766553096206) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12550627475) (lf 864770297587630096) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 1117015860944044072) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1004417077522071594) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 12751994942) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 8707718983484380266544) (lf 11208351879)) (node (lf 102815948431499) (lf 8855274908481676066840) (lf 102815948431499) (lf 102815948431499)) (node (lf 100948774286038799349235726) (lf 8265096208204882935862) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194661) (lf 882793497022201864) (lf 7584194661) (lf 7584194661))) (node (node (lf 113809185431691) (lf 107212584484888) (lf 113809185431691) (lf 113809185431691)) (node (lf 11289920815357227327522) (lf 918839882200645660) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9003002018649834406036) (lf 1062965519663857672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8892402629997261095088) (lf 7231862344203410636812) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14295408787) (lf 1080966176089964602) (lf 14295408787) (lf 14295408787)) (node (lf 1126002723126591642) (lf 8855446048566051340318) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728667) (lf 116011228725310) (lf 1728667) (lf 1728667)) (node (lf 16846250171) (lf 96766955749396) (lf 16846250171) (lf 16846250171))) (node (node (lf 105014166282391) (lf 123154966773776) (lf 105014166282391) (lf 105014166282391)) (node (lf 647239) (lf 9150404810258172526636) (lf 647239) (lf 647239)) (node (lf 7315726437) (lf 1062965522482430002) (lf 7315726437) (lf 7315726437)) (node (lf 3227941) (lf 15973220462) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 104464611000356) (lf 1138821)) (node (lf 1008911880453079192) (lf 10200776728) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1663051) (lf 113262180548666) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 1044951125986181200) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 3195245) (lf 8560172060188781084734) (lf 1006739467)) (node (lf 7315267629) (lf 954849988058529820) (lf 7315267629) (lf 7315267629)) (node (lf 62128917192783) (lf 8265069192104676802624) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574823) (lf 6494019600652427411464) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 44531361882121) (lf 107215269134364) (lf 44531361882121) (lf 44531361882121)) (node (lf 2007189) (lf 1144030862041055260) (lf 2007189) (lf 2007189)) (node (lf 2023647) (lf 1071979316256817164) (lf 2023647) (lf 2023647)) (node (lf 16443662549) (lf 7674701295563557027852) (lf 16443662549) (lf 16443662549))) (node (node (lf 1261021641035644936) (lf 7526956208386795044880) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823216705567) (lf 1116992771199516712) (lf 69823216705567) (lf 69823216705567)) (node (lf 794719) (lf 950357388916310052) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 1044926383753330726) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 104464745218086) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 8264852997332330070040) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928551661581) (lf 136353133035596) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584161833) (lf 1071986468652433516) (lf 7584161833) (lf 7584161833))) (node (node (lf 42333143965709) (lf 3424633) (lf 127557308317776) (lf 42333143965709)) (node (lf 792728653582860428) (lf 11543085084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353743) (lf 8855446074954330406990) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 8560226073697495678984) (lf 1974385) (lf 1974385))) (node (node (lf 88520417976457) (lf 12483584058) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653868811560468630) (lf 100066161770526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901657) (lf 1004417075643023374) (lf 8120901657) (lf 8120901657)) (node (lf 17114783987) (lf 134149814779916) (lf 17114783987) (lf 17114783987))) (node (node (lf 14563942553) (lf 1116971880478375952) (lf 14563942553) (lf 14563942553)) (node (lf 1144019871287656606) (lf 1144019866924613672) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123709622460577) (lf 1004410480183771174) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293455) (lf 1062946279820984368) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7231862348606289805445) (lf 3457359) (lf 107763548586026) (lf 7231862348606289805445)) (node (lf 57727649128487) (lf 123155503644696) (lf 57727649128487) (lf 57727649128487)) (node (lf 121509793800333) (lf 7084387493895012302902) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960235) (lf 78074452492296) (lf 16040960235) (lf 16040960235))) (node (node (lf 918813498284261508) (lf 3506559) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91882494649641645356941328) (lf 918834384642424860) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1728659) (lf 1004393985495842824) (lf 1728659) (lf 1728659)) (node (lf 132507192107241) (lf 8707529812508821061644) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422724115) (lf 878307492667850806) (lf 3422724115) (lf 3422724115)) (node (lf 3959840795) (lf 9150422816960100646942) (lf 3959840795) (lf 3959840795)) (node (lf 1007643) (lf 1062972117538930708) (lf 1007643) (lf 1007643)) (node (lf 16712114393) (lf 8707908115977032499214) (lf 16712114393) (lf 16712114393))) (node (node (lf 1946378253) (lf 1008885487810969616) (lf 1946378253) (lf 1946378253)) (node (lf 5704884293) (lf 100067101294636) (lf 5704884293) (lf 5704884293)) (node (lf 1876131) (lf 14161362986) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 1098986071956291652) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7305658333200028598407) (lf 3473755) (lf 107763951239216) (lf 7305658333200028598407)) (node (lf 1053936882281627786) (lf 7600923333064909127704) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 113813078204559) (lf 7600923351756606799930) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315497005) (lf 1098966279136378888) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124955787) (lf 864780748853870616) (lf 113810124955787) (lf 113810124955787)) (node (lf 12282388627) (lf 1080969471201902620) (lf 12282388627) (lf 12282388627)) (node (lf 974937) (lf 14161084424) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 90169349013516) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295408773) (lf 927847087293972544) (lf 14295408773) (lf 14295408773)) (node (lf 3959791645) (lf 12214255656) (lf 3959791645) (lf 3959791645)) (node (lf 9224371956932425629850) (lf 127557510103144) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 958557) (lf 127553281785876) (lf 958557) (lf 958557))) (node (node (lf 8191210140627843104918) (lf 7084369458605781860368) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893165191) (lf 7822347323339725979692) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 14966734898) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 7674593222366639472676) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 8781587017975575740452) (lf 1138823)) (node (lf 303139) (lf 918817891967795224) (lf 303139) (lf 303139)) (node (lf 13893214411) (lf 136351925076026) (lf 13893214411) (lf 13893214411)) (node (lf 16577798375) (lf 1071979320820219984) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3162479) (lf 127556100358206) (lf 9597722763)) (node (lf 59926403915789) (lf 1144001175226662940) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965261) (lf 9150539929242110165056) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735787) (lf 7010555456314998652936) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10035389090457605750796) (lf 131954482479132) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 34638307680295) (lf 10603528222) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023575) (lf 14966423564) (lf 2023575) (lf 2023575)) (node (lf 16443547861) (lf 8707745985290935238668) (lf 16443547861) (lf 16443547861))) (node (node (lf 1261056275853262856) (lf 8855121781696298680336) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 140200686117051) (lf 927843783054671912) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843423) (lf 950373881590972452) (lf 1843423) (lf 1843423)) (node (lf 3260675) (lf 11141382182) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3408201) (lf 127554489745446) (lf 4630683653)) (node (lf 10846928731713944436742) (lf 864774695634141208) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 100344827939109294114947084) (lf 136353267253326) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803301) (lf 15839518828) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 8781713156148537688168) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 1080958476085461020) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085556881) (lf 9372026969911710318676) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913489) (lf 8781695088973470040072) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114909770817677) (lf 12885450816) (lf 114909770817677) (lf 114909770817677)) (node (lf 12953510041) (lf 113260301500446) (lf 12953510041) (lf 12953510041)) (node (lf 16711950553) (lf 14161133582) (lf 16711950553) (lf 16711950553)) (node (lf 16577781943) (lf 1044923084010487822) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080612379) (lf 6715326490739862650896) (lf 2080612379) (lf 2080612379)) (node (lf 175926223028272) (lf 1144026463994478632) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714698912) (lf 1062965521677123622) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490065) (lf 855781796473192498) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 8707908131370195288106) (lf 2617368583)) (node (lf 57727112224777) (lf 6863008534118911098904) (lf 57727112224777) (lf 57727112224777)) (node (lf 8117504253868195217548) (lf 7527136373262611120182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846282987) (lf 6493920521460625080328) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891648401540) (lf 837748699420712976) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132504104607889) (lf 1144014369366392860) (lf 132504104607889) (lf 132504104607889)) (node (lf 102762089264516544363790356) (lf 950357387037261832) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074417) (lf 765699906978791436) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15944596496403) (lf 1116992774085738550) (lf 15944596496403) (lf 15944596496403)) (node (lf 105015911211163) (lf 8855301933377975222302) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810635) (lf 14966489108) (lf 1810635) (lf 1810635)) (node (lf 1040507) (lf 747685509006147604) (lf 1040507) (lf 1040507))) (node (node (lf 10551960965571011592206) (lf 6715389541134645952528) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125907840311429) (lf 113261241024556) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892515) (lf 1044957720908464176) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 1098992669026058320) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1677860873) (lf 3440993) (lf 114361021104176) (lf 1677860873)) (node (lf 26941055131685) (lf 9371873814539030609944) (lf 26941055131685) (lf 26941055131685)) (node (lf 8191291231262545068174) (lf 9371810782835944980538) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307900154029) (lf 6493992579054663139336) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 927820697673220230) (lf 1080971123154092056) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 102816619585683) (lf 954875276826345500) (lf 102816619585683) (lf 102816619585683)) (node (lf 974919) (lf 1004384090159480844) (lf 974919) (lf 974919)) (node (lf 16443662515) (lf 7010528436916257636364) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 1144021520621748288) (lf 3691192343) (lf 3691192343)) (node (lf 532509) (lf 13825065000) (lf 532509) (lf 532509)) (node (lf 794717) (lf 130856850292846) (lf 794717) (lf 794717)) (node (lf 14093884496544902529118) (lf 765702107344224292) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88521357598865) (lf 8264979093723850162192) (lf 88521357598865) (lf 88521357598865)) (node (lf 7047012421) (lf 8855446056262632734764) (lf 7047012421) (lf 7047012421)) (node (lf 16443580645) (lf 1071979319612260414) (lf 16443580645) (lf 16443580645)) (node (lf 3424553) (lf 6494019616045590200356) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335435) (lf 3506487) (lf 9003056033251550101540) (lf 1335435)) (node (lf 1351843) (lf 1080947480969052184) (lf 1351843) (lf 1351843)) (node (lf 13893197963) (lf 116561118134336) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 14966980688) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403045515) (lf 3408241) (lf 8707800059272789360708) (lf 10403045515)) (node (lf 130304007577771) (lf 105557411561500) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843418129) (lf 9150666030031676768320) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735759) (lf 96766150443016) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520417992845) (lf 1335336) (lf 88520417992845) (lf 88520417992845)) (node (lf 12819292339) (lf 918821190502776862) (lf 12819292339) (lf 12819292339)) (node (lf 729173) (lf 1004392886386851854) (lf 729173) (lf 729173)) (node (lf 8523817079) (lf 8781587004781436207116) (lf 8523817079) (lf 8523817079))) (node (node (lf 88520954929289) (lf 79167521783824) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911309471) (lf 1116994970222805032) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843297) (lf 1062972118612672548) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 1044928582776586282) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3539273) (lf 7674638261661448142890) (lf 11074084997)) (node (lf 126456052375714) (lf 1116976278524985368) (lf 126456052375714) (lf 126456052375714)) (node (lf 130305886871749) (lf 136353669906516) (lf 130305886871749) (lf 130305886871749)) (node (lf 136355080093924) (lf 5239505895649074839560) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 95117487743115) (lf 3416479) (lf 130857722298476) (lf 95117487743115)) (node (lf 62126769446957) (lf 13690830876) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008921229322190992) (lf 1004380791356112904) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 62129722695729) (lf 130851011411976) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114910844559497) (lf 14227767331) (lf 114910844559497) (lf 114910844559497)) (node (lf 2040001) (lf 136350046027806) (lf 2040001) (lf 2040001)) (node (lf 761931) (lf 950350790772703252) (lf 761931) (lf 761931)) (node (lf 1693419988264583272) (lf 8560054940210190172174) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3959676955) (lf 9371657637358869921808) (lf 3959676955) (lf 3959676955)) (node (lf 12953460897) (lf 1008922871206674472) (lf 12953460897) (lf 12953460897)) (node (lf 942181) (lf 14161330214) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 11946688562) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 134151828045866) (lf 10134560903)) (node (lf 10994520700901422022666) (lf 7527109335172172431384) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8707854109071898083468) (lf 8855301946572114755638) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15772246187) (lf 747685508200841224) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789794823) (lf 878307490117713936) (lf 43432789794823) (lf 43432789794823)) (node (lf 1080969475564863632) (lf 954865381221548060) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 121510330671253) (lf 950373879711924232) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057660081) (lf 1062937482385784844) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46730922074117) (lf 878307492936286266) (lf 46730922074117) (lf 46730922074117)) (node (lf 855786745484361882) (lf 8265096195010743402526) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056415) (lf 116010289201200) (lf 2056415) (lf 2056415)) (node (lf 17114816755) (lf 10738630676) (lf 17114816755) (lf 17114816755))) (node (node (lf 88521357615255) (lf 105562780467216) (lf 88521357615255) (lf 88521357615255)) (node (lf 1026932878448541828) (lf 136350985551916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990851) (lf 14966718512) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 1099005863165591656) (lf 3490079) (lf 3490079)))) (node (node (node (lf 84122371432581) (lf 3539297) (lf 8781713125362212110384) (lf 84122371432581)) (node (lf 24741897609229) (lf 9371900836136794882072) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 9150593969139103825978) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 8781388844198808289288) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1187857) (lf 286748) (lf 1187857) (lf 1187857)) (node (lf 1466533) (lf 1144026463994478620) (lf 1466533) (lf 1466533)) (node (lf 1777875) (lf 1004393985764278284) (lf 1777875) (lf 1777875)) (node (lf 2007157) (lf 93467883945996) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 1008922877850550356) (lf 10268893319) (lf 10268893319)) (node (lf 35738356244535) (lf 16643981352) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820701) (lf 1728672) (lf 6241820701) (lf 6241820701)) (node (lf 115457101795695841518534718) (lf 936838893184614436) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 123705863954577) (lf 7600923328666862616592) (lf 123705863954577) (lf 123705863954577)) (node (lf 5436383241) (lf 113261912113206) (lf 5436383241) (lf 5436383241)) (node (lf 15906676933) (lf 1044951125180874820) (lf 15906676933) (lf 15906676933)) (node (lf 3260715) (lf 93469494558756) (lf 3260715) (lf 3260715)))))))
set_option maxRecDepth 524288 in
private def p33586 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22fc43e88ad1192230c39e87770d621dca923d0f31159491626383cf09a9206e463881aa48722b43a05241a3a622aa42fc8c710be13f291fc72f0e66178a91ec54f239920c64198830a4772334427c8a5109d48e60ae8707237548de03b8196a46b05740c95233815e3b828ffc595072247fa918c397078148be29385790b4948b63bc91d50b4948ae25d85b6a45316741d190d489cf05b427352278a56489631587448b43149425085a0a44713342b752218d5235da90fc4b308f5487627b840aa4371d5c8e652198b1212d42d8521780ee0642909c59d242547fe3ab91ff2199485629284a30b45143e287851724270e5486a5211918e23148e7520f8af247228bfc4c922fd48368e4817510fe07643f0c8330fc1482e2c484b70b65482618c881d91622072903c5790a5247240c9920590ee480e45887c6a4031cac39385e2a3ff43748e651a7a34e23128fec59b073a07bc2b68786a3bf477c3eb51fb8ec21d7c2f151f9803a03528fbc4cd0ebe1bf23e0c4c90f8147d62cd876307461e328f9c4c90b16139a8f8c4c909cd47be2fa8682a3db132427151eb90fa21ea8f4c7d10f89022e871819281130224006808aa35b18dc8d651658c2a17d48b251e78e1a1c4c2f151e585da0d7a8f1c2ed06c5478634b869b0bc546de2c991b6a3bf231c43951dd8b3a0e640c481eea36f169443988c70fae23148db51c78b2e471a8edc1c301ca07b28ddc523098e46ea8ecc87b10fa20ba8ded1bd10a9475e3ab90cf239a475643991d3918e23128e8c10103a5473e2c98725070e1de28e6c5930e4a0e443bc51cb873e062486a51c98a5216928e3c5330b0e16d28e2c8bf1179470e05780771c81470620691bf90aa20de45f883690af22c442b51bd917e23228ddc4d9032646e642a88bf0f8946de0ec84fb0ef146d63b187292367166c1cb8786a363215445f87d8a35f18543c251ad8e52166c31a85e30ec21a5c3c247df90fa1f7a3e8c8bf0fa146ae43d887d116946a63eb91a7918e20a2344c5970d1146960e181ee845b00e411651a38a5e065a8d0c09b2235467e31286230a31467632d86a4a3371d8c39a8786848708843128242a33317742e880610481465e02180d4a32b17b43385193916a464643e87caa31f026c066518d901e1f8a8c5c5f50c75449689287e4a303188435240d7814a15ba069c0d3001e035a3fdc65504d91fc632782b48fdf19348c045bb80ae085c3f7823b0b761704115917b23011fbe10b87ef0fe222e445d87e30ff608ac2de9180a3132dbc1768b70a30f03cc8c2c0650a31442e28185052215208e44c8822a30718543525181812a098a8bfc58709cd45f6050826ea2f71fe43f15179801a03ca8bbc29d013609aa8bac3b905c145ce04980baa2e308942e885d9048a006417e516d844a45b28b7c1d122d145b600b801d048a174c17e516b842e17c41155169811e040c05a51678d5e1a028b2c6cf0c79090e0368242a2c7193c34151618392071c012515f84360d2c1da912ea2bb1764352478f8f1e002a8adc1d1155d456608182c8a2af071c1b151558c021a0a8a9c6b90c65454632e856e87c70f1c22883e2a29f113421f856e901f22e440747cd832e1e8e3d187cca29b15a422d514b8b8a223445c8880a28345044075149878e0f8a8a3c06d0a31451630a863ca287185431d5141917220823c8c64b04361e4289fc0670481449645d8806912b08f411f80170ba209ca3c8c093085e19c4446879122491e7e3cf88948fe722e43f747958f2a1fca443c5c50f3e221a89ec3c900d211cc30f83f2a2771a0489cc6510ca615ba89bc64f0d4944d63f788b9100944ce45d87faa26319541374815829e0b923ccc799102944be0e8809305060dec12f87f9104144b63fc87a4a2570f1c026860707bd20461e3804d0c0e0f823e0c53309d11e763ce87c08ff322e43fc445f8fe222ec408445988be155c22c51298836116a893c0bb11261eae43887aaa24b1fe41315123843e01343038234a24322443f3c8a90fcd447e2f68035045d447632f80a704e1220e3ca88830b89446e32d826e8d13161c29885b28d0b1a142e48688a233086c02b823a81f7231c3eb40f981f2005c07d5113a22642f288bc4970c5642aa88ac0550c1e08ea5e5cbcb0e0e2f02889d0c10d62430a888c0a30add443e050865504e54436310864f0d59442e2cb85af0f0a15a423a510989f206525b4c8a51075190e3218b290c562c9a321c62f0c622da2320c6430b8e1902883c597099214c428c4e7b849e091c73d51058b2e14dc2da51038b2e12a420b8476a203026c14e80cca1ff196c35350fd8cba09ba87dc36721f31d9c3b285e2a1b7436c0fa90f78386009232cc6590cae15ba87ac87521e722fc42a50f1838602a2877c57f09ae074c42b87d391621f4a876c57903a6168c3e888bf10e943ae208843290a3107c23e47a18f42214227ac4fb09ea1de2874c7630f11439e20b84548d57196c13946a98d56174435450e5832e438e3eb88c70f8543862ca81bf0eba076c86fc77921bb1f7c43e88ce86c3197c2b7435f86c215b41af50db830607040fa50d98bee18e286bc595036e434286ac1c503dd434e2978740a1a30e1486650cf8b1e14742b985a4a19b05e40ec50cb8b1e129c29485a8a19314a42d0409d813202742b750c7842e08b2862c043019d) (ReplayFast.packedGroup 6 0x43862c385b0a1b712143348e7b886211944248840918f164496d48bf891a4a6245dc58f240d086e10d912e9173167486d48b1898e43ba457c58f21d922a60df9252914b0b0c94d4791850e1e4244dc38f21c122662cc921e912f163c90a422d8be608b244ac58f245d223e11188948ff7088c3fd488b849a39ea40ac21d10292216128911490fb085c88f41db8b2a076a11bc219046d16a62c785a885d3087417442e7843a0b9a175c21d05d50b9610e82e48477086411d4239843208e2131c21b04c5097e10d825e84cb086c132426184360982115c217045508be10b822e88cf164423344d9898e136226ac4c709a9169e2c785a68ef3164c3bc41d78b2a075a0eec59503b91dee2c9877a8eef164c3bb477f8b261dfa235c59108d511962c8846488d316442344229842e08a2430c87d10c11ede43e87b6907b21f441e479391521e4a3dec8a90f791f9645d87e4910322ec4474847914a211a3dac8a50f69218e45888628fef22c43fb4871916222ba432c8bf10c9210e45f884290cf231c4334827904e226a437c82711151ebe43887ae8f7f22643df45c5917217123c7c8b90f1d21b645c88968f5b22e43d645c591021712435c8850b891546437855090d321b42a8486790d21542432c86b0aa113f643284fc90c7218c27e486190ce13f23cbc86109f9002e3cb800a8f271e4c005526d8e3e1d740df926c8b43163c2d052e582f207662ca81d8a5c714a42d1c58f0b454b860be81ee8efb164c3be50d38e46434a868c59521a146be2cd91aea417165c90551a58b3a469242dc20910b51fbe10d87eea2fb088c8be513f844244fa8d0c2232341443e111910ea5bf188487f50fd844643f2874c59b21d121462cc88508d57088c35543db878e0f6a1f0c3c707c11bf626686fc82a7133c0a94235843e08d2122c221048909ae111826a8b6f165c2db45b58b2e16d22d9c5970b6516c62cb85b084830884120423f844208fa11ec221047913ae26484ea89cb132427244e9899213a2210c3cb08410f761e383dca5bb026486243df878e0f7a23bc59908ed16e62cb85b887e70f241f94273844609ca136c22304d909c6111827084df088c13744798b3211e223ac59908e911ee2cc847a88fb166423e478d8b361e323c2c59b0f091e262cd878885fb089417e41f38b3a07ca0f6c59d03d943562ce90d483df16740f741f18b3a07c23c3c59b0f0d1e2e2cd878aa4bf0e7c92f51f78e5e47da88ec223223907d62ce81f4a5b7075c2a68466a5b31a143348fe4a5af05dc864c5290b1e065c90290c8a5ab105c22d52d38f9a21fa968d2410e814a4e09e8088a35f1ccc8d744e38c62138a8edc59d23b549e62c79278a43306dc8ff520f8d9620e69498838a393165c90c48b387ce43ac2038837906e210a43dd1bf080920ee2c791c90f8f21ec43b887d116222d43e3929c8f97163c90744e3899201ec29788b309f613dc0cb87c90f96229443e883b116a10243a383cd0dfe138a967c52f0e0e492c966d2470e854b2e07280e90049492e297858524954a76297807b0c624a72964c17d245116962c785a4a58f1c8c3a0525382ea494a459c4c90a5e18c4962874509f222cc45a88a510fa20ec3e58409031e0f340aa84e4a58b14bc03d86312587065c8c98744a58316242548454a57f07ec8e552bd8b2a05d40ec52bb89421b2a8d3d1a7076d4ae60aa91f0906722c441c47d590661f5294ed29d032d4ade1b58bd0a56b1d1445588c5918e164c4628778902722a440952b3a3561d12958c0af1c914abe3ae8593071a1c943bc52ad8af21d740dc838f236f46dc27884ef21bd4a6603c9298a5571c8c3a252a9909220d2953c0c70049135e26384d6a54b165c2da85b1254712ec10552a18afe4a7e0ae91baa35316548d4529d89f61d127b1cf6303a23c1a94dc62d20f94a6693f8119107222c43d952978c5e41f294ac3e70815496e2c1925aa52722c44505273a4922f3a3ebc3890e3e16540ba852f24e61f5a3cdc00b10e21e6a948c579036e48362ca920ca237088c88d528f8bea178a946c17503254a2e03a8196a19b16541c890cca493166c92452898a2a06ca943cb690f914a163208fe09d17034c0578f0c8f7320cc3dc4e7f9d6e39fc1258e8a9093231c424528380760332898c59703f614e42da4199844644c20c7c19909e2063a940d1d3113949fe318852b00f20f9c246840a91472294451527d8e5618d43a9527b87e6146293cc177240d49de1eb804ea4eb166c3948786a46b148c91a5273918e20a445587c3076e1d1412c8196a4e318c43a2526f82ee0c6c1288196a4a71d6c38f926c89cf132427348bda4a622f2936c38f21bf164c86f52558a5e4952935c19124d3160c05787d38f8e1f4c0e952678a5e1614263815d0e0e1364932d2470e81498e0aa8190a497131c0ae924aa4c305bc0b38024a4bf16740c481c503e94976315840aa4b702bc0e95259882e15ba92bc56b08b948b62c785770eae48b23ebc7d7118a07642a7877890ab15f442a52558326464c3a0519b8726165c8cd5253917e22b242ac7570e3e131c290870710a949462bf815d02ea46ea90ed21d0e79437e86f81d8a49f15642ad8362a49b131c925c70709b1472e2ce91caa4930e848cd51a983b246a41db522b8c5619a47ed48c388da03e242dc5972455215626c885510b6)) (q (ReplayFast.packedGroup 6 0x4a7aa3bc1b7257951d625b85b6a8e714bc03b9334a8e31c7c933546f879e3f42932d26509a94be61f392f8a8db05e404592e4a71b0f9c9c6546b8ec21e32a34c26b1dc9519e3f387a6a8cb0abc88782b6a8c7141c2da4ee59dca0a2413e82931de93b96a318ee505063fdaa31c279051a3b8aa30d461165e0e3c5fc5461871a0e44598545f82ea022c95e545d809645229c6c0772719516e2a085a4a3ab47542d146178c32185c28c545984fa0a2482254578e4a50ac2d1545582ee064aa29ce370eda38f2a28c3cf09ad513e1c88c00a5a31d5c9688778a89b1c7c3918c6aa8971d04a24d1ab0b45511e007826ea88b0f3c9e65443895e16daa20c2a503314fbe04d93eea87f150c2a090dea87b09a42f153958a421c1c2be9394a87712d42db54398a0e07baa1bd241255d50d62008fd0a4131c9490488caa26744cc4034f318e46499a761cec31c9604347985433894e169aa12d42517b150c628185b0a85f18c475d542d87222f3aa15c8c510e550a603a818ea84b2abc5e994251485509e3838740a84b0cfca0b8bdea847003c041542182ea06dc291815d0afe4e1426c885310ba03ec3ea91d103ad507e28f9314a83b0f3c45850e3a1c64332a0dc045019950660508024a82f05748dd51558caa4552a0ac1752827057445d541186e62f8aa07d37308d550362ab85b0a817026c1375409a6be21caa03c4ab08f150168f590cea5d74bac8d590cea80701e408c5401879a115a9ffc87f0f7204629fec5730b454fee34f8474a6831c1c9a053f98a2e07d29fbc0770c564d3a9fac6150bee178a9f9c65f014e09ba9f8c81f103a1f7c91ec8cb247946de0df838f0eba46da9f7c5c904dd4fb62fe93eb8c9e178a864c07521914fa617693e78ec60d8a9f1c07527c622d48c88196a7cb1d5c38f87730e7a1ac43bb53e38c5a1d1a9a5d34b032d4f8606d8114a7bf036c0eb53dd8cd22aca9edc07525ad4f6683784d31ecd4f5e35186a10bc54f562ff83dea7a71c8c3a150cd836e43321f9c3f30a314f461e790a8a5ff05e497f53cf81b64cc29e6c57b21d64c4c26a53cba59a13529e4c8710e894f1e39e886111694e7e9cf81d6a78b180c1ed53c38fc222da9e0c8b523d616929dfc09701994ef63b1878ca77721c441992e6a70319a49c08430a7731c9c37e53b7808e0f729dac56b08b54ece02393b18c060f8294dc3e725354ebe0758024a62f4c5c26c53ad87c217fc22d53ab80ce091220ac6312555104e20a841310d5439e25590e6a753047c23b53a78e521e129d2c2f90df94e8e3929308a43b20cc438921ca743181c8a4539f89f2119a9cec38b037e4b929cdd3670f894e663e881d2a6cf02bc9b353978c2a1a9a8e0c3cf0af6470426b5395a4ca1362976c07725d94e4e02383dea723164c0bb872510c2233c3bb538f88ca48ec3bb538d82ea036c0c8938ba4064d0a9c4c09701a14e1e28b81eea7070f9c06d938326854e168dc84d8a70720cc2055109881a102c2699108a703152c3b9537f879a0554272533fa67e101a9bec56908b94bfe0df92fea6db1d5c38f936c918f05d406d88c6a6eb1a14069866926e94dee1d193798ec61e1a9bbc8cb02ee218a9bac0af1e554dce42787dca6e31d5c992536f8eae1dda9b6c6910eed4dae020803b08b14da622a804707c14d9e2c187d11086074c2a68432a6cb010c06642f18e620bc437e53638a961dda9b0c54f0ef14d7e07d91d3247b48f486650e18a6243829aec5e326b7107434c847491130714176925f06c60d7c3b3917c9103220444453598eae4d5e38f8776a6ab0fdc39e535386ba15ba9a8d1cd2482434a9a7d33523264aaa9a6c1c503e94d2e3d188d0a1b317dc86c93498ba61c629a3c40d237f46fc26a42ef830a0bba9a2c0a122354d0e3ed884d118d4d0699a919321a54c961c8932523994cfe27c8196a5db18ac976533d89f2101a976c40d08160f3427c84f703221cf40aa92eca6771c7c3bc52b98dfe4ae299cc65908e2108299bc3cf26394cd60bb8196a6671c7c916533187ce119a997c04107b94876383862b24394cb62fe8682a65710642b753298a2a11da993c5370b714c9646787df03b94c8e29b85b0a64305d40db81d6a63f1d5c3b9531d8ae61c1c86790f5a1ea135298dc5790b4a06dc98cc87301f6075a98bd0f310ea169298ac3cf09ae10c4989c84710b14c4626b90f310ea168a43dc57b079e21ec26b530f88ca1b143d0c7a1114d20de202883708614c16982878ca61b060c012530b8e3e4c263ab8778a60f07b40e283a8a60b1a2c23542ef85de054a981c60307bd4c0692384d4a487105c23a51bb8a461c1c2be84d9237643cc27d9242a5ff1d741c590de87f31c8c29184c70e0e15f486988ab115a217c87983f909a944968639125059d4bf62a68466a5f7060c0a952f990be214a97bc62104890d461a88866a42b160c0ae9235079e4852435c79b10d54bd62fc83dea5e71ac423252f18a5e057492591b9a3720642973d2e70e794bbe33486c4a5db1bfc275478f8f1e1eea975c70721a54ba68d585a8a5cf13dc20252e390ee16a296dc0fb10e616a294dc41108c94a662bc92e2a4a747b48f8816f07bd48be02583dea43f105c23b5215a372135a903c69108c944be2fc83da8f271e4c3d3511f80ba018c23b5115807a010427250ef80c61462876c3d323d9) (q (ReplayFast.packedGroup 6 0x2e2609b811f091234ba590c5990b362ef44e981370192047c5d98bb6963f16642ce8b21136604dc064811f17662c7a5c3c59913862e2409b80c9023e2e1c5d9c4831a5d273e5c883ab1af616642cb8bb9139e04dc064811f176612046974b91875637442cb8db9178a06fc5c8838f03b61f844688bc9255e2e3444d871f066a2f1a5e4c1bf071e076c3f088d117924abc0df838f03b603ec43985991712475c44d4bc9837e0e3c0ed80fb10e6166444d871f23ae2eee19a8bba972306fc2cc859b0b2e2f245de849122662e445e6887301f60d2c0ed4bcd8b36165c5e485a90a4e0cd45e651338b36165c5e481bf071644cc2938529179a0d0452051338b36165c5e4859925b62ef288cc51d27f92f162cc85610abe166c2cb85530a0244645e48bbd174212441b3836505da0c14183837d172247c40bc9133178944662b0855f0b2e44645cd836705da2e340bc9370a23315842af911906fa0d945b851198b3215842af911909f61c940ee80fb10e6475c5cb8b8928570bb41b351d789de12442d451198b3244645cb84910aee1d5ca1585a6a23315842af85530a020d9c1768305060e47c488c51338a3a4ff48ef81dca2331d5c91684f10a3a4c945c54db98b3a2c5a1d5cd7b075604bc4e086458b32167458b80db16ed17062cc859d1636036c5cb43ab9ba202541568d7b04ea16642cd83ab0766475c07f9133059219142e0864b0c9a20247178795223236e4aa0c6210d59475e6bd83ab0b36165c2ce85530a020c34185833123e233c408389b313a6273c4e191d713990eae2b0855f0b36165c2ce820f05fe0ccc1b383ab2a82550e1da8dfaaa832a7c1b98b9281eb017407a553f8b32165c4e789cb09062722a9ec59b0b2e1674a9e5133a2660b226bdccfb055a35eaa9ecb81162e2dec9568a98aa7716642cd95398d5e1aa2a9bc621227d35ee6ba830d0eda35eaa9ac031045154ce2cc859d014254c603380fcaa5f14e42da552d80da019c23b552b8caa0a7c8be51218bda54a48908670aa5300c48635133a266098a89ac0570c1e0b3489a823aaa4f14e4102920aa5b7036c24892db03b554961f3848908cd548e01d811d29ad329624a8489194953f63278680833b017c0ce94fcaa430f3c24b909eaa3f1a741f68474aa3b17e4a8dc04107c14f8624393e0aa3317d42fe8752aa2f14942d4551589660b54373551380ce531aa88c189073207f40f947438e4618c43a1550f8a5618ac9dd407f8a6a01fc0b581b2aa1b09b4139809b056d3f8e02092f49f633f8c7d886bf1fb9542e150804501a94a7e17e831292ab09cc15749179302255447b929f122d22fe06d88beaa13228c43c4fed8026007c0664e858c562aa2739ce8504aa093c12c8e729d0b3fb412b824b1d09541ea8395089fdb3fb473b5509a0160a4c786550785120a347775179a2f2033a820d04104f20a247fd5041a00e09f48205505aa0a3c1c1448eeaaa0b0a4c1469006aa071a7c25f86ecaa0327a40578c2ca9ff39ac7c782491f0153f601e8086a9f753ec7ff82931dfd53ee141827d1ddd53e677082931f0d3bb6776828305263ff2776cefd04fa3bb277cc2851df153de090813908ed419e007801d02e14126006801902e1027e0f0809f01e53c46833904905063c42833c28505323bda806c1a5010140068008289051e4032800d001052a419aa7ac6010469412e1a6904aa9e71ee443f54f183f207baa77c0af023553b62bc92b2a9d712a42d84ed79dae09f476954e9a0163bbc1489022a9cf3b847f282871f4553961a98fa2a89351243a254e38cb609b2a70c25704b23fb61288feca567149c31692b30b494eae31093aaa9bf1e243c5873323f5536628a8183030e536423b54dd8aea168a965c39d2595536e07894d981de0092a6bc097019d535604d80cea9a714a425180770b52481499a54d18dda11b437254cf809213aaa66c049009a1392a65c5d50bb61a9aa64c5c90d4d531e12287330c421e32a1fc1790e46149c1c8943f281350242d2478f80564af40ee8549036e06f40dd805310c6058c1e2878ea98b41dc09b8f0ca57321c490192b8a5d3149c25092e92449530e10c821d063552fe3ee884f0fb61654a5f54c18a5e18ac03b8197250e1032a5fc0db07ce218ca5ec54508cd4e669cc87d8a97714bc0c954b98a62161c2da54b78a5e4fda95cc52f2572434a2a5c54b08c94ae695c8192a96b474c3bb54b38ab2156c1b252418eae1d049208776a96302bc24c8114a95f107c01254ad8ad607d2a55c3bb1f6952a6137865b0caa1ba2a53c043008e1392a52c62b21754b2ea4792cb21ef523c0f981f1030e43daa51d23f0f15528604b80f6a93f14a42d251b38ec646ca437c86f0fd952760fe949b872a0f02a4ccfa5069a3e62a4bc56908a952560e281f0a357434c8d587caa9270fbc0758476a9231c94916548f8382060c0f753178ae64c5a97dc1c125f552361ca81f0a9171d8c2878786a91307042b754878076033aa42c41108d14c5637f9254a61b061c9865207892e10441f39206a5e7125c20892f3262951d62c49474a9070f3c05793cca90305dc0ba8a86a8ff1c8c38f8ad6a8fb4e1c2da91fd8a0a141c8fe53878ab615641ce9387073a1e1a502c5930b222812932c70724c950ee2c4943aa8f71c8c96752cd8a424b3426c54798c563f8294fc57f02ee) (ReplayFast.packedGroup 6 0x16642cd82d5028204a45d986a91bee37c4695846316ed33ae2cb8d830b3a2f12674d4670169338670f8da51c6e38ec21686b30c8e448266dc5970b3a0842668c59b0b3a0eba5d4c5610abe166c2cb859d17520bfc1b183af0666083c6c14c0f8482006c2f14bbb8f5602d25d4cbbb1726165c5d4859b175e167458e92ad153d2eee2ce8b7106d62a042cb859b154e2ee65568577236d2ece2cd859d1baa166c2ce8b4d163a0e3c5d74b4d8b3616741c0838316552c7e1c8838d1699272e2cd859d1027302c599838f184d015602a8bba87570e2c63b423987be08ae2e4827280a30184016c6210481001e37782e6800b09d46078005000e2c7c01682290fca201c02882cd2a7638ea028c5990b3a03fc0838bc8800f001460782b9163e0eac00382b1055e09d40288dcb19d608e413a822b1a6616ec6dd803b00c20212115c5990b3a344a028c5990b3a2ee40288dc919ca08ac6898d3084572ee42cc859b0b7644346da40518b32166c2f4822b0fca201c0288cd1102632fc2dd910d199d204e2cc859b2a7216642ce82cd098303fc07c40518b32167440984c11a2617a411587e5100e01444e582ca898316642cb844b0da204cc26040518bd208ac3f2880700a20b344e5c6c31b8e34bc2dd8db0902716642cd910c80a303fc6a44007800a2c7c13a8007054a343c5dc8d0b0bd208ac3f187f300a2272c67f40518b321674307823b00a2015c67980a101f9001e0028c0f05722c7c1d58275056e353c3f28807000d1e7e2cc859d0c17017407e400784ea001c07f82cd2a7633ac11cc12f1aed001e13a85990b2e001c16586af2a7638bc36084c31c2d03d62cc859b0d51001e1da859d0b3203e41d982750b36353c3f188130fe60eb41d78269062a001c4e586a90d5a1abc30582cd04723382003c5970b3a2ecc6bb4005981e2c7c13a85990b3a345c6dc8005054a001c07a80f90f3d03d607f80f5059a1ad46744bb38666084a409c5970b3a35a46a08cda8f3f09d458f8c0f1a2e36e400282a5000e165c2ce8bb301ea204c3cf82cb0766353c3f187f3197635b26a7c217045a08a4115916b006a17a42f68d4e9a930ecc2cb859d1a92042c6b6cd411a3535262cb859d1ada35060d5821281eb03fc09980f5059933863228d22976732fc67486b50c8a0b323cfc275163e303c68b8db9000a0a9440982cb0f3e0b32409c5990b2e1abc26180f48f3f303c68b80050c8a0ed42cd859d07661e7c6918d2b0fdb0c8c1d7479f8b32167407c811f2a663572003c2a51b7209d42cc859d000e03d416680ff020e044c5d940f58d761ad470a400784ea00b411487ed0f3e0a946dc8006804f16642ce8bc8800f09d42cc85970b3a001c21180c909861abc16583b3042235d43239194800f16642cb84bf102612f2002cb1f181e345c6dc82b9075609d415880050fc61fcc3fc85bf004e03d41ff800708963382003c5990b3a371c32687ef04c634bc0468007177654c46d84d2d8c9a098a670c5990b2e12f469688138d5e03fc16640f59b7209d467086bb1026112c06480f499c309d467085990b2e0b3407f8d2d01ea12342518caf0cfa328a696c5990b2e112c25f40f58b32167407a4ce18b32165c2ce842310260b3407f84bf093203d66e38ce10c9a1fbc1318d2f011a03d2409c5990b2e167435786bb097a371c670864d0fde098c697808d023a03d2013c0270c9a37122dfc04708a24f52002c229000a08aa184c0ff019d009e2cc859d1b8a1fbc1318d2d011a001c5dd95311b5d00162f885f30b7e16f42f280270006001401a8d4104c61ff44098dcd1a92381c1848de3069a0baa6e6c45107bd36e610b8275101220143f387f9045a08a41158003005a00d42f285bd0bd217c42f68d4f054a098c6a0cdc51a82373422884e128b9353e6a78e22981f377c607829d1a2d32ee02b8bba981f377c65d8dfb163e303c3f187f90b32166c2ce8bb105a20b4c1de80f9244209d46e887ef1a712ec62cd859d17620eba689c11d01f134260308024997715842af837d19760d8c1768b6f0b3636e41c88b8099ef0e2c60c4cbb8b3616745b88b81071e2c5a607c21704ea08b4114822b005a00d42f485f10bda303c6a782ab1a1232ec67b8dd31a2537565c98b1b07122e826a7cce91a9e38cc7018dd389c254726bdc057047530e62cc859b0da61aa2607ce230556342a5e6c2d5179303e469c4bc58666083a5ded53d16e12eee308823a977316642cd86cf0d512ec65d883ac972f16642cd859d168230e406d89ec97231674a304b898b3216745988c0f01b627725c3c6af29f92c8633b85e2963f0eac6d249cf80ae183c11d49cb8b32166c44dc65b2a81170605086aa87570eac1508d168757345c2b0855f0b2e0a9c6e883ab0b820bfc1b38dd3069a2e6a2e0c2a7075637446bd889b05fe16642b0855f06ce374c1a685c1172e271409b80c91baa120c5ca489b854e0eac6bd85990b3a349408f80f8875735ec2cc83ab1722273c58f8b2113962e1c5c4871f11362ec44e281370192047c5ca8d2f09062e5a5d8c5610abe50aa5c4c9cb170e2ec45c4833513a12ece07c8d2e9763272c5c385991775272e5908b1f0b3205e41c881dd0fba03ec427887317722ecc4e58bb1026e047c24a8d2e9773165c2ce80c9176f083419e821097672e244e4953f0aea10442d184ed08cd)))) (q (q (ReplayFast.packedGroup 6 0x348e5e28dfa99c300142cd859d165a2f84a16838f19c22f425e2c59b0b2e16746c183bd178a0eba68dcd75052a356a5e4c22504460d9a5a6c09b28812d1637e85e2910b08644424213968a084c1d9800505b204d46c14b459a4a377c5a283350682348c69882131b4a094c678803b00c202040978bc8968b348c6988d2f1a360ecc69982ed168a0d12412c825169934ce2b0855f0b3616743f683629a63346c10980050ac2157c02282ff046a4fbc1b34d2f800a2db46ef82891b493496002837516d9348e1ba800516da37046ef8247049a093c6d28cf1199e38aa68dc3b30b3616741d68d1b1bf5347e02294f49a370ecc5cb4d13813609aa687c5fb1a17011411a4d01a2f654d267ec12901f10986326826099ef186c11f4cf38dde0baa672c3af06c5336e66d8d01051233f266dc293051a363257bc25505162db2325c03117610eae00b826e8427360c1d9864b1bbe0eac1098cf11a2e00142ae85530a02336c0a08e1f19ca3694185830d2246355c71e91f11c16115c0e884d308562bda672c29316da095c1248e2b1b82335630d8a83864608fa1d5c3b30b2e167410783b31bf6345c00285610abe167419981a70756355c1b181d105fe2a0c65fc2931b49084e2cb859d035604ec109464baa86345c00285530a020a345b6864b1b4a0c2c18691231aae47c471e8cbf1c15192e123825304aa37046788e2b0646192a668cddf1a2e09ec6e84ccf8bf6332e01f823495630bb41d74a8395060e145584cbf83a2134c55a479f8be21e7a412c82519ca094c6cd482584aa20925e6c02f22dd2f266ad824704aa35743258d70976700c40478bb199d208ba5a6cd8d19aa095c6eb4b459bbe360c6d281ab04a633c258fc3cf16a90eae2cd859d1a1e2d1458f83ab16b52d16687859b0b3a2d14631838f189d1e462f587908c97186c030824484c7192c1314b41820607444d049cb82ea4b0a412c25919951e7e018822e8c8b188411f43518f562092002c00517990b263488ac0800b0b243cf8005066219145a642c9800a0d445a0879f179215842af83311bf60b2469182471722347c17f836285931e7c002835116822f2419885610abe2e4416483648f3f15842af8bb30f3e2ec46fd8365076a272a607c06704792f266078bc91a49303e5e48c0f1a62186c198823e981f096465f833110152f26033833104791e7e5e68bb3000a54cc164c0a10f3e0b245e44b9799a22e5a5e6cb411bbd2ec65a080050b3616741d68bb104ce54cc3cf82c91792369c66a82491b192f265e48247049a332a5e4cccf04a6361a5d9cb4106a22ecc5d8859d0b360ebc5a083511a4a00141918d230592091c68f4bb39a4a34ac1da8b978b36167461389cb19c22e5a5a0c351168216742cc8bcc96830d445a082e11a7204a46c14b418b3216741688bc886a32ecc1a88dfa966f191c3384351981e2ecc2cd859d166e33841a88b97168230241c28c26972f2e245998387165d2e261c4839117f50d462cc82d1172e0d441c88bff01b6276a1a8c5990b360b4c35482d1172e16741a84b378b32166c2ce8cd113960b441698b89172e1aa41c78351966e0d4459e4cd18b3616746688c1907122cc2668c59b0b3a0e041c18b40981f2ecc66885610abe0d940028cf3181e2e462cd859d17222d0467b8c0899e72ecc6fd4ceb86e6304a668cbb3000a0b246078b4d1bbd303e1988333066a33846688c0e99c315842af91e299a3166c2ce836d1666309c52488a91849303e2cd859d181630645988c170fae291a5d9c0050b3616745d983af17620c8c1648c0f1b82377c1238da4981f2ecc5d8859d0b360ebc16483ad05da0d1c18a8275053e514c6d2830f1bde38dc6ab887d231a20525ddc02f03a22eea5dec61b181d2ee603082409767191400283b906620eec6b08d5b048e09541298d5d047e08f430d806119c92d366d2824704a63704678880b80c208f2322c5610abe166c2ce82c906620bfc1b383b085930a8c164430580c20b3e30d824085930c34a294027804e0b246c382551b690b2612782471b35009e6c68dd70496369a002cb4d059e19141d98275000a208c40582c91bbd00165a683b304ea166c2cb859d000a2a9c5408bb906f500161678027000a0c141888e3d059e009c2b0855f06e61db471b82a306ce2dc2002c00503a2355a322c5990b3a03fc3228bc8859f2ecc5a685990b3a0b441de80f91382191468d402797662d341d9800504ea16642ce802701f203fc16782c910121f9ca9a83bb1ab50b3e1dd8d60804f00145a6827501560adc01383b31bbe09d48ac88090fce54d46d240278766347c69295350fca201c1648111059e34bc6988bbd004e34ca5dec5990b361b4435442cf8b32165c07f81111a5e1b6c261402787661ae416780ff004d2ece2af8561177a0d8c1768b4d067e2eca3bfd0dd0efd2ece2cd85970b3a2c5c5bd8b8116de50fc5bf4ba98e4a4bfa5a6cb7319a22ea400280ab17660abc6708dfb0b3a2d3458b8385231133862cd859d06aa0eb25d9cce1176215842af8365176633ac6798d6899c32ea400282750b32166c14f8d8319b6050416a86a919c133ae66d8d6899a333445b943518d2238ea1a7c34f06a133462b0855f19d633441b18d0a9a1f16746878389070e0e0c5a14d0f8b36167467f4d0b8b3616746fd8b9119ff2d041c28c0899e7) (ReplayFast.packedGroup 6 0x1efc1e686ff1ab91efe29780770c56065c8c984ee80b301640dd81bd00161efc0b0481d90e2480c40e8dc521a652ec8d18319063a1bbc0a794eaa9e3310c1618b7aa9d70bac22f888495630d9c5588364a95f1ccc3c6548b8f361fd23bcc1750a5e165438f83890eae1de486e88cb119e22ac3e187df0e82468c0c987070f1d437607d91d321b9521603d8196a63b171c98e47398baa177c39c902aa8fb17342ea86389a5f17541e485db079634ba2ebc5cf0bae18eaa28c097147301740794993947201e44c95441a8825142a36c62d1fc14e8602693a0a8d718c403c8ebaa8bb0f3c531545193a601dc73854418c6201ec75d5437811239c2434c41107ce218c43453618e8222ac07d91d326c24af24e5c075139550b604b80f2a85717242e58768a7fb1be439c53ef847a08fc035919ea7d344541ef53d3814e09ca9d7c28920454dc632a82708873087c11182ae886b10d429f8438a69f0e5c8bd85b4a67301d43168dd6a66f148492653358bfe194c34053258caa1a0298fc5f50c724c762e88680a6231954139530f8eda42e2980c6f50ed14bfe06d8466a5e7017404052ad8eae4ab296dc5c90bb21c62961c605054e342a8a0d14106f54b0619582fca483490491052ad9ada4c2a944c2ab0d091406280856ea23b166c88e809b0ade1d8413852418b9617643405133872244ca91ec72302f24952068c09b01a148e607393aea44b099c1b252218bfa1c62902c7db2479475e82282891ffd47369018de2a3830fbc23e51bf8c6215ec1e78e2ea36f0e5c87451958cea178a8c6c5f92a061b928c4c7070cde4c7a8bdc50526f110968e290f30b02148438384d5084a38f287ac495079e43d42d15177a9fa51ac3404425884a1dca8b7d28d240a527a8b5c7071c6544d6006800f01e5443607d91d3221944ce0bb819328da1f0c2a791d32399448639b83ed220d231638f8389076e46a4414854f118944361c490dda676153c95e50db8a5e1d124e5c52f139522f639e88bd0ee540ce804827d2085318e391871f18c538b66ec8e210d7238b2815c3c909961462742c6311d0940362ba85a09fe702fc06280249c5f14847174f0b85e63ada766cf0b09a63b327f8c5c90ba218fa75bc17b02a53a1e0bf806e9cff3a9c84b8257201d39ee28192889c7b131c2bd8864920b241c48280249c7752143d086ca8e7f46fc20244ef8e7e13bc3a34e378d221df491d94849c6715ec290862b079e38be980874683e707c40f9855b28c5388e334862b092e10441f3930e9c3f16041e792649c2f07cc0f885070ab616ca70ac5030b65151e2c991d310be151c99d4e0b896216cc281850708ee15ac0f64e078af651425dec2211779380e12791349bef15e4a044df18e464aca6f7c71f2481378e297928a9bbf149499b4ddb8a4a48926ebc52f269d028e2ab80a29bab05e49924dd38a3e470243dc51f10f5374629793d2994b12846524dcd807a40326e5c3a32915372628e931c9b8f0e849f44dc58a5e4aaa6e1c52f2669138630184e09b831d5c8e74dbb8b1253aa6dcc17d29e136d604d950a845b02841354217842e08b26d8c22322ed21562c988548ae714742b993109b1305f46c44c978a62325a6d7c20128f9369e3ae83832675367e17a91f69b37161491c4d9388f611e41f794ae9b1b1684250887911461b326c4c1f92425361e399872f23f647843c44d838ade028e05193389aef104473d4d758822160486d4d71838a07b26b6c8c9238a1dca6b0c3c707964b026aec5310b0e47b2698c3cb0bb60f242ea84b11a61356e1e383cb0b1212dc22a4ce599ca39fc12882571fe5355e29b8d4f8b1216d26a4c3c71a8314d40b684e49a7342ac83886b5215934c635284749a5f1a9423e4d2b928e1a444a54ce59d6e40cc124901c911739cc672888b1fe2094c74341d989f60762692c227052a3bb2691c3570add345ea8682b092f3125424489789a0b12cc67dc3cb07924fea672ce731d32401c124902a99c314ec26583c90e5a060428c483990721b3266dc0e7083e11da65fd4fd0d0219443c24c9987ce160c29683cf02ba135c43d885310924bca64bc58709c9138627083e098e719ac3644b97972e2f5a5e2c5a723be076a5cbc0db13a92e462a0854f2419209629794372555154e2a98289052a376a2a9cd8d051e367a1f1ccf71049084e02385ff07c500165c8800504262f4c2a98cdb172e363413e82951b862d346ed4b97972200141098bd30aa6336c5cb8279051e36245a68d9e972f0014109828917a5154e002830d0aa608d430094528aa7140400291230aa60c2c27282ff04262f4c5c885970b3a01145cb820f06820ccc5e285970b3a083c1998341000a084c5e985610abe166c6398c9715e60dbc6728c76992f15cc28e859d192e2d64a048c6098e7165c2ce820f066600141098bd30ac2157c2cd8aed06de33946394c978a421c7c2ce90cf10ee21c43a28c97287e18c45c24c978c622c725e2c59b0b2e167464c8c9316aa316ca1f8c96972f35841468cfa972315842af8bc51a460df41b28b9706622e4261cc00d001e03f25e2c005178a3494a95865504de003c04d94f5197e364c6958d05052630e46fb85990b362f5c5f084630d2237c436f8bdc997f34945e28ce1000a1954137800f29ea026c65f8d169a4b38dc5e28d2319c20a54a29830d1b49)) (q (ReplayFast.packedGroup 6 0xac52448afa49e47c23a0c37917a51c860158abc874315dc01583a10e421d040ba883b28262e9a3a0ca6d1bbe29c2390cae71bbe2baa1d0c52700560e840aa89f3142a29b40db8495115e02ac3a085270e410e8601583a10e81249e39192e88e831cec3208fe10c5618c45d543a180561cec8b783a106891c86ab88877240621cc07d938114910e862bb852705da461424a85a310e621dc07d91d310e220cc90192e707421c8490686ff0e2e1c3c277874106be18c438d871f0446249c5d791e127791c860db9381146e18c43a284fb09ee075c390840aa70306dc0ba819703ae1c8603880d90e410e861be83a125224c2c53952e7953e20ec50a4721828a050c36f82d50e422f4a906c37906260d7c1508bd2a3470e2c4fa516f8aee45bc8c291a30c620dcc54f51a38a4e15dc24a85a310ee20cc438874509ee0dcc2058a9f00f628528c2ca6d10762e8a8b7cb931076297286cc5d10d053f4e4658f0b90e21cf276fc723289538be98591bd266d387e2ee868298f305d487281d694ef01a48c24a1d8e1e0bc24fac577241927ce2bb916e933716049c049638a56387a20ac52b082923ee25c814c91b71c1c96348d78d163852435c0af283920c60db88b08f7f516c99d4779838e3c2a380d3ad08ad117eaa88fe486331efc3ed4037896e1a22015c3b303aa00dc015877507123f1c1bb83af0666550c46791eb2af60c641768fbf043a1de450e4319aa86233c8f5957b06da258c3bc8a64847712e422c402b86ee21ac0158377047506ee1b685272ae221fc418887710e221cc40d80fb037508ee1b685272ae221fc418887710e221cc40d80fb157206ee391838502f20c64abb90d1063a1d141db81dd0e0206ec02b860f049e0bac22f823a80570ccc015478f86ee5622015c377006e2b14507802b0a4e55c443b887301f6206c55c852702ea480c0cb928d0b2a1c8c1c292eb0f1d1efe0ba955e80571efc1bb958906da14bc0ba831505da21acab8887710e2480c946819700563efc0a78815102e1e740b187071b921004277486b806e2b12430c7c323451efe3df89aa8faf0dcc52347bfa4920ddc511478fa9861e3a3d0c5e9045d1c7658582c31549037e29c9562806f037c0c6871d06ee00dc1998ab880b3162425a85b2806f1c1c2be8521098e1654391838502f24b1c932939511560f0c01b80fb1036217c86881dd298601623acc3cd1c5d1c8633780b31dbd1c76a5c866586ee2b0a06fc0df2a86233c3ef83890cca1de43eb92bd036e23ea332c0df0cca52e41e84665aa86232c438871f07f31484a1343d186ee286a06fd54f2876553c2c480df28ea16dc25483d10e760224320944087a307544cd8a7701b603e479c40df8f4214ac1fc947521b20db4a7a89f50e0e15f40ba8fd3237605640af87070afa131c1b681750b2a11fc254862b0f7e4b9c3a388d711b627cc1e888ad116a21c41f391c510c24d0c390871d01be037443587590cca1dca4fac73b13ea18ac2528c78a1b30fe44d5c36d148d0fe61bb87a10a56283c86c950329d626ac38381750b2a4fdc1fc89a2a7ef05d43df49ab93564fdc5695503a1b205d425b94eb2a0615f43838fd38e7618ac7178747116a46448d183ff1fa5540e0ba8ad30c560e14ac18dd7115622dc03880fb106207741db80d90572052aa75c3470e760c541768e850c823ee4561857d0e0e46ecab08e2f02be2054186880f1f021f8c1ba91938be608ba86cc17516161c1c7428aa90e8e01ec8c94c79aa1654c42548c789fa73f5c86c8fd28f431e841bb8689096e108ca81817508fe53aa3d0c689095212dc23f83770f420db450947a19432287c4c380db07ce0b1c315956d0f4228443459552aa9f553ca5c8a55159605d46cd8c40aa9f553cac5c377157d553e1bb957d06da52e4aa794b90a5e2ae43918e1f1585553e9248adf2a9e2a72ac4c36d1575561e2428ac0ab0b0e1455c55838e46489aac0c06701e555fea5380cea9d753ac4d0557d86ee283a885d10b0d3e12bc2ab855908ea144c3c2529b89024a6aab9c8732ae6437aabdc5272ae14cde2be9336aaf310ec2b74e158b1212a470a9242aaeb14e42d9481f87a6357218cc72302f20c6440f91eb0fbe55d2abbd2c7115622d407d91eb2aeb4344ab9c5430b4955c62bb85a4aadf15dca25c52728951e8636587a108d555b606d852b0e460e140bc94bf03b9542e0ba950aaad71624a97550382ea11fc57d89ad095201dca818b04aad33ed473882531f0d559e54c82c11341559627b9226aac712ec2dc55618e7619047428fde962319a4588555f8e460e1440e555d85820edaaadc71f2565555e1e79556aab31ee442e55578a4215ec26a4f479e1a3a7c0808f46aa7f036c208953eaaab0a8406855538e6a0e849de55518bfe0f6a973c52b25cd553e38391beaa9b0e9c3c34a4b81b6292aaa5c4af21c14f2e29093caaa931e543d355478cda3b7aa9fc1dd26e654fa973c4d510b243cc5b488ad25cd108632f8420aa8b121c875554387124c2aaa0c3cd08094ab638392acaa7f121c23353cf893210449e7553d8c563712a9dc7231c3d0fe61fc9340a2ff14c48bf5539879a325aa99c8ab244d54c63208fd2905720ac1db550b80ee540e06d83e72716468a8c9d19323454d86297871f07124d82a7ac36d1829442e34f84af2886442c2d854eba982) (q (ReplayFast.packedGroup 6 0x53c0b055cf8492094c81655cd8032007407b55cba63e0ada98cc1b72632169aa24c52728913a1e9f78e8687c70f8c9f74bc5836e2f12ae4d45d2b8f53cc08b55c5874607149bc90e90a2e4d140fa55c3ab8641f435b9076ab871aec35c90aeab8348ec23555bf83560202adec0a104e556ee930917ea9d3017404194c1801e03da9fcd4c129d113c66c193f8881713c427c840aab7301e4adac4991d65544e6e282591b85531ea639513030e07d2273c53509cd4bf66d7820117c24bf4ada8bdca5fb52e45ec885525fa2f62adbc38d1bbd56d6a1d93c8ab670cc45e9517b97b62f3c5ef917b165956c632e8270ab5f149c2d455ad9092474c23455ab8e0e4d82ad4c47508f20fbc07955a7a236569600b8240ab4700bc0e880b4ab3f0184043558183a22acaa60c289052a0a4c78443f3a33e0fca18ec725063952fe32e826ca8bb15d424e85a6a6c7128ca2e478d8e6a1e32234c46b08d213dc9b14e0b81da382c0ff85570ab611dc28a81ec9b4f21cc8e98da710ee1c7c0bb83871039500e3b18784a7c70d5435553d3916602bc55753c9a79227545ea8aaf01a648ca9e4cbd509761a245ec87071fd22abc0ae83cf1ebe13847e853a589764c9a9cec65522f945eea1f8be123be2f441cb917b155e55ec43a90f3067a290c9258bd910ee480c0bc88711b8a477c5e8943f17c20e5c439881b0a4e1c8c95c924f05c649bc5b651dfa73a477cabd53758af2169299ac6af266a51d496cd2d917a94cd635789d50a722abc2da858926ea2f5297ec15d155d13d61c491d301f613d2876c2c12805076e24892fd10e6076a388c7110a6643b2705c1ff1c151d0e2958742814715ac05151718e624e9221fc43f2669381e28f8e068cbf197c9e9516d86560d548b6917104e54eee29593c8a4f749f493d51098a5a44229c2c4a529814e0629793e2a43b147c90e5347891a52fa9a0c52126814bfe29593baa42b147c9a34e9d8a46485264cc523270922ce24088b28a87121464c453fa702115a276c76d1d39076e06d84912b3e16a42a1853f09da076c9b992fe8a9f0284ac044f583b607742a784f4ab43128ca8b559f8922169c97e887283b303ec8e9877b0efa153c0ec4d8d8c5e36324e6c07713993d0e1e583c708b93b1e763810d1e85567603b89d0ab370fb423b51c1882e4702a04c4a727b52e46294817507221c94a048b910a86437aaccc53323e527ce29489f2a5af01ec96b5597803600841e480f308ed4bf642480fb01b607740ed84f925f956562949570aae72e440ba85270e3e4374ab95555808a5552ac9c1011d4d564620d80a8ab1f1a7ca03558d8cfa116aabbc4a70b5155b631586c4aac3128c24489feaabf12b4aa7c41708f155060ba94baaa77133c26682fcaa63105c255845aa80f105ca0352598b324962a85c3d509c947368e68876aa070224a7ac64111154c560aa9314a9d7106413754c38e0e1cf2a2ec0770231516e2cc951f2447178c87c922287371cd41cd878aa73f104406d939ea7f712cc9fd5031826e04d4376489987da226217bc2f702a53abe7579013049240c2a25c62b1b1951061f68518a84f0ccc5fd541d86de2f4a0bdc62d255505960bd8165036513660ae84d894b302ac52c5205a572481204ec09d01a94fde0ae8c1e9c7b109c71e53c7a25613aa6c3cd870f0d45262ff9148a7873e8c1428fe4a7833e1c1238f9689c3012c270510d8e3e4434a9952b589424ad29aacad3079e2b3a981c4a10b514aee2818476a56b21cca8b524d8e46435c9e19226a41b18ac95d50d189ca4c0c8f845418e3e377c3a285412781377e38f92b499270574a2f4c5da8ba297a417ce711f0e09247cb477982ca1de23dfc5270f7d0e160bc838503b91efe414882f23a647ac3df4a598286053406c847f08cd1d1ea8486ca80ab093402a4721844a088c1af4319863243421fac5590f0d0e8601585950e8e296426387070a420e84a938c930e42326c6ef8c5d02f21c8c1fa84ad191e0f9c31593c687eb1484383857d098e18ac39e93cb1156217c1fa8fd88e431d1c3908a590a4215f4015920c992700ac3a38a590e42324c1d095271841324e25c8c92a41b55c443a90f3241a493490fc1d11dc1324e6e483cd241a116433e874094b300ac3a383a12a4e296464985272ae221dc4388ddf18b610545d34e3390e24b1a52cc02b0e8e549c2c5853502da47c461086ff0a5600acab8887714b221c42774c858cfa317e16a82b68e8f00ac60d802b0e8e377c64287070a4238cca9d8c5e990b00ac6428c1ea1eb0dcc63847478e8e037c1d0440787ce12042034c85a9721d1e90f85270e8e00ac2ca8ddf21ea315c64281790e46131c3838dc92ae221cc43b885f10e24d5287ac5270aee307c38390f49bbf0ccc1d04b858bfe17f48f643a18742377a3a3c02b18420e849fb802b0a4e55c443b88710e8e1c8c3a28a598c622dca3a3c5272ae221dc4198871074200ac52c8c570a6a05b45c284950c621d1c3a286ff09ee550427453f780560ccc5244195832a4eb69439294a72b010c0b843a18e4205d46cd802b183e52e41d053818bfe1a0a45ec7570e3e22f2974c5592a994b9e2c5856ea43f00ac61043a180560e8461048bb895a487a1d0c02b0e420e8490681751dc2074445d520d81921d021d0c18d074146167f2931f1fc145be1b98c0a9bbf) (ReplayFast.packedGroup 6 0x58429c1c07727054d762cf82dea28f144c393935c87e7451c1f9473f8a3e0f3c24083e70e7d53be0ae80771c0e5564a775631a1c245fc6ae85f900964bd425a863ca913133ca44562f8e5a14621b0c36106d158b604b90c4a3d347a491a562b8036008c0c5902a91670f3c45956298b3619149f78565274d589e7ba82551f1d58961298f74ac470b5c1e0562186461912b0fc04b07b9587610293a4992706dc2918c92ac3714a4945c1772515586611f86450c461e2ab0bc23f181e08f42ea800d21ed374e03d815d1ba558562fb8719248f174c31f521580f248523a1c743248e555a9edc49d27b548562bd9214ac2708048e55611840a35a2b06c4b521c1517e0db945ea54752e495190e0ac1756a407c5393888e4bd27cec4770d5921b62fc93928d2b21b434a4f77850a582c7bb866304ea3e747cf8d0f29cd3e76b068e612c163ddc13a912308023e72a67c58b299d5836b06828f1f315836b058f7704ea00fc33194e702625832b07c05f03460202b06d423019933ce0a78cf2ac170a047d156099eee0a147c1560789a63f42b02c29504fa3e82b01c28305263ddab00c2831f4557fe46895fd9dc23ed413d8fa2a573176434348d184ea034a3f0c17725711f761c481d888d31f8446887dd109e036c3488468ab8f571c70354cf809a533aafdc215042205f49a650eba61a146252cc3e708222964875446b87ce123423554f3a9e643b2afcc52125a31c1c38f92d09c4b1ad435f8e24abef057426b55f5841e0e82af9c707262d571e4298849253557163949378a7c3082488252538b0e14c438a8d5d221a494a9cfc2d129394d4e1ad935289b315fc26c47b1815e4e7c3d893e0a95f1c54acc54838076020ca22c017019d074e2bf815d03a54f4e2469330a7931ca49bd5335a4c247c2996c1c502fa07dc0f752fd82fa07dc6b852d98a561c1ca2252b78e2a139a939c6170c7949aeae385a68f9f4e7c3e748c582ea2312926c87107f120ae901882aa21b17e43a950d988da1aa27f7c30706bd3abe39483f522093a2e1b98a989a9f353c7f782511d5d353e11382571d5d31e60db80db18f132ee1c481752a7d1df638f877c97c318c438f944897bf08fc32294ae834f52e40d3917e97b717fc22283de813302640674bd982fa07b25eac2c713d52ec676c81011cc52cb614b85ed1761231e2e390d886a74b6c996431986a60c5c5fc42df97b60b7c52188c7155e081c18c42df85be2f6a4e5c62d13950b7e55782df06330ddc5e942df85be2f7c5ec818d118e0ecca1290e1155e080459681b702ea08244ea852d00ee0c64254926b17a92f660c683b3284a05545cbc71522fd0c664ea80770a5a2e5c63c42df831a0b7c1d9942521c20c64ad98bce8633231c10489d500ee2abc1008b2d036e14bc63c8b97095e52dc5ee42df97a62abc95b82df17c20c645ebd5c517a30e8c0e2876306c90b7e463831903fe275455782df0a5e1c7c9338bd921c2161c29884b5095e2f540698bd70b0602bc03b8e49116632ec1e6836b861e357218ccaaf05be2f4c297818d118e2cb4105836b036e12ec5e8831921c22f3c5ec924902ba2f841c4945e85bf353c5e98bdd118e2abc16f81ff22190b7e5578bd517ba2f4c4ea82df058e3a2a6a7cbd317ba1cec2c4862b1a9e16c425b89d505be0b1c320907c9a9f2f4c5ee88c70b5e353c0ff8aaf221b2cb4886836b249a2f849398bd09a9f2f745e989d505be12941639076918f353c52192d90b1214b499a8bdd28ea16d42db89d50a6e11fc254807717be2f5c31583e7252a20d407d8849118e2cb497e8bd305be0b1c7da5335a8764b6696c8bd51a9e290ca5c8bd90a4615ec1e7933517be4e9499389d5095e01dc9e98bd6a66b4b646a793c914854b6696c8bdc9a9f520c5ef8d4f274a4cd26a7c53913aa353ca418bdf17aa160499a9327095e52e45eb8aaf17b20f3c057851f116601e45b65483a66a14e42da85390b0e2f643838521155e01645ea8d6908fe12bc25d8bd72906275299ad33517b957c630b83e10a661902af7c373158957b60e181eca61f4c3c85e55eb811220baaf4c3791589489601291612449485624c83cf2429579e0fb92c8abcb14ec394817d0b3a07eca9785550ab2156c28c93a7227a07b2af1c1fb1ad14ee62f1863b21f21c3417a93b899fb07a467e41af835e068428c403d835200f409292f2a91b0804a4655c182fa07ec6b8536d8d2257049b6522d8a5248b2af0c63109125122999c5272665577e99585e2a22b01b412050d18cf2178a65dd11521a11e363c687352a6e0cba404c2cb10121e5465d541d86d65072aeec7290f15273630d913e9327264c03d89ccabb717e41f04d698a7216e26b3cd691ace146243ec29510f9575e30d95d6abb319f422c55d7848609140358518a3171b748c55307a60e0ebaaeac28110f9508e00b800f01093d561518cce9ddb3bb47ac8f55048e3d5a776ceed03a23b4a776c1d11db2091c76a4ee3802e508a37cceed05320a1477146f38de61be41895437836202223d7c0950fde038c3d78800a46f17e431f484b8a5a48da279c0ff00ee50da21bc1c103d9073e33484110b0a1a443ab859307ce481c9c7884b09e6210c43281cf086d574e103952ea73f212407d81b7273d382e2588e0aaba305fc0fb80e903d938de2428e36a9cb3f1ca728fbe82c3))))) (q (q (q (ReplayFast.packedGroup 6 0x36c7a64d7589720324aec4d498b163522692c3c7002a0f2c0108589239212d4298870108aa19f40664cc781ee07d2661c37312051be669286f8989707ecab54c2f8d2210d2616c96d04122382609cb69080d303629b91c897ff50d47f04b77a4924decb154b758a4e57ca5a0c5871a91281629a93f093c308042da48ff8b2e14dc81548b1ac0a5822431c5650abe146241ac5890b6113f633d919489e714dc3a9443587ce0f3c6ba44139ed6074478c43eb83d228e21f4c29b199502661dd809917fd0e6619f8c16869f1dcc92688c0837319a455f4099837213f41ce8435069e27b404c8c4d220a2b2c2c48c3111620d0c52a4099873a02641a78c4b086a0e648b58c3087330e741a785890732574c52a439987320e741a78c090132312c27e94b713d90d3e0dc83992c8a02641a781b906e62b1a1a7c1b9255e232c43888c9238a43cc42187250eba164c21a851f098e20d40bb922710c60f141f583e90afa0d3c993847f09e619a41e78e0706e61dcc218815f02b223fc381870908250d3e1a781b8906b06e41b98809867a283a279c3731592355c55f4435a97206e41b98ac2869f0dcc56441b9872a0e645fc839d18321c9404c8c1509fa27741be94b9182206e42dc85b5157611fc2c49309181a232433480af10860f3c21a41b98a7214dc52394b7182d026604c839516e230b427e839501322774609820100f252e4608943b181a0e645fc8177037207ae28f91b91c0d06e60ae8aba8133304c100943b0b3e13f41ca839907720cf40448099288612bc2ab855b0b72547cb2385030a0e08fc23b847501de03c435595ff05be06e40f5834f043e0bfc1188c2f02a6009461a88d4869f0ac4367888a83d713cc4e041b98616431415740999826080427e833d01120ee4a5c943b0d5e0e641ce837d069e156c0e181eb0b6a281428d81b90132398c72592dd0b77040c7204099940a156c88280892c8e20d47318099001a011411e8e5d1012397c123817716dd0d3e609820109fa0cf404483b9297250ec3578399073a0df42ce91c703da141c0b9850d030616d49f78a050ae20d3c404800f07ba02247318e5f1c36392c069809b04ea30bc73082ff1cba091c2dd434f82aa587c0b88301067e010cb2389e11c82330c663818f1cce39943e18427069d20265028089101239047318e511682392a404c0d3019e09d402288090a560cfcb238523187d202650280890766591c7318e5f1c96065c72e87c3048e21245ba8b7710124a6a8e3cc13040213f419e8089297250ec1cc839d140a481c8e3800f012e0f7470d51c7a38e03da903d5cd209253040b851c7a97200341ee80892092033c5028e1b9cce390472881d1186f2afc1e78ac2906b390472881d1106a2b22617ce61069a3992502cc351326262429181b893c70034a6049e1986230bc7178c2888cf0f9c1e78411080e4aa42334869908e10ca0dcc9db13da26844c489e513c228144f181770eba1c940dc84c70afe21a2458c1b90a5a0f3c057815d116130d603c80771465304e1dd8bff872a0e741be833f17fe30646099333182d30b619e8a4697ff0cf419f8399073a57bc1be8bff14aa4ccc5294bff8a520df45ff94912666301a5ffcc09159631341dc951317012ff6392922d141d29661b98c1089fb590c27e839510cb57bc6094797abd20b7a27ed64903fa0e641ce8e0b0f2e219452c817709fa312c6248c350b261c948e38c3d158e51d4263852302ba30b497c8e0689fb0b5c9d284bb2876313461b94b90b7230bc2c98725187e146c27e4a59980a4e9460348658f2e382cb2481fd072a0e641ce837d17fe21945fc8c09180a1d740dc8593267650ec46494b917fa109460048658a5e0df4a5c8a59097651d4a5c87230b0a499c6088c33188230a43ae81b9255e164420884811192386c4324bffac9214bc0fe839d06fa52e441a4a5998964b4461e483595964b4456147979c1659240fe839507320e741be879717f230245ff875d0d221dec46588cd10e2213c19f9207180d1e5eb2481fd072a0e741be8797106a0cfc1b98c1690970cfc61f48358e46499c41a94b9188120d6297837d0eae212a3cbcacb0e4a4e8c4658871067e489c56444fd89020f9c263857b079e1e5c42f84fd108620d44278a58a40f51d4b2592072a7a2ff2b25d53d17fd592619e8395148e591e1b98a0eac87590c19e839d06fa0cfcb238a53189a14a4a485647ac8e0cf41ca837d2616233c8f596490f961f5ab24c52706fa591c3ab8ddf0c622a62b23d643073a0ee419e81fd14aa2e0456595138f9621dc7da88712406544ab21c3992c860cfc603564586e62ae2b21c33d073229141ce8c09072a2fe43ae837d2676233c8f587cb1571290e19e8b6d148605dc55782df0a521f2c43b92032909590601f8086a80b5014467484b8c56377a415c1771055151e1c381771096151c3e1535782e64d32415c0770a5a20ac0cb454b87ce122c348854b26ad58fe1e7906eaa830554aa0563d8ad611529f8c16d09d148160ba9204863b05e49f8831c8f63121c3d851f9808647e40b8563b895e16e252cc40700e22962b1cc1ff2749503e1f3869101b6503c9ef5637a68e218c2a493deac6b1524431525b836e1f3e3e7925aa42f14b490b4cbb87ce32ea9c5c0db091a0f9c0ba938b10953a760ba8e9cac671624ae955598962) (ReplayFast.packedGroup 6 0x4552279c72909e5278608e945089b3148c26c4985807e567a494c3cb12512606697848292ff34c424140a38ac6028a4bec2a71a1d25ee1568d1e8843029c21047118b161c424bcccfb090525de682848292e735842414965a27e17448be4961890649ea0cac52d0329257e2c0918892a7121471d49518a4249924a7c57b283d24f60648c849253565c24147778a4a4c0a235c777247611aa48cc49d2b91245ea79889692271d948b8490fa172408c12b8ebc92171264252867087630ea404c83b0920f162ca8548f9a7b2421a47ac55b287123ce111800f0042028487b48e5845a2392478cfd5085e3f22476cfb111da1ad435c8fda91db3ebc3588fac91cb07c40e1826a91c73c84859829720310c667e18fbb1f420c647c848e196aa1c1c5ac48d38af22f123e7d2290a2e47d227cc39501da525206fc20501bd120e96e8939067a5244241890309f206dc3e783310e72254c8ff89848f9f50d492494352922120c48184f911d20e5c3e783c7236614144a288d30dfe434a469d1ab12591f3e46983310f9e23a2469c70712851f3e928891312fd13e6a48873b0bbe17344788719245a177c2e694910e7623c41e38719192e0554a1a8b410b0e14c437f8483120624f43e791dd0b62240c24181b7292224f423f84f911c62394295862b0a961c7c78544f991a611a427c88f691a723e427cc52b11d911a606d936d08d213e49ef47cf878e325c0aa8d2521c211fc3e7852f11c2496c46a47cf836e234c3e788f291e3240c49e949109060cf41e38d5d11e2241c47a8d252be523d6295897d0c56122c383897b11ea05d4485938313c9242e2ed85cd1ab5241e1d9890b121e3494483490f802a0f1c6ae802302e223cc0ae9421185a3d72483c015078e357401181710e7651f448388f702ea05749788f6908023db2485c3c71aba1cec4bd8d25130251f4483c62b217923c61f383c71aba14ac2c8848111e2241c47a91c704120cc46bc8fd712a212ec391853d2a66245a483c481002a0f1c6ae802302e20f3c9e68fcf1ed202bc104815d11a523c6383848108461cec2ed85cd11ea471c10488f10d0225f4a3e922a91e3082425d8fd891c3238447988ed891a4e32475c53904151ce6496943f1295120e39c8cc3292223ac48588ed0e7600542ef80230b9a120c4b0871902e21c1c0ae8f728907330c39c891b0906259448585310b0e0ddc4f0895e8e7325e448d802100361ce48e5890724bd239e03b8e48903b1c1c6f74739903a24f46619491123623ac39c88e70a2e532c8fa8d2b0e7651f44948fdc903b330ca48891b11d61ce447385072ac6524448d88eb038a1ce42838cc311ce207402c8021003623c407b948c91e3005400d80830042033c478896d121e470c46f481d9986524448d88eb0e7205cc473894f0e760f1c00a85df004617347e894b902e2246438c8f5f1fd2134c40e88f492b71b7c2dc494f92361ce4482c51726f5239e28b817303ce253c9bc890506ee239a482c3c7103a24644ad8c971aba1c8c98a481d802a008c010801b120a1c7c1c38dc1103a232a4a7c201078e23c44a7890f0e46366c4b98c97262a357239cc91b0042006c39c83a324524d34483c1ff01ed1ce648d88eb0b3a524439d87390a3614c496e8907242643544b9897706fa4b42483c1ff0402237c478894f12e6243c03b817725e123ae48d859d29221cec0be88eb120e25e429c92bf0e7125e62418944920f246c66388eb9236120c66189651986524447594c112bd152e42688cb0a9523ae2ce853903f61cec733855b2ba5120e48d95ef1986120c6c489308907330c24189308a7b1c8c0bb885e89075244293859f0b3a1cec49e802100360e5424181fd12f214f424485a910e603dc92f934d11d605cc28b890729222ddc8dc490787ce149c2c8871f10be131c4a148eb92f2120c0fe949111d6241c4894979890607f41ca83c70042006c07b934d0a0e48ca272d1ed06221392241c3950042006ca4a80f7072a525498b850f23960f1c1e585db004217349bd83c102420b4416b826f0d06120ca59845c89075244293859f127a25e4241902b0e3e21dc43887450c62248298bd2130a0e4c5aaf9c70712f550962698ed0a62f0e541e39233a4660c3c2728303249d48ce1e390d389d247b4180924e920f5244293924d219e21dc919887121a6241a489c9512356244a475d49111ce15e449e81fd11a6124491988ea9dbf0de4a1248eb9dbe23aa926c15d262d24161bb89049307493443b491993062464a0b88f8abdf4b7449c52a9abf65252663c3a3038a008400d817d2bce331a8eec5db0baa1a9c8db4d258b12216c6924d5b9ab6477495453a584124e923bfc3910e4a1dfc86655e99eee3ebaaecc335125957361a188e8aad71ca4a01551390fe1ee408a54dd879e24eaa60c3771215524697c8948a86b330c49853f18c5e4a5299dc3c70a66162c38a91eca5f34b7419f8938a5bb0ddc48152a9878e0f2c25b858908ad4a6e0e2948ca467008400d80f724bd48b610494b8a40f115422b91dd81921a0a733ce67073a36e2733d1dd1ccd471e48989e500ee1ec21b5c36b192d24a63158631125146e6383898292fb1c1c4c0448392b626144be89830e46120c383956ea07f40fc1448ff8a32b0b1c1db502ba9ba44644bd4f6b819e48ca733c17d0e7139860ff94749c37)) (q (ReplayFast.packedGroup 6 0x169e2ab847489eb13d478c90a3085a42a2237c5990a1211bc2b744f589ea42cc2158f2a89eb10a42178f20878f0284079438183d20ef4094838104150e16438920325390e060f483bd06660eba18cc6a5233a1fc2122c5650a1615541de812903d2082c10885390f0a230c2d841f98b7a09920ecc72d0e520eba0b8c3591a4505460a88170822f3b347814083838a4f9a011c3db278a443200ac117128a4be44a4824508fe15dc00a894b17c2248200ac023002a24e2011c3c909060f2c011869f08fa036412292f91292045c4a2852708fe15dc2d1887f0f7212cc46a90ed124100560118483048a12cc46a81d9095624ec00a80210036240c06780af1dc207e4474808311cd076697c8949022e25142418023048a12ac49d8575096623541e583c90042006c48d80f308fa225c345869f0db221cc4a587390fba076449c837d07820cdc1064245822e251412284a306322352122c02312f2252c08b8945048a24e424183c9079611d434583811292545c43991d31b8257621c0c5770a4e47549ac4245848a0c6624183cb079211dc076891b004625e44a584750d16036408b89450eae14944819375263621cc27d94b4848b235408b8945048a128c7ec4245925207e408b894511d2235400a801b094601dc0418eb2822f008c24184af022e4b7449c8209040224a20cdc7072aad045e24183c90796008c25784750d16442c4a593270d1225244a1875726b21484383857d119243cc8e284d50ee6198c4b994dc8047120c011819b127612a42c485b70906008c0cd893b09520f1c1e5858908ae0f248818117023e24a46d795ee83370c644a386690b9a176c2118681048a045c0118483078e005400d872911fe0e044a190e1192e12c40cd88d511d2020c03b8ebc8703251c33485cd0bb6108c34083c727a1091612283199292251c33485cd0bb6108c34080230906005401085d5120634ac25888d5019e18e4057862b1e4509164a386690b9a176c21186810046120c1e38015004252e499389430962240c06788d5015e0f3c78b41178906008c1e483cb0bb61754352847512fe235400d8015022e23a40418077090612a449d88d5002a008448180cf2561045e011897f09060f241e585db0baa1a9423a84a91276235400d8021130203cc00a81fb1ed6240a011c9470906251408b8023127209144c0894b01b203b448d84f5256909160118939022e17342ed8947128a120c1e583c9048a246c076847d08ee1a2c23f84ad1a4a1494a8b893b0d0221dc43c920311460db43628931038a4bf41d185a703ea23a42008173032d09160118939022e251c4a2848307960f242508245127612b46978477120624c406c838111a509162e685db128e251408b802312721284a8b8879114621cc07d848307960f24211836d0cd21a044988319070a11f434582448b4f19a41e390a8870b120c06c846d070a554c496431989060f1c1e583c908ee11d47ea909f0d16048c36284011d61008e4a289470942008c48d811709060f2c1e48319095a11dc48180d9198e05d40bc88e9066e24b218cc1170b9a176c4a3848307960f2449d8681063219a423a847d02563f9218cc68b128e251449d900d10f2228c2508669048b1b1431789208047045c24183cb0bb6177c01183c9004217542e6801b01da07f4a88809908fa11dc4c09495048a0bf4256827329fa349418c4117928e120c1e583c9022e24ec2628d3108e9045eaf785a70baa176c4a3894511aa1ddc43c88a310ee21c4253871901b2045c352894b0d92252438f92268d93251446a877710fe1ee44818877240620cc43a90f310e6474c25380150046006c364892b11d2020c99d8077128605c40ae84d91cb21ae4884492b890616646708d89125a4abc49846c9a6c6573208bd5ef022e356c4a441178b4e57bc2ea85cd128e23544a284a70eee21dc43c88a30e321cec31c8903128a15dc46a81171a3e512a08bc0d90132251446a877710fe1ee42538483078e0f2c33186c908da529435a811726c602ac474845d0ab636e2364c6630d9224aa38cc94709060f2c1e4847d13021a2c6ad89490e3255b2495c37312611c661e48483079611f43458477240620cc43889470baa173439d87188b4f17542e68947128a2354af7877710f2228c43b9203106621c4253848307960f24010801b01e624a423e8981098a1a2c2d38d5b12921c6631c862b0d961c644958d4911d11c664a4862b0bbe17344a187190e0e48740838f509ab746d4a1a45a78792120c1e5801b004203cc2d3847c9a6319a42d34d2f89060f2c1e4847701da246c2ea85cd0bb6251423a86a501b20f1c90389030ab6162c4a1851d263605e46e3892c9a5725244a3848307920f2c23a85d50b9a53f449d8639222d349624183cb07924fec25689470cd224ea495c47f0a5e19a449d858b25d91b264a2857709060f1c1e583c908ee25e406c89470cd219ac49d892b08aa116406489030ab6162c05588d51252250c25383a32a2e49ac43a8d0521e646d46dc8949249623a22d3c68b11aa251425385770b4e21e445186c91a3f0b1449045a78b4e2512682c939128e0b1c46a4b2d80622cb267dc1fd2595331e2bc931899871484a6145418a4e1502642c57d12a130b628e924c978b14bca2a43eb81420faa39fc57b0e7d2dde2ba93da96b3148cafb4b418546) (q (ReplayFast.packedGroup 6 0x389a12fc2370436373c12f828d03a20c3467682cb05461db467342cb8992448c55a84d319b9097e10d8dcf0b8e00fc11a84cb099e088c030802504ce223c1998984846f086c6e782370596171c30d8d4b04b23304186803f1aa608d4151825e8597086c6e78237044613342658bb9198209646a5830d0bf6354c2f1865504bf1db46a642378446133426584c911ce34f4145825504a6352c66089cd0c36547468c8d47011e040c2f9822f0fd61eac05b82630caa4a3a02bcd550436373c11182cb00ae4d1415c80ab056e54dc2ef81d11b7e2a64070c24711a9015e165828d03a2015c07082371a3a34841298621177232f211bc2cb11ce086c6e782b90156023c08191690f4e1f9c11b82b706a236145968db6846f088c2ef8237104e18846c282551b6508de18987fd1b0a038e190864481c3015c14682cb11ce086c6e7865b04460ae405584cd099603848b487a70f521f9c41195351b0a18841a8880d0bc60adc1a385fd06f60c4c1da916d1b21038632d8223057213342658d1d1a4208a43108351101a1fa42f182b7068e208c2fe837b06260ed48b68d2880af086c6e782cb11ce0a34111865b00ae0a3468e91690f4e1e540708d99049e273a070c5df04be36743b68da080af1a2c12382290fc61fac3f287f30f5a1eac4038d37011e040c02b8d7b22d202dc1669159046e0384071861321ae1044242937308c9203631095a50d550d4631095a68597086c6e782cb1aaa0a3418682230cb623a40e88351155e0a8c54c824f100b1db471043519c4e093c54c42cb8596588410d8dcf061a0bfc6de8d3f100a0d449a2480583a20a344028347005e36f46d48d2119e645a43d58816900b23fca718dbd06a30a8c3b68db685970bfc10d8dcf0446196c47485670aca142c28683630b8223fc197828d059636ac69f8da91a420ed401781d106920d448b442cb851a15942b38363100a20341658d4305460d2418b8be2900b34a46f98805049e55244e7480d83a220346938349062e2b32406c3b503a200bc14691690f521eac411880d06f645641a4824f1bc923fe32d8223099a132c31085e30466538a474c4cd099618542fd85e2859734646a582cb1a9920166a28bcd1a511e7e0e8837a8597040c35f8e0284c735342178d4684bf133426593f484370b2c40282cb043609ec049803104c61e7c474830311fe354c2f8822f0fc61fac3fc87ab04be02d2474c031044a09ec049830311d2177c47f95a30f4e1f9caea822f0be238c247fc2c516d923a657b8e288ffb1e8411785f11c4d1e7e113825d057202ac157426384c6089c3cf82cb043609ec12e82b90156159c2b282af11d2246c3fe87e72a6a091c481834706ca588447f8d3e92072adc26684cf05fa240c5f5491b84f62adc12fc2cb04f6024c26684cf04be0d1c17e890386625072474c6d11c69098e018827b012617b4131822e91cf00c40178d3c912f1324aa8479f9aaa074413d80ab0aaa097415c879f0566158c22d8ab30596225c17f802f04f6024c26488e7022210ac21695a31b3a380471087a72a3a1f9c67382530451239e2648e0f1c26365c596842f021a37f4a8e8cde912f09ec055855504ba0ae43cf82b30ac6116c55982cb05fe0c0c44b8e130eda386244bc02f04f6024c088842d2b4636743d387e70f411e7e70e82cb04360744049802f022209ec05a87a70fce1e7c3d0880585fe368a3cfc2250bbe38a2165c8e91bd9098e13187e284370b2c10d88e904f6024c3cf8de91a8636a4696802f03a21ff440087950f560154ad1916919ae358c07f8d2700ba225a3cfc2ff059709ec12e82b901560abc165915b1a790b2e15c80ab04ba086c474879f055e09ec264830305962014123825504a636f46d98ccd03a2547455a84d31b59201613d8b6c8f3f09ec0498de91b52363c69682471a01086e474827b0126086c1d983b5059600bc0e8879f1bd237846b18d2d10021eacad19169021a349c66b81ab11cd1e7e0e8827b04ba0ae405582ff055e2aba165c8e904f6024c6a18d511a5a0bfc18187fd1a7a354c3f3879e843723a413d80931236186c10d8d431aa2352c69686b90ff22014165825505fe34f210dc27b012600bc8af81d104360d1c4908d2d120620046f087ab22d2349c494c323181d248626684cf1251246e474891b12420d1c10d49299bd24b046fa492184f6024c4818de91a5a20043d595a3021a2ee466b491b923623a46a182ed047d246e4748d4312071334267832105f90d461a8837a91ff09ec049825f043620041608bba91d315942b3825d05c60d9c1a6827b0126097c40087ab1aaa074410d95a305822a72473c1e90246082a413c4cd09964fb2401c1e9041d1a4e3728bca8c9b193469686b90c1a200c413869291ab093c6cc47ff99e61e643ff825e84c71fe413148d381fe040c042805d1a31225e01f95be8fe3450440a47dd82464bca3c1c04122911ce62fa86db0c79177e30a85de8e330c8c40546c9828216c22efc4cd099617d49f545db8da6175632786a68b9b158c26485550e020f72280c4ff0a0116f62de8299050a3bd22decf090506410a1c0d03b217a0944760401b8036008407941af835e07a41de8cfd0252084425782e0848b147c92241af870207a40948cfd0b320ef41058211048a14e42d885570ab216f43c28473035d16f6289878308e9) (ReplayFast.packedGroup 6 0xdcc4864b93992e111c87048998d3a22625a2c4952a2d2cde2ad83669657421c81382531d812ad681f827d15692bde2e5924695a309f4747432d87960cb24a3c5570ab602a24a2c945128e411255ad03f04f24012559d1d728b209e480549cf87920f2c23a8482939327244e78279051e3ff24e7d009050a3fda4e4c289052a40ca4c2c2f322ad24ee04d893a92ff026c138497988ea25de9a293f308ed25ce5678ad10e7e2b4a4a7d447046909162bd824492971ba430a86ec865b0f241968482929306dc0ba91e903a5251e1418f0c928b09e41468efe8b7b16f413c828f051a3bf24a1c01d0022035249dc03b01a924e65bd8b8116fe28ccab98b16926317ec30094d0925b4f047da432d896611da195c32d06561bf45de492b9eee3e82490c0a503d9247e29385a29237105ca8f49038c9e1b3c8c148ff8c2e18fa066c01d0022033247ec0472bb523c6208894e91d30ae408981071d8d22162e393488c7746d41cb863b22861ccc9de4823a36a2dfa3face5d0496397a3f4c4a727fe432a3cfc5892ae91e6e5958b2710aa2c8a3ccc5d322b90c5e5b78b71071a2e02114c3b906620c5c1148fc700af015c5b74229862e0cc41dc827507663f1c48f8b6f1702585c1c68228862f0cf451983b91f8e0b4c168833116fa0cfc13a83b316de1e6458b838b16e246dc32282299f2e0c5c7df830105fe0c0c7af8f871fd200d4114876d0fd23f9441182ab0f3e3b823ccce8b1b5e372c9c391fd17362e7c4e290cb25d621dc3f08b9886870cf4044431b85ea1bf20abc58b0a6647b2029cb1706862dc2005c723235637140ab8dc300a6002c3cd87990fea33cc442831a86870d0c1b98aa686872dbc1a191df06e62aaa1a1cb6f06862dc226cd0f309b10d0e1b988e9153a2a9c1458343141923a64738a9d06da2a7a473c37306ee2e4a46ac3df09d1234e0ae92692469224e16b88fa880b5594202488789364bba441c38728ad2206a899118904f4dbc94086c4903314dc6dd480d8ec60da2136c26f27e609b40e4856e89e3142c27848079b0607d2402c71b09ee4c123fecd5d245e45fa3f9c4af264d1fc6296883324064cfa041c3a301051f963588b368f5b028407b47a99f5639a40868eda8f2b3f647e8842b1dc11e4e29983e08ebf088c9f18b448de3162c92c46b58b164b52349c4f5157d19c64788eda8c4f52dc4f246118e2e47c22f5c75f0ec24784a5145dfa77e0034a50453fa68e4f7a232c67d0192116a1e1c66919350cbe8cf832e80370f24241897700361a7c23e42e98ab216d2165c39d03fa588a145c1bf2345098e99481f484bf0044042423783ce0e9a0cac07b0c5e065210dc53f0d090386254841726d24b5205bcbf117de1a445fa405797020e4458b402981c200a405b82b90156015c15b8b6c80af015c070802911ce02dc11b821b1b9e1594285878504521fac3d587e910461f8c4078d5503a245a469b825f06f60d1c887425f87660ed46bf8df903d2443c1d7834706aa0c5440a8dec846f00a46d142198ba244fa05bc0290516368a014c02901c2015c10d8dcf051a2db415180b71a9638840e88e25043102de02b80e1005202dc10d8dcf051a2db41518237043207446a88d4d04c618342f3825f1102454a10cc2b90431098e26488111a8d08de15c86bf1c5902de146802901c2015c10d8dcf05722db415180b71a9a38b40e882198dca2aa205bc21b1b9e03845b682a30052015c15c84c91c4a0bfc18680b7043238e47138deb0c1a179c0e8814f154a2aa447e86e708fe08dc378956f190a2a9c21784b5154108de10e86471106221c448881904be0ba43918c8484331cec2648692816f1db46a940559a9a38c42698e00805300a410c82cd01c2015413181d11c1213241e78aa480ab333c13a803f0156155410c8563059a11740708057154207446a88d4d1a8e34ec2f5825f0066224c3d588d3139202dc091808f1a3100a605585550432158c166845d01c200a46608cdd19ce07442178aa08053086416680291c1210bc71a4029851a02ac2aa82190ac60b3422e80e100ae2a840e88d511a9a00a46a385eb04bd00a6014810d111a224c3f987ab00aa02dc69f808f0c3644fc68c42198436373c15180e1051a2db2070c0570436373c284850b046e119412680e104320b2c1518627199e33ba10cc465048e368a070c28d08ca093412382b90156158c2648555043234f40708cc91b3a547422e8d95085e0adcac04219851a119402b82ff061a02ac2aa8563059a117471a82190bbe35446a38d431aa6184432383c30bd6097c377914a8bbf07443b685df1c09119611b8dbe84bf1ad4323842f0ce108de12f8237051a119430d81d10996202c18a879506420c8c6c787931b211e5618a825506420c8c6f28df30f270d241da87f08997132c12a825319c5132e66482591b31119612f8237177208fc0e884cb06461192265c3b506622af2232cd9104a6336212fc21b1b9e097c11b8465061a132a2efc42f157d132e16582232b4a132c673876d19d9132e26584cf007e3422232c2cb04b20c340e8828d005e119471382ff139a0b346f58d351c0a08740a7808f00a645a41e1879288cb1db471a42cd89922042165c223099a132c32a86010bc5097e11b821b1b9e132430d825f04b20c34713828d03a20b2c1519123156a134c6ff42cb900a)))) (q (q (ReplayFast.packedGroup 6 0x3f643ca842d08bd02de3548fe7016e0b441e081d106fa517c59c41cf890a073a46bc0dd04120e5c3b1934f236646dc2ad85050e6616e425890ff06c920963488c3c903330a44f280af00ee3b84a418e708a971a14069954726b9124e3949519197d11ae1d98ede81bb0374561438f815e246206eca4d067e30ec1988493071e11ac06e8c0088d70cdc1c78493066230ec61487cb06f221dc901858308d64e7c4f2849d19be152c5bb8b788a972e2c2a584fb2191152e6648c0488d711ac5f24493949a0cc42498c3b1982310229fc5690ad60d8a249c38f187649248da8763072e1f2c43b920310e21c8424991b717be1a7c24185eb06f2300461f917b16f237146e182d304665382249c38f066e30ec92491b51852160c66c8c0088d72fcc5f88df116d90e3e19f838e88d3172433d82331a2d0e3e5618c3b066e30a42c0837314c631ec41d8b98871702641e043379a1216241c58493269e50ec19b84690a7236242d9838f16c22d94254862b0e3e2f2c5ae4469866e3424249838b08d20e3ea1d8d570b124d3c65a8cb916c61d5c8e59213253631a428380d90e4a482c2d989e509520e3c6554469866e3424249943b071616249a7846908d6484c94d850702e6036490585b313ca12a429f944d0eae152c53d92c51781152e1c78a75296e319229fccb7103229fa235d44d16c22d9491388ab10e2474c2a5935911ae2d72234c3371a120e2cb098b38866f3424249943b1aae0e2c2c4934f104a549c29c89e50b6612a419b8b0b161a2c3c58088fd0eae1c7c06d846a866f279419b8a2d036e14fc0db9219180a11a4632453f8a5651346358cad02f214fa412cd09092650ec6ab838b0b124d3c4128a1b16162c34587862b11fa4d6446588711b8a0cc456948fd8d161a4470a8b00904b34242498d57187e3424249838b0b124d3c19888fd06623424249838b0b124d3ca268175258a310490c8b8a89272b0c1d98d09040e16241c58493096a20d428291b3104a3b7a47eca7914b5209633e82d30ebb252c374875d082e338a40cd4b718d5124e684820913ca081c2118cfd0926209450d8b09161a20649c58b00904b124c6848201071620945b08cb5236a32dc90c83311809209668482011672124c684838b104a081c47e8a7d14b646d453cd21914fd23f60db820913ca16240ba88fd145a2064991847f18824864a078c64945b32e490c8c6891fb05d410489e5236a0e5c3b187870a0a1c6c6dd852d0a7e32aa412c4931a120e2c1038a4d036e08244f2858902ea23f461f88192646209461948fda3363102249cd090412279410383310926286c58594b715a5124e68482011672108c67e8d0907160cc42498627836e31048ff8c0089271cec1048201040e0e5c3b187870a0a20d46dd84930c4e2d82249c52b0e76279494989930c823aec3158a7b18f232a2234c49308d10e2e1c58c10904b11fca07438b9a121624ae98d09104a50ec1c58c3c904b34241c58201104a23f460683731a3123f653d8b6102ea2ea49368c05067232d2412cc410716108c67e8d090b1236bcae98825041227941b98b09161612d48858b0101f2123470d48258b1216dca3a943b0952279453d8b61271632a23aec6ed08aa23f422d45eb8bd6361a313ca2d168e189c5b1438f8d2211aa1c5c38b2c6634221c5c38f06620cfc6848daf071651d41a189931ce10e2e357864104120eec1a189931d4e3aec321862b071631a21c7cc41067e0cc4357842319fa20941c78a790eba29f452d862b0a5656da53cc6af0c8251e46348bc302ee4abc296807b26950e3e5af820107760d0c4c986411d763a9c1c78642904b29e46588c67104a18b45df4b5f841207f453c8cb1196622a45af4d1994362a3c4548b0c9a13108c67e8c3a9a030824a3a4a2d94f208045164b09961208045474cfd80162b0a65ec527197933b62bc943299cf15642b4845699c710643564ce1897219f46ba951d0dd9337e634961b178533760bb8de280170dcc0054cd9987e30f46f88b7899af07f41e0400b80162b0a666c1f72395002e005815a998f19cc8684b23aa0e2d34559400b867a002a4a0c6cd0eda1cf249fc8111279002e561800b02b51e3617687630f19206e6f184fb25650b8e24795ac80170cc4614800b02b62b0a0bdc0c1254d056e1bb8c1e801730446008ac3149a002c0ad80dd0f9621dc901887110e6206c294893f187e1c8c6e28b7902f649bc1718cb6927f46d4620484b888e0ada0adc7cb10ee21c439280dd187a489c42540dd872a1c843e58877240621c419f8c3f1b8a370c5bc961b04b209444f281fd05ae585c7c5400b949a1f2c43b8871198e002c61e8c41236a560c61f400b8f9621dc901887110e6206c0bb852916464c6c06c8c41127e2504ac791b5186630fc06e94bb02b6002a591d20310e22d948da8b63253a2c8a27cc1fd09f10b8e17180829983331c6608b4699934acc5c54cc797222ce2660d44f252132f6abb91d923292416482922889e31d8c2784c9ba1c6370a278c1c50b3a0e8c9bd84f121d12fd68d391ce97df2fbc14a82991dd52fbe791829320352fae15b82af170a4c925f1c42102e12f8668993f8979b44ac2724bcba776152a1f9c329064e0fca2a2d38f0a8a4e425dec52d00f64fc25ddc53903f605f40d9490d8b124962484c90d12120ddc4ae490d86da) (ReplayFast.packedGroup 6 0x34ee6c791b71b6121be6db91868c67449c2f3460f986a34ec4c445e98c1e17a4319886f2a5137b63c29403297d37a628293ee9bcb04dc2ac85b09bc3196c9cb4dcd8a622f326e5d2db110a1ab26dec58921cd350e03b8a2294b712c452d4aa39a862b1a37ec21f2402479c17f86fc95032a8c5404db9aace2af26dbc59d21d536ce98681f49b5b18743564dab8d3e120c34d8697247e1d7c2f54da98c2a17ec31f4da18b82196c32f8f9c96f30d7437d82fc817b34bc54240b996f2140c6dd40038172000c05e4d998a1615943c24d9780c2356a6cac0ff01e5361e11190f92b6109fe13f8d869b270a6c16e4d918536196c4a74d8f8cb636126c3c03122e5361614e940a97ef024c5fb80ba9af30a848d04d61865214626adc03b026602126abc6010552332a6aac29b2689354617f835e99ff267c03b8a0c935b26b403b8a1e965f2cbc67f4d4fa1e60912236c46d21fd352ea788c209a932afc2408ac09a6334c450d4d4780f228326a2cabd07072aec1c18aca9a872af416389a085930b245654ca38916125c6514d3f8742288269ec07b138926364c68079146d34ee03d89c09a6b57e45554d31944257e4511499580f22652551c99f141a4e2c5514d2f9342036c5604d2d879e2bfa695c6550cbe035c1394ab795e21c1c575466f9a562adc3378afa9a5719ac9ee41b983722b1a693c65f22a12c465888af897ef44b469643c38786321a5f6cd2717ee19a45f647698b961764341465d8cba1da258fcb1f16a1347603b852d1066480c68e4d2983fa0e2a693c66b0cde329a692c24d1fe9348e2e592b89a4306dc8ff8c029a3f0ddc60e49c780ee01ec4e34c2398461a4460e4cb7a1f232da68ed33d242d1516245852d0e4a1a441f385449a331f1490b4d178fc2232a684c377184533f61bb8c2499c70ddc6134cdf86ee2922403c59d100d260624180ed065a260266cd3d5056d32fe0078cbe85c71a4417148fb85aa032447d4cc98afe160c6144cc7a1464edc7904cc1a092373265fc41b0e0132e66638454996f50f41b24cb580ee31a603c8a34922f128c48b431d87220c725afcb5f1849273e4e78d928fcb030463445e78bce1f921b4c76306d10c6e3b2831a87d7048c1f54b598afe2d62575c0b315d505ae29a816a8abb011c9c940a38aba028a659c69b0d2e1a7c24185e29963171caf8472b8e56451a656c2212c2d32ae0388d4e9763120496c45bb9d862ec408385ba943b161c29882b70562026cabf4737838a161c298859709920bb40c4839f0e420cbc2a3c76514390d862978546865f0d8439b832e9953040c7274c7b86e63052219c1552a7210ca635c717103d241e17992fa82df05bc4834c69897244a220ec69904d21072633c5990e6e510261ec4111879281638b83d9140931969bd8b0f16721ccc07690ff17a12356acc88d498830c949394361a1f20d842f14c3f8b0e4ada06ec0dd1b81119625c8464987b1204998416b82d6241a406d161004a099c4064c3b8a661c5499a4c338d3e4e9a608d0f92bbd3006395920121f24caa5fad2590ece43e4900944097e747cc185893c970b13245c2913a97e3125496b4be588ee120a4aac67712a92f5689c868297970324072841b04ce43c25e1ca790b65119e28f848108cd24fe49f8d7491af162446b4bc1893253ba5dfc72b0e4e13f25ded21914890dfe1bf8c08975315542b1845c887b005401240d3887a034a5ccc0ed25f92cbe1d9838717122cba5c5c38717e903862c480e096f312a49214b778a32467c88a4191832203649ab4b6583a2046a1bfc37f18312d8e1c38a4490d7147c4354b218cfe2c825b0c1fb25912d7e5ea8c488f1b0f9c240887a874b0e943c64b5da6f62d7459c478d83121e3492f4b5d8e6643fa5a3c06f1fe52ce61d190e8961f4dec1d1851726990da61d181c506d12c267c58fad04a2398a53fc03b2846033a490c6ab0b8224824b0c43d089215ba0c5c18b12c1006e1e5801a949b174c5264a7da3f64e9a53dd19f227d29e62ad81ec94eb46bc2b2861694b7532431e4a4d8bb21a9a516c0ed2abd22ee07688ba9327122c5de49198b1a360a47ec4b71069235e25a958c8a7b16442979473091a0f9c3e18849297a14f2415c387105520963928e3690330db460847cd87464aa23cac1ff120919860ea820b0055189e3168de309f6436a2a5c37708d702cc60f445f977a01ec216c7cd107d107620e8660872709649554337a9aa0ac206ec8cf23d65172059c33d1586293406e80b314b20cdc6148393038a0e54100929b03de141c0c385b9097612bc4f280af294253a44c98e4087270e4c216833710310e4e059842d14b2117c1c982d72462189c59c445f8166588c216c0dd04120cdc21680b301ba0cdc4c98089095e2794ada8c28885b08244f28c2913262ce43d88c3288530bfc15840b7801a5112059cc3d066e30a405b89e5015e02cc52c80dd04020e5486a8507085216d41e094b3053a3b82214c9e5185202bc2a540b781ba29640598201072a4354283929b0b7204b4a4e40b3949a0cfc19b8c29016630f423589e500ee02bc33480b701123af41558e48816f279404486411d3e3aec162862b178502ce06e8a59066e235c1048c2901663b849db8fd1016e12c49938fd907fa10a48c240b78d523f9c6208825186502ce2968209185202ac05980b70962)) (q (ReplayFast.packedGroup 6 0xcc4abd887710e2291420a8a32822b02bc24e8527071e0e4c08a442586f255ec43b887110ea471429385790b1e1c1c5ba87730e7a073421285e68faf06443eb82cb06620cfc1b98a470f9621dc901881a91ef095c805481b8a1e27723ebc331067e1f5c1b98c19182e1f2c43b9333070a0c5a3e3c3931b85143e60b8b7119ba2fe21cec37313b906460c88941073a143c0e28dc7180a29443e588772406586c5be450f832231ea1cec19112821f1c0e28dc7180a020c3b1839d0e42531c287881b13d205dc5e8826704d209d404182f3073a1c840fe8a4309f21f3c914949505fe120c87f850700ca4c34a0985c71fe602cc15b816f0d01206e13a899711ee07f45218cfb13b228f2287c19112821f1c1ce850f1b991f1e0c8833f0f8e0cc44a08a51180a05dc29487cb10ee21c4901819700e227a413a8c05073a07f45218cad06e632044b48967173a371467d82311ce51f1e0c88bdc8a1f07f44f4419186622e0428784a72a2e21fc3dc887724060cfc4a0839d0f8e06445bf94b716dd064603a82c503211f1e3e38b7f06e652dc5c147c7894e545c43b92030af20dcc40d41918a52129c08d87e903a20642287c9411702275c28787cb10ee21c419f83730f8e27aca9e87cb10ee0e144e147c7874a2772287c7cb10ee480c438837312ae54f43e5887724060e74168833103fa0dcc4ab948f10ea43cc925854b0a1e1f1c5c14957873a07f419f8331195a523c168895702ee48d42a58c170a1f1c845e8808309f21f3c91494950a1e099c17f848321fe141c032930d0b8e05bc7f99177056d255e0fe833f06620b444ab8c53171e25640418cfb13b30bfc18080c51dd9275e5c0833f128215e4784833113ae27647588df113b527665eb89fa93af15e44ec89d71be22db24ebc37113ad2db61b88b6c93b30dc44ec4f09867e25041ce81fd1b9a0dcc60b87c71d630de45b647c78f8e1f2a6e6c7cf1d622f426bbc0ff1ed5308e3578c228bd3092c2f44d29883653aa5fbc27b17ed33869f4932e98930ddcac24437890235da1e5c3cb086d1d9e2c38dcc883b1d9c20e4c0181663c225fac59917e924fe2858c008ebf196c3af445f8a5a117a195c32b19ed00de01b893e8cc30ecc3304c0985aa338240dd61b1036314a5eecbdd06de30525f3c33f14a52e0619f8a530af20cc45228df1146525065c0894114a20cc460281770a520cfc3e58c4910ee2df443892030726065a5c0c9410af20cc45f38c0917022952604cd29066215e419f8c089a532624676c2c514652f9e15c8d28928325045f38a510f9621dc9018529066230144f4928b16f92f9e4a0837903fa0cc46028fb514870b44521494186622f9c4a0833f0af22e04604cc090af2534c603955b16dd30264f5871f256627025c0cc0913da50245c0494197ce0cfc4c48a5514a6129c67685270e3e28cc43b88790c5a21c4451894097d3303c11e818726992f9e1bc857906620cfc7e7939f14862f9c5f44fcf83fa0cc47da82d1148650427e4c4ab2a9e1b4ca984b5b8a5e521254bca9706ee2d6a7dfc1290dd13ea62ad925697cf2db4aad8be69ecb3d9483684d3210125762698fa886d30894111836912b93ec611194191171125624a800a98e74464a848c7295db1c54299875295232bb40158a909f570754afa4fa18c5e1cfa218c72308612d4e1bb8a2b16ae3c242a18b529f3b0ddc5fd4d77879e15ec6bb4f7380f2119a459cc371fa121a687080b28a9b21642a6886890bf01e467f4841a25e5544376443188220f9c240885f108210c2203c3cf00f6101a216c51f1165101e296842d080d32a66548e489edb092c7464f6b831a01d467f4d7787ce35da7b4cc3709a923367af96071fd1213e1f393cf2a7e213c27d88cd26113c866ae917f079a055479084069ebb0ddc4ef4f5187ce14ac2ca81790e4658dc9a14b0d8a962c322a2c7570a893c86943818e9e174c2c9d18c609c7715f471d496b86ee2aea488c96b06ee2442784cb5506ee2a3a4f8c9f106ee269277ec52b24b93bd6a008b589dbf032c93b4ecd8c5e483c4c94c239846309a0f5c07b03d53b1608681131e1d3b0e7318fad04ae3de2758d3452929298e8b58a6287070ddc1c14e9791421b3207ec90d01f9030e20d80c311ad22ce2bd88b29d1f164c39293771b81399e8318f01021e3a5a72cc377150938fe7eb8fb3022639ba71dc581185138e61bb8aca9c6f042c0888e3e9c6b043c76243f787ee217a718c077149138b61bb8ac89c4f0e245424e2588f611e428185570b65358603c807b13310a06852901105024132657d59d147d329e1bb8a988757195414f83ab0d052fc60ba8529263515d62ba8bf0994b193c8c04ca3864e35825f2c601055a1a1a2e6c655054618044a74437994a329c2408cae814b166c3c080a4879712846514183830610da1e4c3c907962f920cec0410c7a17340ce8cb09bdf047c712439b9bde46dc1cd888e9c4b019c0f4942c913754dc6f781470966226a710c61b0c7938763108def23390eae2e385c90756090270dc27504dd386609794869c27026c150941a814b15bc0b880a50d55383e4ef8e0986ee2682684cd09158d380e02f90ee9c03156cb1e4dff877e0b826fec559229937e62ac937c9beb156c9da4aa997560ddc5544df398420ddc5624def8c421914120801724921aaa6d8c5fb2289) (q (ReplayFast.packedGroup 6 0x163e2c78a32893b39bc3b68e6c89130cc40db805309120cc424e833f0af201c424d84950b1f294c5228df114a114763909224893b0cc419f81cd00a60cc419f8721022a15e4168849d084a1d8c4c28bdf0c821254445830b061a0bfc118835f249e0a845a093c723e23d0c28185070a36203403780d92636294c27d81792566301224ec2d100a60cc419f85790b3e2fc44f9849b01b2190424a83c103a2163c0a380c9093a090c322851c8b1f11fc09b94c504b23c9a28ec47b079642bc12c9076893b222c17f8db506bd126e294817525a6527a244c37d072e122224ac5791466527c43b887116fe2dbca9e8b7c89230abc15b82690d0112264fa8425977a2952207c70f1b3d0e6622a8b4d08ad014e19e8373148e0cc40298398871f126c44395092a2d0cbe25c867d1aea0cbc376894b246d097e49785ea80a7002c2bc859f1076014a00cc01904bd05ae23485ea822b0cfc0b580b3022a433c43b8871071e46cc19e871b282a0fe4529438f867a0e3c08a80b3219e21d48798331081e492c52a440fa19e21d4879851d1bee492c522438f822a02cc28e8331189a37dc6034115867a0454059800b0e0e30b45134369867a08320e6c00b0b3e0de48bd416b867e02cc1b9816b06620cf405990cf10ea43cc0e681792826291a0e6ca572496314a0b5c00b067e2d3c3838c2d067a28a208acb3f00170644005837312ae167c1bb807f06d228f43bc95e70f9a2f4406c80a1022a03c40e689d5112a21fc3dc816a822b255c005819100fe167c51e95e70f9a03643b18333038a0ddc2ce8579022a275444a88731092290c26493d3187a103c97389e8822b255c005819100fe167c51e95e70f9a03643b181c506ee265c2ce8a0113fe225443988490849002e2448957147a167c0c8807f2bce1f3406c83770666275444a887710fe21c43dc838f0016316c08a8ba6871f28f403f8491071e1a7c8fa89d5112a21dc438871b07f112464ab8377183e255c51e859f032201fcaf387cd0922275444a887710e221cc4248527066603643b183a306ee125440283f8892306444ea889510ee21c429383330912255c1bb849d0922002c24ac8db18b112264ab8a3d032201fcaf3899706ee28044f28527112a0ccc38388771c6627ba1c7c489039a255c03f859f032228f4af387cd01b21d8c0e2837306ee0da43bc808317a20bd459c8b5d0de20e3c9eb8a0529b512260c8837712ae265c2a584890af214742d2887710e2327c1998c050e460fe21c7c3771a0a0e3c4b6448980fe28f40e684a70a9614742bc85a310ee21c4244937b0e36376a244c95700fe167c0c88a3d2bce1f344cb854b06ee03640e684a70a3a15e42d1887f0f722d7c08c8079175910962649525187a103c97389fc839b064403f8a3d2bce275a0adc67f26d63b7a03fc95706ee24d44ab8ce3147a056c03f899713b207344ab859f01fe4ccc1be92a901de03c406c957b10fe1ee40c8877902d70ddc00a802502d6306c5b98079296107364ab83772af621dc4198c1d24fe2dca0adc99700fe15e42cf89570a4a169443b887110ea471443991d3091203fc2c7875713b21c7c999935906fa4aa406c849508c2056c2638b750e0e10940e687730e7a4f9444688670c92183434a44958af20ddc29285a50e3e21dc43880ff183e55846e48b750e0e074439e8401110112264ab837306ee31d4638871f111101fe1bb895711be06442448a3d13be07140be81f723b601fcae88779004912264ab899706e606442bc8377092a31dc6508a0314ba33346488c63091227ea24ac37712ae0dcc605819116da233ca0291eb092a545a5b6c9df265a33341be8f0a94bb31dc5cc8a029487255c68f4a3d86ee255c8b749fba89218c45d749e998ae2e8c64187232bc127664ab8cfc93af255c7ae4337866e0ada4eac95706ee30944cbc34103211d1e2d084a10c5e1d1a4c0cc531c5e31524b4c6b120e90e2e168838a92cf487c7af4957867a06424a0ce711f6a043477047e980ea0b143f4493f89463472378c4c90de122264c188948faf0ddc1b98a5c8e830ddc87a471186ee0dcc636457586ee0dcc627432f8a661c545f94191865e06444a093c9074a0d12197c9410b3e064419782150fae15d43e5887724060ddc707961b16e515d68e58f9c865f06442ba8345130215d43eb8941038a1d040c8859d073e062492f91cb05da1c8407280e90246047c92783630aca1d94388854b24c20bbc01282310626013c38b84db065d1c463e5887521e60ddc9258c248aeb1d044a083350fae06444ab83771112260449a8b730e2215d460d4889866a2fea388c5330e2a13240e2859d17965664388858b02de2224930893f07e236da4acd12b19b1255e1bb93f706ee49e45fd494183220ddc8b748df9302237a444c7150992162c388893f0636304240dc39f11111f5e0c88cde8e8306441bb8740872700549304385a406586a0c8c39303220e1416987d71d620b4c3e5887724060b5cb0d837913a91f5e0c8838505a60cc440d47c7872a1c843b1808317a246cc87483030602099c2828dab23e613a433d918c8bcf370c6e287c704a240b21c2c5e7072655ec43b92030fae0cc4a4e89412af621dc1c28b6e9283183c6e1481b86f22f3a2f3c7d7067e0e4c294957110ee480ca4e85e7067e0cc460345e796fe586c4f5439397ce) (ReplayFast.packedGroup 6 0x28740e48b848853111442543c982ba148c1e4928d0f8603ec4f690cd13b50f261e489ba865b0bfc408853f065a0d7a010c1cd0922081c1dd8721077e1d8c9bc8bdf0042261428287330e5e126c214801b221647242f584fd04660adc50e80ab272a521c0598579146625245948f31163115e6739888b2c2a15e42d1815d00ea394c72b82471ca9168e5298707165515e62bc8949136e51ec4de45799322263c5d889988853126c24883bb26f21ccc38d85050ec600843c481cd040e0efc2148dbb0af2270451985a30166161c3b385a48b47168c9338b288b4705d40db88d324ce2ed22bcd3790a0a1d8c3c487330a26145c4c2802117be1c842d188c301121904037888b05fe08c400a880c893712441dd93790e5e1ccc28281cd040e1d8c0108bdf0f121c841df85790036442c8e485eb09fa08cc50e82b70166521c540888b0daa268424d80751a923aca2bcca9909220eec1df81cd040e1d8c3c493790e662f7c507948113421c6c289850500422b246f187a3116e15e42d185ad011219042f3888b179a02ca214d0ff0d4e0d7c32784288bcf3a1466145a38b62155c92794b305fe43fc23b8a3929e915e66dd80890c8243fc6a8888a89230cfc248449b9416285c50c8d2f1ee512460e6849106160c34a5c80b310222332248c33d039a12441dc8343297202cc1cb837d0af255a424d457986fa55a424a44f9892a126e58b8c931465036e06d8f50892b34d45564491839a0cf41e08229092a124412195ea892b0bfc14d835e89230734a5c80b3092208f400694b9047e22142e383e1119912461a183c1105e08a21f1d23f26f1090e11f823d0486188c824806b220d0f264df885513790cb615182a108b9080e57f86691629009e101888b004e583c8778080839b0cfc19883c918060f245bd832d039a0f2439283e3188a05dc96243e39b12293a0e6c3c9039a311a1e4c3c9065a0ce41ca800b1b120f8c16983bf05a208a4a4a80d9141e124460287e9134512462bb89a128122b1a1f1c00b153236241ca800b0672283c55c85292ae221dc901800b2c36335c4d043c9865a002c1ca8d8907920b4c1df82d10452525406c83e3141d120e56a8b13281226ba1f1c9a10fd22b1a1e4c32d00162b24196800b06620f24294957110ee480c438839517d22a642f38ab88793002c6c48a0e869f1c7c3ab8707069d0da60bc83912412486a196c1cd065a0f24562832d867e0cf40e683e306d215e419e832d144e20ec59f4369867a07341b48339150a2b2c55c8b91141d0da60e6833d06d10f2619883c886d30cc45428acb06d228845c88ad487c70cc402b893887932cec6908c4686d350fc55c42cb935e2a5424d8a208407202c1f141cd872e1d8c8da81cd2492080c0e28083092213e49cf94c705fe0b2c3e386950905080e1cb93790e5e1ccc28985050ec61e2492481cd0e4246d45ef82cb06d20b441e082030b461a5434f83c911162f1c24a8aaa8793048c097813d055e0adc1e490ff164211dc2ab8bea8d3f0c2c18682ff115d0da61cb869f05a60da41e0469f839a492419e820d10460e5c1e091b50d2a1d8c5ef8ac91fc23e5c1258f8706160a9c4b344f9978e002c55542cb839a46d41658c448043008427c463b849e397a27cc017001e007428e42cb822a2b220e6c3970e421d8c2cd82cb016607346c481c501062f44248826706060bfc3c49379161e142c38d89190c7636ac33e82b70d3e18a427c8ac5259e293a34fc6ed088e182231dc1cd038a0e5c9bc850b0ec61e24165859b161e2464399871b273e020c1d28d8905fe0c044c294c709222f440598b5d08da03c434f863b0686222c51d9267154d18ee8da8763072e51f431d815b0a391a7e4c190ce8c933b0c12a82531cd513e605990cf10ee21c438384ee85970e5c3b181cd01062614181830105fe0b2c24893790a0a13a43e38bd104ce1d8c0e28b5d0de21222248c3bf1209120e1a1888a85972f4413483970e4207f416582d109f2484c3e784830d4e141c0c385c723e63fcc24841cda492073224dc57700ea126a0e6c33d0399163e7f083bf20f907362d1873d041a1a540e6858f180a51b458c458f8e461a7c2c7817716ce2a4c4dd8b27239a1f2a2c7c7230d3e249c59293391371073610681cd180a51b43b941cd8c921c8c2c781cd16f6272c4f341cd8e46073454c89cb13411cf61cb85a326f21c6c39e87b9150e2d2460294ed16311ee659e892716751cf639e8c03039a2ae23b9cb8d039a2a6a39ec3970ec62f7c32482d10ee61a5439e8b7b0c5a41f46eb824d206d1cf60e6873d15311dce5288a4f065a15dc6f88a0c8e7b15dc6f8469f945e282c51894ed14491a568da86408c93310c1968ac68b1f46d4527858f0af2283a307c5810ee518369cd8bc48b4b55fc5f5448989120f6402384908913033c19b85ff09210cb619e81cd86620cfc0e6832d09120cc4029800b0b3e10942d1c2d3072e1d8c00d8bdf26f246dc39089850782145c28987330e5e32cc10684fd04660adc08f812f168d0cb6198833f039a1224198805305a606dc005859f13ea0df4196820d07810cb608a81b713ea0df45f880d90e4227cc0aa82d3065a168c3b185eb0f0e0cbc1e087170cf608cc28284e9056e21b481845a38af2126c0db89f5001601ec02b4489866215e4244833f0b46183c24d45a38af2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25cc0138dd085170b2c91680b3041251d43208e850e0e0b4c6028afb05163742169c7070afa1d6424442cba45a02cc50887071a021d0c50b428b9a9e22b20b5c01b00a648b40598021157605ac0108c1682d70cc419e820905a200840b583c106fa0d3c0ae82cb130105ae290857f06620cf42638209245a0b440108daf28ea0f041be816b10b612ec885956308d2156428287850d3618fc37686630516324c5a182cb8c6251ea145ca2914ae297c62e8a610b2a05e4218416b8c6205ac649947b168505ae5338a6314bd014e010816b00a633aa0b5c01b02d607f41c5416b82d62b14198833d141e0a2c55c416b80422aea00dc16b00360cc45b7416b82d60dcc169416b862a0b4c165801b004205ac5d0838102ee0cfc5cf8d9b016614c42c387e111960c5c985416b867e008400d82cb05a636bc58d89c5070205e44928923173e366c059836b29720f341dd83bf070a05ac5ce438582f24e121c0c33d14690b4e00d8a988597006c16582d306622e32169c3810596006c1988a9a8597008400d82cb05a60b2c1c0c02100a50b2e56282cb0036534c4cf42cb8036008416542d386e62e6a165c33d141a014c51d4207a096422200dc2cb040e006c1df94b90166008419e8331067e0dcc4ee8a4700ea0b4c0bb92f1182d006e19f801a868705740f5401b8662006c165820700420cf41ce837307620d0a1a7ca6b2bf229a21a1c3c104022fe452380751832305c64d8b3080370cc419e8207059600841a1846906e6006a12fc01f0026087c1118439019e19f4158401b9b5e2cc46d7801b036e097c1c083bb297202cc4ee8c93069e295a1c0c5eb129a0d3c46c425f86fa097a1a1c33d06e60d0a1a7d2e50fb6480c2878a46868727745fc8c17182a4ce452342d398a6505c52b42cb867e081c01082cb05a60efc5648343297202cc198820d2bf22b2a1a1cac91b5e52e4059833d06622b1c38389a1141e52049c042cb840e00841658331067a0ec455d83c104022b245078acb11522a12165c2cb040e00842348ac906620d0c1dd943b297202cc55c8723186e3212165c331040e00841a782cb07620f048348acb04025182165c34f06620cf410380211b5e0b2c1c094ab20d10e0619e834b06924114830839b05fe540a165cae3142626945668ae115121c8c4e5420d871a2ae2103c021040e0b4c165833f158a0cf4198820c8597081c1698021067e014c19e833113422ae416585772af637c443b8385143d081e198802110ca0084103809900a62ae419e8abb141e0a2e1458a84840f0084029820715720e3419e8bfd1595081e01080530702081a1c6cabb071a2b2a1c0c4690687005448085ea841b0dcc53289f718fa314499c8c7e840f008410383bb041a0e047da420d80a60d3c7da4207867e008419e86410686081c62283810b1e3a7c316899500ee281a103c33f041a002c1038e85059715dc165420780160cfc1a186410b1e081c75d42cb89062882106c20d0c820d0c1fc82ff05960e047318fad1f4e3e944ca8077069227e43168d608597190402982cb1d0a3eb47358207840e26b2248c56b0ab6115c1568454891318b461b90a6884b3cb40e88f7087f33b0c3248e5d04b23e021e4c47708f20fb48ce438193ce0b14621434f840e2b1a196cf57049e3d6a114c495065a573c6924207858a26820e6c4f5135106e6290881c804300840e68201072a06e411483c0837300840e68201242605cc283929b072a584c5f48daf1b12081c16982d1297216d42dc80b30b12493ca5990d906060a7c044833f0c820d3c0dc8d611ce106e605981b90e0e444c9508b14869f294c39d87070c820e02103c021039a0804a4d41b9816638eca3881b9069d0726198805680430cfc19881cd004248b405981c905a20824918820707920fe4a388b3e87f305d46498d9b0722301a1e4c3c916963cc45b543c982ea366c626420795962a1491680b315921d5c38393511571072619881c9067a289a0e4c1cd00420b44104923110120cf42124027915a43cc7b4402186620cfc0e68491040e0efc1dd80210392009c02b84f9016614c42c3836b0d3e472450e80890b7e28cc1e490691d4e043478943c993a2274c4d992051385009e0e481cd0922081c1df83bb0b2e009c05984c90a62438434f93ef2392287404486db1115009e0e48021039a124410383bf09a2090c1e4802706160c349d0808907f201d47608ead09a6396a013c3c9039a12441df81c9040e0d0c1fc8075092a08fc3228cf7047a188c3758489001a16bc0134495865a3a041238e8c87f326844da81751b3627aa1e4c1cd0922081c0108a27084a283a196ce9f2b9e402a121c4b50cfa16243ae41c9804207342488207039202cc1218057092a0cb40ae8c930f362ca2196ca3f2bf22902121c491039a081c0e480b300420efc1dd83c907f2126c03a815d04860cb474f8cc11ecd0cb61628b3d2a022522121c58901121904196888b0486396a24dc1cd040e072405983bf0936132c2d18579101608f460780b71e8d168e185830d274223e22bcd02d2016573c1258e9f20fa3b8ca4395ca8997081c1df83bb0b120224320832d1d3e23dc2c7449b99da29421fcc3c9141e520403a8523032e1e8c45b8ac928fe0fe2244c4cb19a50f264c483c9134107261df83bb039a165c298858721c20dac34f84290912) (ReplayFast.packedGroup 6 0xb7a4e5ca1d05bd236e46d82de91b3236416f49c984ea2f5201bc03705bd066613a8198929f09d44a748d791ae0b7a04ec2750139250e13a8942938b302416f497784ea25da4bcc27512f1270e13a941a84db09d413640cd84ea0332472c27511c9270613a91ee937f09d4689431986320b7a10dc2750435177e13a85de92cb09d44b244fd89fa0b7a4dec275273926ee6ba82de937309d45eb435384ea0d4a4dbc275297d26d613a93f2927b24f416f47fb84ea1fea068c27501a126ce13a911c9113222416f49ad84ea333a4ccc2751a1d265e13a94e2932b09d49a2499184ea446a4c7d51505bd262e13a93be930709d4a54422d84ea08b24c0c27522f925d613a919692e709d48d0496d84ea448a4b4c27521f919de33b82de855b0ab416f42a985520b7a118c23105bd0a8615082de854f0a9c16f42ab85560b7a152c2a505bd032e06582de85470a8c16f429b85360b7a14fc29f05bd0a7614e82de84d309a416f423584ea08d216cc27505b10b6e13a82da85bb09d416e426b84ea09aa33ac67505bd0b5616a82de8cfb19f416f468584ea1a12343c2750d0d035613a80d484e309d413842b7856e0b7a33fc67f05bd19ee33d82de846708cc16f42af855e0b7a341c2750d0502fe05f82de818b031416f426784ce0b7a4aacb0b06ee32523e1d0f31de9016e0ba87570a464d7c18e8b8b00b61f0c4aa40c981920b7a4abc7db158d25561268196929b57b421e494b98d2262a49ccee105323f92497c01b05be4dc44a2492b9ac232ba209c4131da2134c79749278166045e08b828d051e3c5c79484d31d9d045e7b28299022d1e5e32d85e28b1f103400d8796802b00542c742cb802a0b2a04cc0150131249600a94da87c700541f1451d802a1472491c0151f6121be00a886e8dfb005437e4919802a537a48ac0151b0d241600a8db29203005453e48f7802a304246fc01519711cde00a873691b700545df48d9802a2c82469c0151875233600a8bf482f700540bd48c3802a48023afc0150ebd17ae00a85ea89fb005427e472b802a1caa45cc015247122de00a930c915f00549dc48a9802a56ea44ac0152445223600a945a911300547f94887802a4582440c01529b121fe00a90f690eb00549eb4867802a479a42ac0152359214600a923e9073005487c466f802a22e2336c01521f5178e00a85e2881b1f6c42882d70412006c680840d09624c9c320866f0d0a2b2455f9117158d103642882d71a02103491680b315822afc6178ac6881b48b4059833d1446148c42882d7162a2ab415c801b05be01ec3178d0115fe34b424b866d10721032428c7db15960cfc3ed922d016608241e0837d2bf22b22145c15d0515212e2be92ac9077006c59182de906719a4a9048238b9e387a40eceb505320a147238d851d252036406901b04fa415a406c295050a3fea404c80905120a5483c4809a0360a3c803480584f239d23f4c01b28151f6e00d837905bd1f4600d950705bd0e3600d838d05bd09be0ac8c5f04dd1ee688d81588a232d441bb8a8c87872fb4588801b06ee0f0a012c0150a22143403291612222009213dc8f90f7209ec3e3cf2f284a3c623dcd05f1ec2134c827479b9b9e377413d8d148ee7233405945dd802a231c34185dd0c9e29f23a1c7431dde0a648114743852a1d0a3aecf8704fa3e8a3acc01b052e0b7a3a1c2931e551cf6394872d07511cbe1bb89008df31b7c0ac46f1819e056221cc223043e10e477282de85630ac44e482de8d87171ca6446c18ab2525a35ec0150446506235cd3590c9346f40cd41d383a61f62309c3fd1d4916f63ab8b8a87230a5480542b5872a52ca159c5bd05660b7a0dec649208a0a14841415f889620d20acc2b50df20b7a02dc7570a46131c18e8e8f226647fc6ea805b0c2605640af81bd291635ea16fcaaf06ee2f4c19f8aaf05be2abc35c935d06ee45ec5e9402782f20e4401346b9955e0ddcad946b3841248c216fc00b05bd1a7eaa1936111961bfc901954122fd1a5668b8dc089970ae426584e48c9309e4147905c8c47188c81182851ffd188e13e829520b9179e643837715f116be1bb8af48b4b25d41bb89148b4701b4651458f844650f22bccebb049240da290cda51c56095c678450fab86421485d86c3216914066538b7289f313e483890790d6641ea27cc4f90d7a1adc83f44f992d241ca272cd390d761b0485b44cb8d721b0c858449b99563aca24ad5e904f224aa244c2992105120e141903c88d33b641448ed28863474c9858ac8873b0d6c9f9850087374fe48c789c8871b2f844e4438ba24613921c2c37115750e06b018ed6852f3e1c7f282971dc1074e87987d103a638f45ac434f836e4e64a3b4317892e18bc6e942fb92aa0ada029c05313d90436a6694a7056d041e7a38ca9020e043476542d39a4e09ca168c53f07320d7a165d0f922c200941b182fb196d05ae0bb8c9880a7014c4da4099813214541f788b88133214423e856b1b65014e1c889da804f06dc38f875721bd008638f87071fa64c2a00dc33f004e3a2c013801b00a648b4059820905a2008454e833d146a51d41e08b951d3a026458d402782d60dcc013428b82ee07aa013cac906620cf400d8053245a02cc10482d105960a2c68083c106fa009c38395f915ae1d0c57f402790b615c4680922d0166442c38386310a42)) (q (ReplayFast.packedGroup 6 0x2848bc811f0d121fcc07589e1169a442c34f80d90d7a14bc2b887170a72059238bc3770766199472c81750742077457e8b0d0fb214b41e790f31f9a1db426a452f85a2056c0509179023e442c3f984af0d121c5c2d942d186ea0b421c3c377070e2afc4d09527141d0b461bb910b05a22b2a265c1750a5e58d495e410b82163932168d10b02b61a7c16884cb06ee12bc564930b119243cc87082431586066c55f469f86ee389c56542d1895e0994345869f09961fcc289850302b6442c168837715960ecc3ab877b1196480c2808377141e2a14296817529090b468708c0d10820ddc1d982051b720b444d4963f13c9132e34f85150a06144c2cb850916ee0a7414d82d502b60ecc257910b0d5e1cdc36b90e10b72082c40c873b06760ebc59784ca90331a2c1bb8ac3159206e45654737895e0992218ce3906ee0edc21888288d3f12bc23b85570e6e16c21c3c377150a2b2c564869f070d1cde25784770aae4c8c0ad910b0a621c5e29c869586ee0e1c50746659a7e282a263c17503d50e1e1bb8ac915962b0cad58a8482b7382c1bb910b02b61fcc0fd84c703d238243328e39070e0cd455c466586ee02243328d471d4d19960448d771d4d131e257815b2646155c87087f303f6303429b8e0b06ee442c23c84770d16144c1f282d1130e26c44f28757098e148c9c8833513450b460118377157e30dc24c90a282b70ddc257910b02b614e40fd8c4b0b661a242ad92e106fa38b416888192bf20db457242d186fa0ddc95f8ac306ee51fcafc8d2d1909056e1bb8ac906ee5624885815b05a20ddc5618acb15720e1cafc42d186ee161c2988acb141e1a5455c415b895e442c111925f014203c40ad88a90e2e1cda0adc39f06ee19940ad871f190a0f34176924f05a230da0adc70724be03c41cf81c506ee088c51191bb02aa206c176890704d2493c29f86bd155a2234118815b237e30c2089c99f135e26c429586310eae377a084c1090225224e17683449107220c14782951ced220e74d82891cf91fae24c8ba288d31fac14684688fd711a41498f788f2f4fe41cd88d1008e36f23bbc6550bea1a1a2e1d09521220ffc75342e79cbe398c1238e5c85cb27f4575426588f611e4281940c80131fe440782e505ce00242e182648d7f221c1b346a58d4a23a475942919dc23f941488fb48d4b23a471b46918c2a1e5a32bc4812145116e4da845a833b17e40ce45e99db60a4c7bf45a180363092294cc2717f6486459944cba01e132c84b44f990a2500a272d06f07fa41da265d02f0bd23c4a171d07120d60ffc74c4217822200c42f9842b042e44943f583770f56000a085c10b020a390a084c10905c5044e76381131c69123e445850088cb33a486344378b360c7c19291f714ea2362212c68b086d0c463eb8a1485c723a476381011e09064632d82708297180434140c180162aea03fc14b00fe064425680ed082e22eca49851507da0f2435280c10c9e195c4fb855b0b1607b44088459019204d40de419180fe052c354407f832239840a5895705c60ddc03f8c9d08ca0de406484250622430c3b690bf1a960aa484244658d161a445168c8e85c7052c4ab82e30d1628b4164432f8c0227ba171cacb03222af43ab814b12ae39840c8832f05c614540be818911762b142bb8a0f15822ae4294848f11050cbe7308ac50eae07146a2877b119e47ac3bb895685c7255c197857705c621cc2d042e38eae474c3bd837d03ea036407682e315810cbe7308ac48323052c19786a903fa0cf44ab858f03220b247f3432f83fa052c25680ed082e22eca4983c9030603044fa851514f108ee36695090b51070e27c84cb0d7e13920a5c14b05aa26ec19788108297052c16b845282cf0de44ff414b82ce12e410f845303fa060c0a4814b08ca12e40b3823b03da25b45068e00818303040e1959088cb017c0bd445386f20dd455e423b808a00fc0a3416781ca08ec33e819902ce114c09489f888a7059c11d84530cfa180450689d90092224c503423b82ce162c232811f102208ea232c1670b16204425c846508b2048437489950929119607280e9043e26ec02689f282cf28140088a0d14220b5423280c90ad2106415995bd130a241c0f48167138a23ea508ca050022283425c896d046a11642fd81210dd9283630082350cf9281607280e9043e10f40bd8049009a26ec50282d70252281e1ba89671579281625c821f01d205ec072843d009a26ec22c80e5033225124ffc37506e22b624fecaf110962bca4fdc311060e4bea4fcc453128927de2ce948913eb087c21e817b009a115a4f9c43d12ff0c2c17f92fa92af255c684427584ea25fa3dcc2750f7127be13a916293db09d469145dd84ea1772411c27510450e2e13a946885bf09d41c5410d821a0b7a1cec2750739005600a82de85f70bec16f439b84ea0e6a165c2cb05bd124624882de84bf097c16f49eba8ca0b7a0adc15b05bd090e12182de88cb119416f432f865e0b7a19bc33705bd10a621482de8a3b147416f401b80360b7a4acc95905bd206e13a881a93d309d49c448c784ea231a4f3c2752505030e06182de86a309d41a8493b84ea24ea4eec2751fd9276e13a8dec93b309d466549d784ea342a4eac2751a51034e13a80d28ed309d43b449d384ea4d9248ac2751229274613a91f8883b107416f48fb91f6) (q (ReplayFast.packedGroup 6 0x162420980130862270c4e9804711be133492c86fb0dea0c4a218c4170b1212d496a84570332204477286d30171104e20b8589096a10c2100c2012875075607f8589096a075420b8413003647248708503220644d4218441381fe104a218c98b0e01075607f84550b1212d42d8853901f210c40ea8f4d091a0de450c44558b1212d42d885392876006c105443186f22a149c58ac0837f4724a1d8539078e06fc1d9820b239214149bd878f037d106e8e485392af907565258a26837f06fc60685a1037e30341bc8ac8837f06fc1bc91c9096a06fc1e385050b12006c192937b22dd06fe8e48539141e06fc55e91c90a0a006c8d98daf06e22a220dfc3c72392146c282910b096a05d40ea8869236615f43838d2f08360f3426a885310ba03ec3d181d7037e2d6c54e441ba39216241e38505236612d4a1d801b08622774237801b08aa1b0420d878713860ef41c6446f8cf20eec2f54431a1c2162465f845908ae15a43c383bd125d07560ea83c70827472429c820b28750f1e2c4885b08262af425a90e106f20f1a209c4b521c20dd41e3c9bb102224f219bc13b01110b8e4e3898c85a30d7432e422d845a362c1478d9c845b0a2414a8dd8842f3b043b68ebc839b12646454027895e006c10089b5004e58ea00cc4af003216241928417095e006c8e480278a0625e200cc02b00b2009c60f802b00b22af401580591666161c885802b00b2006429c8c2724320dcc5fd8c0b06f20604890816d0a8e184400a402780b200ac60d802700320164015910b039a0d0465041cd80b200ac4ef805900562ccc01384d10032016401584af2216309455e80af09320f3c19d83af171242349db8f0e804f006402c802b2216309c5998abd004e509a0dcc05d0d79006602c802b04161fcc61281b90056016410584af0032073419285b903bb155c95d41cd84161a2423589df014244d42a7917914720f7438381cd053e14bc5a88ae7284229b20e6c7a91c7e1fac186888a837312bc02c820b136a25e40adc5030b71016600c84af003626d44bc850307de58ec1e384790cb60efc02c410b815a104a02cc8d10dda1a1c3009506803312bc00c801b136a25e41f783c708f2196c36b80590bf6253a00cc4af00321b5c13283250142155cb054019895e442c00c80590216028489a8337120611c2085c4af021611bc23b410b8056442c613802b003201640ad89cb1666307c01587370d1612bc28185b904162af40dc875700561dfc199810b18c1056e257910b1206099202cc7770f2d006601584af2aaa00644da89ad12f20fbc1e380f306f2269a00cc059095e088c0ad803f021636a400c89ce82b7555401584af01e6277a085c7f302130d0410540f382123acc352810a80b312bc05080f300d24d6cade82a30bf6088c02c86910dd101662fd85d30eca1bf457b402b895e0ecc0ad821703ba0c94015822d05a212bc0ad80a1042e0774079806926b656f470d913514720164885869f0766088c2ab95a90dae0cdc2fd912b0d2207341718113875e0c34489402b845a0b44257815b0142085c0ee80f300d24d6c70d913514720164885869f0b2e088c08985550aae161ca8f83dd005614dca68886f05361cac4338608805707342c38377095e442c218802b0a5e2bf2015c377076600ac54b8511151e1924985452f893219c2218c4af29a206bc2e141cd86ee12bc0e6411385a202840ad821703ba28e425780f300d24d6c70d913500b2442c991843112b2044a171c3771cce3b14ada8abe82271a7c1bb83b31b720b8c65381130c6256e457e4431895e4c8c0ad910b0861044e1bb811288630ae434f8430845b0b4405084af02b6085c0ee80f300d24d6c70d854f076628e414f82a3045a11c6b05846f8aae0c962d888eb0b6d08b61bb83b3095e442c481888b21c221046dc8aa12c7e2a9210bc05905a202842578589082e235c0cc92d483bb085c16a81dd2a960b44257822301be08b431b86350e560c9432a910f09fa0e66433831a864b12bc99185590c6e088c31a8059056e1ba432d86fd0d2108b6885815b0d29085e16884af136a25e42818217025216e210bc4af05a202844c141ddaa960b4405084af03ba26540cc86e283bb12bc16a81dd05461bb20eec2d500b2056c16884af044627ac13481dd0b720b5415b84af2216081434a88db0dd61d4c34e886683bb016416a82d113d608b4885815b0d3e036425785970d5e13fc28d85370a72077409185ab0dd611c40b89069201e42547898e7f042e42420eec3770766053433280711cb205d487281dc845b016416884af22560c9416a89eb045a0adc2989550864b44ac0508e1b03324fe42e481290d120f6a116d12b00b2442c0ad83b3095e088c16a82b70cf6554444b87fd045a1c3c27e8325060614fa192c3af064a319a116d51f0e1e13f202cc2d102b60ecc257822d0b12105c1cc804708de440402c820b0a7216c202cc2d1095e02840ad84172b5217042c4910b0d3e0ddc1d9859700b213fc0b88db91f4d11be08f80c9132a3852116c2d102b62d34885869f01420364257822322f2047c07587f30d1204849db822d0dce17044ca88890ef238ec38b422d90da12bc168815b014245e408f86890fe636d44f08b4d22161a7c06c852f018a010c4da822d12d240044bc83571cf611bc2b887168a5f21b425782d102b6) (ReplayFast.packedGroup 6 0xb5c4bd8ab28a931a1400d452f86624a7a077c0ef0512201473b451f851a09e477b44b591a2006a244cd73052a3562238cf411e7e1adc79e43f5a9ce006a174d0d511e622da15acf8105263b7213dc27b050a0a547fc427ba0a609f480a420d9cea0a1473e41f39e3a0a0c829418984fa3562024c601009208d2085c10b1df60a6482b410b850a0a0c79140f98b7216dc28283f4815b1e2c3c4850505d1016600d83890d0a0e32029c9b502e2035a013c52f297200dc00d8549004e12ec206885b01be0b5c2dc8331246215642828785132e1a5c13d894313a2014c18982fd13da0ac2029cbe513321bb2013c0270fb62682013c5490a5e00dc00d80ff11a2014c02c83b9004e510c47a963a804f14bc02980ff0a9200dc00d88d1067a01641dc8027015a07cc6d794b90166042c2838189030e256c07b854f1e22419c9d080f8821714bc02980ff0a9200dc00d88d1067a01641dc8027015a07cc6d794b9016646940f780f70ab6003482485b707ba1b7c788833101f3042c10640ad856a518c9094027804e122202cc037078212d41ca851f08e1014e19e8037003603fc46885490a5e52e404480ad00b212bc88594432c7609ec2ab850307724d6c23a86d30dae3c441988052815b14bc07f8089006e006c4688c3501f202f40568e4081f303fc07c8e4e80af01ec10b405380ae014c03c86311039152629794b9006e0c3439d801b25b615242a787e9052d153e00d815905620b5c468454993da48822a3c6f9040114be01b801b041223441df852f061a541a297c209006e006c46883bf096a541c28fc01b07660b7c23593a10616045c26ac6550997180434342df803614c42c382de896b00dc10082b30c020c343fe827b8402006c1d9846b27420c2c13d426b850a3caa06bc9b5136e035c1354489803607cc472921300ca1eb2238c01b0ff60e32237c4891e19117e37086db03a9074e0db81d328ed11567f282951f0d114e07f88d0873317841cc44318a66235205ec0ff017910b634f8abc81b7123406d441daa1a0ac220dc48111e110664ea801a85a31bec16843fb823e58b201cc03923250f1e1118690878b19d420e43898d661032112c2250dee178a1c3c58718010da62968f2086c3172c37e42c99136387215bc48b1d990876245845e82070b244ab40c386ee283c070853703b200dc06180ff06ee01dc4158c3715721cb401180891d59030e061821d03b20ddc5608ac300ee040a10ec377006e2afc01b837703b212bc01582b7043903860ec8377006e0384257802b06c2087650d8a17079e126466390a30156554410e436181c20ddc01b8abf03b212bc15bc0ff00ee12640448eb28403251415740e183b20ddc01b82b704022afc3ba8077197639641b08b0d08ce0364070436186ee1c7c4b18ac28403286c50b8a21079e147c100819a856f0ddc01b8b0115ea2c1c38f8962843b4e840ac420190b2304c42c884710a621241e7857b2a8a040461e41d986ee07644d0405b8a4608041b483c5043a016a137c3cf0cad076606f83b304de14dcb1c92a503b200ac2ad85590eea0ddc1d9836d15622aea0ecc7752c721a7c25d90e10a6e0ddc1d980371a9230dc84a90a303b2008a137c377006e0adc70484bb21c239640ff85b90a0e476c1378c3706c109beaa893a1276e0f6c2e4826e86c307fc7e842b786c238b415b83890976438406f83770eea34c21b0ce2d056e0ddc4c383892a86232c4388361034e1bfc199852b258e268a1b0d5f913c90ade0c686610e3e0e2486e88ab21b618a415b88c50572164c25d86eb0d161df446588cf0fbe0fec265410388ce040c21642b782ea0e2486e8860840347fc2a48e8e83ab4fe415b41bf8ab22cda061c377157e00de1b080c3181a0f1c01b8a010fb626ba01bc3c7006e0d840ea80c3096a1d5c0df89a710d20804383899d26a20cc44d141bf81860f1c25a81d506c200dca38886913bd00de1b080c3037e162460680371412216c650403786c2075406181bf0b120e1c00d8af3140600dc0ff8a9702ea2ebc6cd846b0a62138a1c3c361037e16241c380c3037e0de44d8438790b60de4579436186ea030c70481bf181a00dc0ff80c308460e1a0eac361083607521b0c0c30b12006c68095d306f2261a0eac0c31492549c70740c3818650ea070c37715822b241b683608187030c0ea820108a5030e06184b521c207546068201189603fc33e86e301120e7421840c3896a438406180e10832075460681bf0402312c07f86d31b9602241ce82168833440c28191c886c32aec5658a0f24be0f9c38f83611571104e1b98c6e81c3038460681d50402312c06181670487497c1a240ef95a239da070d1c9037e14c412140c383aa03fc25a8c0d037e080462580ef0cfa104c06180cb083244040f481e10b12165c87085b109fe0e7422a86e30cb211bc92c80e12856173c1af82f3124911be3568885042d11560ea8201181a312c1ce84b521c210c6b0a8216883306fc07784b521c2090a209d36b0fb9030e07781d503d2030c33e84b508b2583440840c391ae106433e8c0d03aa080462580c302b209cc449853e873b03fc171837710bd03be07f81d501de262c0f081e92c1a162425a84130b621c042b4853f073a0d92209c1d50402059a077c1d503c203bc07f89e281df12d487081d501de12d420b951f01fe)))) (q (q (ReplayFast.packedGroup 6 0x23f40c98b530a21064e1bb819306fa0fec52441938a6e042447e849302e6015c93a95c50ec20c3420e40238a6e042447e802309262afc68486692b0e42ca011c53711fa1ca401188b30a6e042447e849302e6015c09b830d03a905ce29b88fd0212124c29b81950b6215649d39327026a0ae402b815f02e60c340f541738e52438429b88fd004616c42ac93a724ea0df42aa932703fe0824b0881090b36187c351851902e6064c10e837703ce0c4210ec3b304dd07ae993813502b2196c43341e786ee079c1b8849714d9079e24b8c28832b015c08484b1028244142ac93a729721554757813908fe0ae439485370b360ee4186815921fe187c28c81730327015c08483410d1614dc47e86ff03260ddc0ca8a5112aa2aa457d8407160906561bb8195142e2a8415b8af4832b0ddc0ca8a1b16020adc5524195879e091442c8857108e23044cd41938a6e23f4084819315ce2bbc575843515d1064e08480570dfe14dc47e8193032a32244aa83431755065608480570dfe14dc47e819303ce30a45d18c8302ba06520f3cc1f02ba150c0f58ba4832729441098a3714da3e845374057821214dc27981e7043a15649d391af00ae296c2dc4057843a15640c9927507720df4279858703ce14dc08488fd092604ec1028141026a07fc02b43fb9926307a1d9c3770d25015e897805706ee0ecc27a8a1687670ddc10b807b09ea2a8202bc3b3142a015c54f43b386220ecc109883314d90ece1b88057174d0dc66498511062e2c7210ec19303ce14dc3649104832713cc0f38537021223f424987290b36064c3c59403274e36641be85590eaa0d0488285b127c2494c0ff8137096207542fd863d0c2e05cc1b883b308260874188cb5714a2324c4aa421d8622164410e8ba3163a074c5d343b395de285454f821d15d10dc61bb837106da2b821b8c37713560db454e821d15b9064e27981e70a6e042447e8493032636c4158419389e604246d885370212079c47e849303aa064c7578de524e9064e27985370212079c47e849303aa026c05580590cb6387430a96310c520df43c093e309a61a9c1d192492ab212c499385b106260fec70c85570ae2055423b83e507660ddc21784c706e252040c98436898f0ddc1148aa0886f015c552419386ee148c0c987c521e630dc26b442f94a22a4c4aa8aa9098e2bea1d9c3b316ae2bbc1a78a5087670ecc2888c0114562c7418b8a8a87670ecc6148a6d12922b9a1d9c37102ea0d3c57581eb153d0dc6109849710f508de32d864f0561079e1b884f3021214dc0f39275274e46bc269914522ca36c42e481d505621a9c04d83551b76431418941e786e213cc08487630ec20ecc29b85590b6244143b087630ada15941b884f302be04242cd8781077608dc0f3842e846f0eec2cd84930bea272439c8437046e185a269c109274e45148b28db10b921072217c41d074e17ec62041e78b36079c20e86170bf624021d9d5dd22ca36c420e437182120dbe1b785591bfe44121b7d17524e9097e65a8d3c82bf088c10f81090a6e097c21c82b102be124a12fc25f1b5e4f24484425f821214dc19f872f06de0dc46dd825e86e3088c10f8013003e124c378425f8682097a1b7c53702120cfc39785a50446087c00985cf0e5223f424983df24a624440ac89710cd2125c1e78139213d097e46e896f123a4e2c47741098e5214dc084836f04be0cd419f837106e627c21b8c729097658e4974932286df1ca429b836f02134f243b191b52ad61a6c34b81090732037c952855b1792219c42a84f286df097c394853706de037cb1c93a5254a156419a954c84df2ba4573826f15d50dbe4d2836d06e2006c4d3425f81fe097c1d9837706da0424145d3c91575097e01b836f04be36bc9e495e5066a0c442178abd0e8215d414588e6885f1c44573425f81fe0cfc084c53702124e9c2ac83412549042634d869704be10bc36a8109264d10be01b842f09e5097e34b869b006e1ca429b86cf0da6546434384f304be1c3427e442f861a219c00f801304461bc21b7c0370e52494a142ca0106ee26ba12ec01b085e2b9c1b68ada80ab097415382ff008a08d42e4836f12f64b0c18584c910220a1402a80b302cd0a1612e82a7008a08d42e482ff06de09d41428dce86df159c2b28d8506cd097626488110ace159418582ff061a153c15485cd1b9e0d9c12e851f06ee1324141836f1a0e33d426980b318e109762b384c91022159412e836709920a0c6838cf51a22340c269865c8a9f15542b384c9102215942b1845d0a9e0a6c6e783670cae19243b6851f1bd60d3456d46578992195c6f380550cbb0d3456f465985fe0d9a32bcd0d03a23532324c649085e1db470246498eda34422a7c3790c9201542a782991a211926264837515d5153e02a829919ea134c683451f9aa6074468843d1958e0b0c55e42798e3a2baa109c0b307a229c20c4c4c90312384c2a78dcf042635ac13c8d5f12fa355c6b784011989062632481890a3d1926244854f9c263ddc6b9451f969a373a241c51f090515261de89448997153c1df801b0a92132c4a245c38a3e3c02265c5c30caa132c00d45c38a9e0efc2e145d39b4636942b745c38a921f422d0c2932009153e2a7801b0caa1a1c300854929f1164e1448ee68af708d400d454f80361524b008ee08a932d3400d854911a2) (ReplayFast.packedGroup 6 0xefc14cc3390532006c4b695fd29ce132c1c282ff037e0b7436f845719ce15ac1b3433985320e1417f85cd003625b4185830d0672493c27587728673006c1dc82908533006c4eb85c90fd20a641dc82ff06be0e1214cc01b050725ec24a4191877a006c770829905063f940c88fa285a30e5c1c241918c0219540c8414b82962d04328865319a21e6c2b74275871209d2157c1bd00350a3e147839085130efc3ae4285882e566a138c383102509be2a5857f2599097ea8e8fe3295e1902013c02704be09bc19f89ae84df009c3ed825f84be008c142425f93be0ddc15740279c12009c4ef4237856e35e40de422587462412082c0b725ed00063f788010f56023c2318105016a00043d74191929e0a6a0c5c999054106262fb822482af135401b8b4081a7097c144828d1dd103461f993ee819b188c3a1809b13a60c4c066827111a200dc06889bf136a25a41ad80d3089212ac2ef92a90422062468d856e81a71d0c4b980d105b21ba2068c74301a20e6c31180d30086004413a85d90a5d034e311809b01a2010c1898553045a23441ae835b12c2260a068c62301a603447f88d8481a7188c06983bf08a9034e4b986e481a3034411b80d30562055c4b986e682af026c4e9863703161d4427480470861034e11b81d481a31d0c11b815705620344304809b045a154c13789d311a203340698313089209c42f582d10ade0d6c19a819082af1b840c5855d0ea20ac40ab84e9013643120c5c999031608dc18fc13508a908de19f82d883172664158809b0316279c441823706720cec10e423793320ac404d84830626062c066863711a218d448a822d0aa61d2c0c8835b12c21ba411b8399078d09c618f835503230bf42ec827083172664158809b045a154c3a58751091e0644217961d2c7210d419a800d031506464cc82b10136123c24183130c6a18dc48a822d0aa6064437484b90b1a10842b7835b137d06464cc82b1013618d431b874b0321123e25989828907010c4cc82b10c6a18dc04d874b073625d425c86e9032308dc1e38399032109ae135905d05323bfa135c28304d50dbe75c836f203d0f461e88a9888df22dc6b844658c3a4ff213bcfa31f0e09dc7da444b8062119203fc20f00fe085221bd467045d0346223804701a110d601b8942885f026c01b80d4882716242db44078caa1a0a1fdc31b0bc50ade15b846e83e707cc14c8ef887eb0b5437643b38cf217aa1cec39d1d4642342009092873b0e747508403211d0e761ff8612871b0bcc21e43898b92275a1c2c01b06ff0de41c243718906170a1b7c24920690426a7f8ce50d6204247c142879d220a1c722435394922d8c1bf4343823e02fc06289048663006c5b94311826a4f0a171cc2105bf002c55e42b7851a0a3c79542af83b226c214ac0af0b0621ac70383cf0a9909f69898b5880db0abc69581d480d701b4035962f27dd09be10f82230561097e2d08f0484a300dc27842458dda36a4374421d873a0b8c4c4837700f633fa106c04513d10826106829504fa3a520f5cf39020a3b820f3cf271dde092c779419584a23faa0c9c8510f0905ce0b9902904923a4a0b9c25704963a0a084c25704963a2207cc30f0ea5031e1288f74815b0a4c68a4059a0423fd41288e8080af16e409a88d080a7006c02c83b9077e02b406386d900a604e416e4053803601641df83b9015a014c07c80570cb6539a07cc01b00b20efc1dc80ad018e1b6416e405780ae006c0638059077e0ee405682d709621b0c4a7805300b20efc1fa40c780b20efc1dc80f880b3006c02b82df061601649d0830d00a6249c02b805900a6057c2e484b50412006c1c4819280af0164029805703aa12d41c4838c80af014c00d83b9077e02b40ca815900ae141439985b90db243fc25882dc80b3014c6d78023021201640af81e7018e05ca0f3c10900b2057c0cac05300360efc69d88b082e73404084805902be014c1cd801a818f02ac01b96330036031c01d804311062e4c0598641125620247428643129218ac528415f808a15ea084c58900a604240ea82b305be204420c845c82131624029801b07720efc05685b5269e265c28281590f0e25b46fc4059821212dc2c480530036057c1dc83bf1a764d3c458963301120c3410b82ff29ca01620afc10900a605cc0af419384ea12520b9c01b096e384c0de415f8b92014c00d82b104ea026c4c891b682131624029801b106a16dc27f8505077e0eec8d987870ada1b046fe860713660ac2029c01b099658cc01b858902e61da40298209077e0eec0af83310bfe180440f8109106a14148d987870ad2115c06682fd272a0c4a084c01b0996112ca834053899600dc00d85890b6a4d3c2db84ff0a0a112c084860100a61e2c4cb838080a7006c2cd83b900a608020b9c4cb006e006c01185fd02be52e41a9415f80360eec41189ef1231042634189ef0ec21e1202bd1b30036265c4ed40238212008c1b7805680b3097c4a54057868214dc02b815f00b2008c044874d066a58a4247415f861a015a02cc1090e5214dc00d80592a32177202cd1b500ae0c341c6402380ae042429b88fd02e6057c011830d00b1057e38a8056804714dc08488fd092605cc02b8023279207fc8828559274e0c3411b841c804714dc02b815f004612c42d88559274e1a8c350886680470d0401185370212)) (q (ReplayFast.packedGroup 6 0x222c0de41dd85ea1afa0a8c11d025e389207cc0f9095e07740a88088803b195470d89bd001e00744e741dd895e0774300867b03ce099409286ea83cf1b4c59141dd81be12bc87086632216079c6ab86eb0c9e07740618e3883bb12bc375869d0d16382c06f821f0bc612bc870807122160774991855906c1084601b86870545079e25790e1006e382c06f878300e2198c88581e7024604ec39b889908720804345864f00561a1c0ee88db0a6e219c3a941dd803611ac17181dd04222a5a0eec1dd04231c7c383857d0eae35b49b741dd803607720f3c4af062107765798a7302ea4bc207cc4af01f2047409785b903ba16da07cc4af01f205460d58d6881f300dca4140438b8e172435684af21c200dc02193b70c11010e2e385c90d5a12bc87080370dae18dc15881bd013603e41898043218a037c8248241010e08a207cc01b013612bc870803702a203e444980df290d054601b8043218a037c0a840f98036224c06f8bbb0031031ea7f8257018d035e7c38e71105e095c1678fe081a303e406882b701a2035c158844712e61ba206bc44701a208dc37440d192da034402380f9063e0e22068c0f901a200dc6fa84b9003615842b3855b04d6035c0e28211127103e606884510ce625b42b085670ada156c13694fa81a3006c116896d01a212e422282d903a9034600d80d112da08b407c89b5000a02b63a1844d229e02b42e940f9845a53ea068c96d045a53ec1168dfd07221b742ff85650abe156489c896d044654ac0cc87fb001e20e41ae80f901a2079c26e84db0625079e2ff83e081a337f42ac8fc90dba157c2b2896d037a0b8c06881e70c620a3a07cc8c30f2603e4a578793276249f21c8c96d051108b62278451045a0e443f2896d072e04d44b488b0872f25a41584395803630721c8c96d08a2011c1cd8451008e0e268808622845b11441c484c9059a08b49d980cc845b0e241668451045a04d424443898036110422780050add0e165a6846887030d04171435b8cc610921a1c41b2b8e1ac43c6433f80360b6414d433d928a0adc5a095068673006c29443119fc23f641fe8fd085c738b416b42df838a0e7c8f142dda52e06f216dc01b07410306060837300362af41b680c0856b392c79a84011e6d0a2e3c7817a84a30b5437440c180360304605896b01830ad406080b305b63824924801b056a030405982db05160ddc5b08a0f157201dc9a094b7158634242c3825085b74dec00d89df16c2008c1d181c50a2e142c39a934d01b20b5c55e801b0ec62fec7188a4928e614f43e48c1d0f6a2434a588c1a85af006c61242d180f206f215ac0c10532006c3ca8df28533006c4b58c0a8183002c14c80c118ca2aea060c01b0532002c0608abd0036002c1d190e915461a2c145957b10f2228c9068d0885330a6400d82de85330a2c14c878f0a560e8c9de871b2af621dc43882afa4e206f214cc36d05160ddc34d8abb07461c841bb837517a2020c17a801504660e8c1d28763130a15dc2cf84fd05320364157957b10ee06f44388917082a268a157c2d501d222240ea429980360e8c0e287cd292a0b541a181d4852f1804340429580360f42145ce2d06ee0db4145421b8036383a10ac59528ee074c3ec876b09b107f6a4988868393006c10a41c782ba0a520dec01b0a0106467d9895d1eb105ee00d82e281df2ad4820840301dd057e00d8bfa822f006c16d4115850a44dcaa740b3803637ca029c01b157901261d3801b8092057c00d84cb022e0ee415b404980a60bfc1c280490ad215ac20c83668093045c029815f003602cc0248b4103222512024c049097202cc1c2805302be0bfc00d896d0b9a06fc22b40b382be006c15b811705a2014c0af804900360ae416b896d12ae06f422c845d08fe12b42c580b3022a040c6394117822e0e14029815f05fe14fc1af924f003605ec5a0896d08b905ee1c2811700a6057c17f853f249e012400d84b912da115a08bc053003625b417f8385249e045c185830d278e1dca08bc3bf0996014c0af82ff070a0f04186811682bf014c00d817b0136386c2e4815e837b163c024417b8092006c0bd8311055e05ee4bd805380a60e14024801b037a0b5c0e483970ec64de487492492c321c8428b85130e6607f469d8131027204841b2806f0ad6071ca7b817b0baa0f2c13d41fd80920b5c1c2801b03fa05641b294b30996193c2ed856b095a086a0fec04905ae006c4c890ff19b6050425684cb052d072602481bd070a006c0e4839503fa525409080e50702066414b41c9809206f416b801b067e0ee41df84551f0e3f1c3ae81c9118e0a4c1d58b4d2316079a029c04900a610320dec83b037a006a144cb230379012614c83bf0092006ca838299077e012400d81bd169a0a2214cc2990672012400d82dd08d10a66144801b0532066419c804908d21b7c36e85e9056a0cf477184031ce10a6614c83398512012400d8b4d08a90a6602487588513012400d828915650a3e1499020837b06f414793ae837b0a3c841404980920a640de82ff06722d0400d8d93056d0ce61c2801b0a920d7a0dec01b12f6384c19c81bc80930a6400d896d06b6132c4bd8049141a0e24a6783bf016623e414687c687130d6c4bd801b070a0a642e685491fdd0d6e00d8339037a384c15b4117803625b41dd830b249e045c27580b28673) (q (ReplayFast.packedGroup 6 0x13c15980550b6e578c18f81af066e027c08988071fde4c02027c037013a028c34e8699009e165c07385c0841b12bc19241f3809e0074257801507e9039e10f82330462221c44a407f9c161a2416d83b9074e1ae4600404f813a00dc0f980e7009e07cc04e801d002a12bc03f8125025225b42d9850302164d6c4c041f3895e005400e809d006e083413586e2821707cc08583fd08060a1c755426b80fe3554135407f8dce2654159401b803601fa0e6c01b03990c9600d83248773006c28843af80361cf21d6c01b0bcd0eae00d842c8753006c38843a780362a5a1d2c01b15210e8600d8faa873f006c611439d803624421cdc01b10050e6600d87ec872f006c55b4391803635121c4c01b163d0e0e00d88e086e3006c951435d80364c1a1a9c01b15610d1600d8c62800b006c002432b80362e2218dc01b1a650c4600d893685f3006c49942f1803624d216cc01b05b10b8600d82e0841f006c107420b8036082a177c01b19050b9600d8c56859f006c64642c98036323a147c01b14d909c600d8a7284db006c573426580362852131c01b15e5097600d83ac8487006c60d42378036308211ac01b1491087600d8b548423006c59941fd80360d120f3c01b075d059e00d8c26813b007400a84af0dda006c0b384af2646027416a832500365704121409d80360b6404e84af2216059c0f38055003a4c8c00a85971c1607f400782e3037a18c40858991136a11e20fec01b043e08d42e4826d156215ac0fe409d895e079c02a80370b2e011404e82a683cf15a407741678036079c1088167054d084600d8167006e079c895801d095e4c8c00a82d5004e1d9c0de807905c618c42d8853901123aa475a8e4701f209720f3c01d095e055e00a86ec803b12bc991801d0bf618fc6d4861908f503bea188476803b12bc9918da9095e16dc077801d095e4c8c00c80f103d2055c2b489b50cbe08c44c2851c82af17eca8f863e81df03bc00e84af2646005415990e10b6e16c429c83372c2a044e00d8015043a085a077c01d006e038602294d6803b12bc00a801d0dd1013e02280d4803b04a42db40158036005400e84af01de1b3c082826503d2442c1d783ad21c217d436e82ed009e4d6c23a85690ad60d9c1f582112c2a0cac11481bc809f03bc00a85f50b2e140c28a850911fd005600d801d095e03bc367810504ca07a488583ad2646155c2ac855b17920054558401d81de17d4257804f0aae547c367863f0226038423a8513020a16ac2ac85550dba165c19a95d7003a06f2089c04f0aae1c8400a94b2803b006c0b389090cea13f41b08228802b03bc36784af08ea144ca8f82650bea195443386552b7a007418d801481c312bc07786cf04ca00dca9181050246155c23a83ef0dba0214044803f2bc60064100404f895e03bc367810504ca16c40278123286d013e00d80ef0d9e12bc2d8850308ea15ac2b4935b006e4384aa882650bea0384390836506c62d3410882f3022603bc2fa84af0b62140c9ad821121c20bcc5a686cf006e5544132804f1249044e19288b9009f0c0402740e1803603bc36784af0b62140c23a841f0ad615a427f9323020a099436e910b0b2e34ac0708e0b01d6047c138843904020dc411882370879038625785b10a724c8c870910b0036009c331803701f2351417280e11a863a9a07cc01b05dd03be00d910b095e00dc07c90e12aa203bc15c86d304ca54ac0828129035e009c1ce81130b620c94281853903c211d42b483650621044e00d90e1296609c46a295e30e221d045e087d6820b16e42db85030b4d03be07c84af0dd6055c0778557020a08b4a96832325ed041600d80ef0ab6156407c81e702ae12bc375869d0c9e00dc885860104222f942f18687020a0eb41d48e0b05e208c44fd8027124a03ca082c2f50cd903be00d80f903ce055c25786eb221616c428180ef020a098c08983ac84c7041425785b702ae03e401b8e0b03d2009c07988d10559041625780f9006e1bac2d8850303ce03bc27f85b702ae1a748858597045a04145a68da106ae0d646c1814700320e7c32241058036442c2578037040237bc23b85690ad6041419183a8820b0a3c92f8e0b0209079e110821f045903be34e864f01dd055e25786eb0d3a193c01b80f921c255441ce826302ae16c4281853903ce1c84077c4fd0bc625dc30080ee83cf006c257803721c2442c1388d450706382c2a58a4913be071c38841578036098c25786eb0d3a055c484816709f9055e2ad855904c612bc375869d179252cc27e815703cd098e00d803701f212bc8709551073a1bac327910b0b960b2413182712966493c5a6801904220be40a393ab0459098e00d855b0ab2133425790e1221600dc2cb95e31c16009c131913d063e07bc2d585190e4e1cc423283631a8a0d4c1678710863f141c0f285b884c7156c2ab8262859300dc07c84af21c255441ce86eb0c9e16dc2d885030a0e14e4164831f295a11da18fc01b1c16009c2f085cb221612bc01b80a303c22234188cd4505df1c443eb82cf8e82071e24c81c68593006c25785b10a0616dc26685e10b9600dc07c90e12aa20e74375869d2216165c192827110720b3c2b58477023e0b2417a835e8593172c3278211059208b2167cd8306ca2d340a3428f80360d9c1b282f9075d08de00d830b05fe0bbc75b8344845b) (ReplayFast.packedGroup 6 0xa82102c2e506ee2b3a0f9c72f05e107be1c582fa83bf37040bb934a83330664759405980b215e412b8f6c837f0bcc0df41dd86ee07740af81df05c655ec43b8871082a06f20efc34103ba0ddc0af821106721d8c0de859f06ee08d43e5887724064a441be961b04360e8493a82e283bb0cd4171957b10ee480c0e6859f06ee0ccc11a83a102ea086c6f181bc830b061417b41cd86ee0842035c06b0481070e24590b4835f3c4cac98f48820b1b9c0824147828e086a067c0cf12ad066e2cd87330a31047e4439139023d04d609a85931e05063e0ef818e833342bc20090a2831f07840f1866e831316bc17741838916037a0b4c6ed12ad059625184990759056e0f382ed04b9055e0ae857f28ee0d3c3ec80ab0f85054e057827d2a890546102821a8287480c3f8937f031d04d61468293200504c632a8273033219ec27c41218cb2080208fc5e310720772089c86711860fea085cbff1ce104160e18956820703446734049a80601243c540f98656059a073c0f901ce0b5207cc37505a9039e1bc805281c3118c06fcac106ee0e52067c10306ee0e7a066c2c906ee2c0a05bc1d50bfa015a04ec8b90435025e0ea910f040102260a185bb043501fe141827680cf060c4a6405783aa4c94100404f85521162021c221001a005c0338904804f2fa4447402192ae5294171401d942e0ddc1474019ab16090a00ac037095e442c00a801d00420064013804305aa07540a8812f0d161fcc03f82e2808712bc00c8027002a00740108043006e24ec4da81d512f204ec0ad4043856204c40ac401981fe008400e8015095e00dc0158a7f02b2578c00c402b81fe0222010d54b009e00ac00e8015221600dc01085030a3614dc29c809d05c611ac0ea80ab012e18a405b80271c16010c02b40b788d60b8c02180e0812f12bc0108503013a055a021ce3b0085015e131827118620e9c0ae83cf1061010e383871f0199008602b869d0d32552c027802b0446007400a910b095e00dc021851507de11cc05b8d8f0dae16c42ad80cf05aa009c00c8097037a00b40fa849b06fa07340108867042d0086171852b0c62008423540cf8f722fbc471800f08060ff41ee8e790526391205bc04f00ae005400e81d50d32107404d804308e6145434e954b0056088c88584af006e16c437685590ab618a405b8027003243145dd934d06fa4f8c189886705c611ac295802101c102de00a804f00ae00740ea89730d3210741f785152a9600ac111910b006e382c44480df130a0bcc1be81e702a60cd40aa80b708d5010e00e8015095e02740ea80430b6216e42ab93a88087005400e809d03aa00dc027910b095e015c34e8da112ee099c86280190d32165c2d885b90dda15542ab8477063e07a428c924f0de6062402183c6813b015c257804f12ee1a7434c954b0446005416a8097042e219c04e4057809e033caa584af264600ac02b8019013e11ac1718027002a442c01b80e10e3e38ec38380cd0c521b8a067c04f00ae0064013954b0056088c88584af006e155c2ad847508f2140c28a83ef0142033c3f982d703de0df407380f3977605940b4843c81cf14ac23592d101c3098c13881c71861033e2ab84af08f2547c2b88559009e015c00c80272a9600ac1118015221600dc0fd81e90dc61ba431482b9019e30d416c82171d4e219c1e28391046a29645e083a8819f11ac171870708d60b8c066871f068a098c16f80f8819b4f2c96683cf051e05741364057802a12bc02b855708f23efc02b85711c16552c027802b002a442c01b87f305c60b6c1dc83a7070e0e241c1819b0e3e215c9e588c10c52257c4c74057802a12bc027801d00ae26d412840b785c638bc1318271186208541d3405788ea11e428185b30252047c0ea404f895e438400e801502b200dc9db804f003a00540ac82b1095e00dc05b827b0412015c20185372c2a203205bc04f003a00541588159095e00dc16a8027016e06f403c809d2646155ca8f82410e9a1b8c24d869909320e74433409d837a0b8cb0a942e809f007400a82b1042e013c16a809785a2009a027c01d002a056415884af019a09ec090813508060ffc71286d70501007600a8097019e009c0de8079042e00dc00e84af019e009c04b804f037a56e42ad8559060e0d9c1d48abe809f013c067833e809f033c0138097009e12bc00e85572a3e15642aa821f002a165c07982b30dda1ba449880a10032170434c8995046203c418f8925059602744fd85050ebd033e00e8557095e013ca8f8559002a033c15986ed0dd209142fd83c70d320d82067c01d037a037c2ab8097009e00dc2c393a1002a12bc16a80cf025211e436b810b00563644302821706f201ec13240cf85aa025c0278037003a161c9d08015095e04140a286d71aaa042a04bc01d0aae12bc067847707de025a067c05d012f00fc04380df0109013e00e80370ae2442c04b8e0b009e047c3f982e305b60ee41d38387079e1c7c4a840a38c6206f2027c097003a00dc2ab84af08ee140c027805705a9027610f85fb013a178a04bc037008a234406782a7012e013a04ec36111fd013e257801d0aae11dc28a850308f21a64a8f85590aaa087c00a86ed0bf6178c1b085fb0b2e23fa00ec037013a07cc070801d002a12bc02786e2813f07ecaba404f83e602742578015221600dc34c820d01e2))))) (q (q (q (ReplayFast.packedGroup 6 0x6461b98298831718044ec40d586da0352028c69f00a1059625180cc821f3e147ee824b1f2500f601e93271fb2043c4ab84a10165049e31e86190c2a490a087c03d264e3f6402280e7094602ca01ec045024e255c05186dd1fca3f640c5810f1f0e17b436b8fe70c8e06f4073848d094601e44858e71112200ac3f38d6910fa05940668f5f007a501a087c9570dba3f9407382a705363b840f58fa3021e1e447388fd100820174042418b808a086c07340a39fc2028c1714185802a037a058c4531dc20dd41bc80b104d9049e171947902231abc32040d586e6014a054c257037902260ce825e808b06f4014c045030a01840038641000e1d44003808900520ac40888d7f015100a6014897b01a900a6003811101120804030830b005219043a880a8822301844ab8045024e398c161830b1ca204444bd8e4103a2014a088c045024e022412982b280c301140c58061024e094c088407f85c6014c2359417046901860c58045125a022403f800700c225ec367867d1fc602247da8fa31dc23f647f38fd1061610ac019896717ed01867f2830d00c1062e04480070daa1b6c15882b31ce2356c099805d00be00ac17f81b1066608640548d9906b90226044818b1ce104467208e63029a0444734418b808a06167cb824d1f69049e1738127049209347bc4127808a58947c540f981360c22044c08901ab011449640a9807e02a40d1805f010d02a6002803f0bf6185c31f874b0682025670180868053357c0148cf88113001c1868f551fca01863b68fe8808b001c1828045000e0184044818b05fe335410c4061939a001a022c0070c362ee4ab44007800e00bc1fc80952c4e0114030802d05bd0116003802f012a589c022802f07f2001c04a96270e3200bc00380952c4e088410c4095849e091c7c0405181f20842022c02f07f2018402282a504421c6416b809500a254dc0508c0f227e14fc8e586250c1636540938474812b088401783f900c201c400382d7076a0144a4a853f10162ee401695530c4a0eac16a847d0a3606c406f8211046a31e40ba819702921f24901847f16d221dc94a9299050602ca028c29906920142022c385005f0bfc017804512f6180404a807f12ca276404440958546086449480a901290116022802f05fe03540c282a10e3208620c2c0d5008a00bc17f82b300c200fc186821f10160c8c0c2843d04ce06420c2c061007e0c3410f8255110e0c2c0c2425586460acc0c8c29900a20d247e2876d1f850356003830d093a09647ed80bb8eda3f7a022c02f000e0aec15e807f06a20a444ab809b020a011413280d4805f001c17f802f061a02ec0c8824f0eda3e420c8c76d1fb500be017830d017625ec300830b13b20cb41518191049e3b747cf8fb901260d343ff41919f1a3b547c486ef029e024c0e8834d05d6205c40787ab1042568c160837a81773e541278fde805f00bc12c863a805f3e3c1268e6a800f3eb40038b091f16092c7bc830d1f660b6c03f8f9904aa25ec76c830b05fe024c7ac8fa52932053c01781d119e6205c3d5879d0176058c21184d10f06064212ac24b04aa3de2003cfad04423e9416c831506460c9c10c8fa706920a6486a82db07f23de4030802d2aa60b7c1c28349054a3b641d5803103a21e847ac87e3061e203c0038fb285bf07546cb810485b7173412a42d99016303c1fc808912f609561868faf0eda3eca110c32105fe202c1fc40a984420ab40448061007e1afc4438569015210f43bc808684a70c344bd849c812b02547d1834d05310866a72820986be0a6204ac0511f363e9414c94e512523ccc03f8a83012a188430d8fbd1f7219343ba83230761014602882192b79014614c820904a63ee402887191f6d094e1828209837a3e94732808904a608247bd405186fa53941a3837f069206f412a829f05363eec7bd805104ae3992028cd651ac601840288fbd1772202c8cc862504e61ac4007895701ce328c0d8808084ab0df4a728347111e0d247d28d651ac60ca419381bd16ee096412a8e651ef601840d8964085af3f047be82551f4d0b56194832106460c9c4318d6705ae328c2b38d6306c60b5216bc31b1aca0b561a482988597255c3178641005639aa081cdfd020619f2164c2c7059218b474b40ff8cc619ac07f42c990e2480c313429380c20212147c03712ad0276128809d028d0a360a882630f3d0a1e33e895680cf039403342838c6218bc171895705030894993427d81ca10f207fc0c908b1021607f808484f703fc25f427781fe131213ac0ff0985020607f808081ef03fc07b427181fe2eda135c0ff05c1072607f81c8841703fc105421b81fe0b620a6c14d043505160a2821a8293052410d40c98192086a132c4b90435098e25b821a84a312b410d42458962086a095c12b043504de09b821a8283050410d412d825a086a09cc139043504a6094821a827704ec10d42258976086a093c127043504f609e821a827f04fc10d41338266086a0ffc1ff0435047608e821a81d303a410d40eb81d6086a076c0ed04350396072821a817f02fc10d40c5818a086a097c12f043501f603e821a83ef07dc10d41238246086a092c1250435039e073821a8263088c09841538b06054a063c071018d08560e2822483a716540e9407f80fe57f2106c22305d1077639083e28017002c0ee420984ea) (ReplayFast.packedGroup 6 0xb8c0de807902a6255c2a580fb094a0b1490e87b316c9054e05782e3037a18c4033807900160ddc01b81530e0e48541214153801600dc00a837718521ec416740fb85c6152c38389570c5612942c281b7266e09bc429885910ba13ec27b80fb16d21f540eb91d11df902be0458377032d022e033818d0116108c0b58377003e0844033808b015e160c00581b702ea054c5cb81550fa6485a0a9c067003e0634105808b038e01dc0a9815d059606f20aec00b06ee0054a5c82ce82a7019c00f800b06ee1ec4a5c821c8117019c005837701e64e2c0458957002a054a045c06701e64e2c00f818d0416002c1bb84a51fb2037c254824280ff492414c406780fe022c0058377037a090c03386290c5e255c11280e721c21bb4375835b08d5019e033808b037a002c0a88377046a007c108817500fe090c240815d05c601ec2968dd3252a11ac41f8b970f46498a0aec07b0a5a18c49d68b5a80ff05bc005815d0046019c0a8837700fd05be005853102ba008c171858900ce05441bb81ea82bb002c045803712ae122c13184610d52033c85a41139792044a0abc6a90209047620b92d50cfe546c22b408b8016019c0a88377046a04740454153806e0bba045c153003e002c1bb821101be11ac0ba824502ba148c0ab80d901164c820abc00b002a0ddc00f8211036e059c1b9875723fe0a640af816f06fa074c1218589082e055a0b7c2ed23ca14fc1e441538016008c17180f302ea04746cd854a823b002c06f824521c103ce00f81cc80cf002c033826306ee090c0058067044a11fc12289570cd2161400f800b06ee084406f81cf08220f9c01182e322d614ac3158e2308d620dc3458587079a350464b8d5d046a055437f83730532554c91e815e80cf002c1bb868900ce090c23580f30016005414080df05c61c1c0de82830e7d03ce4ab84971fb1027e00a895680cf007c0058689006e16242d985370a960b8c2818957051a0ddc10882351fb2122c06f910301b24c848d8924a803f002c0a981ff048e104c0a98247003e08dc1bc800b03fe0ddc03380c5013e255c0f988b701e608d40ae811d1ae2064208ec377048608dc076834301bd03ce0ff8539178603a408e80f2813f02ac11b800b03fe0a0411082e280cf002c0a981ff048e05bc1bc806701ce027a033c15302de091c00581ff06f2019c04fc149056607540a6823112fe06e2033c377048607cc4ab815302de091c00f8379001607fc10c81bd013e0dcc14c806702b206fc118843d01d211ba04fc23700160ddc04f825280cf0de414d81bd06ee090c0af8957003e08dc0058067001a08f412695c104a70c5c11a424d837a0ae41bb824312ae002c0ff80d901da049406f8485093618a44a9868b0f9e0e7a033c1f3001607fc1bb846f116e083406c80ed24520df406f882502cd007e1bc800b03fe005c007801f01ca02fc03385070b66251c1338190848f054c00581ff04c60894122895700160ddc12180df039e008c1718e230d161f3c0c841cf81be255c1bb81ce82df002c0a9837702de098c112824512ae091c01180df0486073e0e78166848f054c005816f05c614ac11289570c560914131847f0cc60ddc12180df0b0610441f38837079a0f3c1b5846a82df054c0b78237801607fc344854a82df054c00581ff02de4c9c17141d183fe16cc2ab80ed08ee14545e1416f82a605bc1bc800b03fe08641bb873b03a2523c70b80d901da03a407281f30486037c21e80c5046208dc0a6807108cd08de0738125195a255c0de931f090a126a0e8c66306ee0df44258167074606420b7c00b03fe098c209415382de08dc0a9816b86ee08d423581c70485054e0b586ff02a612940b782370432002c298858723e235740aa83cd06ee08d40af824302ee4d9c68c416b832205bc11b8153043207140b583770486002c2c385310d5e165c5c28669049a1c54860416b82de08dc10c8cc902d505be005825303a2161411b821902de2e5c0b5c377046a11ac0ae816a82df086411b858503a205541b9829902de05ae1bb823502be11ac03b816a83a3054c11b81d102aa06f43b684a506ee0b1431780790d9a229c8c8883d0816485c11a41d1894a06f401582c50c5e01e43b686cd114e1edc08d81d11cb505be0a9800b04a614dc11b8219099205bc63581c5001614dc2c481f3048e12a420b88811199093612682e284a70b8c0a98237043209361bb8235296e057a123c00b06ee08d40af80df048e008ca5b82e2848f0ddc2a28166846f002c0fd81530d5e06f4135802882a7255c005815303f652e401b8377048611ac05783810443002c00a80df06ee00dc5d8824282a7002c4ab8037002a08641bb815305c6088411b917f1aba05541e682350486057c06f84870c1908de2c282190dfe002c2c38531006e00541bb82350486057c06f8177090e02bc20887230fc24954422843284430b8c10c83770a9608d4798815e8027007c00983090871054e4ab81bd04421c540a94221801600541bb80df006e08d4121815300ea0da20a9c00b002a0ddc06f8037046a090c23583cf02a5086619a821884371abc135421985c60ccc1bb823500160864235815d06e6492c14c885d1036472c3d181ff28520cc210cc2e306ee002c2c38531066607ae11a84e30379002e1bb800b046d067619a82e2832f0d0411a400b8016)) (q (ReplayFast.packedGroup 6 0x71a07ccd1519de040469b409b9e4e3d4c0808eba802b026c4ab8225006e006c00a86df0dc206f403c8107008e03e42a3410787be0f7430185870a6252e410b91f1034a00aa07cc223001a003c02082170c060f6c2c388d3285e0b8a00ac09b12ae089400a8037003602ec33d83df001a003c023804101ee041a05dc1d50562011c07c409b8d5e026c05d826b04c505b6391819682c31c549d8415b8142055e02e80f68177026c15c847f00360f3405d80470096055c09681bd0c5e006433486cd113e210c8e2899b0dfe45fc1ed912f0bca17fc08141578436026a07ec62b2a1e3a5a05dc09b0d5e09ac00d83df0bfe03f430185e525ea026c357809d025a06f431780bb02073c8c80d82071e9d03f604d821b0271026e357801b0852029c2ff85f903aa0ac4023809b0612091404e8133045a4b7c47640a787be011c02b409d826e0504045c1d50bfe015a00dc04d0c0e006c1ef4083841e00a203ec0e712ad01ee01b826a8037006c0124073a95e0f82032c10312ad018e159892105a6110c2c5814d2a3a0412012c0d50531006e00d8607009a022c01283e08043110cabc401b8036018c0de8021006e01a2010c0630042019400d4069839200a2032c957037a0b14026860707c2129403c862f1d663a6422286411d361c5427640638042006c1358037037a072403c8e70804300ac00dc0730192006c010803701ce09940268a0d0566013430383e100c6022c012406380c605341cd820f130a0794074892280c70174043401b80e600140268607059a06f400d844504ca110c21d826303ea255c1f0862f0ade071411b820f250a1c5424e805f80f60612012c30d061647ca00dc0c9009a087c0128149028e017c50680371bea0acc03e8267041e085400d4025819201cc026860701ce0aa414d805f004a162c1f040259bea0d9c17682f5043e013403180050c0e0b3447b83f1004a022c74340259bea0514012801b03fe0d4a012c04d0c0e2f44041402180be03240398005009a181c166821f00d2022c3bc8025014e04a404e8065110e37d453b867710a236b406788c30c820082032c07300be009405381290ef2181c026808b01920014166821f229e0acc13486bd00ca214453b40a781920534154829b1bea1962012c7790c0e0134045821f088604ac1f0802502da06ca034c1bd00d204b4095802880d3017c064804d0c0e01a42ad81c51bea0aa40a68083841e04342d8406980be01cc002804d059a087c8a7806900ca020c1b286bf05e609f40ad408381920a6c13386bd029a261400d81e901f90196002804d0c0e0b3410f80e900ca03ac1a9829b04d2055c65888ae80d3017c0648073000a013430382cd043e020c074806500d2029c14d8269029a2144107810d0a31029e00282cd229e029a041c005059a01cc8a7805f0192013404180a7856604a401e408381920a6c13386bd029a0bcc4c2808301fa0e6a02fc1bd00be0494091802880bf07d40b0822f00be01f60648073000a013430382cd043e1de403e83e10a3a10f4031858b014e05c202fc16103ea08bc026805f010d018e35f95910719017e00282cd009a181c10f801700be018c10a83e10b16103c47b819b021a08c6107803c845f03240268607043e07144438df500be018c03e82a90cee0f840a48851220e083a0fac13d027e01120b0c1bd02c204f409f802882c32044026821f02c2221c02e807d045d058606480050112087c166804d00e620442c581f5229e05840ab422f819237d4154814921c2006a0fac25124b2105c88f888682c3032410f813b024a0a6c1a9959108dd040e0de82e30c5a4c3a039c04d037a07d40398a0d020601e4186821680e707d4303804d07c201cc320830b295d01ce0de89570c5e0bfc0de84231d76422c03c807300f6032479380030f4e1ef40b0830b1edd07d617f856d0c0e01341f081bd059a1d8c10f8839048e255c317800504620fa4133835903d608bc02f805d03ea32c40e99064848f156412381038192099408142318c0e01341f085590462091e0158237861a139a118c0c9046204fc22282b2846303240de89570c5e00146fe8089055207ac83e422f810e10f41c98eb683f31e9c3d287e70ff207e411742218582014a10ec01f0191086628789568017002c325420780162eca101c00b26a90006005800083e7002c22541eb80160a520ebc00b04f102f600580bc83a7002c1d541cf8016080a0e6c00b0749071e0058632837f002c1cb41b9801609fa0dbc00b072106a60058b2c82c3002c0b041638016058a0d3c00b06f502d600580b48007002c001419780162ae20c8c00b15a506160058a0e82eb002c565416f80162b0a0b5c00b150905760ae820882cb17fc341415d840e0d2c1a4904682a717ec22f410d8a620f8207dc48d02c9007e005801e81e7128406640af839200f2045c53507c1019e0d4802a80a7002c029401f858e014a009c1c90215002e1bc8067001602bc2c385310992007c2cb8377037a022c014820b187e35040b681a705c6184407d86ff0a5618c42c283df002608c4a53810d040202dc3318015117a0dcc14c8be30bd6059a045c0af01160ddc079816d046903ce15c81bd00ce03cc057800b172e0b8c45f818504d6019a07dc2e3037a18c4005803712ae190425282c520e2111c7b140af803e0ddc1088067015e) (q (ReplayFast.packedGroup 6 0x9a414c40f39c4203ca07cc0f910a21ca42eb40f980a603dea01878e81e7409481c82491d7d03c630a85d481431b0c5268615078e1754050845881d70afc02940d78192034e1ba8052818f1bb40c58288817f15542b1845681771d4441a408381061162050c01b02b1027624580f28137139483e4099856e0cbca83408f81a604d41fe950481170fbc07584768107006c0ea40738dd60862037d09b20d21aec84a40658bfe17e40824047989205aa014c1731cea06547fd4021a9fe031c3fa4011819e3f9a006c01b002200840a08429013a006c0088021026e05040ea8bdb001e080498884290bfe0f6c006812b027a005422f86d1045a04c4014820f24be08f2014c13d028204dc22f822d099207dc29a81a10732074c6fd80648043004400a81c9004200a402383e10bf2019e0358380808f006c033842908861114023800f001a008400a8011039209c40be859d04d654c422f806b01ee0b8c07c853b00c9019e00680290042006c89783db0b8e041a014c021002a00440e4827102fa167400d84c90a6a00a4006804707aa09dc032c45f037a041c8cf80588053008400a8011039209c40be8bdb017600a413b827b07be079436c83ef0b8e173c0788099150601ba014cbdb0176008400880150036111c221843b07a60564111842309920724138817d0b3a00a40328067031e0b4c046826b0db21b840de809b00f20402033c2710b3a005c16986ab0ada078c3c481b7035d01962ce8171269900a611181c90a6a1324138817d0b3a02840f082d304d222548cf861700b206f2010c015002206ac0e4401180360044171802100ca111c22f802880cb006c0328041001a019a035d46b0379019e06b81bc80cb004417192f5005306f43188fe080430084008801501662f6c17189570c5611fc014852b079a1bfc97f92e28043004417189570c56005423f83cd0042111401486ff25fe21dc030d517016500a617189570c56190498740218022005423f801b00421904032804703aa0ae417189570c5614ac1e686ff01fa4bfc43b85a907850086010801b0bfe0a7c053402180220b8c295806b08fe006c1e68029008e05642a382010cc6255c15c862b0d9a229c450883d10e21012008c06b0036004401480470a8e0082014cbdb0562056409c8447061100864ab801100360034023804102b217fc22281bd263a18bc120863d29fd004601480110c061c541ed40118042004400d806706260d5400a81bd00c2039c1a08083041a472c0138041045101860de807900c20a7c24e8341005500a6008806700361114221843b00520c4ca2981a4805306f40b0800d0082035a010c01100ce006c014804700421114221843b0852255c0de826b0c5e04b4039874d1e6e06a40478edc80e700140d28312804300a4020800d12ae006c0de862f004244bc1ed85c7048253fa010c01504ee006c0338029008e022c096829f097a00844ab801104460f6403980bf03a642648078f131e92199c10340bf8a6613242cc90e910ea1a8c385863d03d101ce1aa80be8043005400d8073004204b407684290979008600881c50b3a019c00d8d7103e214341aa8359017e00841ed8603062502fe38a831280e7005400d827704d610a2014c95700ce006c0028335037a18bc014826b027e01cc26494af0a664fbc97a94fe80e700a4135813f17b6255c1ee83e104a2171c2fc86c3047e0422008c06b00ce02fc00882730b9201cc1ef40bf80d6006c05f800d008e01040aa845f04e61744083c1070379055605f8041001a01ac00d81bd04e617242e8863d020d02fe035801b017e10a411c40bf82aa197c05f415580360054033806b0336088c21e81cb116e24840aa80e910fe09cc1d785c90ba20f8431e8aec8337039c0cd82730b9201ca0aac27704ea03c48e040bf80ce006c0d9406b80ce006c007808d17b601ac4ab8155017e06f431781a90bf2190497a83e10e9a56620d9c00502c20c4c19a953b16f20bf42b785cb08860f7a0d4cedd1f0206a47ed415580d6003c5ed826b017501ae0078017003607d413281bd010a035a033c01508fe006c1e68155009613845ed806b00ce0854223815904ce06cc1128264836701ac033801b00962f6c10a844702b2099c2708155002a11fc1e681b3044b0a64432836d2b4215cc43b846b127e139c11a41b38036012c5ed8215036610a210ac06700962f6c270801500360f741ef92f5099213742e381f504ee12f42cc80bf03d207520fac01717b6006c0f280bf01ce07520f2c3df0b8e4bd400d81bd010a041e120805880d7012c22184df07b9019e0258bdb09c2019c02581e507be171c1ee84dd25ea13845ed8107002a006c03580e703aa04cc11681f506020c6a0fac01b01ce08b402583df0b9e0f7426e84c90726168c9f7406b899212f42cc81e909920754099822d00d601920f4c957027e06f4032862f00d653fa0f2c4e100962f6c00d842900ce09940d9c13f12ae06f431784e1261e17e431e861b105d06966bf9352820f012c0838bdb09c2019e0de807900ce085a0cdc27707be0c2411585468177006c21480ba820f012c5ed801b020e111c09c83df04560ac2083c04b17b6138400a801b03aa056415c813f01ce09cc0de89570b92174431783e10c7a132426e80650a4201ac1b788650eda1dbc6c641019c923a0475e8ebf0062) (ReplayFast.packedGroup 6 0x34c006867d1752004400782b3004a0e02007c2710b3a07240de800f0dc20a6c01282e30a760cec9f7802f83560162012c6e1035601aa007c079001e0722008c17b04e1003e16081ab1d3d001e001803712ae06f41628079000e09ac74f4007806e255c254858908fe000c03880070cc606f4015862f058a44c436688a70f6e02f408c4007800600dc4ab81bd058a18bc00385390b12034c006845d0ac6165ca97819f24e609ac83e40078056000e018800304ca094400386a90021001e001847f04c609944ab81bd0c5e00940648031001a00bc0078007025a04fc15a8fcb1f023b742f98206800f06f4018800f000d00be018800f000609944ab826308fe06f4317802500a60db414c802f0ec6000c00680c904ca255c0de862f001e0aa414d8fa906ce0c1c987403180060994020803112ad0106020800304ca07aa020c003001e050483e40318c5e06f2007c031019218a4001826512ae098c128847f0082198c2fa867701e2003c21c80b32a2e21e445186c5019e014c42880f6801f198c314895708fe0ae40074041800600c400680c904a209941318df900820ae432081bd00921b0c8a2404992ae4e9c06790bf0ee20192020c00304ca094401880c9056637840068df90c8207ac9d380f8806318a4001826512ae098c23f802581d619ac007c6cd114e47ac0304003801e039c4ab80250006128424580410199000e00780e712ae000c01886290cc60ae436688a723d6545c05980418062003c05d80e70c8100c60298025001e039c4ab81830006003c07380d712ae108c08b81bd009e0a7c317901320a23c6c01881b901260db40fc4003801e039c012804101ae255c0de862f022e013c211818321563c6c8098667000600c421b404181ae11642fc800f01ce045c0278159000a022400780e701ae045c027914501e60096012800f01ce035c02084590bf2049a020c025001e039c2fa8126804b105c00780e712ae0ae406b8025008203fc22b8571037a36340594041804a105c045800f01ce255c15c80d7009204ec09280412a9e11dc3458515037a021c0258df525aa07b42b88747039a0e02025c00f01ce255c02481bd0c5e105c092954f08ee0f943458071079a009415c86630d8e229c41e84090a4a02ca024c4170116166400780e70092012c226804d043e006c02a88c700c5013620b808b009a06f40168020809b035c0a285992486140c28a8509037a29ec010404b81ae01240a280ed004a1ad402683e1009601b49218e7b046101b606b92d50ae2009400780e712ae0ae434581bd00cb1d1c059404d81ae05142e38607037a44fc0104049882e166400780d7025201246fe8df5009a17943018607015a553c20b808b001e039c4ab80d7037a00b4317836f0eda040a026c0d700921ad40078129050a105c04583e1009a041a024c00f02520a14aa784170116039c2ff89ef0036041a012c417001e1624209812901dd005e8f28298801f035c00780c7002e00942c485b7020a17fc02486a913de329448181150036048c11640638bfe006c5a0804d023e0dfa024c01701ae00942c481050bfe01b441a90e1017201cc086951d0201009600b800f018e0094032804900e6490c1f6863c804b031c007801701ae10e404c86a90f3203d4041801b022a11cc46c844d194a240c047822d0c3a047411881b10992068c28c4017801e035c0638459002e240c04d4017818e003c012801712ae018c0e9806e804b005c00780d7018e1624036845703a6105c35480cf2135005e06b80bf19ce116400780c712ae009410080170b2e162407e84170d52033c0e180de802f035c012820108b2005c33f8677017e339c00780c7011e09740f3823106ae025c039804924860fb40898638812f06043548319194a240c63381b10459023e063800f01ae018c354831901da0a12031c0c7001e0124076954e8093255c067809d2169009606b8459002e19fc063800f014a240c0f5863d210a186492180ce802f035c22c80c70255003e06b8439001e028406884590766003c06b80a101a2116401283a30ff62512007c0d7004a166c21c8049001e05240a680e901ca010421e88b7099e07049148063012e11340a5801a801f009403681f7001e0e8c145400f81ae0094024800f011e0cf400d89eb03de051c00b8086811f166c3b181c51372020c33f914f09920f82007c0d70092003c02683d703de07541008407026901b60ff84128093035c673843908b201241008655011e19fc428878701ae11640248201011e02fc67380250b360e8c03685890515012606b8459168200945e8837f0211009606b80c7009204c40128135810619fc33b81dc8263031c06b833c82572514047c655168227040b2808e818f035c0508289128a0adc06389bd028d031e4d680c6814319f4041404981ae255c19e80a1009207ac16e40498462035c04184390cfe19dc4288641228a0cec024410981ae020c33f86770872080400d8ce703264514052c01b013707ac04d40a181ae0cf4041867f0cee255c21c8835004613fc171862b014a080400d849119ce24340508192814b255c01182e30c5620d427f80d70b120cf408480a5082e02860508183215d0426011864100e50416159845b0105040661c814681fb05c469540f9819e4212027c01b009d03ce0de80e701e6014c067836d01f2)))) (q (q (ReplayFast.packedGroup 6 0x1c17180670055001e00381c90e760e02015c07f06fa56bc43c88a310ee21c4293808f00561d14345871b0e3e1e2c0434007816601140568fd88007001c00180a681630b2400340af818e001a056c0030186001a052c111000d028610d8006813f000c102409d800e000c05b4057800e000c02b409b800e000c0564099814a001a04bc471000d023e11d8006811b000c04c80068117000c04b80068113023c00340878006022c0034085871e001a041c089000d01fe65e800680fb264c003407b904e001a03cc003186101be003800300dd01de0018ce080db01b4003406b800601ac0034065800601940034073800e000c5c34071914a001a034c68d000d019e316800680c70b1c003405d8586001a02ac68f000d013e3348006809b000c8b380068097000c614401d80060072024c497000d011e24f8006808b129c003404380060622020c6c5000d00de31780068063122c003402f8942001a016c003048500ae3658006803f1b340034019800630aa00ac0031669004e003849f0021001e0298003002a02cc0098175003e00ac0fd8185000e026c2c380770a5a14c400c809f01be121c20881df032e00b406c836d00a900b6003807727a6050c426402b8006006400380150166027c06f801302ea1a7c427816a803f000c00c8007016252e401e800d28de05ba00ac003002a001c009801901ba05d200ac197033a001c00a88b523d6568200ac527002a1c7c157401582ea004e060816b01aa01fc0cb800301aa01fc0098053008e001c138803d016200347e88d811afa012c0bc80b303b6037c046852505c60054a2e8018802b1c8c439887710e20fdc955401381aa001c04f802300fe02f426082e31e72027c009837501be001c105809f098202f40b58003000e00547a684870031005600180070b5a005406d8f4b1a82080a009c007013e08441ca80db02bd001e003807d0089003e00193d4800f014c003800f002607dc00f81d3005600b417187bf037a0edc2a0824f02d60c740cb402d8666004a015c175003f004c0fb8007001e0b8c06a816b037601fc0cb4013800e167c009820f018205d2009c007001e0b8c00f801100262d1200fc00301aa001c2cf820f00aa03640768019168a21cc4248c3d01bd004e0c28da7032d003e0078341030900460018018801f000c00c80d5000e167c0c6820f010e004400780d5000e167c0c6820f00aa03b406f400fab2a21cc8e9800e8023001c2cf959510e6474c42480d5031a083c0438c3d01b20154007c1971b8205d2003c05301660274003802302e9001e1718053016602740ba80b301aa05440ff807f0106000c00c816f02da258a001c03101a6004c0038003001e0a1c0508df5009e007c008802f005600b40de402f8022001c01880d3001e028400f804f050e37d40098003008206f4016936b052600ba016c0590c8a00b419180428023003c008402f800e00c4069800f0142013c009802e803f034c0078287000e004c01b400f800e000c00f8049001d00c600380130062034c026828702d101360188007009a007c83b404d81a60872018c03100920a3a018c003009a034c024829d05560a9c0098007006e06f4018805901c658840ae4031800e00c2026c1c90083001c01e40138026001c00180af0082001c05d81108083004c0038003051e02ba009c007002600c60d5803c8027004c16880028027001c7598041051e0d040de8003002603ec74f80bf006218fc2fb821680830d04088401f894a000a009c221000500461478007000609c401e400f803e41da003c003037a01e400382211d3e001c00781ab0089001e001807b000e034c15c800f037a02ac065847f0006004c038808502fe0174024804d01aa0104138811b00e61ed4008837d105a5572020c0630081012610d80028027003c001821b0092019a007c0c9000600ac007821b00920a3c009400f800600ac0de800f00d10326069800c814302844ab40a78d5e029a063c6af0c79030e3578276817f246c4ab40b982420a6205bc6af016d015e3578056815b1abc14b40a58d5e07aa04ec1d912ad026e061895681331abc34240978d5e0f0a047c6af03ad0236619895681171abc0e740898d5e11b2043d3c90531020e1b889568103500c14c4073a69a0a62037c6af263901b6357843e80d71abc92040658d5e4a22031cd710531015692f8298809b12ac4ab404b8ec60a62024c6e112ad00fe0e28298806f1b8c4ab40318dba255a012d0830eda421a007c003006e255c03c82c51d3d001e001803f01a6001c33f81bd02a612ac00785c7227e08cc0ac815b00b1003e069800f000e19fc0ea80310092034c003867f001e07540068003006e054c0e48609004a1c4c171404981a6001c33f800d1f52000c01f84ab02a6042c79c802b17b202f201fc00701a6003c33f803103a9003e0698233000f00fc003800f00061304020c0bd1e7100fe00184ab04d600fc0014007800e12ac001826b0006001c255803f92ae007c0078fb4800f000c0038275001e034c0068003084619f47d4803f0db21b847e88ee11fce3f940858fe10066071c015808d02ae2f6201fc1d5056625040ad803f17b207b40c38080801f000c0078957003e001c0e4827102fa167402081bd1bba255c03c862f1d3e41f40d692728083003c018c26b0005003e00380030392) (ReplayFast.packedGroup 5 0x504010823f06460db400b4019801e0194046829f006a006403990a1202e415478f85ef0029006604681bd00ca0a7c01d85e5006e414478d9013002b024c005400f807600d40468663000a003c15280570bca17fc00c800900c6007400a802f20e1007601680490b023c6c02090131c1a4274708800b0ed6228c21380910aa10026008804700110066002806f006a00ec007808d054a015c2f285ff0cc611fc00c800980c600442c080070082229c8f5803d066a00240af802302ce1c9403d401988fe0234152866300c6010445391eb107a007401780190e0e44641c080b3046a09140de807d072900be02e81bc803b3c1c83d90070106081c7a2401988fe11ac6ae8060801f0804029800f003200740038201007606640978fd8803b001c01d81370266042a00cc5bf0401003e100808d00a6001c0628035000a003c23f8007002b012401780310032010c6ae804b0e0e0b8c1c08335004614dc00e809f00f2074402d8014807701bc01d403d85c606fc48f8d5d016500d60de806f006a00ee2fa80ae806b02640468005006a42f4843903b0552092c8134035800a00d41718067217900d60378335047d009e0088009968a02ca002c00500760292002c009037a00141868058800b1bfc01d82e3037a019c27788ab23a60024013837d06464c2c1868005010e243c037823e800b00ec0138323000a588437f82e3037a019c27788ad238a38a401a8de90101009e01e83332c3200ec17181bd00ce425c027830302ba009c028404f866600f601d82e3037a019c004805f1d7500d63ad836d005a013c307400980761bfc186800906060c3c0de82e300ce13bc45a91eb007a07f418a803480130c3401d81b1061e07f418183150dfe06f4171806709de22d48f580090a6201ac7b7902100ea422a01ac00906060c3c1868f6f2042422c01a8075a17221f402787e3005a203c1b68814806b00ec2fe806b06d6161c03b400985c6019c7b79021211600d40a78075217202342fe806b009a134432a816320b61eec1a6800880eb55ec045403d807606ac051403b861a0cd43a680050e9e01d401d81bd27de016201dc075061a1d241a080050e9e00f401d8094807b027403f813b027e00f203fc0a1013901d618683350e9a368c03a81bd1c52368c125880b1b7d01d671480a919dd01160298007808a0d040038063806e06f2003c013030a001c171802b016206f2015c04f0021001e19a800700c6004c0c2802300fe007c45087f7114e1edc0de807504b6046c11380ab014200ac84185f500ad01fe0318087009e16f404f404585c606f40338063014a00ae050907c800f018c0598045037a)) (q (ReplayFast.packedGroup 4 0xdc9874001800a023400082ad0b9a0aa404d865100a6000c004830b000d00260298001011a0aa401d82e300e206f2003c01b0f820bfc0448341066a084c0c8817706da02e410481b5007e0df48d48c008007006c18581bd00ba23e2000c0070bfe000c00385ff009a1954046800900da0034031803b006a01bc03280a1001e002c7fd8eeb00023cec0948f80801702840de868b0be2002c0098ec908f20382009c125227e391c1248ef08017081c0058093012e049489f8028801f023400380a100ca17fc0268655001a018c01d80352026414478d85f10029001e00380630076026483e400781aa0194046829f006a00ec0318013000e003c00440138be217bc808400f801e404478a80152099003e0078eeb1ff6024c0198261225a02d2007c0390fc61fe4130905a800f018c0048035011a198c0028011000e004c2c082f9062206f4110801f113a229c8e991eb007a009c6ae802308d6059c384870300d201542e283351042057c95781a6801300242ff8073001e0194046829f007600d4037801705c61c1400c8013037a019c82c901d002a3c9200cc08d0bfe01cc00690ad202e415478f8067012601140f94017866a08fc0de80a119ca04ec0874009806a198c002800900a6005c00c80490021005e007808d037a0a7c01d806f027e) (q (ReplayFast.packedGroup 1 0x18a4008800b00460204059868b0109002e19a90c10ed60ae431481750092007c0cb9211113900260528002800f000400280990049000e0de80050002) (ReplayFast.packedGroup 0 0x6001c000800500a60024015836d0e96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33586 : (runProg 6 (evenMask 217) (s33586,get4 s33586 0) p33586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h36 h62 h64 h78 h84 h87 h90 h92 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u100 := (R u36 Z1837 36)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33586 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,Z7426,(R u1 Z3 1)⟩,⟨Z813,Z4865,Z813,Z813⟩,⟨(R u36 Z1853 36),(R (R Z5526 u23 23) u87 87),(R u36 Z1853 36),(R u36 Z1853 36)⟩,⟨(R u113 Z2555 113),Z6638,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3765,Z7683,(R Z188 u84 84)⟩,⟨Z1102,(R (R Z5057 u78 78) u84 84),Z1102,Z1102⟩,⟨(R u36 Z2050 36),Z5747,(R u36 Z2050 36),(R u36 Z2050 36)⟩,⟨(R Z2781 u126 126),(R (R Z6792 u64 64) u128 128),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z354,(R (R (R Z4134 u23 23) u78 78) u87 87),Z354,Z354⟩,⟨(R u92 (R u90 Z1336 90) 92),(R Z5172 u78 78),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u107 Z2227 107),Z6056,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u62 Z2947 62),Z6974,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u107 Z548 107),Z4680,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1575,(R (R (R Z5339 u23 23) u84 84) u87 87),Z1575,Z1575⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3252,(R Z7302 u16 16),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3598,(R (R Z7482 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4918 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1939,(R (R Z5546 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u113 Z2614 113),Z6674,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3828,Z7820,(R u65 Z232 65)⟩,⟨Z1127,(R (R Z5080 u78 78) u84 84),Z1127,Z1127⟩,⟨(R u36 Z2066 36),Z5787,(R u36 Z2066 36),(R u36 Z2066 36)⟩,⟨Z2827,Z6856,Z2827,Z2827⟩⟩,⟨⟨Z382,(R (R (R Z4260 u23 23) u84 84) u87 87),Z382,Z382⟩,⟨(R u92 Z1388 92),(R Z5201 u84 84),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2245 43),Z6114,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3007 43),(R (R Z7026 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u92 Z597 92),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1611,(R Z5372 u84 84),Z1611,Z1611⟩,⟨(R Z2456 u64 64),Z6342,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3337,(R Z7328 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3671,Z7573,(R u65 Z65 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4951 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1976,(R (R Z5576 u23 23) u87 87),Z1976,Z1976⟩,⟨(R (R Z2679 u84 84) u100 100),(R Z6715 u16 16),(R (R Z2679 u84 84) u100 100),(R (R Z2679 u84 84) u100 100)⟩⟩,⟨⟨Z277,Z3876,(R (R Z7851 u64 64) u128 128),Z277⟩,⟨Z1218,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1218,Z1218⟩,⟨Z2099,Z5962,Z2099,Z2099⟩,⟨Z2856,(R (R Z6883 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z399,(R (R Z4399 u23 23) u87 87),Z399,Z399⟩,⟨(R u92 (R u90 Z1455 90) 92),(R (R Z5234 u23 23) u87 87),(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨(R u45 Z2300 45),Z6184,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7104,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4785 u23 23) u84 84) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z5404 u84 84),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2495 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3418,(R Z7372 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R (R Z7642 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R Z1064 u23 23),Z5005,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1996,Z5669,Z1996,Z1996⟩,⟨Z2731,(R Z6766 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z321 u23 23),Z4020,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R Z1252 u84 84) u87 87),(R Z5144 u78 78),(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨Z2201,Z6008,Z2201,Z2201⟩,⟨Z2885,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R Z480 u26 26),Z4532,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1514 u94 94),Z5299,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2321 109),(R Z6248 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3145 109),(R (R Z7226 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z752,(R (R Z4818 u23 23) u87 87),Z752,Z752⟩,⟨(R Z1781 u100 100),(R (R Z5430 u23 23) u87 87),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u113 Z2519 113),Z6502,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3467,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,Z7430,(R u1 Z12 1)⟩,⟨Z823,Z4902,Z823,Z823⟩,⟨(R u36 Z1861 36),(R (R Z5531 u23 23) u87 87),(R u36 Z1861 36),(R u36 Z1861 36)⟩,⟨Z2574,(R (R Z6650 u64 64) u128 128),Z2574,Z2574⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3794,(R (R Z7711 u64 64) u128 128),(R (R Z192 u84 84) u100 100)⟩,⟨(R u30 Z1106 30),(R Z5062 u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u36 Z2054 36),Z5764,(R u36 Z2054 36),(R u36 Z2054 36)⟩,⟨(R Z2786 u126 126),Z6802,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z360,(R Z4146 u78 78),Z360,Z360⟩,⟨(R u90 Z1343 90),(R Z5178 u78 78),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2232 107),Z6076,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 Z2963 62),Z6978,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4737 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1582,(R Z5356 u84 84),Z1582,Z1582⟩,⟨(R u109 Z2357 109),Z6300,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3261 u128 128),(R Z7307 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,Z7496,(R u1 Z36 1)⟩,⟨(R Z904 u26 26),Z4926,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1955,(R (R Z5560 u23 23) u87 87),Z1955,Z1955⟩,⟨Z2628,(R (R Z6686 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z244,Z3854,(R (R Z7829 u64 64) u128 128),Z244⟩,⟨Z1134,(R (R Z5084 u78 78) u84 84),Z1134,Z1134⟩,⟨Z2077,Z5839,Z2077,Z2077⟩,⟨(R Z2837 u87 87),Z6864,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z387,(R Z4300 u84 84),Z387,Z387⟩,⟨(R u92 Z1395 92),(R Z5205 u84 84),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2249 43),Z6138,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3031 107),Z7032,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4760 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1620 u87 87),(R Z5377 u84 84),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6358,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3376,(R Z7336 u16 16),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3680,Z7608,(R u65 Z69 65)⟩,⟨Z992,(R (R Z4969 u23 23) u87 87),Z992,Z992⟩,⟨Z1984,(R (R Z5581 u23 23) u87 87),Z1984,Z1984⟩,⟨(R u49 Z2687 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z289,Z3882,Z289,Z289⟩,⟨(R Z1222 u23 23),(R (R (R Z5112 u23 23) u78 78) u87 87),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5970,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2864 u64 64),Z6896,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z403,(R (R Z4412 u23 23) u87 87),Z403,Z403⟩,⟨(R u30 Z1467 30),Z5253,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 Z2308 45),Z6208,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u92 Z3082 92),(R (R Z7151 u64 64) u128 128),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4791 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5411 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),Z6432,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3436,(R Z7377 u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R (R Z7666 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1077,Z5009,Z1077,Z1077⟩,⟨Z2020,Z5695,Z2020,Z2020⟩,⟨(R u62 Z2748 62),(R Z6773 u16 16),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z331,(R (R Z4068 u23 23) u87 87),Z331,Z331⟩,⟨(R Z1278 u26 26),(R Z5150 u78 78),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2205,Z6016,Z2205,Z2205⟩,⟨(R Z2890 u128 128),Z6940,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u90 Z499 90),Z4540,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1518,Z5307,Z1518,Z1518⟩,⟨(R u109 Z2325 109),(R Z6264 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3153 u126 126),Z7276,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z758,(R (R Z4822 u23 23) u87 87),Z758,Z758⟩,⟨(R u43 (R u36 Z1792 36) 43),Z5453,(R u43 (R u36 Z1792 36) 43),(R u43 (R u36 Z1792 36) 43)⟩,⟨(R u49 Z2526 49),Z6522,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3493,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,Z7469,(R u65 Z21 65)⟩,⟨(R Z827 u78 78),(R Z4909 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u45 Z1892 45),(R (R Z5536 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2588 49),Z6655,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3813,(R (R Z7802 u64 64) u128 128),(R u1 Z199 1)⟩,⟨Z1111,(R Z5068 u78 78),Z1111,Z1111⟩,⟨Z2058,Z5773,Z2058,Z2058⟩,⟨Z2795,Z6811,Z2795,Z2795⟩⟩,⟨⟨Z369,(R Z4158 u78 78),Z369,Z369⟩,⟨(R u90 Z1353 90),(R Z5183 u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2237 107),Z6094,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2986,Z7012,Z2986,Z2986⟩⟩,⟨⟨(R Z587 u16 16),Z4744,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1591,(R Z5362 u84 84),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6318,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3318,(R Z7316 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,Z7552,(R u1 Z41 1)⟩,⟨(R u90 Z926 90),Z4933,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1964,(R (R Z5565 u23 23) u87 87),Z1964,Z1964⟩,⟨(R u36 Z2648 36),Z6694,(R u36 Z2648 36),(R u36 Z2648 36)⟩⟩,⟨⟨Z263,Z3861,Z7837,Z263⟩,⟨(R Z1143 u94 94),(R Z5090 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2084,Z5854,Z2084,Z2084⟩,⟨Z2841,Z6870,Z2841,Z2841⟩⟩,⟨⟨Z391,(R (R Z4380 u23 23) u87 87),Z391,Z391⟩,⟨(R u92 (R u90 Z1440 90) 92),(R (R Z5224 u23 23) u87 87),(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨(R u107 Z2269 107),Z6152,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3041 107),(R Z7056 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4767 u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1624 u87 87),(R Z5390 u84 84),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R Z2482 u128 128),Z6380,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3392,(R Z7340 u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z88,Z3686,Z7618,Z88⟩,⟨Z999,(R (R Z4975 u23 23) u87 87),Z999,Z999⟩,⟨Z1988,Z5658,Z1988,Z1988⟩,⟨(R u113 Z2712 113),(R Z6748 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z296,Z3886,Z296,Z296⟩,⟨Z1241,(R Z5131 u78 78),Z1241,Z1241⟩,⟨Z2155,Z5980,Z2155,Z2155⟩,⟨Z2869,(R (R Z6916 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z440 65),Z4492,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1473 30),Z5269,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u45 Z2312 45),Z6222,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u92 Z3098 92),Z7165,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4796 u84 84),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u36 Z1745 36),(R (R Z5420 u23 23) u87 87),(R u36 Z1745 36),(R u36 Z1745 36)⟩,⟨(R u113 Z2511 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3452,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z7673,Z141⟩,⟨Z1093,Z5015,Z1093,Z1093⟩,⟨Z2038,Z5711,Z2038,Z2038⟩,⟨Z2757,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨Z344,Z4084,Z344,Z344⟩,⟨(R u90 Z1284 90),(R Z5154 u78 78),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2214 43),(R (R Z6028 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2908 49),Z6954,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z507 u78 78),Z4566,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u62 (R u30 Z1528 30) 62),(R (R (R Z5329 u23 23) u84 84) u87 87),(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,⟨Z2329,(R Z6276 u16 16),Z2329,Z2329⟩,⟨(R u62 (R u30 Z3178 30) 62),(R (R Z7291 u64 64) u128 128),(R u62 (R u30 Z3178 30) 62),(R u62 (R u30 Z3178 30) 62)⟩⟩,⟨⟨Z774,Z4849,Z774,Z774⟩,⟨(R u107 Z1830 107),Z5495,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2531 49),Z6608,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3500,Z7406,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3561,(R (R Z7478 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4914 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1924 109),(R (R Z5541 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2604 113),Z6666,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,(R (R Z7814 u64 64) u128 128),(R u65 Z225 65)⟩,⟨(R u30 Z1115 30),(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u36 Z2062 36),Z5778,(R u36 Z2062 36),(R u36 Z2062 36)⟩,⟨Z2816,Z6824,Z2816,Z2816⟩⟩,⟨⟨(R Z378 u16 16),(R Z4188 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1383 u28 28),(R Z5196 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2241 107),Z6102,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2993 u126 126),(R (R Z7021 u64 64) u128 128),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4748,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1604,(R Z5367 u84 84),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6330,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3324,(R Z7320 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,(R (R Z7565 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R Z958 u23 23),(R Z4946 u84 84),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1969,(R (R Z5571 u23 23) u87 87),Z1969,Z1969⟩,⟨(R Z2675 u100 100),Z6702,(R Z2675 u100 100),(R Z2675 u100 100)⟩⟩,⟨⟨Z271,Z3866,(R (R Z7845 u64 64) u128 128),Z271⟩,⟨Z1201,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1201,Z1201⟩,⟨Z2091,Z5861,Z2091,Z2091⟩,⟨Z2847,Z6876,Z2847,Z2847⟩⟩,⟨⟨Z395,(R (R Z4384 u23 23) u87 87),Z395,Z395⟩,⟨(R u92 Z1446 92),(R (R Z5229 u23 23) u87 87),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u107 Z2275 107),(R (R Z6168 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3047,(R (R (R Z7067 u16 16) u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u45 Z628 45),Z4779,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u92 Z1656 92),(R Z5398 u84 84),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R Z2486 u128 128),Z6388,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3399,(R Z7348 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3712,Z7624,(R u1 Z101 1)⟩,⟨Z1008,Z4992,Z1008,Z1008⟩,⟨Z1992,Z5665,Z1992,Z1992⟩,⟨(R u113 Z2719 113),Z6761,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z4006,Z300,Z300⟩,⟨(R (R Z1248 u84 84) u87 87),(R Z5138 u78 78),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2178,Z5998,Z2178,Z2178⟩,⟨Z2876,(R Z6920 u16 16),Z2876,Z2876⟩⟩,⟨⟨Z463,Z4504,Z463,Z463⟩,⟨Z1507,Z5274,Z1507,Z1507⟩,⟨(R u109 Z2316 109),(R Z6234 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7176 u16 16),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R Z747 u16 16),Z4810,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1777,(R (R Z5425 u23 23) u87 87),Z1777,Z1777⟩,⟨(R u113 Z2515 113),Z6478,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3462,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3761,Z7678,(R u36 Z160 36)⟩,⟨(R u30 Z1097 30),Z5042,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2046,Z5732,Z2046,Z2046⟩,⟨Z2772,Z6786,Z2772,Z2772⟩⟩,⟨⟨(R Z350 u87 87),Z4120,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1293,(R Z5167 u78 78),Z1293,Z1293⟩,⟨(R u43 Z2223 43),(R Z6038 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2934 113),Z6965,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4624,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u62 (R u30 Z1539 30) 62),(R (R (R Z5334 u23 23) u84 84) u87 87),(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,⟨(R u45 Z2333 45),(R Z6285 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3234 u64 64),(R Z7295 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z809,Z4855,Z809,Z809⟩,⟨(R u36 Z1841 36),(R (R Z5521 u23 23) u87 87),(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u113 Z2551 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3517,Z7417,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,Z7427,(R u1 Z4 1)⟩,⟨Z820,Z4867,Z820,Z820⟩,⟨(R u36 Z1856 36),(R (R Z5527 u23 23) u87 87),(R u36 Z1856 36),(R u36 Z1856 36)⟩,⟨(R u113 Z2556 113),Z6640,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3769,(R (R Z7684 u64 64) u128 128),(R Z189 u100 100)⟩,⟨(R u30 Z1103 30),(R Z5058 u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2051,Z5761,Z2051,Z2051⟩,⟨(R Z2782 u126 126),Z6793,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z356,(R (R (R Z4136 u23 23) u78 78) u87 87),Z356,Z356⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z5173 u78 78),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u107 Z2228 107),Z6058,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z2952 62),Z6975,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u107 Z551 107),Z4692,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1576,(R Z5352 u84 84),Z1576,Z1576⟩,⟨(R u45 Z2338 45),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3255,(R Z7303 u16 16),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3602,(R (R Z7485 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4920 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1943,(R (R Z5547 u23 23) u87 87),Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z6676,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3829,(R (R Z7822 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1128,(R (R Z5081 u78 78) u84 84),Z1128,Z1128⟩,⟨(R u36 Z2067 36),Z5818,(R u36 Z2067 36),(R u36 Z2067 36)⟩,⟨Z2830,Z6857,Z2830,Z2830⟩⟩,⟨⟨Z384,(R Z4270 u84 84),Z384,Z384⟩,⟨(R u92 Z1391 92),(R Z5202 u84 84),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2246 43),Z6116,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3009 43),Z7027,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4756 u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1614,(R Z5374 u84 84),Z1614,Z1614⟩,⟨(R Z2457 u16 16),(R (R Z6346 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3339,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,Z7574,(R u65 Z66 65)⟩,⟨(R Z986 u84 84),(R (R Z4952 u23 23) u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1980,(R (R Z5577 u23 23) u87 87),Z1980,Z1980⟩,⟨(R (R Z2680 u84 84) u100 100),Z6719,(R (R Z2680 u84 84) u100 100),(R (R Z2680 u84 84) u100 100)⟩⟩,⟨⟨Z283,Z3878,(R (R Z7852 u64 64) u128 128),Z283⟩,⟨Z1219,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1219,Z1219⟩,⟨(R Z2100 u100 100),(R Z5965 u16 16),(R Z2100 u100 100),(R Z2100 u100 100)⟩,⟨Z2859,(R Z6885 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z400,(R (R Z4400 u23 23) u87 87),Z400,Z400⟩,⟨(R u92 Z1458 92),Z5247,(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u45 Z2301 45),Z6190,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3076 u28 28),Z7112,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4787 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5405 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2499 49),Z6404,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3432,(R Z7373 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,Z7661,(R u65 Z118 65)⟩,⟨(R Z1065 u23 23),Z5006,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2006,Z5671,Z2006,Z2006⟩,⟨Z2734,(R Z6767 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z323 u23 23),Z4036,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1254,(R Z5145 u78 78),Z1254,Z1254⟩,⟨Z2202,Z6010,Z2202,Z2202⟩,⟨(R Z2887 u128 128),Z6933,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z484 u26 26),Z4533,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1515 u94 94),Z5300,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2322 109),(R Z6250 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3147 109),Z7233,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z753,(R (R Z4819 u23 23) u87 87),Z753,Z753⟩,⟨Z1782,Z5443,Z1782,Z1782⟩,⟨(R u113 Z2521 113),Z6508,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3488,(R Z7392 u16 16),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3548,(R (R Z7433 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R Z824 u78 78),(R Z4904 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u36 Z1862 36),(R (R Z5532 u23 23) u87 87),(R u36 Z1862 36),(R u36 Z1862 36)⟩,⟨Z2575,(R (R Z6652 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3800,(R (R Z7726 u64 64) u128 128),(R (R Z193 u84 84) u100 100)⟩,⟨Z1107,(R Z5063 u78 78),Z1107,Z1107⟩,⟨(R u36 Z2055 36),Z5767,(R u36 Z2055 36),(R u36 Z2055 36)⟩,⟨Z2787,Z6803,Z2787,Z2787⟩⟩,⟨⟨Z363,(R Z4148 u78 78),Z363,Z363⟩,⟨(R u92 (R u90 Z1347 90) 92),(R Z5179 u78 78),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u107 Z2233 107),Z6084,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2975,Z6980,Z2975,Z2975⟩⟩,⟨⟨Z559,Z4740,Z559,Z559⟩,⟨Z1584,(R Z5357 u84 84),Z1584,Z1584⟩,⟨(R u109 Z2360 109),Z6302,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3262 u128 128),(R Z7308 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,Z7507,(R u1 Z37 1)⟩,⟨(R Z905 u26 26),Z4927,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1956,(R (R Z5561 u23 23) u87 87),Z1956,Z1956⟩,⟨(R u36 Z2645 36),(R (R Z6688 u64 64) u128 128),(R u36 Z2645 36),(R u36 Z2645 36)⟩⟩,⟨⟨Z247,Z3858,Z7833,Z247⟩,⟨Z1137,(R (R Z5085 u78 78) u84 84),Z1137,Z1137⟩,⟨Z2078,Z5840,Z2078,Z2078⟩,⟨(R Z2838 u87 87),Z6865,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z388,(R (R Z4316 u23 23) u87 87),Z388,Z388⟩,⟨Z1397,(R Z5207 u84 84),Z1397,Z1397⟩,⟨(R u43 (R u36 Z2250 36) 43),Z6140,(R u43 (R u36 Z2250 36) 43),(R u43 (R u36 Z2250 36) 43)⟩,⟨(R u107 Z3033 107),(R (R Z7033 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u92 Z608 92),(R Z4762 u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1621,(R Z5378 u84 84),Z1621,Z1621⟩,⟨Z2474,Z6370,Z2474,Z2474⟩,⟨Z3378,(R Z7337 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3682,(R (R Z7611 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z993,(R (R Z4972 u23 23) u87 87),Z993,Z993⟩,⟨Z1985,(R (R Z5583 u23 23) u87 87),Z1985,Z1985⟩,⟨(R u49 Z2688 49),(R Z6732 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z292,Z3883,Z292,Z292⟩,⟨(R Z1223 u23 23),(R (R (R Z5114 u23 23) u78 78) u87 87),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5972,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2865 u64 64),(R (R Z6900 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z404,(R (R Z4420 u23 23) u87 87),Z404,Z404⟩,⟨(R u30 Z1468 30),Z5257,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2309 45),Z6214,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u92 Z3087 92),(R (R Z7157 u64 64) u128 128),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4792 u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5412 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),Z6440,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3437,(R Z7378 u16 16),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,Z7668,(R u65 Z128 65)⟩,⟨(R Z1089 u87 87),Z5011,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2021,Z5697,Z2021,Z2021⟩,⟨(R u62 Z2749 62),(R Z6774 u16 16),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z333,Z4076,Z333,Z333⟩,⟨(R Z1279 u26 26),(R Z5151 u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2206,Z6020,Z2206,Z2206⟩,⟨(R Z2891 u128 128),Z6941,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z500,Z4558,Z500,Z500⟩,⟨(R u30 Z1522 30),Z5311,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u109 Z2326 109),(R Z6266 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u62 (R u30 Z3165 30) 62),(R (R Z7277 u64 64) u128 128),(R u62 (R u30 Z3165 30) 62),(R u62 (R u30 Z3165 30) 62)⟩⟩,⟨⟨Z764,(R (R Z4823 u23 23) u87 87),Z764,Z764⟩,⟨(R u43 (R u36 Z1793 36) 43),Z5460,(R u43 (R u36 Z1793 36) 43),(R u43 (R u36 Z1793 36) 43)⟩,⟨(R u49 Z2528 49),Z6526,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3495,Z7398,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3557,Z7474,(R u65 Z22 65)⟩,⟨Z828,(R Z4910 u78 78),Z828,Z828⟩,⟨(R u45 Z1898 45),(R (R Z5537 u23 23) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2591 49),Z6658,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3816,Z7803,(R u1 Z200 1)⟩,⟨(R u30 Z1112 30),(R Z5069 u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2059,Z5774,Z2059,Z2059⟩,⟨(R Z2809 u23 23),Z6813,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z372,(R Z4168 u78 78),Z372,Z372⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5187 u78 78),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2238 107),Z6096,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2987 90),(R (R Z7015 u64 64) u128 128),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4745,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1599,(R Z5363 u84 84),Z1599,Z1599⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6320,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3321,(R Z7317 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,Z7558,(R u1 Z42 1)⟩,⟨(R u90 Z927 90),(R (R (R Z4938 u23 23) u84 84) u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1965,(R (R Z5566 u23 23) u87 87),Z1965,Z1965⟩,⟨Z2650,Z6696,Z2650,Z2650⟩⟩,⟨⟨Z267,Z3862,(R (R Z7839 u64 64) u128 128),Z267⟩,⟨(R Z1145 u94 94),(R Z5094 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2085,Z5856,Z2085,Z2085⟩,⟨Z2843,(R (R Z6873 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z392,(R (R Z4381 u23 23) u87 87),Z392,Z392⟩,⟨(R u92 (R u90 Z1442 90) 92),(R (R Z5225 u23 23) u87 87),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R u107 Z2271 107),Z6160,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3042 107),(R Z7057 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z613,(R Z4768 u84 84),Z613,Z613⟩,⟨Z1625,(R Z5392 u84 84),Z1625,Z1625⟩,⟨Z2483,Z6382,Z2483,Z2483⟩,⟨Z3394,(R Z7341 u16 16),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,Z7619,(R u1 Z89 1)⟩,⟨Z1001,(R (R Z4976 u23 23) u87 87),Z1001,Z1001⟩,⟨Z1989,Z5660,Z1989,Z1989⟩,⟨(R u113 Z2713 113),Z6749,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3976,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1242,(R Z5132 u78 78),Z1242,Z1242⟩,⟨Z2175,Z5982,Z2175,Z2175⟩,⟨Z2870,(R Z6917 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z455,Z4496,Z455,Z455⟩,⟨Z1477,Z5270,Z1477,Z1477⟩,⟨(R u109 Z2313 109),Z6226,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3099 u128 128),(R (R Z7166 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4798 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1774,(R (R Z5421 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u113 Z2512 113),Z6452,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3454,(R Z7383 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3758,Z7674,(R u36 Z157 36)⟩,⟨(R Z1094 u87 87),Z5020,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2041,Z5712,Z2041,Z2041⟩,⟨Z2763,Z6779,Z2763,Z2763⟩⟩,⟨⟨(R Z347 u87 87),Z4092,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u90 Z1286 90),(R Z5156 u78 78),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2217 43),Z6032,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2921 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4568,Z512,Z512⟩,⟨(R u62 (R u30 Z1529 30) 62),(R (R (R Z5330 u23 23) u84 84) u87 87),(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨(R u45 Z2330 45),(R Z6278 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R Z7292 u64 64) u128 128),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z775,Z4852,Z775,Z775⟩,⟨(R Z1833 u100 100),Z5496,(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R u49 Z2532 49),Z6610,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3501,Z7408,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,Z7479,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4915 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1925 109),(R (R Z5543 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2605 113),(R (R Z6669 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3825,(R (R Z7816 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1122,(R (R Z5076 u78 78) u84 84),Z1122,Z1122⟩,⟨Z2063,Z5779,Z2063,Z2063⟩,⟨Z2818,Z6825,Z2818,Z2818⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4200 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1384 u28 28),(R Z5197 u84 84),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2242,(R Z6108 u16 16),Z2242,Z2242⟩,⟨Z2999,Z7022,Z2999,Z2999⟩⟩,⟨⟨Z592,Z4750,Z592,Z592⟩,⟨Z1605,(R Z5368 u84 84),Z1605,Z1605⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6332,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3325,(R Z7321 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R (R Z7566 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R Z959 u23 23),(R Z4947 u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1970,(R (R Z5572 u23 23) u87 87),Z1970,Z1970⟩,⟨(R Z2676 u84 84),(R (R Z6708 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z272,Z3868,(R (R Z7847 u64 64) u128 128),Z272⟩,⟨Z1213,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1213,Z1213⟩,⟨Z2095,Z5956,Z2095,Z2095⟩,⟨Z2850,(R (R Z6877 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z396,(R (R Z4392 u23 23) u87 87),Z396,Z396⟩,⟨(R u92 Z1449 92),(R (R Z5230 u23 23) u87 87),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u107 Z2278 107),(R Z6170 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3052,Z7077,Z3052,Z3052⟩⟩,⟨⟨(R u45 Z631 45),Z4780,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u92 Z1657 92),(R Z5400 u84 84),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u49 Z2490 49),Z6392,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3412,(R Z7349 u16 16),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3713,(R (R Z7626 u64 64) u128 128),(R u1 Z104 1)⟩,⟨(R Z1015 u28 28),Z4996,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1993,Z5666,Z1993,Z1993⟩,⟨(R u113 Z2720 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z309,Z4007,Z309,Z309⟩,⟨(R (R Z1249 u84 84) u87 87),(R Z5140 u78 78),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2195,Z6000,Z2195,Z2195⟩,⟨Z2878,(R Z6926 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z470,Z4512,Z470,Z470⟩,⟨Z1509,Z5276,Z1509,Z1509⟩,⟨(R u109 Z2317 109),(R Z6236 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7183 u16 16),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4814 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1778 u100 100),(R (R Z5426 u23 23) u87 87),(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨(R u113 Z2516 113),Z6480,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3463,(R Z7388 u16 16),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3762,Z7679,(R u36 Z161 36)⟩,⟨Z1098,Z5043,Z1098,Z1098⟩,⟨Z2047,Z5740,Z2047,Z2047⟩,⟨Z2773,Z6788,Z2773,Z2773⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4125 u78 78) u84 84),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1299,(R Z5168 u78 78),Z1299,Z1299⟩,⟨(R u43 Z2224 43),(R Z6040 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2937 113),Z6966,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4628,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 (R Z1540 u26 26) 30),(R (R (R Z5335 u23 23) u84 84) u87 87),(R u30 (R Z1540 u26 26) 30),(R u30 (R Z1540 u26 26) 30)⟩,⟨(R u45 Z2334 45),(R Z6288 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3235 u64 64),(R Z7296 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z810,Z4856,Z810,Z810⟩,⟨(R u36 Z1847 36),(R (R Z5522 u23 23) u87 87),(R u36 Z1847 36),(R u36 Z1847 36)⟩,⟨(R u113 Z2552 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3519,Z7418,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,Z7428,(R u1 Z5 1)⟩,⟨Z821,Z4888,Z821,Z821⟩,⟨(R u36 Z1858 36),(R (R Z5528 u23 23) u87 87),(R u36 Z1858 36),(R u36 Z1858 36)⟩,⟨(R u113 Z2557 113),Z6646,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3773,(R (R Z7686 u64 64) u128 128),(R (R Z190 u84 84) u100 100)⟩,⟨(R u30 Z1104 30),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2052,Z5762,Z2052,Z2052⟩,⟨(R Z2784 u126 126),Z6794,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z357,(R Z4142 u78 78),Z357,Z357⟩,⟨(R u90 Z1341 90),(R Z5174 u78 78),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2229 107),Z6072,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 Z2957 62),Z6976,(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u107 Z554 107),Z4708,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1578,(R Z5353 u84 84),Z1578,Z1578⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6294,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R Z3258 u128 128),(R Z7304 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3603,(R (R Z7487 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4921 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1949,(R (R Z5548 u23 23) u87 87),Z1949,Z1949⟩,⟨(R u113 Z2617 113),Z6678,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3830,Z7823,(R u65 Z237 65)⟩,⟨Z1131,(R (R Z5082 u78 78) u84 84),Z1131,Z1131⟩,⟨(R u36 Z2068 36),Z5819,(R u36 Z2068 36),(R u36 Z2068 36)⟩,⟨(R Z2835 u87 87),Z6858,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z385,(R Z4272 u84 84),Z385,Z385⟩,⟨(R u92 Z1392 92),(R Z5203 u84 84),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 (R u36 Z2247 36) 43),Z6124,(R u43 (R u36 Z2247 36) 43),(R u43 (R u36 Z2247 36) 43)⟩,⟨(R u43 Z3018 43),Z7028,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z602,(R Z4757 u78 78),Z602,Z602⟩,⟨Z1617,(R Z5375 u84 84),Z1617,Z1617⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6348 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3372,(R Z7332 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3674,(R (R Z7577 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R Z988 u87 87),(R (R Z4967 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1981,(R (R Z5578 u23 23) u87 87),Z1981,Z1981⟩,⟨Z2681,Z6724,Z2681,Z2681⟩⟩,⟨⟨Z285,Z3880,Z285,Z285⟩,⟨Z1220,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1220,Z1220⟩,⟨(R Z2101 u100 100),(R Z5966 u16 16),(R Z2101 u100 100),(R Z2101 u100 100)⟩,⟨(R Z2861 u64 64),Z6889,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z401,(R (R Z4404 u23 23) u87 87),Z401,Z401⟩,⟨(R u92 (R Z1464 u84 84) 92),Z5248,(R u92 (R Z1464 u84 84) 92),(R u92 (R Z1464 u84 84) 92)⟩,⟨(R u45 Z2306 45),Z6202,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7113,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4788 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5407 u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2505 49),Z6424,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3433,(R Z7375 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3721,Z7662,(R u65 Z125 65)⟩,⟨Z1067,Z5007,Z1067,Z1067⟩,⟨Z2017,Z5687,Z2017,Z2017⟩,⟨(R u62 Z2736 62),(R Z6768 u16 16),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z328,Z4048,Z328,Z328⟩,⟨(R Z1275 u26 26),(R Z5147 u78 78),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2203,Z6012,Z2203,Z2203⟩,⟨(R Z2888 u128 128),Z6934,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u90 Z488 90),Z4536,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1516 u94 94),Z5302,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2323 109),(R Z6252 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3150 109),Z7234,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z755,(R (R Z4820 u23 23) u87 87),Z755,Z755⟩,⟨Z1784,Z5448,Z1784,Z1784⟩,⟨Z2522,Z6514,Z2522,Z2522⟩,⟨Z3489,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,Z7464,(R u65 Z19 65)⟩,⟨(R Z825 u78 78),(R (R Z4905 u78 78) u84 84),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u36 Z1863 36),(R (R Z5534 u23 23) u87 87),(R u36 Z1863 36),(R u36 Z1863 36)⟩,⟨(R u49 Z2576 49),Z6653,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z194,Z3810,Z7797,Z194⟩,⟨(R u30 Z1109 30),(R Z5065 u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u36 Z2056 36),Z5768,(R u36 Z2056 36),(R u36 Z2056 36)⟩,⟨Z2789,(R (R Z6805 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z365,(R Z4150 u78 78),Z365,Z365⟩,⟨(R u92 (R u90 Z1348 90) 92),(R Z5180 u78 78),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u107 Z2234 107),Z6086,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2976 90),(R (R Z6981 u64 64) u128 128),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z565,Z4741,Z565,Z565⟩,⟨Z1585,(R Z5358 u84 84),Z1585,Z1585⟩,⟨(R (R Z2381 u78 78) u126 126),Z6304,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3263,(R Z7309 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R (R Z7511 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z906,Z4931,Z906,Z906⟩,⟨Z1959,(R (R Z5562 u23 23) u87 87),Z1959,Z1959⟩,⟨Z2646,Z6690,Z2646,Z2646⟩⟩,⟨⟨Z261,Z3859,Z7834,Z261⟩,⟨Z1140,(R (R Z5087 u78 78) u84 84),Z1140,Z1140⟩,⟨Z2079,Z5842,Z2079,Z2079⟩,⟨(R Z2839 u87 87),(R (R Z6868 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z389,(R (R Z4376 u23 23) u87 87),Z389,Z389⟩,⟨Z1404,(R (R Z5208 u23 23) u87 87),Z1404,Z1404⟩,⟨(R u43 (R u36 Z2251 36) 43),Z6144,(R u43 (R u36 Z2251 36) 43),(R u43 (R u36 Z2251 36) 43)⟩,⟨(R u107 Z3035 107),(R (R Z7035 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z609,(R Z4764 u78 78),Z609,Z609⟩,⟨(R Z1622 u87 87),(R Z5379 u84 84),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨Z2476,Z6374,Z2476,Z2476⟩,⟨Z3382,(R Z7338 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3683,Z7613,(R u65 Z71 65)⟩,⟨Z995,(R (R Z4973 u23 23) u87 87),Z995,Z995⟩,⟨Z1986,(R (R Z5585 u23 23) u87 87),Z1986,Z1986⟩,⟨(R u49 Z2694 49),Z6736,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3884,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1224 u23 23),(R Z5127 u78 78),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5974,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2866 u64 64),Z6905,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z405,Z4470,Z405,Z405⟩,⟨(R u30 Z1471 30),Z5258,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2310 45),Z6218,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u92 Z3093 92),(R (R Z7162 u64 64) u128 128),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u30 Z677 30),(R Z4793 u84 84),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1731,(R Z5416 u84 84),Z1731,Z1731⟩,⟨(R u113 Z2509 113),Z6444,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3439,(R Z7379 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,Z7669,(R u65 Z130 65)⟩,⟨(R Z1090 u87 87),Z5013,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2032,Z5709,Z2032,Z2032⟩,⟨Z2750,(R Z6775 u16 16),Z2750,Z2750⟩⟩,⟨⟨Z335,Z4080,Z335,Z335⟩,⟨(R u90 Z1281 90),(R Z5152 u78 78),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2212 43),Z6022,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2892 u128 128),Z6942,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u90 Z501 90),Z4560,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u62 (R u30 Z1523 30) 62),(R (R (R Z5313 u23 23) u84 84) u87 87),(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u109 Z2327 109),(R Z6272 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u62 (R u30 Z3176 30) 62),Z7285,(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩,⟨⟨Z772,(R (R Z4825 u23 23) u87 87),Z772,Z772⟩,⟨(R u107 Z1827 107),Z5483,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3496,Z7399,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,Z7475,(R u65 Z23 65)⟩,⟨(R Z829 u78 78),(R Z4911 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u45 Z1899 45),(R (R Z5538 u23 23) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2602 113),Z6660,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3817,(R (R Z7807 u64 64) u128 128),(R u1 Z206 1)⟩,⟨(R u30 Z1113 30),(R Z5070 u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u36 Z2060 36),Z5775,(R u36 Z2060 36),(R u36 Z2060 36)⟩,⟨(R Z2810 u23 23),Z6814,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4174 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1360,(R Z5189 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2239 107),(R (R Z6098 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2988 90),Z7017,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z589 u28 28),Z4746,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1601,(R Z5365 u84 84),Z1601,Z1601⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6322,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3322,(R Z7318 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3652,Z7559,(R u1 Z43 1)⟩,⟨(R Z932 u84 84),(R Z4941 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1966,(R (R Z5568 u23 23) u87 87),Z1966,Z1966⟩,⟨Z2659,(R (R Z6698 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨Z268,Z3863,(R (R Z7841 u64 64) u128 128),Z268⟩,⟨(R Z1146 u94 94),(R Z5096 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2089,Z5857,Z2089,Z2089⟩,⟨Z2844,Z6874,Z2844,Z2844⟩⟩,⟨⟨Z393,(R (R Z4382 u23 23) u87 87),Z393,Z393⟩,⟨(R u92 (R u90 Z1443 90) 92),(R (R Z5227 u23 23) u87 87),(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨(R u107 Z2272 107),Z6162,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3044 107),(R Z7061 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z618,(R (R Z4770 u23 23) u87 87),Z618,Z618⟩,⟨(R u30 Z1627 30),(R Z5394 u84 84),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R Z2484 u128 128),Z6384,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3395,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,Z7620,(R u1 Z91 1)⟩,⟨Z1002,(R (R Z4978 u23 23) u87 87),Z1002,Z1002⟩,⟨Z1990,Z5662,Z1990,Z1990⟩,⟨(R u113 Z2714 113),Z6750,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z3996 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1243,(R Z5135 u78 78),Z1243,Z1243⟩,⟨Z2176,Z5984,Z2176,Z2176⟩,⟨Z2872,(R Z6918 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z459,Z4500,Z459,Z459⟩,⟨Z1503,Z5271,Z1503,Z1503⟩,⟨(R u109 Z2314 109),(R (R Z6230 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,(R Z7173 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z724,(R (R Z4799 u23 23) u87 87),Z724,Z724⟩,⟨Z1775,(R (R Z5423 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u113 Z2513 113),Z6472,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3458,(R Z7384 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z158,Z3759,Z7675,Z158⟩,⟨Z1095,Z5036,Z1095,Z1095⟩,⟨Z2043,Z5714,Z2043,Z2043⟩,⟨Z2764,Z6780,Z2764,Z2764⟩⟩,⟨⟨Z348,Z4100,Z348,Z348⟩,⟨(R u90 Z1287 90),(R Z5165 u78 78),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2221 43),Z6034,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2924 113),Z6959,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4574,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u62 (R u30 Z1534 30) 62),(R (R (R Z5332 u23 23) u84 84) u87 87),(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,⟨(R u45 Z2331 45),(R Z6280 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3211,(R Z7293 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z776,Z4853,Z776,Z776⟩,⟨(R u36 Z1838 36),Z5498,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2549 113),Z6618,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3505,(R (R Z7410 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,Z7480,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4916 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1930 109),(R (R Z5544 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2612 113),(R (R Z6670 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3826,Z7818,(R u65 Z227 65)⟩,⟨Z1124,(R (R Z5077 u78 78) u84 84),Z1124,Z1124⟩,⟨Z2064,Z5782,Z2064,Z2064⟩,⟨Z2819,Z6827,Z2819,Z2819⟩⟩,⟨⟨Z380,Z4214,Z380,Z380⟩,⟨(R Z1385 u28 28),(R Z5198 u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2243 43),Z6110,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3002 43),Z7023,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z593,(R Z4751 u78 78),Z593,Z593⟩,⟨Z1608,(R Z5369 u84 84),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6334,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3326,(R Z7325 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,Z7570,(R u65 Z63 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z4948 u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1973,(R (R Z5573 u23 23) u87 87),Z1973,Z1973⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z6712 u64 64) u128 128),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z273,Z3874,(R (R Z7848 u64 64) u128 128),Z273⟩,⟨Z1214,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1214,Z1214⟩,⟨(R Z2096 u100 100),Z5958,(R Z2096 u100 100),(R Z2096 u100 100)⟩,⟨Z2852,(R (R Z6880 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z397,(R (R Z4396 u23 23) u87 87),Z397,Z397⟩,⟨(R u92 (R u90 Z1451 90) 92),(R (R Z5231 u23 23) u87 87),(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨(R Z2294 u100 100),Z6174,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R Z3073 u64 64),Z7101,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u45 Z633 45),Z4781,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1659,(R Z5402 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2491 49),Z6394,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3415,(R Z7350 u16 16),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3715,(R (R Z7629 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1042,Z5002,Z1042,Z1042⟩,⟨Z1994,Z5667,Z1994,Z1994⟩,⟨(R u113 Z2725 113),(R Z6764 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z315,Z4010,Z315,Z315⟩,⟨(R (R Z1250 u84 84) u87 87),(R Z5141 u78 78),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨Z2196,Z6002,Z2196,Z2196⟩,⟨Z2879,(R Z6927 u16 16),Z2879,Z2879⟩⟩,⟨⟨Z472,Z4514,Z472,Z472⟩,⟨Z1510,Z5292,Z1510,Z1510⟩,⟨(R u109 Z2319 109),(R Z6240 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3121 45),(R Z7186 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4815 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1779 u100 100),(R (R Z5427 u23 23) u87 87),(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨(R u113 Z2517 113),(R (R Z6490 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3464,(R Z7389 u16 16),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z172,Z3763,(R (R Z7681 u64 64) u128 128),Z172⟩,⟨(R u30 Z1100 30),Z5044,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2048,Z5743,Z2048,Z2048⟩,⟨Z2776,Z6789,Z2776,Z2776⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4127 u78 78) u84 84),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1306,(R Z5169 u78 78),Z1306,Z1306⟩,⟨(R u43 Z2225 43),Z6044,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2942,Z6967,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z545 107),Z4648,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1572,(R (R (R Z5336 u23 23) u84 84) u87 87),Z1572,Z1572⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R Z3236 u64 64),(R Z7299 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z811,Z4860,Z811,Z811⟩,⟨(R u36 Z1849 36),(R (R Z5524 u23 23) u87 87),(R u36 Z1849 36),(R u36 Z1849 36)⟩,⟨(R u113 Z2553 113),Z6630,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3521,Z7419,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3546,Z7429,(R u1 Z8 1)⟩,⟨Z822,Z4894,Z822,Z822⟩,⟨(R u36 Z1859 36),(R (R Z5529 u23 23) u87 87),(R u36 Z1859 36),(R u36 Z1859 36)⟩,⟨(R u113 Z2558 113),Z6648,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3774,(R (R Z7687 u64 64) u128 128),(R (R Z191 u84 84) u100 100)⟩,⟨Z1105,(R Z5061 u78 78),Z1105,Z1105⟩,⟨Z2053,Z5763,Z2053,Z2053⟩,⟨(R Z2785 u126 126),Z6801,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z359,(R Z4144 u78 78),Z359,Z359⟩,⟨(R u90 Z1342 90),(R Z5175 u78 78),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2230 107),Z6074,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z2958 62),Z6977,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4733 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1579,(R Z5355 u84 84),Z1579,Z1579⟩,⟨(R u109 Z2356 109),Z6296,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3260 u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R (R Z7488 u64 64) u128 128),Z35⟩,⟨Z883,(R (R Z4923 u23 23) u87 87),Z883,Z883⟩,⟨Z1950,(R (R Z5550 u23 23) u87 87),Z1950,Z1950⟩,⟨Z2626,Z6682,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R (R Z7826 u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1133,(R (R Z5083 u78 78) u84 84),Z1133,Z1133⟩,⟨Z2069,Z5828,Z2069,Z2069⟩,⟨(R Z2836 u87 87),(R (R Z6862 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z386,(R Z4276 u84 84),Z386,Z386⟩,⟨(R u92 Z1394 92),(R Z5204 u84 84),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2248 43),Z6126,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3028 107),(R (R Z7030 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u92 Z603 92),(R Z4758 u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R Z1619 u87 87),(R Z5376 u84 84),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6356,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3375,(R Z7335 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R (R Z7587 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z990,(R (R Z4968 u23 23) u87 87),Z990,Z990⟩,⟨Z1982,(R (R Z5580 u23 23) u87 87),Z1982,Z1982⟩,⟨(R u49 Z2682 49),Z6726,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z286,Z3881,Z286,Z286⟩,⟨Z1221,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1221,Z1221⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5967 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2862 u64 64),Z6895,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z402,(R (R Z4408 u23 23) u87 87),Z402,Z402⟩,⟨Z1466,Z5252,Z1466,Z1466⟩,⟨(R u45 Z2307 45),Z6206,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7117 u64 64) u128 128),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4789 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5409 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),Z6428,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3434,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,Z7663,(R u65 Z126 65)⟩,⟨Z1076,Z5008,Z1076,Z1076⟩,⟨Z2018,Z5693,Z2018,Z2018⟩,⟨(R u62 Z2745 62),(R Z6772 u16 16),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z330,(R Z4052 u78 78),Z330,Z330⟩,⟨(R Z1276 u26 26),(R Z5149 u78 78),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2204,Z6014,Z2204,Z2204⟩,⟨Z2889,Z6939,Z2889,Z2889⟩⟩,⟨⟨(R u90 Z495 90),Z4538,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1517 u94 94),Z5303,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2324 109),(R Z6262 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3151 109),(R (R Z7237 u64 64) u128 128),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z756,(R (R Z4821 u23 23) u87 87),Z756,Z756⟩,⟨(R u43 (R u36 Z1789 36) 43),Z5451,(R u43 (R u36 Z1789 36) 43),(R u43 (R u36 Z1789 36) 43)⟩,⟨(R u49 Z2523 49),Z6518,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3491,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R (R Z7467 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z826 u78 78),(R (R (R Z4907 u23 23) u78 78) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1890,(R (R Z5535 u23 23) u87 87),Z1890,Z1890⟩,⟨(R u49 Z2579 49),Z6654,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3811,Z7798,(R u1 Z195 1)⟩,⟨(R u30 Z1110 30),(R Z5067 u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2057,Z5769,Z2057,Z2057⟩,⟨Z2792,Z6806,Z2792,Z2792⟩⟩,⟨⟨Z366,(R Z4152 u78 78),Z366,Z366⟩,⟨(R u92 (R u90 Z1349 90) 92),(R Z5182 u78 78),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u107 Z2236 107),Z6092,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2982 90),Z7010,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4743,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1588,(R Z5360 u84 84),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6306,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3317,(R Z7315 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R (R Z7545 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R Z908 u26 26),Z4932,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1962,(R (R Z5563 u23 23) u87 87),Z1962,Z1962⟩,⟨(R u36 Z2647 36),Z6692,(R u36 Z2647 36),(R u36 Z2647 36)⟩⟩,⟨⟨Z262,Z3860,(R (R Z7836 u64 64) u128 128),Z262⟩,⟨(R Z1142 u94 94),(R (R (R Z5088 u23 23) u78 78) u87 87),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2083,Z5843,Z2083,Z2083⟩,⟨Z2840,Z6869,Z2840,Z2840⟩⟩,⟨⟨Z390,(R (R Z4378 u23 23) u87 87),Z390,Z390⟩,⟨Z1412,(R (R Z5223 u23 23) u87 87),Z1412,Z1412⟩,⟨(R u43 Z2252 43),Z6148,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3037 107),(R (R Z7036 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u92 Z610 92),(R Z4765 u78 78),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1623 u87 87),(R Z5381 u84 84),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2479,Z6376,Z2479,Z2479⟩,⟨Z3388,(R Z7339 u16 16),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z87,Z3684,(R (R Z7617 u64 64) u128 128),Z87⟩,⟨Z996,(R (R Z4974 u23 23) u87 87),Z996,Z996⟩,⟨Z1987,Z5653,Z1987,Z1987⟩,⟨(R u113 Z2708 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3885,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1227,(R Z5130 u78 78),Z1227,Z1227⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5976,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2867,Z6913,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z414 1),Z4476,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1472 30),Z5265,(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u45 Z2311 45),Z6220,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u92 Z3094 92),Z7163,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R u30 Z679 30),(R Z4794 u84 84),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u36 Z1742 36),(R (R Z5419 u23 23) u87 87),(R u36 Z1742 36),(R u36 Z1742 36)⟩,⟨(R u113 Z2510 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3451,(R Z7381 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z139,Z3738,(R (R Z7672 u64 64) u128 128),Z139⟩,⟨(R Z1091 u87 87),Z5014,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2035,Z5710,Z2035,Z2035⟩,⟨(R u62 Z2754 62),(R Z6777 u16 16),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z341,Z4082,Z341,Z341⟩,⟨(R u90 Z1283 90),(R Z5153 u78 78),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2213 43),(R (R Z6026 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u90 Z505 90),Z4562,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u30 Z1527 30),(R (R (R Z5328 u23 23) u84 84) u87 87),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 Z2328 109),(R Z6274 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u62 (R u30 Z3177 30) 62),(R (R Z7286 u64 64) u128 128),(R u62 (R u30 Z3177 30) 62),(R u62 (R u30 Z3177 30) 62)⟩⟩,⟨⟨Z773,Z4839,Z773,Z773⟩,⟨(R u107 Z1828 107),Z5488,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),(R (R Z6532 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3498,Z7405,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,Z7476,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4913 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1918 109),(R (R Z5539 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2603 113),Z6664,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3818,(R (R Z7811 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1114,(R Z5072 u78 78),Z1114,Z1114⟩,⟨(R u36 Z2061 36),Z5776,(R u36 Z2061 36),(R u36 Z2061 36)⟩,⟨Z2815,Z6821,Z2815,Z2815⟩⟩,⟨⟨(R Z377 u16 16),(R Z4176 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1371,(R (R (R Z5194 u23 23) u84 84) u87 87),Z1371,Z1371⟩,⟨(R u107 Z2240 107),(R (R Z6100 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2992 90),Z7018,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4747,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1602,(R Z5366 u84 84),Z1602,Z1602⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6326,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3323,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3653,(R (R Z7560 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R Z957 u23 23),(R Z4942 u84 84),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1967,(R (R Z5569 u23 23) u87 87),Z1967,Z1967⟩,⟨Z2665,(R (R Z6700 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z270,Z3864,Z7843,Z270⟩,⟨(R Z1147 u94 94),(R Z5098 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2090,Z5859,Z2090,Z2090⟩,⟨Z2846,Z6875,Z2846,Z2846⟩⟩,⟨⟨Z394,(R (R Z4383 u23 23) u87 87),Z394,Z394⟩,⟨(R u92 Z1445 92),(R (R Z5228 u23 23) u87 87),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2274 107),(R (R Z6166 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3045 107),(R Z7063 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z622 45),Z4772,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5396 u84 84),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R Z2485 u128 128),Z6386,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3397,(R Z7345 u16 16),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,Z7623,(R u1 Z100 1)⟩,⟨Z1005,Z4991,Z1005,Z1005⟩,⟨Z1991,Z5664,Z1991,Z1991⟩,⟨(R u113 Z2718 113),Z6752,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4005,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1247,(R Z5137 u78 78),Z1247,Z1247⟩,⟨Z2177,Z5986,Z2177,Z2177⟩,⟨Z2873,(R Z6919 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z460,Z4502,Z460,Z460⟩,⟨Z1506,Z5273,Z1506,Z1506⟩,⟨(R u109 Z2315 109),(R (R Z6232 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7174 u16 16),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z746 u16 16),Z4801,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1776,(R (R Z5424 u23 23) u87 87),Z1776,Z1776⟩,⟨(R u113 Z2514 113),Z6476,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3460,(R Z7386 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3760,(R (R Z7677 u64 64) u128 128),(R u36 Z159 36)⟩,⟨Z1096,Z5041,Z1096,Z1096⟩,⟨Z2044,Z5716,Z2044,Z2044⟩,⟨Z2770,Z6781,Z2770,Z2770⟩⟩,⟨⟨(R Z349 u87 87),Z4108,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1292,(R Z5166 u78 78),Z1292,Z1292⟩,⟨(R u43 Z2222 43),Z6036,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2928 113),Z6963,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4588,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u62 (R u30 Z1535 30) 62),(R (R (R Z5333 u23 23) u84 84) u87 87),(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6284 u16 16),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R Z3232 u64 64),(R Z7294 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z808,Z4854,Z808,Z808⟩,⟨(R u36 Z1840 36),Z5499,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u113 Z2550 113),Z6620,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3510,Z7411,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3578,Z7481,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4917 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1931 109),(R (R Z5545 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3827,Z7819,(R u65 Z231 65)⟩,⟨Z1125,(R (R Z5078 u78 78) u84 84),Z1125,Z1125⟩,⟨Z2065,Z5783,Z2065,Z2065⟩,⟨Z2821,(R (R Z6828 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z381,(R (R (R Z4258 u23 23) u84 84) u87 87),Z381,Z381⟩,⟨(R u92 Z1387 92),(R Z5200 u84 84),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 (R u36 Z2244 36) 43),Z6112,(R u43 (R u36 Z2244 36) 43),(R u43 (R u36 Z2244 36) 43)⟩,⟨(R u43 Z3005 43),Z7024,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z596,(R (R Z4752 u78 78) u84 84),Z596,Z596⟩,⟨Z1610,(R Z5370 u84 84),Z1610,Z1610⟩,⟨Z2435,Z6336,Z2435,Z2435⟩,⟨Z3328,(R Z7327 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3660,Z7572,(R u65 Z64 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4949 u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1975,(R (R Z5574 u23 23) u87 87),Z1975,Z1975⟩,⟨(R (R Z2678 u84 84) u100 100),Z6713,(R (R Z2678 u84 84) u100 100),(R (R Z2678 u84 84) u100 100)⟩⟩,⟨⟨Z276,Z3875,(R (R Z7850 u64 64) u128 128),Z276⟩,⟨Z1216,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1216,Z1216⟩,⟨(R Z2097 u100 100),Z5960,(R Z2097 u100 100),(R Z2097 u100 100)⟩,⟨Z2853,(R (R Z6882 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z398,(R (R Z4397 u23 23) u87 87),Z398,Z398⟩,⟨(R u92 (R u90 Z1452 90) 92),(R (R Z5232 u23 23) u87 87),(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨(R u45 Z2299 45),Z6178,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7102,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4783,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1668 92),(R Z5403 u84 84),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u49 Z2492 49),(R (R Z6398 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3417,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R (R Z7632 u64 64) u128 128),(R u65 Z116 65)⟩,⟨(R Z1063 u23 23),Z5004,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1995,Z5668,Z1995,Z1995⟩,⟨(R u113 Z2726 113),(R Z6765 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z318,Z4012,Z318,Z318⟩,⟨(R Z1251 u87 87),(R Z5142 u78 78),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2199,Z6006,Z2199,Z2199⟩,⟨Z2882,(R Z6928 u16 16),Z2882,Z2882⟩⟩,⟨⟨Z474,Z4516,Z474,Z474⟩,⟨(R Z1513 u94 94),Z5298,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2320 109),(R Z6246 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3143 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z751,(R (R Z4816 u23 23) u87 87),Z751,Z751⟩,⟨(R Z1780 u100 100),(R (R Z5428 u23 23) u87 87),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨(R u113 Z2518 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3465,(R Z7390 u16 16),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z178,Z3764,Z7682,Z178⟩,⟨Z1101,Z5046,Z1101,Z1101⟩,⟨Z2049,Z5744,Z2049,Z2049⟩,⟨Z2779,Z6790,Z2779,Z2779⟩⟩,⟨⟨Z353,(R (R (R Z4133 u23 23) u78 78) u87 87),Z353,Z353⟩,⟨(R u92 (R u90 Z1335 90) 92),(R Z5171 u78 78),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u107 Z2226 107),Z6048,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2946,(R (R Z6970 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z547 107),Z4676,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1573,(R (R (R Z5337 u23 23) u84 84) u87 87),Z1573,Z1573⟩,⟨(R u45 Z2336 45),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3237,(R Z7301 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z812,Z4861,Z812,Z812⟩,⟨(R u36 Z1850 36),(R (R Z5525 u23 23) u87 87),(R u36 Z1850 36),(R u36 Z1850 36)⟩,⟨(R u113 Z2554 113),Z6634,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3522,(R (R Z7422 u64 64) u128 128),Z3522,Z3522⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33586 ok33586)
