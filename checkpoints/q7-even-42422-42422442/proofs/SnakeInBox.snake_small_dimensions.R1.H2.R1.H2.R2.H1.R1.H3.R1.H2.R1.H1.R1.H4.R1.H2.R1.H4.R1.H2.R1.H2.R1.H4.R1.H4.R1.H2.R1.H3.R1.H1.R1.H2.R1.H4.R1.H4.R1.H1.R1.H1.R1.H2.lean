import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s40916 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424585) (lf 101166881374256) (lf 155653)) (node (lf 8560118009301034123400) (lf 9297978755151535980574) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035271) (lf 9150539929242110165056) (lf 128107132035271) (lf 128107132035271)) (node (lf 8855486620552901755048) (lf 81373255860236) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 900812293645844612) (lf 3539321) (lf 13960200254) (lf 900812293645844612)) (node (lf 532529) (lf 9297978760649094119464) (lf 532529) (lf 532529)) (node (lf 123709085573321) (lf 1098994316682887176) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107217) (lf 8707601871202370748430) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 450583) (lf 131954482479150) (lf 450583) (lf 450583)) (node (lf 35737953558569) (lf 1116998268757737518) (lf 35737953558569) (lf 35737953558569)) (node (lf 991321) (lf 1071972722139840568) (lf 991321) (lf 991321)) (node (lf 13872496543863466033208) (lf 11409817642) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 417827) (lf 1008916274136809507) (lf 417827) (lf 417827)) (node (lf 105015911309471) (lf 8855392018564662329398) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876069) (lf 6125057697579801018376) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 127554355527716) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597587) (lf 3391829) (lf 1071971072335527984) (lf 1597587)) (node (lf 2885984269) (lf 9150449838557864919070) (lf 2885984269) (lf 2885984269)) (node (lf 7181279307) (lf 9150512912042392404040) (lf 7181279307) (lf 7181279307)) (node (lf 15772246187) (lf 8707601870102859120652) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 878304192522305566) (lf 9003074085033454960744) (lf 11476885643)) (node (lf 11289920815357227327522) (lf 9298023796645367906344) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1728707) (lf 116008006680590) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 1044949472289554446) (lf 16846332147) (lf 16846332147))) (node (node (lf 1261056277933637640) (lf 1116999922186387510) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 136901614297257) (lf 1008919572671741998) (lf 136901614297257) (lf 136901614297257)) (node (lf 1007643) (lf 116012436979780) (lf 1007643) (lf 1007643)) (node (lf 16980599027) (lf 1062953976402378814) (lf 16980599027) (lf 16980599027))) (node (node (lf 88859811120685952352403462) (lf 1135019269370642508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 869299194036617376) (lf 7527172404258653405242) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16443547845) (lf 7010528434717234380808) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 1071971071664439334) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 855785088431390776) (lf 11074117765)) (node (lf 26941189349415) (lf 8265069173412979130398) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124504285601103884) (lf 8265096220299510841420) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104127590605) (lf 7231916387398939181068) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81605370723245044522893318) (lf 1135014319085289502) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16443187365) (lf 8855392010868080934952) (lf 16443187365) (lf 16443187365)) (node (lf 778329) (lf 1062965521542905892) (lf 778329) (lf 778329)) (node (lf 16712114419) (lf 8707655917696434176020) (lf 16712114419) (lf 16712114419))) (node (node (lf 10805797005) (lf 1008908582051905594) (lf 10805797005) (lf 10805797005)) (node (lf 138001528610987) (lf 7527109351664846848054) (lf 138001528610987) (lf 138001528610987)) (node (lf 778319) (lf 1099009165123027054) (lf 778319) (lf 778319)) (node (lf 139105000128748) (lf 8560036937906308562980) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 26940786663433) (lf 1135039058432458864) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747322053) (lf 9150512904345811009594) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 8560117987306438590472) (lf 15503777959) (lf 15503777959)) (node (lf 3195187) (lf 97867943788586) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208351879) (lf 3342703) (lf 134152767569976) (lf 11208351879)) (node (lf 61027123585063) (lf 900812289283047464) (lf 61027123585063) (lf 61027123585063)) (node (lf 61028197523471) (lf 9150593983432754987092) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058063) (lf 936856484028383244) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 149536802701320) (lf 1116999921246863400) (lf 149536802701320) (lf 149536802701320)) (node (lf 93696104703966975552176150) (lf 1135007169977434158) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023635) (lf 114361021227056) (lf 2023635) (lf 2023635)) (node (lf 8121147447) (lf 765703206855852070) (lf 8121147447) (lf 8121147447))) (node (node (lf 105014166282391) (lf 1008911876090232867) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356244527) (lf 7600959378354602573878) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892581) (lf 6493893499862860808200) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 801730897652367396) (lf 3260675) (lf 3260675))) (node (node (lf 97318121824393) (lf 918821190502826014) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503794375) (lf 8855337980866691924032) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404841) (lf 1062963870396416008) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408193) (lf 107763548586026) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1044931877553012784) (lf 1138821)) (node (lf 7181131819) (lf 7600896314765679738910) (lf 7181131819) (lf 7181131819)) (node (lf 128106595131529) (lf 9298167925027583557696) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 87970325954572) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3391869) (lf 1062963874422947908) (lf 1138699)) (node (lf 62126769446953) (lf 7822257249148155150376) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178579145) (lf 950350790235832332) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 8707628892800135020558) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671546503) (lf 837769597188259894) (lf 10671546503) (lf 10671546503)) (node (lf 66524279136297) (lf 954873077803057198) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272265) (lf 116011630624828) (lf 15101272265) (lf 15101272265)) (node (lf 136905775456441) (lf 11812470832) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1466531) (lf 1080973874818842696) (lf 1466531) (lf 1466531)) (node (lf 864796144299327646) (lf 9298167919530025418806) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7047258149) (lf 8707601867903835865096) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 7010528451209908797478) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 9003074054247129382960) (lf 2483101701)) (node (lf 7315218445) (lf 7822320294045380313118) (lf 7315218445) (lf 7315218445)) (node (lf 13758980235) (lf 9150539933640156676168) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 6567806579146423091212) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5167489035) (lf 900827138461597726) (lf 130857722298476) (lf 5167489035)) (node (lf 12282388627) (lf 8265042157312772997160) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 1062965520469164052) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 127552879132686) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080595979) (lf 878307492936286266) (lf 2080595979) (lf 2080595979)) (node (lf 136902151184553) (lf 1008922871206674478) (lf 136902151184553) (lf 136902151184553)) (node (lf 1728667) (lf 14161576004) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 127557308776552) (lf 2056427) (lf 2056427))) (node (node (lf 127005875298439) (lf 1135020366734786638) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115221553312) (lf 8855337977568157040698) (lf 106115221553312) (lf 106115221553312)) (node (lf 7449944167) (lf 9002776794681489833992) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 6789194546121779052586) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3195235) (lf 1071957873766400056) (lf 13221798021)) (node (lf 26941189316623) (lf 8855392005370522796062) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 8855446073854818779212) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135039063399416012) (lf 96766418878476) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 927828394254614662) (lf 878301994170105896) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134152768077988) (lf 9150666016837537234984) (lf 134152768077988) (lf 134152768077988)) (node (lf 680007) (lf 950367284655325222) (lf 680007) (lf 680007)) (node (lf 139104933028069) (lf 104463537258516) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10738679956) (lf 1080971125435793466) (lf 10738679956) (lf 10738679956)) (node (lf 1126004372998078634) (lf 8855274924974350483510) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401457348696) (lf 6272523563778688778248) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980541676) (lf 6789167521225479897124) (lf 16980541676) (lf 16980541676))) (node (node (lf 57727112241161) (lf 6715371534432717832222) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377247941) (lf 9150539925943575281722) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642313) (lf 114358336585736) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359031) (lf 101166478721066) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 114362363183164) (lf 7305658333200028598407)) (node (lf 91277957943850287122137102) (lf 1008898681950552104) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12322920488879339913230) (lf 9298276022413756923988) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1080995317913796814) (lf 13959790604) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7748434236364146507923) (lf 102265520603182) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 927843783054671918) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 1098994319367241776) (lf 2023575) (lf 2023575)) (node (lf 16712130743) (lf 11141382182) (lf 16712130743) (lf 16712130743))) (node (node (lf 855771900802187414) (lf 1080969471201902627) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738356146207) (lf 9150485880549023481910) (lf 35738356146207) (lf 35738356146207)) (node (lf 1876131) (lf 936826796945555464) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 8707691955289546227748) (lf 3326211) (lf 3326211))) (node (node (lf 128104984289445) (lf 1080950779504082974) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503777927) (lf 7822338327135587500096) (lf 15503777927) (lf 15503777927)) (node (lf 136905372803301) (lf 127552476479496) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522881) (lf 1098992669697146922) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3539277) (lf 8560145030894435418160) (lf 1138823)) (node (lf 128654337392778) (lf 9150422816960100646942) (lf 128654337392778) (lf 128654337392778)) (node (lf 8560262142083443769540) (lf 7822338331533634011208) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960235) (lf 10738565132) (lf 16040960235) (lf 16040960235))) (node (node (lf 80396297311661228071944203) (lf 3506557) (lf 134153572876356) (lf 80396297311661228071944203)) (node (lf 12886352040) (lf 9297996775047603634216) (lf 12886352040) (lf 12886352040)) (node (lf 1008921229322191048) (lf 116007872462860) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132506789224625) (lf 936849887092736014) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1543675913) (lf 900827140072210486) (lf 1543675913) (lf 1543675913)) (node (lf 8120705081) (lf 1135017065582231598) (lf 8120705081) (lf 8120705081)) (node (lf 778333) (lf 129756532932668) (lf 778333) (lf 778333)) (node (lf 1121531563521933496) (lf 101165807665208) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15369314469) (lf 927853686511222860) (lf 15369314469) (lf 15369314469)) (node (lf 1441187619047702584) (lf 7379562422871689527354) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 747672308961034248) (lf 7852564517) (lf 7852564517)) (node (lf 3473689) (lf 8560081975002093977638) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 8707691962986127622194) (lf 2483200005)) (node (lf 4094042125) (lf 9298059819944828796958) (lf 4094042125) (lf 4094042125)) (node (lf 1679437) (lf 9298167929425630068808) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 7231889365801174908940) (lf 8389501005) (lf 8389501005))) (node (node (lf 112159649513604) (lf 954870333990141982) (lf 112159649513604) (lf 112159649513604)) (node (lf 8929061901273685835922) (lf 7822338313941447966760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974708232082422267924) (lf 116010826072120) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 68727597867109) (lf 765699907515662356) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1269899) (lf 918836589504331834) (lf 1269899) (lf 1269899)) (node (lf 34638710399019) (lf 1080987063388209198) (lf 34638710399019) (lf 34638710399019)) (node (lf 137453047988378) (lf 130856045379694) (lf 137453047988378) (lf 137453047988378)) (node (lf 2072701) (lf 15570567272) (lf 2072701) (lf 2072701))) (node (node (lf 8486322021408760414342) (lf 1117009268907638868) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 7822338323837052616762) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 936845488643506184) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 936845490925207594) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3178857) (lf 104465953177656) (lf 4764803079)) (node (lf 61026184060943) (lf 9150593953745941037086) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323533) (lf 9298239989218691383372) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856929871) (lf 101164465455116) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 927828394254614662) (lf 878307491728326696) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1499191) (lf 864791188308672558) (lf 1499191) (lf 1499191)) (node (lf 581655) (lf 116012436766762) (lf 581655) (lf 581655)) (node (lf 16712114405) (lf 765702107344224292) (lf 16712114405) (lf 16712114405))) (node (node (lf 1302559) (lf 1135014320964337722) (lf 1302559) (lf 1302559)) (node (lf 9224227823600260169882) (lf 7527136373262611120182) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101264080) (lf 7010393326728413020168) (lf 15101264080) (lf 15101264080)) (node (lf 16779231470) (lf 93469494558756) (lf 16779231470) (lf 16779231470))) (node (node (lf 57727112224777) (lf 8264898036627138740254) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 9298167921729048674362) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487820872) (lf 9127297032) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359035) (lf 1044928579018129450) (lf 3359035) (lf 3359035)))) (node (node (node (lf 335881) (lf 3277173) (lf 1703996) (lf 335881)) (node (lf 401455) (lf 7084369471799921393704) (lf 401455) (lf 401455)) (node (lf 1071971074416656582) (lf 9298276037806919712880) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856913457) (lf 134149814779916) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1243039678052057092) (lf 109964249595950) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135802505322675) (lf 1116994970222805038) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385289) (lf 1044951123972915250) (lf 5973385289) (lf 5973385289)) (node (lf 2023607) (lf 93469226270762) (lf 2023607) (lf 2023607))) (node (node (lf 12953329823) (lf 1116999922857476160) (lf 12953329823) (lf 12953329823)) (node (lf 34638307647519) (lf 8265060179407863906358) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892515) (lf 81372987424776) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 11006345252) (lf 3547567) (lf 3547567))) (node (node (lf 101716705222793) (lf 7084369466302363254814) (lf 101716705222793) (lf 101716705222793)) (node (lf 40136939708425) (lf 9298077853035035983936) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899561) (lf 6051171644292049518604) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260741) (lf 9003074050948594499626) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 8707746005082144538672) (lf 1204363)) (node (lf 4094042155) (lf 7600923336363444011038) (lf 4094042155) (lf 4094042155)) (node (lf 8560262142083443769480) (lf 9298077857433082495048) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846282987) (lf 6567779557548658819084) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624254603) (lf 107212987285534) (lf 1071986467645800556) (lf 13624254603)) (node (lf 131954281685160) (lf 7822284270745919422504) (lf 131954281685160) (lf 131954281685160)) (node (lf 1080987069898653896) (lf 1062965519932293132) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1085498367919390896) (lf 9529950222) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1261038683465875464) (lf 1008906383028650038) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12416639145) (lf 1080976068271767598) (lf 12416639145) (lf 12416639145)) (node (lf 680011) (lf 1728572) (lf 680011) (lf 680011)) (node (lf 1121530463204868280) (lf 104464342564924) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 56628540203047) (lf 1008918479804039244) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691389105) (lf 8265006138411358617658) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241445) (lf 91268592222216) (lf 15638241445) (lf 15638241445)) (node (lf 3408159) (lf 855775192826740774) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 8707718984583891894322) (lf 10000343173)) (node (lf 7315365925) (lf 8855355976573503766558) (lf 7315365925) (lf 7315365925)) (node (lf 12249124504285601153092) (lf 7822347340931912024140) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104127639757) (lf 93467883945996) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3154370575) (lf 1008913529518686238) (lf 3154370575) (lf 3154370575)) (node (lf 12013838485) (lf 9298077839840896450600) (lf 12013838485) (lf 12013838485)) (node (lf 972894631594852500) (lf 129756533358700) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13724936101522781798484) (lf 6494019607249497178132) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12550660251) (lf 954865381221548067) (lf 12550660251) (lf 12550660251)) (node (lf 34638576115755) (lf 1135039055815114798) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820749) (lf 1099005866588143720) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675216444) (lf 16375873652) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 31338833174565) (lf 1117015865977405536) (lf 31338833174565) (lf 31338833174565)) (node (lf 55531042086981) (lf 9298077849736501100602) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257831) (lf 96766150443016) (lf 15638257831) (lf 15638257831)) (node (lf 3506477) (lf 96768432144426) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 1098992670636671032) (lf 10134560903)) (node (lf 34637770743823) (lf 9298275992726942973982) (lf 34637770743823) (lf 34637770743823)) (node (lf 1062963875027697804) (lf 9298167932724164952142) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 110620845065368920025317422) (lf 1062926485121630220) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288440841) (lf 954870334661230632) (lf 3288440841) (lf 3288440841)) (node (lf 34638307680295) (lf 954863182198259758) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777863) (lf 116010288382000) (lf 1777863) (lf 1777863)) (node (lf 16980549845) (lf 855774099891798052) (lf 16980549845) (lf 16980549845))) (node (node (lf 10551960982613777367054) (lf 918841539252813888) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8389140541) (lf 8855301946572114755638) (lf 8389140541) (lf 8389140541)) (node (lf 123709555343520) (lf 720654014831771656) (lf 123709555343520) (lf 123709555343520)) (node (lf 137455464202430) (lf 936845490522554404) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 97318121824421) (lf 819741997224280094) (lf 97318121824421) (lf 97318121824421)) (node (lf 6912860231) (lf 7527172407557188288576) (lf 6912860231) (lf 6912860231)) (node (lf 108807751488355205487591464) (lf 936856483759947784) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3195197) (lf 8560145027595900534826) (lf 3195197) (lf 3195197)))) (node (node (node (lf 110512261111943) (lf 3424633) (lf 15838576700) (lf 110512261111943)) (node (lf 4362477615) (lf 7822239234749645635624) (lf 4362477615) (lf 4362477615)) (node (lf 1071970524325265550) (lf 950360685572194312) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1657386792662171696) (lf 1062937482520002574) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14295408773) (lf 116559171977262) (lf 14295408773) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 927847081589604398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967257) (lf 950367285863284792) (lf 8120967257) (lf 8120967257)) (node (lf 66528440295481) (lf 1044928582776586282) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 123158188531870) (lf 927851485340483656) (lf 123158188531870) (lf 123158188531870)) (node (lf 12953575611) (lf 8265069186607118663734) (lf 12953575611) (lf 12953575611)) (node (lf 1990851) (lf 87970057519112) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 936856485638996004) (lf 3408145) (lf 3408145))) (node (node (lf 6789194545579406164104) (lf 7822239229252087496734) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12101460469257547055112) (lf 9150512907644345892928) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 132506789159081) (lf 8707502790911056789516) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293511) (lf 828759092486406192) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155655) (lf 3457353) (lf 855780690384879664) (lf 155655)) (node (lf 8560118009301034107016) (lf 7084387480700872769566) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595147913) (lf 9298113881832055013440) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 738678309214519308) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 900812293645844612) (lf 3187075) (lf 127556100358206) (lf 900812293645844612)) (node (lf 7583834161) (lf 7084387486198430908456) (lf 7583834161) (lf 7583834161)) (node (lf 132505178595529) (lf 14161084424) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107185) (lf 6494019603950962294798) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3691241495) (lf 136352529055790) (lf 3691241495) (lf 3691241495)) (node (lf 4362543159) (lf 1135012667535654958) (lf 4362543159) (lf 4362543159)) (node (lf 15101272277) (lf 12348710968) (lf 15101272277) (lf 15101272277)) (node (lf 113643491687329514818043960) (lf 96767761154096) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1351843) (lf 1008916278633300040) (lf 1351843) (lf 1351843)) (node (lf 12819325111) (lf 9298113876334496874550) (lf 12819325111) (lf 12819325111)) (node (lf 7315726437) (lf 6493992579054663139336) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 129753378816036) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 13960085552) (lf 7158066364012550996100)) (node (lf 7315218469) (lf 9298023791147809767454) (lf 7315218469) (lf 7315218469)) (node (lf 5167996939) (lf 9298086864632337252424) (lf 5167996939) (lf 5167996939)) (node (lf 9224444023324234301610) (lf 90169349013516) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 864780749256523806) (lf 129757942218856) (lf 13624500363)) (node (lf 11289920813158002606098) (lf 7527172394363048755240) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990867) (lf 1062965520066510862) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 1062963870799069198) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261056277933621256) (lf 1135007172595253302) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12953526441) (lf 1080977167783411758) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825608356753915930) (lf 1044951125180874820) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980599019) (lf 12751994942) (lf 16980599019) (lf 16980599019))) (node (node (lf 100616656707719) (lf 954876383787122766) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115624272048) (lf 7600959380553625829434) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443547813) (lf 936842190108573704) (lf 16443547813) (lf 16443547813)) (node (lf 3178789) (lf 127554489745446) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 882806686598266936) (lf 13221601413)) (node (lf 34637904994347) (lf 9150512888952648220702) (lf 34637904994347) (lf 34637904994347)) (node (lf 130306155323595) (lf 8855392030659290234956) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368016167116) (lf 936845488911941644) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 113810124955787) (lf 92369915854888) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443187349) (lf 9298113868637915480104) (lf 16443187349) (lf 16443187349)) (node (lf 729159) (lf 14161313828) (lf 729159) (lf 729159)) (node (lf 139104664576213) (lf 101165002326036) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10403094669) (lf 1008908577555374138) (lf 10403094669) (lf 10403094669)) (node (lf 102816351084699) (lf 7600896327959819272246) (lf 102816351084699) (lf 102816351084699)) (node (lf 778271) (lf 5460866824533992112136) (lf 778271) (lf 778271)) (node (lf 16980590836) (lf 8707610890496253411364) (lf 16980590836) (lf 16980590836))) (node (node (lf 57727649128487) (lf 1135039060579942512) (lf 57727649128487) (lf 57727649128487)) (node (lf 125907840344261) (lf 9298086856935755857978) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 8707691939896383438856) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277107) (lf 828755793951522858) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 1044939574134423612) (lf 13355835527)) (node (lf 61026049777679) (lf 918826688060964904) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879339946054) (lf 9298167936022699835476) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175194319) (lf 107761535320076) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 1135014319756378152) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 864793387331960878) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728663) (lf 1044951123838697520) (lf 1728663) (lf 1728663)) (node (lf 16712130803) (lf 801732003874881574) (lf 16712130803) (lf 16712130803))) (node (node (lf 105014166282383) (lf 1008911880586788928) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356244511) (lf 7822320307239519846454) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925349) (lf 6567680476157833232392) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 7010564478907416199204) (lf 3285391) (lf 3285391))) (node (node (lf 128104984289447) (lf 927828389891784734) (lf 128104984289447) (lf 128104984289447)) (node (lf 13490512007) (lf 9150485886046581620800) (lf 13490512007) (lf 13490512007)) (node (lf 136904835915977) (lf 13959757832) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440961) (lf 1044949474168602666) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 1062946276330930224) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 7822257243650597011486) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107668971721) (lf 9150666030031676768320) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449976939) (lf 855771899526365196) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 3416479) (lf 13960249412) (lf 1006739467)) (node (lf 7583703081) (lf 8264979106917989695528) (lf 7583703081) (lf 7583703081)) (node (lf 132506252353741) (lf 950356287794053132) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 936845489046159374) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282224791) (lf 878304194132918326) (lf 12282224791) (lf 12282224791)) (node (lf 8120639543) (lf 1008916274136809518) (lf 8120639543) (lf 8120639543)) (node (lf 16711950553) (lf 13959323708) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238713) (lf 1044932980823097394) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1351717) (lf 1117002671837872200) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 9150666024534118629430) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 6272640657369000624136) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 936842192121839654) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 129754184122416) (lf 4630585349)) (node (lf 4094042149) (lf 8265042151815214858270) (lf 4094042149) (lf 4094042149)) (node (lf 15772278987) (lf 9298113886230101524552) (lf 15772278987) (lf 15772278987)) (node (lf 8389533805) (lf 6789167508031340363788) (lf 8389533805) (lf 8389533805))) (node (node (lf 630797) (lf 918841536971112478) (lf 134156257230956) (lf 630797)) (node (lf 16308953267) (lf 8855337967672552390696) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 14161182740) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 129751902421006) (lf 2007157) (lf 2007157))) (node (node (lf 3959676955) (lf 900822184887795747) (lf 3959676955) (lf 3959676955)) (node (lf 1116998273120780456) (lf 1080980466318344238) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2056395) (lf 127557510496360) (lf 2056395) (lf 2056395)) (node (lf 2056379) (lf 129756332032108) (lf 2056379) (lf 2056379))) (node (node (lf 819747502366670982) (lf 1135020368882270286) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 565315) (lf 9150485882748046737466) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 93467615510536) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 792726996932493354) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3228003) (lf 1098979471933276216) (lf 1105927)) (node (lf 61026184060967) (lf 9150539910550412492830) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871693) (lf 9150593979034708475980) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930598604) (lf 801717703512834060) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 113259295359110) (lf 837761900606865448) (lf 113259295359110) (lf 113259295359110)) (node (lf 134152768077972) (lf 9298239969427482083368) (lf 134152768077972) (lf 134152768077972)) (node (lf 974931) (lf 1044951123167608870) (lf 974931) (lf 974931)) (node (lf 139104933028053) (lf 107762072190996) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10738679948) (lf 1116994973108994106) (lf 10738679948) (lf 10738679948)) (node (lf 1126004372998078618) (lf 9150422830154240180278) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457348696) (lf 6493884492663606050824) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16846348479) (lf 765702100633337892) (lf 16846348479) (lf 16846348479))) (node (node (lf 26940786647049) (lf 6862945487022662680606) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172896167502018) (lf 9298113878533520130106) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642281) (lf 1044909887320457224) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424567) (lf 855777391849996330) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3506545) (lf 13153894460) (lf 1122313)) (node (lf 1450033) (lf 1080956277062221864) (lf 1450033) (lf 1450033)) (node (lf 131405666967755) (lf 9150666047623862812768) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 127552744914956) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 107214866432046) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 954865381221548078) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108004269683425430) (lf 14161412144) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2023667) (lf 792727003643379754) (lf 2023667) (lf 2023667))) (node (node (lf 855771900802187406) (lf 1080969474624847936) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 34638576148527) (lf 9298059833138968330294) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925351) (lf 8559928836122088685576) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 855774093315112996) (lf 3350935) (lf 3350935))) (node (node (lf 101716168319113) (lf 1116979577059917854) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486430125394151096454) (lf 8265060184905422045248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 129751499767816) (lf 132506789388489) (lf 132506789388489)) (node (lf 3547567) (lf 13960036394) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 8707718983484380266544) (lf 1204359)) (node (lf 1053944578863022218) (lf 9297996769550045495326) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7969930299079227113608) (lf 8265060189303468556360) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846266603) (lf 6125057699778824273932) (lf 16846266603) (lf 16846266603))) (node (node (lf 9597722763) (lf 3539325) (lf 1062977069367787624) (lf 9597722763)) (node (lf 16107577512) (lf 7379562412976084877352) (lf 16107577512) (lf 16107577512)) (node (lf 1080978823360118984) (lf 950367282910494732) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1085498367919587536) (lf 101164599672846) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825393685) (lf 918841538581725238) (lf 3825393685) (lf 3825393685)) (node (lf 8120639529) (lf 927853678659469358) (lf 8120639529) (lf 8120639529)) (node (lf 761931) (lf 130856044576828) (lf 761931) (lf 761931)) (node (lf 1121531563521802424) (lf 114361558630456) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1026913085091496068) (lf 954875282128011340) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1441187619047702576) (lf 7527136375461634375738) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906709733) (lf 8560036922513145774088) (lf 15906709733) (lf 15906709733)) (node (lf 3490073) (lf 8560090982201348735014) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 101167015591986) (lf 4630683653)) (node (lf 7315365937) (lf 7600977379558972555294) (lf 7315365937) (lf 7315365937)) (node (lf 59928551710789) (lf 9150666034429723279432) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630988) (lf 936842190377009164) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1171471) (lf 1008893184392323102) (lf 1171471) (lf 1171471)) (node (lf 12416606373) (lf 8265060171711282511912) (lf 12416606373) (lf 12416606373)) (node (lf 134704738771141) (lf 14161281084) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727597867093) (lf 1062937482922655764) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1532059) (lf 918841538850160698) (lf 1532059) (lf 1532059)) (node (lf 33539064487979) (lf 1117015860944044078) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321749) (lf 134154378182751) (lf 6510321749) (lf 6510321749)) (node (lf 68727329366077) (lf 1099008062188847212) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1035927981061849222) (lf 1135023667417153620) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663171) (lf 8265060181606887161914) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 8560081958509419560968) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 8560081977201117233194) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 8707746009480191049784) (lf 2617368583)) (node (lf 34637770743847) (lf 9298167906335885885470) (lf 34637770743847) (lf 34637770743847)) (node (lf 130305886822541) (lf 9298276018015710412876) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856700463) (lf 855760899175579660) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1006739465) (lf 900827139132686376) (lf 1006739465) (lf 1006739465)) (node (lf 34638441930803) (lf 900819985864507438) (lf 34638441930803) (lf 34638441930803)) (node (lf 974871) (lf 14161362986) (lf 974871) (lf 974871)) (node (lf 16712114389) (lf 792723705108496420) (lf 16712114389) (lf 16712114389))) (node (node (lf 10551960965571011592206) (lf 900825489529700416) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575931) (lf 7600923349557583544374) (lf 4362575931) (lf 4362575931)) (node (lf 123709555343520) (lf 936825697433911304) (lf 123709555343520) (lf 123709555343520)) (node (lf 16779231422) (lf 6567833613938326896676) (lf 16779231422) (lf 16779231422))) (node (node (lf 31339370061833) (lf 8855193846986918133790) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670172895966150788) (lf 9150666026733141884986) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751488355205487820840) (lf 8781505937789120135176) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391803) (lf 1062942977796046890) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598025) (lf 3309941) (lf 1062977062656868412) (lf 598025)) (node (lf 7583703087) (lf 7379517376979811090472) (lf 7583703087) (lf 7583703087)) (node (lf 936862535504150670) (lf 950350789967396872) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129722695729) (lf 792721504877281294) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1220755) (lf 112163272884270) (lf 1220755) (lf 1220755)) (node (lf 7010591510958326464662) (lf 1135009369000722478) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901717) (lf 1062965522482430002) (lf 8120901717) (lf 8120901717)) (node (lf 16577781943) (lf 855777398426681386) (lf 16577781943) (lf 16577781943))) (node (node (lf 15100813471) (lf 1135012670153392192) (lf 15100813471) (lf 15100813471)) (node (lf 11732417495893935570990) (lf 8855355989767643299894) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1990891) (lf 765699906710355976) (lf 1990891) (lf 1990891)) (node (lf 3457291) (lf 8560145024297365651492) (lf 3457291) (lf 3457291))) (node (node (lf 128105521225897) (lf 7379517371482252951582) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729259986953) (lf 7822347334334842257472) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 6272532573176966791180) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293509) (lf 129753781469226) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335435) (lf 3490127) (lf 107763951239216) (lf 1335435)) (node (lf 3288686605) (lf 7822284265248361283614) (lf 3288686605) (lf 3288686605)) (node (lf 8560262142083443753096) (lf 7822347338732888768584) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 6789140486433576091660) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403045515) (lf 819744752982736926) (lf 1099008065410072684) (lf 10403045515)) (node (lf 1466419) (lf 8265006128515753967656) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 1098994316951322636) (lf 696403) (lf 696403)) (node (lf 1085498367650955440) (lf 8707718964792682594318) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1261056275651919880) (lf 1008913531129298998) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 16711622839) (lf 1117004865827602478) (lf 16711622839) (lf 16711622839)) (node (lf 679963) (lf 778300) (lf 679963) (lf 679963)) (node (lf 2056315) (lf 13959954492) (lf 2056315) (lf 2056315))) (node (node (lf 88859811120685952419553314) (lf 1080976073842098252) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 106115691389089) (lf 8855301948771138011194) (lf 106115691389089) (lf 106115691389089)) (node (lf 16443613413) (lf 6494019600652427411464) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 114360349851686) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 104465550524466) (lf 11074084997)) (node (lf 7315169293) (lf 9150503881753393463326) (lf 7315169293) (lf 7315169293)) (node (lf 12249052438445024641036) (lf 8855365009061525962828) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104396091621) (lf 6789194529629104635916) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301854223) (lf 1080971123556745246) (lf 5301854223) (lf 5301854223)) (node (lf 16443138213) (lf 8265069178910537269288) (lf 16443138213) (lf 16443138213)) (node (lf 1098997070630109332) (lf 1728672) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13724936103172250566740) (lf 936842190913880084) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12550627475) (lf 954865386523361338) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 1135043453861691438) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369941) (lf 1071986467847127148) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050138345532) (lf 6494001601647080685604) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 22542605918217) (lf 1135030262339436640) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681079912863791333380) (lf 7822347331036307374138) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 8560090965708674318344) (lf 16577847527) (lf 16577847527)) (node (lf 3359023) (lf 801734196187250730) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3195245) (lf 13960151096) (lf 11208302727)) (node (lf 61027123585067) (lf 819747494782418984) (lf 61027123585067) (lf 61027123585067)) (node (lf 1062962225558880396) (lf 9298239990318203011150) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194347) (lf 9395732492) (lf 16175194347) (lf 16175194347))) (node (node (lf 149534520999944) (lf 1008913530189774888) (lf 149534520999944) (lf 149534520999944)) (node (lf 93694038668630720082395158) (lf 1008906378532012078) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023641) (lf 950367285326413872) (lf 2023641) (lf 2023641)) (node (lf 16443547861) (lf 114360216453156) (lf 16443547861) (lf 16443547861))) (node (node (lf 86441664369572064459407374) (lf 927847087293972544) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1423205656265465914) (lf 9150449851752004452406) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 843877) (lf 6051171642093026263048) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 8560081973902582349860) (lf 3162371) (lf 3162371))) (node (node (lf 92919941079177) (lf 837756396002197534) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302181895) (lf 7600959383852160712768) (lf 5302181895) (lf 5302181895)) (node (lf 108807751488355205353373736) (lf 8560172030501967134728) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244351) (lf 8707718980185845383210) (lf 3244351) (lf 3244351)))) (node (node (node (lf 110512261111941) (lf 3449251) (lf 15972810812) (lf 110512261111941)) (node (lf 62126769446959) (lf 8264961092519480180776) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912858317001) (lf 116007604027400) (lf 114912858317001) (lf 114912858317001)) (node (lf 1657386792662138928) (lf 10738581518) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1745045) (lf 116561319460910) (lf 1745045) (lf 1745045)) (node (lf 9076653869361651826838) (lf 954868679756480558) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794713) (lf 1044951124375568440) (lf 794713) (lf 794713)) (node (lf 66528306077753) (lf 1062942981286101034) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 303139) (lf 927851487487967304) (lf 303139) (lf 303139)) (node (lf 106115691372703) (lf 8855364996966898057270) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990819) (lf 882793497022201864) (lf 1990819) (lf 1990819)) (node (lf 3440913) (lf 1044949473765949476) (lf 3440913) (lf 3440913))) (node (node (lf 8560118009301034123428) (lf 8264961087021922041886) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527523827993837576) (lf 9298086860234290741312) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835670185) (lf 78074720927756) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342663) (lf 7231952435987167510576) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490121) (lf 882802288551755824) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 7379535385880762466334) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 8855446067257749012544) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579047833768) (lf 765699906978791436) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 109962438189190) (lf 3219847) (lf 129755123646526) (lf 109962438189190)) (node (lf 925745) (lf 7379535391378320605224) (lf 925745) (lf 925745)) (node (lf 132506252353743) (lf 950337596096102412) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074449) (lf 765690006005432334) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671546515) (lf 138549404860462) (lf 10671546515) (lf 10671546515)) (node (lf 66524816023607) (lf 918844280247222318) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368585) (lf 14161477688) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543862660726840) (lf 114361021759536) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1368227) (lf 1008916274136809539) (lf 1368227) (lf 1368227)) (node (lf 12819325087) (lf 8855446061760190873654) (lf 12819325087) (lf 12819325087)) (node (lf 7852597349) (lf 738665109706276872) (lf 7852597349) (lf 7852597349)) (node (lf 3195157) (lf 6494019617145101828134) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3473749) (lf 8707908134668730171440) (lf 872488965)) (node (lf 4093992973) (lf 7527172388865490616350) (lf 4093992973) (lf 4093992973)) (node (lf 13893214411) (lf 8265096218100487585864) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 91268860657676) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 878307491057238046) (lf 130857453863016) (lf 7453250302387237781643)) (node (lf 11289920815357025861650) (lf 7600959370658021179432) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728659) (lf 950356288330924052) (lf 1728659) (lf 1728659)) (node (lf 16846348531) (lf 1071971070053826574) (lf 16846348531) (lf 16846348531))) (node (node (lf 1269787) (lf 1135014320695902262) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 1117005965339246638) (lf 16711688377) (lf 16711688377)) (node (lf 1728715) (lf 1062965523690389572) (lf 1728715) (lf 1728715)) (node (lf 16980598971) (lf 114362363936836) (lf 16980598971) (lf 16980598971))) (node (node (lf 127005875314855) (lf 1008919579315667022) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115624272032) (lf 7822320309438543102010) (lf 106115624272032) (lf 106115624272032)) (node (lf 15369543845) (lf 8560054936911655288840) (lf 15369543845) (lf 15369543845)) (node (lf 3195173) (lf 129753513033766) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 114361557811256) (lf 11074183301)) (node (lf 26941189349391) (lf 9298086841542593069086) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724082829) (lf 9150539935839179931724) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063399416036) (lf 8560081960708442816524) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 113810124955783) (lf 107213658374184) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443023509) (lf 8855446054063609479208) (lf 16443023509) (lf 16443023509)) (node (lf 974937) (lf 950356289538883622) (lf 974937) (lf 974937)) (node (lf 16980549875) (lf 114359141892116) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805747853) (lf 1008913531397734458) (lf 10805747853) (lf 10805747853)) (node (lf 138001260109995) (lf 7822257256844736544822) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843297) (lf 720652915320127496) (lf 1843297) (lf 1843297)) (node (lf 16980590828) (lf 6494019616045590200356) (lf 16980590828) (lf 16980590828))) (node (node (lf 31338833174537) (lf 1135043456478969976) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377215173) (lf 8265096210403906191418) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 101164197019656) (lf 1908841) (lf 1908841)) (node (lf 3309875) (lf 936849888971784234) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208417415) (lf 3441009) (lf 1062953972912341052) (lf 11208417415)) (node (lf 61027123585039) (lf 927833887449923624) (lf 61027123585039) (lf 61027123585039)) (node (lf 12322848423038629232654) (lf 9150666041026793046100) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040943823) (lf 1044949472155336716) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 100066497314862) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 900822184887795758) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023623) (lf 1062965522348212272) (lf 2023623) (lf 2023623)) (node (lf 2040055) (lf 1062940782262845478) (lf 2040055) (lf 2040055))) (node (node (lf 105014031999119) (lf 1008911876090257472) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356211759) (lf 8265042165009354391606) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990885) (lf 6789041405042750504968) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 8707664933691781955620) (lf 3293443) (lf 3293443))) (node (node (lf 101716705222821) (lf 954849988058660894) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503843527) (lf 9298059838636526469184) (lf 15503843527) (lf 15503843527)) (node (lf 136904835915945) (lf 8707908112678497615880) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473729) (lf 1062963872678117418) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1098975073886765104) (lf 1335429)) (node (lf 102266058326154) (lf 8264979101420431556638) (lf 102266058326154) (lf 102266058326154)) (node (lf 119311039013001) (lf 9298239982621621616704) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315742763) (lf 114359947853836) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 3441021) (lf 127556503011396) (lf 2885787659)) (node (lf 7583834161) (lf 8855274917277769089064) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353737) (lf 950357387305697292) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 9002803819577788989454) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12282159239) (lf 878307492667850806) (lf 12282159239) (lf 12282159239)) (node (lf 4362543145) (lf 1080973869248479278) (lf 4362543145) (lf 4362543145)) (node (lf 16711885001) (lf 14161674300) (lf 16711885001) (lf 16711885001)) (node (lf 136904835801273) (lf 1062947379332612146) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10773348921001831055364) (lf 1135017068199903304) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356228145) (lf 9298239977124063477814) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315693637) (lf 6494001586253917896712) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 93469628776486) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 130853695766576) (lf 2483134469)) (node (lf 3288637453) (lf 8855337962174994251806) (lf 3288637453) (lf 3288637453)) (node (lf 13893197963) (lf 8855446071655795523656) (lf 13893197963) (lf 13893197963)) (node (lf 7584194637) (lf 765688906493804556) (lf 7584194637) (lf 7584194637))) (node (node (lf 13758472331) (lf 927831144039825438) (lf 13758472331) (lf 13758472331)) (node (lf 12550824083) (lf 9150485872852442087464) (lf 12550824083) (lf 12550824083)) (node (lf 102762089264516544363790356) (lf 116009483894820) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867123) (lf 130851414065166) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1302683) (lf 900822190994817082) (lf 1302683) (lf 1302683)) (node (lf 1531963) (lf 1117009263874179118) (lf 1531963) (lf 1531963)) (node (lf 1663131) (lf 129756533751916) (lf 1663131) (lf 1663131)) (node (lf 16846315707) (lf 1704096) (lf 16846315707) (lf 16846315707))) (node (node (lf 1035927981128999074) (lf 1008922877850550356) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 581699) (lf 9298059835337991585850) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 792708305234821128) (lf 7047274535) (lf 7047274535)) (node (lf 3260711) (lf 7010555475006696325162) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 12348522552) (lf 1006706695)) (node (lf 34637904994319) (lf 9298113863140357341214) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323589) (lf 9298167931624653324364) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135039063399366860) (lf 828739301277106188) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 113260302033034) (lf 878304193193394216) (lf 113260302033034) (lf 113260302033034)) (node (lf 134152365310100) (lf 9298275998224501112872) (lf 134152365310100) (lf 134152365310100)) (node (lf 679959) (lf 1062965521677123622) (lf 679959) (lf 679959)) (node (lf 16980582645) (lf 127553281785876) (lf 16980582645) (lf 16980582645))) (node (node (lf 10335977612) (lf 1116999922454822970) (lf 10335977612) (lf 10335977612)) (node (lf 1126004372998013082) (lf 9297996782744185028662) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 193520556818520) (lf 6567671468958578475016) (lf 193520556818520) (lf 193520556818520)) (node (lf 16846282943) (lf 936842191987621924) (lf 16846282943) (lf 16846282943))) (node (node (lf 57727649128485) (lf 7379454321087469649950) (lf 57727649128485) (lf 57727649128485)) (node (lf 7822338331541218279556) (lf 8855446063959214129210) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129453998121) (lf 1062924286098374664) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506487) (lf 882798990016872490) (lf 3506487) (lf 3506487)))) (node (node (node (lf 73735) (lf 3178869) (lf 127557308317756) (lf 73735)) (node (lf 3288719401) (lf 1134999473395974184) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967695) (lf 9298240000213807661152) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946281) (lf 9003074034455920082956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704425491) (lf 107215269134382) (lf 5704425491) (lf 5704425491)) (node (lf 105015642841255) (lf 1008908577555300398) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 116010422599730) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 801734202898137130) (lf 16577880247) (lf 16577880247))) (node (node (lf 855771900802154638) (lf 1080969471201927232) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 34638576148511) (lf 7600977392753112088630) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990887) (lf 78074452492296) (lf 1990887) (lf 1990887)) (node (lf 3482023) (lf 114360215633956) (lf 3482023) (lf 3482023))) (node (node (lf 128105521160357) (lf 1134993975837835294) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 8855355995265201438784) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 134149546344456) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178821) (lf 8707908131370195288106) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3408207) (lf 104465416306736) (lf 1335431)) (node (lf 1053944578863022218) (lf 7379562407478526738462) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560226109437932765320) (lf 8855355999663247949896) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 6272631652368769122316) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403029131) (lf 3383707) (lf 1071984268622545000) (lf 10403029131)) (node (lf 16107700401) (lf 7527136365566029725736) (lf 16107700401) (lf 16107700401)) (node (lf 1080987069898670284) (lf 116012436520972) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1085498367919587504) (lf 114358739238926) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3825393673) (lf 927848737836482614) (lf 3825393673) (lf 3825393673)) (node (lf 11511308769138242404392) (lf 954875276826345518) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1007709) (lf 134154579509308) (lf 1007709) (lf 1007709)) (node (lf 9187586568371679461560) (lf 1062950677867495480) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1368103) (lf 954875284275494988) (lf 1368103) (lf 1368103)) (node (lf 1441187619047669808) (lf 7600923351756606799930) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443580645) (lf 8707610875103090622472) (lf 16443580645) (lf 16443580645)) (node (lf 3522841) (lf 828753594928267302) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 1062947375842558002) (lf 4630814725)) (node (lf 7315267597) (lf 7822338308443889827870) (lf 7315267597) (lf 7315267597)) (node (lf 42336231399437) (lf 9298239987019668127816) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091627) (lf 8560054939110678544396) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2080497675) (lf 1008895937332641822) (lf 2080497675) (lf 2080497675)) (node (lf 12416606357) (lf 8855355982071061905448) (lf 12416606357) (lf 12416606357)) (node (lf 134704470204565) (lf 116011228725310) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306045013) (lf 10738630676) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671579283) (lf 927843788759089210) (lf 10671579283) (lf 10671579283)) (node (lf 33539064487963) (lf 1135030259721961518) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510321741) (lf 1728720) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675347548) (lf 15839002732) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1384489) (lf 1080987066810892384) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 8855355991966666555450) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 8707655911099364409352) (lf 16577798375) (lf 16577798375)) (node (lf 3375405) (lf 8707655929791062081578) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4765048839) (lf 3260777) (lf 107764488110136) (lf 4765048839)) (node (lf 25841409253391) (lf 9150666011339979096094) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062963875027697860) (lf 8855392031758801862734) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13503521126143666995278) (lf 114358605021196) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3288457229) (lf 918841537642201128) (lf 3288457229) (lf 3288457229)) (node (lf 31339772796967) (lf 918834384642424878) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038938879508502) (lf 950357389721616432) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664461525) (lf 801730904363253796) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777399830) (lf 900827140743299136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 68723839311931) (lf 7822284278442500816950) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101264032) (lf 8707493781512778776584) (lf 15101264032) (lf 15101264032)) (node (lf 16779165886) (lf 792723698397610020) (lf 16779165886) (lf 16779165886))) (node (node (lf 57727649128457) (lf 9150341752166807830558) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 9298239979323086733370) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 9002866866674037407752) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522875) (lf 1098971775351881770) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4899282953) (lf 3375481) (lf 15570108476) (lf 4899282953)) (node (lf 35737416622121) (lf 7527091329569755938856) (lf 35737416622121) (lf 35737416622121)) (node (lf 1071971074416656526) (lf 950356287525617672) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1657386792662171752) (lf 828750301896310798) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14295408787) (lf 113260637044782) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 900825483422728238) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729173) (lf 14161428530) (lf 729173) (lf 729173)) (node (lf 2039929) (lf 882798996190953514) (lf 2039929) (lf 2039929))) (node (node (lf 123708011454623) (lf 1135014321366990912) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691405495) (lf 9150503894947532996662) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925315) (lf 792721504474628104) (lf 1925315) (lf 1925315)) (node (lf 3293455) (lf 8707718976887310499876) (lf 3293455) (lf 3293455))) (node (node (lf 128104984289417) (lf 7527091324072197799966) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259970569) (lf 8265069192104676802624) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 639588116927201292) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342661) (lf 134151828045866) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597579) (lf 3539279) (lf 1044949474571255856) (lf 1597579)) (node (lf 7315267627) (lf 8265006123018195828766) (lf 7315267627) (lf 7315267627)) (node (lf 1663051) (lf 8265069196502723313736) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 738667308729532428) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 878301993499017246) (lf 15839395948) (lf 11476787339)) (node (lf 63225878470707) (lf 8855301938875533361192) (lf 63225878470707) (lf 63225878470707)) (node (lf 679955) (lf 14161117196) (lf 679955) (lf 679955)) (node (lf 1085497268139327664) (lf 936856484162600974) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1261056277933637652) (lf 1080963977066709046) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 106115288719529) (lf 1135019264605519918) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007691) (lf 116012436930622) (lf 1007691) (lf 1007691)) (node (lf 8389615675) (lf 129753110380604) (lf 8389615675) (lf 8389615675))) (node (node (lf 88859811084653856798556166) (lf 1117004870861127756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691323553) (lf 9150449853951027707962) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906676933) (lf 6567806576947399835656) (lf 15906676933) (lf 15906676933)) (node (lf 3473695) (lf 11140562982) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13960101938) (lf 13221568645)) (node (lf 7315365901) (lf 9298077834343338311710) (lf 7315365901) (lf 7315365901)) (node (lf 12249124496039062568972) (lf 9150512914241415659596) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057823949) (lf 792710504258076684) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5301985295) (lf 1116999920575774750) (lf 5301985295) (lf 5301985295)) (node (lf 16443138197) (lf 9298086847040151207976) (lf 16443138197) (lf 16443138197)) (node (lf 9002984002601856041108) (lf 950356289404665892) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104933028083) (lf 93468420816916) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12550627467) (lf 954870335869190202) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276715) (lf 7084387493895012302902) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369933) (lf 1099008065611399276) (lf 8389369933) (lf 8389369933)) (node (lf 14020088509751603462204) (lf 6567788577942053109796) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 57727112241189) (lf 1135030264486920288) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115941660810297348) (lf 8265069188806141919290) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 97865662087176) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 7010564482205951082538) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355786375) (lf 3162479) (lf 8707908139066776682552) (lf 13355786375)) (node (lf 61026049810447) (lf 837761893560336424) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062963875027648652) (lf 9298276019115222040654) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507192090831) (lf 8707718963693170966540) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 149536802717708) (lf 1080956280485314600) (lf 149536802717708) (lf 149536802717708)) (node (lf 93696104730989123407855654) (lf 1080963973643681838) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777815) (lf 114361021128752) (lf 1777815) (lf 1777815)) (node (lf 9298276040563618513108) (lf 1062939682751217700) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88521357615247) (lf 927848738507571264) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 9298023804341949300790) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 6124958618387998687240) (lf 876647) (lf 876647)) (node (lf 3195139) (lf 8707655926492527198244) (lf 3195139) (lf 3195139))) (node (node (lf 128104447402149) (lf 864777994169073694) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217785703672605851654) (lf 7822320312737077985344) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 9002893888271801679880) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 104465013653546) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92368171745412) (lf 3473785) (lf 16375513148) (lf 92368171745412)) (node (lf 7583703087) (lf 8855256902879259574312) (lf 7583703087) (lf 7583703087)) (node (lf 123709085573325) (lf 1044951121154342920) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792527921200) (lf 6272631653468280750094) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1237015) (lf 123158389325870) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1008911876090232878) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 1062950674377629752) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466164312) (lf 1071950180540858410) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 319523) (lf 954873083104755784) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 9298086854736732602422) (lf 12953575607) (lf 12953575607)) (node (lf 1597603) (lf 1062937482117349384) (lf 1597603) (lf 1597603)) (node (lf 3457297) (lf 1062963872275464228) (lf 3457297) (lf 3457297))) (node (node (lf 8560081976655523119240) (lf 8855256897381701435422) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12101532535098123534344) (lf 8265096213702441074752) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9150666052579048063176) (lf 6272559594774731063308) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375433) (lf 936849889374437424) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 1106053) (lf 3539273) (lf 114361020940336) (lf 1106053)) (node (lf 3959808043) (lf 7527109338470707314718) (lf 3959808043) (lf 3959808043)) (node (lf 114912455598217) (lf 9150593972437638709312) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052578913616040) (lf 792721504743063564) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 109962438189188) (lf 3375485) (lf 1044949475913433156) (lf 109962438189188)) (node (lf 4362477609) (lf 7527109343968265453608) (lf 4362477609) (lf 4362477609)) (node (lf 123709085556937) (lf 950349690724188172) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074417) (lf 936842190511226894) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282159251) (lf 138551552344110) (lf 12282159251) (lf 12282159251)) (node (lf 3825655849) (lf 927851479636181038) (lf 3825655849) (lf 3825655849)) (node (lf 16711885013) (lf 12348809272) (lf 16711885013) (lf 16711885013)) (node (lf 13872496542763149099064) (lf 1062946279820984368) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1400995) (lf 1008916280780783688) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 9150593966940080570422) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 8560027915313891016712) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 765703200144965670) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3490133) (lf 127555160834096) (lf 1409359877)) (node (lf 7315365931) (lf 7600959365160463040542) (lf 7315365931) (lf 7315365931)) (node (lf 15772262603) (lf 8855392028460266979400) (lf 15772262603) (lf 15772262603)) (node (lf 8389501035) (lf 6494019602851450667020) (lf 8389501035) (lf 8389501035))) (node (node (lf 1155085) (lf 900809546275553310) (lf 134155988795496) (lf 1155085)) (node (lf 12550856883) (lf 7822320299542938452008) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 116008409333780) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 13959806990) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080595987) (lf 864793393975787578) (lf 2080595987) (lf 2080595987)) (node (lf 16711622825) (lf 1135020364117164078) (lf 16711622825) (lf 16711622825)) (node (lf 2056403) (lf 1098994320709419076) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 13154648132) (lf 2056435) (lf 2056435))) (node (node (lf 127004935774343) (lf 1117005970372755534) (lf 127004935774343) (lf 127004935774343)) (node (lf 106115624206496) (lf 8265042167208377647162) (lf 106115624206496) (lf 106115624206496)) (node (lf 1892455) (lf 8781415865796572561416) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 6567833617236861780010) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 1062950674377441336) (lf 13221666949)) (node (lf 61026184060971) (lf 8265096195010743402526) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886871749) (lf 9298113888429124780108) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218402152652) (lf 8707655913298387664908) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 86871016292486) (lf 819747502097350696) (lf 86871016292486) (lf 86871016292486)) (node (lf 101167016476820) (lf 9298167911833444024360) (lf 101167016476820) (lf 101167016476820)) (node (lf 729111) (lf 116009617293350) (lf 729111) (lf 729111)) (node (lf 16443662549) (lf 9932603412) (lf 16443662549) (lf 16443662549))) (node (node (lf 87971266199692) (lf 1080966176089964602) (lf 87971266199692) (lf 87971266199692)) (node (lf 855786745484361882) (lf 8264979114614571089974) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401457348696) (lf 6051162634893771505672) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139105000128748) (lf 6567806592340562624548) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 57728185999399) (lf 1135043458626453624) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111478853765) (lf 8855392020763685584954) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642343) (lf 855758700152324104) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326259) (lf 8707691958588081111082) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 12751192124) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 954855485616799784) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920488879339945998) (lf 9298239993616737894484) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911055) (lf 1062963870664851468) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 107214597963822) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 918836583665713198) (lf 135802505339063) (lf 135802505339063)) (node (lf 1630359) (lf 1071972721602969648) (lf 1630359) (lf 1630359)) (node (lf 16712130791) (lf 1071947981517602854) (lf 16712130791) (lf 16712130791))) (node (node (lf 720663361889681550) (lf 1008913531800387648) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 35738356211743) (lf 8855337975369133785142) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876163) (lf 7010402333927667777544) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 828752495416639524) (lf 3318163) (lf 3318163))) (node (node (lf 97318121808009) (lf 1008893184392413214) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893165191) (lf 7600977398250670227520) (lf 13893165191) (lf 13893165191)) (node (lf 128108608430249) (lf 9003056017858387312648) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506497) (lf 1071971071932874794) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 11811651632) (lf 1597573)) (node (lf 128655344099490) (lf 8855274911780210950174) (lf 128655344099490) (lf 128655344099490)) (node (lf 128107132035209) (lf 9298276011418640646208) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960491) (lf 1062937482385784844) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885804043) (lf 3473789) (lf 129755526299716) (lf 2885804043)) (node (lf 132504104607913) (lf 9150422822457658785832) (lf 132504104607913) (lf 132504104607913)) (node (lf 8855446076609906966728) (lf 950360685840629772) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057660081) (lf 96766553096206) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 819742003734659206) (lf 900819991971561526) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 66524816023593) (lf 1117002666804314158) (lf 66524816023593) (lf 66524816023593)) (node (lf 1117015867454554312) (lf 127557509644348) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1121531563521933528) (lf 11946688562) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11342749829) (lf 1135017070347386952) (lf 11342749829) (lf 11342749829)) (node (lf 11806208975238779568176) (lf 9298276005921082507318) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564549) (lf 6567788562548890320904) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 792724797909237798) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 134152230699056) (lf 4630618117)) (node (lf 7315267621) (lf 9150485867354883948574) (lf 7315267621) (lf 7315267621)) (node (lf 8634004080183119200394) (lf 9150593976835685220424) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792429645) (lf 7010528436916257636364) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13758472325) (lf 927848736225869854) (lf 13758472325) (lf 13758472325)) (node (lf 16308986035) (lf 9298059825442386935848) (lf 16308986035) (lf 16308986035)) (node (lf 102762974726248130400632852) (lf 116010289201200) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306159701) (lf 134149948997646) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1269907) (lf 900827140340645946) (lf 1269907) (lf 1269907)) (node (lf 34638710399027) (lf 1135023662652096558) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056347) (lf 129756331606111) (lf 2056347) (lf 2056347)) (node (lf 16846250171) (lf 1062977066146562152) (lf 16846250171) (lf 16846250171))) (node (node (lf 1035920284480454790) (lf 1080980471888609364) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1614019) (lf 7600977394952135344186) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 7010555456314998652936) (lf 7449927719) (lf 7449927719)) (node (lf 3309863) (lf 7231916403891613597738) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 936853188446240824) (lf 2617319431)) (node (lf 61027123601455) (lf 8855446048566051340318) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912724033677) (lf 9150666036628746534988) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 8707691942095406694412) (lf 1957999) (lf 1957999))) (node (node (lf 113260302033030) (lf 864783498371137576) (lf 113260302033030) (lf 113260302033030)) (node (lf 134152767963284) (lf 837769590141796398) (lf 134152767963284) (lf 134152767963284)) (node (lf 974919) (lf 1098994318696153126) (lf 974919) (lf 974919)) (node (lf 136905641205973) (lf 129752305074196) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10738630796) (lf 1135009371618508858) (lf 10738630796) (lf 10738630796)) (node (lf 1126002723126591642) (lf 7379562420672666271798) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709622460577) (lf 6789032397843495747592) (lf 123709622460577) (lf 123709622460577)) (node (lf 16577847487) (lf 8707628904894762926116) (lf 16577847487) (lf 16577847487))) (node (node (lf 31338833158153) (lf 7822176178857304195102) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 9150593969139103825978) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500509225) (lf 1098953083654209544) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277113) (lf 114360618287146) (lf 3277113) (lf 3277113)))) (node (node (node (lf 73733) (lf 3195253) (lf 129756331606076) (lf 73733)) (node (lf 4362477615) (lf 6863008542915004121128) (lf 4362477615) (lf 4362477615)) (node (lf 131405532717199) (lf 9298276029010826690656) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946225) (lf 129751768203276) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5704425477) (lf 109962102112302) (lf 5704425477) (lf 5704425477)) (node (lf 105015642841239) (lf 1080966172666970158) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288981) (lf 950367285460631602) (lf 6510288981) (lf 6510288981)) (node (lf 2023655) (lf 828755800662409258) (lf 2023655) (lf 2023655))) (node (node (lf 855771350710796430) (lf 1080971125838446656) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 34638576082975) (lf 7822338321638029361206) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892547) (lf 6272559592575707807752) (lf 1892547) (lf 1892547)) (node (lf 3514795) (lf 1062939679261163556) (lf 3514795) (lf 3514795))) (node (node (lf 128104447385737) (lf 6863008537417445982238) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259987013) (lf 9150503900445091135552) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 720654015100207116) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195205) (lf 127554758180906) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3440975) (lf 936856486444302384) (lf 1597575)) (node (lf 3288686629) (lf 7527136360068471586846) (lf 3288686629) (lf 3288686629)) (node (lf 8560262138234951729288) (lf 9150503904843137646664) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 6493992581253686394892) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 878294296917508126) (lf 15570960488) (lf 11476770955)) (node (lf 131954281685160) (lf 7600923341861002149928) (lf 131954281685160) (lf 131954281685160)) (node (lf 1080987069898670280) (lf 1044951121422778380) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8892402629997261095088) (lf 1062927584633257998) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825377289) (lf 954870335600754742) (lf 3825377289) (lf 3825377289)) (node (lf 12953526455) (lf 1008918473160097838) (lf 12953526455) (lf 12953526455)) (node (lf 761883) (lf 679996) (lf 761883) (lf 761883)) (node (lf 1121531562716496056) (lf 12349341752) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 30239724216359) (lf 1008918477656555596) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187618913452080) (lf 7822284280641524072506) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638241477) (lf 9002758780282980319240) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 8707691956389057855526) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 11945869362) (lf 9463472261)) (node (lf 4093943821) (lf 8265060166213724373022) (lf 4093943821) (lf 4093943821)) (node (lf 59928551661581) (lf 9298276015816687157320) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 8707628891700623392780) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5301723147) (lf 1008893184392585246) (lf 5301723147) (lf 5301723147)) (node (lf 16443187379) (lf 9150503887250951602216) (lf 16443187379) (lf 16443187379)) (node (lf 1098997070630109380) (lf 14161674400) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13724936103172250681444) (lf 91269397528596) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10671579275) (lf 927848738104918074) (lf 10671579275) (lf 10671579275)) (node (lf 67624059232307) (lf 1117024657037197358) (lf 67624059232307) (lf 67624059232307)) (node (lf 8389402717) (lf 1062977069569114216) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347516) (lf 15973220462) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 26940786663461) (lf 1080987068958376032) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 9150503897146556252218) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 8781442887394336833544) (lf 15638257863) (lf 15638257863)) (node (lf 3457325) (lf 9002803834970951778346) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 1062963873617641528) (lf 9597689991)) (node (lf 61026049810471) (lf 9298239963929923944478) (lf 61026049810471) (lf 61026049810471)) (node (lf 936861435992506508) (lf 9298113889528636407886) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13503521126143666995246) (lf 1044912086343712780) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3288457225) (lf 927848736896958504) (lf 3288457225) (lf 3288457225)) (node (lf 34638441930791) (lf 927841584031383598) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777875) (lf 950360688256548912) (lf 1777875) (lf 1777875)) (node (lf 16980549861) (lf 90170691387428) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551960982613777399822) (lf 918839888039215168) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107771) (lf 8265006136212335362102) (lf 8389107771) (lf 8389107771)) (node (lf 15101198496) (lf 76974940848136) (lf 15101198496) (lf 15101198496)) (node (lf 16510730430) (lf 7010555471708161441828) (lf 16510730430) (lf 16510730430))) (node (node (lf 57728185999369) (lf 9297915704756752678942) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198343) (lf 9298276008120105762874) (lf 5302198343) (lf 5302198343)) (node (lf 108807751456828358694338600) (lf 104462731952136) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178813) (lf 11408998442) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4899282953) (lf 3408249) (lf 1099008059235991612) (lf 4899282953)) (node (lf 3288719401) (lf 7600878305864728363048) (lf 3288719401) (lf 3288719401)) (node (lf 1071971074416623758) (lf 950357387037261832) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13577312605488510992432) (lf 855771899660582926) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220741) (lf 113262784528430) (lf 1220741) (lf 1220741)) (node (lf 9076653869361651925142) (lf 918839882200645678) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 116010825252920) (lf 6510288969) (lf 6510288969)) (node (lf 66528440393833) (lf 114360619106346) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15101075617) (lf 918844288233209928) (lf 15101075617) (lf 15101075617)) (node (lf 106115691405471) (lf 9298077847537477845046) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925283) (lf 828750301493657608) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 104464611000356) (lf 3375377) (lf 3375377))) (node (node (lf 128105521160329) (lf 7600878300367170224158) (lf 128105521160329) (lf 128105521160329)) (node (lf 12101532535098123534404) (lf 8855365002464456196160) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136905372803241) (lf 936826797213990924) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211591) (lf 8707664940288851722288) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335443) (lf 3375445) (lf 1062963873080770608) (lf 1335443)) (node (lf 4093992997) (lf 8855301933377975222302) (lf 4093992997) (lf 4093992997)) (node (lf 5302231115) (lf 8855365006862502707272) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 936838891842076684) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 837759151492251678) (lf 16376266868) (lf 13624270987)) (node (lf 11289668611578869858322) (lf 9150449844055423057960) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1745107) (lf 950356287928270862) (lf 1745107) (lf 1745107)) (node (lf 7852679219) (lf 107761669537806) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028832359645192) (lf 1080971125167358006) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 136902151184567) (lf 954876376337989678) (lf 136902151184567) (lf 136902151184567)) (node (lf 614427) (lf 14161526846) (lf 614427) (lf 614427)) (node (lf 2072827) (lf 1310780) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120682653817520134) (lf 1135019267223158860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115288670369) (lf 9298023806540972556346) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906676901) (lf 6789167505832317108232) (lf 15906676901) (lf 15906676901)) (node (lf 3490079) (lf 104464745218086) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 129754318340146) (lf 10000375941)) (node (lf 11068532865974057385996) (lf 7822347315643144585246) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 12249124504285601153036) (lf 9298086866831360507980) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091597) (lf 7010555458514021908492) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 43433863667727) (lf 1134996726899245086) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416491669) (lf 8265096200508301541416) (lf 12416491669) (lf 12416491669)) (node (lf 1098995421161226388) (lf 116009483075620) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641320661) (lf 936845489448812564) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10805797013) (lf 1008908577555300387) (lf 10805797013) (lf 10805797013)) (node (lf 105015911211163) (lf 7379535399074901999670) (lf 105015911211163) (lf 105015911211163)) (node (lf 794719) (lf 15839420524) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 747687702123823140) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31339370061863) (lf 1117024662070427760) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115943859833552900) (lf 8855364999165921312826) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 828737102253850632) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 8707664936990316838954) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 129754720993336) (lf 10134610055)) (node (lf 34637770711055) (lf 864783491727212584) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 8855446078252865290324) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 104463000387596) (lf 16175194343) (lf 16175194343))) (node (node (lf 149536802717704) (lf 1080971124227833896) (lf 149536802717704) (lf 149536802717704)) (node (lf 93696104730989123407855638) (lf 1116992771199516718) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728711) (lf 116012436815920) (lf 1728711) (lf 1728711)) (node (lf 2023543) (lf 11007164452) (lf 2023543) (lf 2023543))) (node (node (lf 88521357582479) (lf 954870336271843392) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356244535) (lf 7527172402059630149686) (lf 35738356244535) (lf 35738356244535)) (node (lf 106994141370981130044981282) (lf 6272532570977943535624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3252619) (lf 96768029491236) (lf 3252619) (lf 3252619))) (node (node (lf 101716705222823) (lf 900806791724908574) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893181639) (lf 8265042170506912530496) (lf 13893181639) (lf 13893181639)) (node (lf 132506789404873) (lf 107761266884616) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375425) (lf 936856486041649194) (lf 3375425) (lf 3375425)))) (node (node (node (lf 109960357789828) (lf 3506553) (lf 1071971073275052094) (lf 109960357789828)) (node (lf 401449) (lf 9150404808059149271080) (lf 401449) (lf 401449)) (node (lf 132505178595533) (lf 1062965519663857672) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107241) (lf 738668408241160206) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 253975) (lf 131952334995502) (lf 253975) (lf 253975)) (node (lf 1515577) (lf 1080969471201902638) (lf 1515577) (lf 1515577)) (node (lf 729161) (lf 1062965522885083192) (lf 729161) (lf 729161)) (node (lf 13872496543863466164280) (lf 1098971778305130538) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 352291) (lf 954873085252239432) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 8265096208204882935862) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 10738532360) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 13959987236) (lf 3490065) (lf 3490065))) (node (node (lf 8560118005452542083208) (lf 9150404802561591132190) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12101532535098123517960) (lf 8855392024062220468288) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9150666052579048063144) (lf 6493920523659648335884) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408201) (lf 8707691961886615994416) (lf 3408201) (lf 3408201)))))))
set_option maxRecDepth 524288 in
private def p40916 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x485e26783fca42b03dc0c952138dd21c4a908c48b0aa147362f491cd0afd483e268811aa41b01cc08d51cd8c6a1c8c3a0454989ee15223cbc7df0fce22544218797108247340aa520b8a8e03fc42281550f431fac3d052098a5e1d0a903c79b05be1f2e43d87caa40b0474901c83d240321ec3c751ff8c5242aa8bdd17b02a946be8d78390a3fb222c444873aa3f71c943a151f98fbe1f9c44a88430f2e21040aa85170a9547de44a87c905bd47d621291f38cc611c28f6c10106da47b28f8c17123dd46e629f812b0a9220e444a80ff06de46e28f7c37f216d46ee8dd8796a3db13ec29f812b23b205528f5c7290e4e15fa3cfc79f235e0e4a8f4c72b070a1d628f3c49f097547961e084b6a3c71f9c8bf8156a3c3164c32251df893e12da8eec8431081476e18d8712a3b3430c08e51d781fe467a8eac0b323a704b40b7408787c613aa042c085000e021a8c4c5e9231147461818394a27b16cc2c9913ca39f193c33d51cd898e152a8e5c5c523930bfc38b51c78d821b442bf51c584f60e528e1c71d06aa1ce28e0c2a7069546fe3a891bd8cb6197c2bf51bb912a20e28dcc79702a946de1bd810b02d1465e27a849b232d46d685c91b3872246c642091af90861f9a8d6c50d0bea1c5a8d5c50b234946a631f8744a34f01f420b51a582ee15528d1d0e30e7146864458888a33f150c1b1812b02a946761ff882190421ffe44587fe904721ec411519b893613bc25791998bb642e28cbc4af023a4656410888b0f19464e39586e523230de43a9518f8a1615528c6c5b30ea1462e39c854b21c7438c44451898dca17742bf8729230f196c3a85185854e0bda8c1c0bb01bd1b3e24f86cf0c3615fa8c0c6bd0d9215fa8bfc8430f3d45f6420884310fd45ee1c891798f2e22543ef51778a0a12e28bac3c1097145ce1888501024145c621690d28b83025c6d745bf8b8216fc275516f8e5645b63788752a1d706142e090eaa2d721fc8b4c8430f25459e2c985fe8abb164c323420b811e014c2ae820aa2cb00fc0115163814214c28b0c6132299457e30b820ea2bb1b9438a515b8b72078c427515980be13aa3b7c4d909b61dba8abc71f0e85455637491538a1a17ec38a5151813a08422aec55d03411fce41b87f2a29f1ea43d1514d889614c28a5c3e1083145260ef81b0a28f11242984215812e08528a2c399052d450e1f18022a2830eac25483bca27f19ac2ff513d8cfe1802875c06703611c6602390ea8e231c4426d8718a2771844322413b827a04ec011475b8eb60012150c17d05aa0a823aec75d000944e62cf864482cb059406351378c3e14c289ac86f110a214a1e9c3af08a60f4a1dfc3ab0b1e12a41df5133888e14c2898cde1046637223dfc8830f7d1e5609087718ee21e52897c52b08b144b635c80f10ece21ca3ebc7d70f7d44ae1d783d2a253019c27551278b661802892c7f110e3217c43847d791061f5a427c061035d1ea644187a88ed7157c3b5884ea247190c890c6130c2a14c288fc57f004606a42bf80230de6447608682faa22b07640c1911d032615842b19114a23b001c00481af0ad608423e1c61704210a7e071829e8ec71d8c3e1511b82660d2a88cc3af009216941e74789875e01242d283d08ecf1d9c3c447b391061eca3e0c7ab110a1f0220dc181038e0b5420d80030545445e26e8714a22b06bc0088210a227137417d511188521162887d0e70299374e28284ba9b6f060c02485a50325212e31080a304251d7e3af884b0abd36be30e82108c9b140c2a946498c92158c3264da782fe014c12a819c95931ddc067c8950f2d03360668011019d096e02785ad0339093e5658ac90d662b02121c24f048636bc12d8db68487091c1218dd2849f366c6d3824f1b41443626b910b826244260518530a20f1a8c2ca86dc84b305dc19183a8849b09641268da1048a359a126c24d0486357a12ccdaf1ac209646cd51058afe19843235103813e14c2880c6110766112c2bf8667085d43fe04e82158c2e085287ec3951b0f21e443d87e28edf153c3a8852b08e1181e30389cd145e172c516476d90fa21fc3b6876f10061e4c1fe84d1023d275643488028c0f181c4ea85c913a5181e2e685cf14a9181630385610c0906de0e181b71b0d43ee23e842508e543e60968166a1ef187433450f5867a0ac42b98214a1e7187c10846a589d614c435287290afd43c61a790ef8e5e1cb42bf50ed826a05bc09b8022883716b40cf44158836136420a50eb875e12d42d083d2a1d30ebc22785a501f60f4a30dc61b0c3214c2873c12f0262008a2edc83b0bb3222c410455b8bb6156c2ec50e5826e0292871c88b107510ee20f843aa1c310b423c50df830606140ff474b89d61d2c298481b8ede206a86ec50921b712042a850d987be109423d8472a1af120486ac3df08ed434e1ef848108e543463958754a19f121c2a850cd8e4a1d1a865c42508a9432630e8214a18f150c28080ff06220564862c12121871e5c44a878a8693083410881330c3e18842984347869214bc1a350c18b52183c32c4135820a04d40b750bf8b2a17f285ec6410afd42ee09c8168a16b140418587008a230d9c85a44c18936130428884aea17314fc27785330a9542de0968168a16b040c0aa50b38a6a10ea858c53f09f61532857c535215b14fc2a3c4fb0a8d025604a80990a61) (q (ReplayFast.packedGroup 6 0x6148a441b7838206da14fc181053d096e0e4825a82af150c0ab44b18a7e1532151c18105450a960c082a4833b05f40ce41a182fa06820cdc17d03350eee1d583ba877b0eac1de44af893612c2232c54108c912ae24d84ae88d3126c255415b8a86056a0a9c54302a505662a1815888cf150423444638a82118a0c6c54108cd05ee0bd818c8fab1fac3ea47fb90861fea3bfc8430efd20164218804905b2214416475d910a1d72423c88510dd1fbe44287ee8fb322143ec4785910a1e123d2c8850f4920de442885a812321a4048480d90d220323dbc8690f6d1df6434877c89ab21ec26a480990f621e23fbc88b0fed1fe644588088fbb22543fc47d1912a1f423ddc8950f751da63ee8768906b1f7443048338fba21623fac7dd0fe90f7641b83dc8eeb20dc3ba47cf90be1f3a3c3c85f0f0d157e441855e8eb7220c3ad4831910621722afc8470abd20be426855e905b21242af4523906a148a3fdc8330a451fe641785228fef20c429144d5905a13521eec7f907b91dce3fb83dc8ed31fec1ee40918ee60242002c76900091d863b08004a61f16b40cfc17d033d152629f8548a61b040c0aac54302a9479628291e4a16b1b8485a45118a8614428bbc49f22ed0efe01983bea2a3061c8a8515586424552427c185109d17060c385c0a1ff061c87f50f3830e43ca864c18721910f2e1d783ca87a30ebc1e846a989461aa2074c4a501d1064e0c18192836306140d841b3830a06ca106c187041906be0c281ae835b06140d641ab830a06aa25fc49f097d12e624f84b8897b127c25e442f876610ba1e6c3af07990f3e1d783ce87d70ec41f5420f830e083a109c187042508460c382108563062415852cb8a124b2a935c38124d546de0b891b6a6171c7c939530986fa495a10ac1870429456e0c2915a9097061c42550cf8a12433a983c00901914c1628685f50e294c0e39487270cbe46248e38710a603029c07052ff825a0e1c085816e8977141c25d52fd8a1a1b3438987110e861b9c2f792b4a5f704ac97cc35d257912ee24f80fb09754bde1f084eaa5eb0edc1fc52f38c524272978c1530a3e119225dc6d309754bbe08092ed89f6151e29f81212406151a975c4fb21724ba63ca8844a5cf1b348ab52e1893e4b82972c03700f94b8e2ca86dd0ada17fa970c6ab01f612ea96fc10105c54636377918c8dab1b5436191bca5bb1c7c94f52dba5aa4b5c3a252d98d8a46f21fdc5cf07f5494e24f80fb24a54b5e31a923aa5ab18ec36b8748a5a70f7c27552d18fa61e62201c40309d54b3e20e80a708b14b362548ce8a597121c2a952c7851619ea94cc891101f210c4074841904e22423ffc3d708760fe43ff8808900716643004793832e3e723c7c7130e2e1b048c444b78a7e151c420883d108621ec43f878f25310fee24f80770a020c4c96384d3099e04843c8879310d2210c401887f07f61c1c1da86ab096d4b2643484cf10060ff294cc501062601dc2e792988a9714fc2a552c7893e140418985cf258a1c14268887d10fe21a442188030f260fec08c83b501d612e2962c501062601dc2e792c3824245ac38252c188fa115295fc8770df919de38787410b8a189433b52bd8a8603fc0aa52bb8dbe193c3a852b9a402048295bc0eb23cd4ad639187210afd4ace2978746900321ec40052b1a4060462956c63b25594abe3c7887b0fc60e4294cd29902414ab631a857ea3b71ba436691daa5571bc41c452a986124a9e3708704a54b18943a252a38b8a1c0a950c5cf00ea0edc1ff529f870e45b294ec0a7087d1ff63e187fc895b126c256529b883e10fa925c54324954a662698704a52f184491d5295876e4232949c30105120e52948c18305914a3e3728712a42b0b2490a82ca8ecb001441b8764a417150c9054daf830e36ba946c0ff02394a2e0388120a5130f7c8f9528793aa1e42413c843104d4a1607087818fd61e02941c119102748043bd47c3912a204a091c1870f85046609184c702314a063e487dea4ff48043f1527d898e131417151e5893e47928bac49f22e949ee1eb83fca4f3211493bc7e9072d219e4348866a4eb13742748712a4e71b943a95271832e0b8a86ac48321a91ef643487bca2f7040417081c9024122262a1917a85eb0bd4444517986c603fc1c89179233d478e2a182790172478c1c9526fa3421f8292ec50124b9490e9218700a4db03ac08d526b821649a609c816ea4cf109429852658fce210c42090b0a4c71c948e05261815e053292fc3170749497608e916b0e01496e04a914d01610bd6445887685e70bcc27482f4a4b3485c37e52578de248aa92ac49b0d6612ba929c6d9097549461aa8390a49f0e0c8b7524d82160e1c85b524b82aa49268bc8394a48f11b406652458cda1cd2921c5d910ed462e29f84f90a6e462a6e9c49f1ba547be8f784dd0aa91f4e44587d2a483126c1db84aa8f9322543e4523f90ee1c0291ec133029120ae44a882b09a948ee37586ef0afd48e60b891ef06fe48de2748752a46b46c41ca52338d561c02918c48d245f14242a847e98fd61fa28d7c84106aa46ba916c279072920664348818a4571c7c3a9522980e60482913c6d90e8537160398dc4a44b109423850bb870a42ea911c4fd24431724382521f814e03721d0c375074146de09691b6a43b128c298521b8b72180290cc7210e85) (ReplayFast.packedGroup 6 0x523618e948b851e0e8aa44c49b0a760c2c37080730d6604843c5878d22d220ac2ec887f08d20fbe1f78702a90f4c648be90b8a90b21143c080dea9071b443885461a37642e2364c32523591af638f86e526161d441cd928f0e2e1d1436486bd0b665182a40c5e5256951fe2f88710a8fb1acc9bb547b8b6647aaa3cc4e902dd51de03985c92709512616582cf0552063ca248022a8eb14cc42d547386e251c605c8158a8df47ac3a8546d8a620d34a35c621014608428c2c4dd09b60dd48c252638272498a2f9c5e70be615faa34c13306ea498aa33c76900094a5e8ab871f0e8a166c91592970ea951963559156a8c70adc1a554618c2215faa2fd17d21695176038831325d9516e17982c928b344541a35457905e1fcc1dd54558de2199ca1c54538be60f0c208545180125122a27c72b069551360389447062621fca25d16902415126056910ea88f0c4c2e58706a88b029c0a653ed81764fb40c654438bf61c5aa20c0db02a6029c092814ca87f02ec06d543d8176054aa1dc83d240220e43e48101023a0484075806b0596080414d819505c150e61be91eb0ea54586213845708aa05048b0489580e22252a1bc7f50f4d50d60388537112950ce33386650afd50c61db908ea85f194c33c542d910e1cd2a15c0bb26bd50a6234934b0881509e29c843b269611a2a12c71d0fb94fce9f981528fab1f5444954238852116aa10c7a11101507e8ee854aa83b2024380541b8e561d62a0cd3db029947d623f91f4a82f139420c541587be11c2a09c51d087d5046404880125114f1e31493c70871503e3318750a5af18ec96b540d80860f32a05c52d08b1502629984ef076e4d12a03c3d10b3a1162a02c0610365500e8738148a74f0f5c9d350cb88fe432a3c7c6e50f1d5006214862508b54ffe38f93fd8dca1d429fdc46701ae19ea9fcc5f10afd4d76400880926b94fde2d2912aa22318fc24480ad2221441e1639107059d4fd640c883ea7e7134423253f186da04ac98653ef88ce063426893ed8a3e054a9f5c6110c8d4fa61db87fea7cf139423c519d876e14e48ce84aca7cb490c25553e381d64dd29f0d2050a954f7e38f8746a7bb45340a553db80860f3a9ecc4691083210439a53d781fe02ec08d93d5a4024de29e9c09301614da62419368a79f17dc9e753d1864e4d929e7c3270e214f3624685090aa54cc60859330a7970f5c05d93cb26f14c4698884aaa79720041fe520f87fe0ff4254920ea79310fc9e3c51d0e694f161618148a5734ae49bc53c381f605329e0c3f910024de29dfc10b0de20e1c17b537589fe1aac25f83b507fe4dd41fc53bd89a204829ddc46910464de29dcc52b08b54ede0d286f30b854ed601e807ea7671bc41c38758a76302cc0b75233a466479a9d7c71b27414e76099872527394eb63668710a757015c03f53a981fe4e9e05d886ea74b0e149d1c72b0ea54d26099872b26914e863a9875106ba193c0ac818d273f20643ce408780be021a9cec7450e8614c42cd86150c8d4e6e22880b0a733141407d9174a72f134c380539589ca1c5a9c9c5c5082d4e4631f91a925aa14ac22c845500860f429c7c6ed05561aa29c6c09501614e2e2819252a713140c2a8465d885619742385387868a14c29c2d36122d64a9a9c1c03900fd4e060a985210e694dfe01b8456a6fb15b436e533587fe20864108468820f041c99a5363815a4d8a9bdc09d1b5d4de63cd881710dd4dde9b0916b21694dd626893738df604829b8d23b0ea14dbe01b80b1002201fa9b6c6250cf14ade35592b688df186c237842ea54f0c2c953536b82160e1c37882faa6d30f7c23953678a0a494a752c653017a3a929b2c6e50e2d4d8e2148456a6c304041858120a6bf0f5c232535d8d6649662e49258a6b7166c3225359876a11a29abc4270a6121ee086887aa6ab4d3440f53538a1615429a8d12b0b3a16843a3534f819e20e42a545dba172176c234534d819e054a9a5c80d10494d263a8846b0a614d1e059818ca68b12b42ec883b0a954d0e40d886aa68303ec36e5339a6721d6299fc1171afd4cf60828022a67718a433c53398c9e119a99bc5c50e294cd615480e8a66716841e75331870e05a2997c76d0e094cb6059932b87ae119a91fc4f50d6614ec25591970bb2134c91f53298dc213d424d86b30a7642d443a8877105617641f88468a64f107c23253258a3e1192991c5330d664c862a585db09554c7e30d8668a63b12fc88c82ce866f0cdc3ee531b8e3e1d52989c765105d4c468ca811aa23b068c88e5289a6261bf23c1c80925124c441da86ab097d1d6e3ad8782a6331acc85a531782424bc690092f0a62b45f42585313899e0fda988c5c90e0d4bc641e84b0a5df054c950c0cf107212c2944c801101217241fb84cf0e0947e638f87508dab1b543a851cd8572077417c517b854e0bca8afc4e50e29452602383cea20b189422c51018322063c89550f58dd21c52874c3df0821225618392ee911700e401e84b8910b0434441c05d09d50f261e491de90f7041c0114879860e45ea367c5dd23991afe35f86ce90df150497848698c224412430c53f23f11e5e29f879684170954105485f813244023b6c4ff0ed90d260c3834890bb13c4950485b89f646e242cc5332335213602090e89093062487a484389064a223f5c18522bd15360c3915e8383))) (q (ReplayFast.packedGroup 6 0x1c7c3aa86111eea3d5c14d930b26123ddc1a38f731f0341d47f7821f1f013dce16c958514de24244858b4b25ae172c5a44f57a4561bbc38f875526163d5c91c86111fb20e8c1918f752106418c808822b1ee5420e33f91669fb33d5c91c871f0eaa184414d922b0dde138498586831eee3f64ab48f6b0c8e562419183a50cd2109429890830bfa43640aec15d2b153f66a58859f1fb1562e04d80c6ab1355e40c98fd99fb23dcc10f9062a8eb061c30e9589042548e638f87449eaf1c7c3a2922b0dde1c7c3aa8f570d061844334829b09b60a4c19195470c8e5604915871f0eaa3d5c341861105360a4c19183a51eee0d1c135930b247251d2aa3c1910dae0b22a3ac6ef0c2219a4312829b0c9e1bac36f84e109b61c7c984915724a61aac36b86471ed610942988125027e04c416380c703064364a1994f328ea5644aa3958b257a14cc44e82d52b1956464dc85c9130d551eaa5879ca8eb26dc45d89af129251d44804f77aa8e3fda470c5c5002e003c1d788e09ed7005400b923a9eaf48ac1d183230e3e3d5c3aa86111ed63dd62cf956903253dae80a8f770456419a7abc74905823d5cac88f7504663daaac8c22b045e41927abcf57202608e480151a78b3e064a470c8df11c217248d388d29f330ccc19c8f98ab1f0ccc7ee558da9c622f2ac5c917127a4fc44585589803a48eaac3c28f06460e8aac2c339065e3f5aac1c7811089560623e8550aaff396cabec2211fad55ee30886470d063fdc9c683eeaaf352c42ff55779c0a087c70155759eda39541169006aae7081c7eb557184763d2aab7c909121646f2ab6c3391e0155ae1038f009fef18741074fa783923cea7b2c94d12423ef44814f539f4e3d4c7fb82171ec93d4e10e82231ea53e9e7df8fa7045e3d1aab4c00d001e48eaa02c5bd2809559e2818554aacb10440fb8412aa6b05c4a9a556389f2152a36ac6d50e8955860c6955f8a26152aaaec7550eae1bbc8f5555b8a6a152aaacc0c50186008aaabc4fb00e612c49019360aaab0eb42d583dd2aa7215c2ea55518ade15d4334554f8ac619a298ac1b30dde16f43ac475b86ba193c8684423804e4af40ac851b0252049c02684d501e20eb43ad40918846024295bc80924024ada910c4f9262a48828bac50523ca45d435580eb246555360be818105c1552e4338678aa9353c441d5547868e0d2c09e8210aa8b14dc2a545198f3a20643cd85430a310ffe28085c900e6048494383fe8a3302ec1eb84d50a321192aa1d20107ae550605d9378aa7f140408e553d8a0251daa66c13302954ade28090b5256e0472919c6e129994766370850127e204ac3cd91d9101203ac919553b885a008aa9cc50522e954de01f8043097154d6096814a8dab1c7c96b86d4aa6748ec3ab4105a16e041409684dd021205ac0a384b90126010c01155318e3a1ce2a97c093019554b624186630d3554ae39a80ab2825108628c841f084220ac417805107b954a621f84410842157c1de51918e564642a93c17b0baa20cc3d355258a561152a91c13902d5548626e84e7082d547ea30930caa3b1d8c15253218a664c82a8dc1712a294f8629984ef27c154660ca82e2aa2f1c0417a873c820b041485b5515825a052285ec6112179544e2368494aa23107c0c6541da83a1e6aa87c52b0ea94cf6084933caa1b0dfc3a952438d66490aa85c5c91e615426314871d0e75541e0358412aa0b0edc7935243a48611a2a52d4a502b550a629c83b728511fee3fd8890a3b3040c8ec930ca7af0f5c9eb55038dc25342a80c36b040e3f72a7fc7290eb153f610683eea9f718c439d4fbd86d6081c7de43ef87de53f4a7d8fab046e389aa7ec217045a08ac71654fb843e088471e43ef87de3d5470b82251e890fbe1f78e1504623d2aa7cc217045e08ac7e94829843e088c80543ef8436086470e411f89360fbc40f88290bb220ac3b88877023e0fcc38144c181fe476495e44af808e44aa1f8c07325d90fbe24d84c1095e0fc408f878b0ee220ac44083ee87e30fc41fa882b10ea1c0a9ebc07327ad53de29c84aa8803102c20084ea8b6b16dc2da84eaa9eb14cc25554f389ea140427d8c60a9e31fe421f54b18b2a52c2a77c21f04563ee2a76c63f016153ae90290aea9d3040408e54e78a724f92a72c3b70959538e380917d0a95538635993e4a9bf02ac72c54dd8a022024900870509a60472a6dc34b21e60d1aa6cc0090421535e1db9426a9ab12142ab54d381763a62a68c4f3299f1acc29d93e4a99b040492e54cb8916155a739c5090aa937be6f78d5901b239caa2fc133289d0f1ea2f854a81f30f1c07c9176a9930edc73154c78c7e432aa62c31f0dd246b2a61c5dd0e2153061898071023152fe31f8454a97b1acc38054bb8a1a17d420853038dca1d4c9818756a973002403f54b781763a4a909c31f24251fd632787548d7b142c35e40058fea0012a5ac4350fb952ce04e8022a963164c3a454af86fe4c2aa56c27d01bd52ae314843e8abf157c3f654a98c2e44e2a53c68f0aa14f0605d83d7278152969cf8466a9471b341d194990e914a2e189928aa9431aac40490b4a93f025c108549d88fe11d2a4dc05b25c952663468710a5b34b643a854978a6a216aa4ad2d7237d524e8ab871f0e8a166c099837921a20d349158611030e138491d9491876614c2a47c5a30db9) (q (ReplayFast.packedGroup 6 0x2432b02c36106be239ab01c6cd0e91580627d84f5135957feafd89a10c5a270aafec0a7029d57ee318862b133557e60998379289d42862fe81cb214157de31486b3215557d68d08734a5830ebc1d992c0abe7140c8ef55f18d66429aac8c4f109fa26c27ccc6b310813d6e849901d0cde42527a0c1e70325364e0638478839b14bc3a241cbab2226da0dbc1cd1eb606dc7a081cb1b253e3e7cc8f8eabdf0a3c2fb8200abdb01c497655eb864657a614783a88317062c7bb82391ee9579e19f8530abcb1c943a255e387661284af0c1330e4a14c2a5fc3af076652faaefc71f2bbb0ecc250812d0a61552629a841f2a9242e2406c80d107d576e1d983b123e53e46007801700f93d6e0e68db31eb606ec7c854bb875e0ec4a5d55d983d24852aebc1e92b41575628384b8a8c351840aa55d384e63ed2ae8c0970425573e188953eab9b0bcc0d181a50276572e877834aab933d8c32186130ea1210629d8841095543a624190e8896b12d41e853f98bca4fe2ae3c5b30c3215fa39ec2852b891cde39b85150e7957163158678a64713e499155c386da0c2c8ec55c1a5420562adfc0bb02b156f628a8521241556ee00395b9802202c21e9c0430b3a0f4a482c905120e15faadbc1e9032556d6106820f00125692ad9c0bd148956c60c48187069d56be04b8122ab5b1aa42bf425b82fa096a896c0e3004e1a7c89655ab90c20e52ad4c187042615d401155a78082469aad2c5630325568e04b820cab431664acfc041032556762dc81acab371a7c152559982564af2acbc59903de565601d8192ab2720c4428558d8ad6191aac4c2c10e85561602d81b0aaff016c03e52c381fe4b0aabdc5bd035955e603081aa964702ec591557181762be2aa3c05b035d538e02d81aaa2cf16e40d74337a29e459a19ac335066d51d634f86b6a853013c85e541183c2016c2de81aea52f19c48cdc5a90ba9459e0298263217b16bc0ce508381762ba2808c09d21913f6685684b10a26130c2324fbd817629da7ddc5d51f4f20cc3d842dd8b7a213a16dc2dd09a60b6a7d1c61722a13e4e20391189ee702ec95081569ecb194c0c64f638c22190a7b0c5070d96477a2cbc66107ca11c2061c0c321c910262048597007a0f427a9c4f128513d1e2c9859b0e1d3cf627b95449e1713dc2584ee380c24c5276ac4fd0b925042714ce3d1eaa08ec8054e198be21c52150c69f0541230e30b859f0c8d07062e585c91551057638f87450382230c94b922b00421bac9849493056236344619297076648ac270871f0a62003c2ba801d0ace05743aa86832b0e08441d38193028238626c6c5750ace191a470c71f244d070646192970aea0074108871f2352230c94b922b0e8618940ae87550c9e136c985930903820aec1608347074646941358f6511c236044a4891f1f7a2402470c91b128a3ef447e41c18e3e46a44619297076648ac27085310e86005c0ae86ef09ca136c98593091b1a05041d283a703820adc19195791c5223847854d8d91864a5c915802102ba1bac9848d8d1c31360627c8d810961363e433883e9b1b524c1584d81aa9620fa461c187030606240ae922b0dde1c7c3aa930b1186360484195790d0e3d4a6c0c1870312060c0ae8e19001a006c6c080b09187230cac385770ad21c7c6c686470e8936364618187030606240ae8e191b031c7c3a2922b09c2453419181410749230e0ae818703120d1c0c18185118636047a38f611ec63cf41298f7311d1230e0c38189068e4c2446388cb118606240ae903a91870dac4614d81801a06140c4801500fa363a0eac59d0b421d220e6cd8d039a070c0ea8d809b1b3b8c0e881bd1b19392e7258ed5201d3b8e7d38d829dab3d7c11b8e489c97392c7b8822d1cb5392e11582311c451a7633184910d3936ee32087449b1f36ec0e881bd1b1d36ee7c981bb1b7538a676a8ee3037a3c2a70cce191c963eec11b8e289c97087c1108e4a9c333d1c7b082251c313e7e7cf8f511c7208dc7eb4f9f9f3e089410f8e229f3f55fc7b84f999f323db41108e549f33089410f8e1e9f1f3f3c71982371e993e261678f8781ce0ac27bbcf771f0e38b41118e1c9f0f08a4ab84f779cb23dbc1108fd29eeb3dd411282371e9d3dd671b821f1c413dce7b183311e8d3cee114906e9277167c3a4415da4564c2449d8f7302ba1c7c3aa829b247218447bb415d85360d1c985871f0eaa48ac37792391276420c3088f751f0e05747cc88cd129a23ac1368f890d063e147c7821f1e753e267c489489f33455c14d834726161c7c3aa922b0dde48e449d90830c223dd47c3815d09c21b5cab4923b1196252cabd91a91f12251a49dcf870e3e1d5491c861102ba489c14d922b0dde1bac36f84db26164c2419195872a8e191c7bb8f6b068e4c5433487432b023f643558f992866060c4a0893b058e14cc075919a9f3324f44a6894509e614cca7182d31f3d3e1e38f8755247218440ae922b26120cb47cc8f6b28ea4c547c34f998ace15a494b4f898b963e8a7c3cf991f120cbc7c34f738dde06b20aec71f02ba1d127abc909121648ea0aed22b0dde138438f8755261618447ab94b10cfe17f48418f6b0c8e0c8c1d28669084a43640ae85309eaf1c7c3aa86111eae0b6414d922b0dde1bac9848f730646561caa38f77068e191cac28fd99212242c85e4f73a456) (ReplayFast.packedGroup 6 0x4f94a328c6ca46748cca8d93e12d5b03ac27c96ab86165aa608094eaa7c346dc07d8b80a46748cc35986ab2a3603acb54830b02024f82b54d1b72d4f455c5c65619825a586485b5233ad4e48cab0cc16b01265862919d1b702e204b40a480eb01f62e041859232ad4f13e429a951b01d612ac2ec883b2ab55a9648e891f00455a8e067947315fd5a76059847891bb23746028a1f2d462d648578839019e5a72b51c8dd143e3014857883d240220e406784f906164fc49468b9b01d605e491e56a18a0a4adab4fd36707a61052b4ed24f17365a6eacc836f15fd59c626d93a2ac7f21fc8ee955aa9ff0edc8455285a50a2112219d1a10bb214f427986b308d210cc38345db876e176a903d47315dd237646e920713fa293cb3885010a7a152c41d91a1249e283c38e83170a7a1cc4218963f149203ecb4686ab29fd58fe8d0853d0e621acca7fd63f0e69481e52796710a7a10c4080830b0a021bd42a59487107a292440480fb216a4a9c95b86ab0a0a5a34191860691bb2374b3894ff240d5a663ac852b2d2f11d423c83df093153fe927969717993d8e7b194ff0c855a5e1be873108621924318835720ca0dbc5985207a40e59c2b4ac0eb01f6534462f5207970a0c2c37080ff0a025a549038bcd27e20db43cd880924021f2c38092a726c20b7c17186ab05360724165832315895a5607580fb247e317a903cb8502660de4395834b05360c2c37080ff166251cc1b89206ad27127c1a456918e5644241a6568f80e64dd2b44c0731555237646e967109f214f42a588391076033c2ec968901d6495407d924f178e56641b78b2aad135a2421883172d1a1aacb43568dad1e479ab44c53d2d0a493c5e3885b1655516618b8375054e0e8c1799459058d5a1e29e84f91583152c46fd52b107510ce219873491bb59c429e84f90a9620f490088dd01d603ec9918b8106164a3246ec53d09f2152c41e9201101220ec3fc8839019e5a1c17f83232d1a1b849f887010d6622545608a8d11ba237cb44568d94fa03fc94556878a7a5a1c27c854b107a202421880ff2d1a0c2c85a92b70d565a3e282931cad1b13e42a5883b0ff2247c48e96892d172d2442d8adcad13127c21881330e560de4a2f814d069a14c415780a7012e1074310842f21660ed425f84b90db6136ca19941aad0f14f427c854b1072033cb428b8128e62caab42c53d09f2152c41d96838d6654ae8d087f90a7a18c4a955671ace2295c63690af1072033c3e49683171a493c5ea959906de2ce2b41c0ff0dc20c2c9f88bd506f2517c14d82df06e22ce2b40d119097d59fe098814aacef060c1635671ace2293c29a9677261227f2b3bc5010a9659dc41e5671a612524cb38544181fe03ac08b9440acfb1404090870500d61714100567b840e0ceab38d671179a2e14b3cd3f10f3659dea509156ace342bc8ab815d0d560d74b38567581f61b6498e567383220b3ab38c839107a033c4049599216a2d22b37d28d2cdb480c856540d85ea1bfa81ad40d206a0f32b35c12b06aa478ab34c35522f1599e05580dca687194cb3193430cf15996329966326864ceab31c6532a2159869378392acbf001c00480c6acbb1aac359961f15d5596e05c83692492056295dc7e30fca20244338701257619e2b2cc41f0176054cb2bd39f08c959561ca928105bd594e1aa950924de0e5ab28c36701fe0c449bb90b510ea220406787e92ca145fe07f83110f9a1f248b4917f0fbe45ccb28c15901ae0e52b27c35322f1593609583632495504e28a9412a9e3107c05d815301ba145ca7887788e6f18a439b564b86c603fcacc90c322e55926316863117a9591e281960aac8314041888704a1af18b486990d7083a193c21f96412c694b0e28092c2ac8b02ac31684412c8719f4b20c80f10d558fe318862d14ad58f617a8734ac7717842f691eaa0733d744148fb4a063411c7e38333206140d607b814e9d133a5c740821f1d113efe7df8fdb20720ccc8324fbfa06a3f4c1978fbea06b0ce41989034ac733f1c37d8ff0ac6f0ec425084eaac6b18b433c50558312061417c4ec3a0c23b0c2549054ac670f8c034503d9fd640f41999070904304bc0c482b10af2439a383c49b0a721fda1fbc82107ed1bfe37f84c50e0d46762e4919ca84b04aca124f9989e63e62b18c2cf058e1a8c158562f8162051ab16c89b113a008ab15c8bf1182008a8b2c14901e645940a556298266589e07d8148ac4b1aac3a156238a1212042a956218a7a0edc921561f8a06587607d91e6ac3714e4a725619821203940114f578de23d5aa84c53d2a114a2e280928aa6ef14049bb54478a02511a9c2c50127094676278919ca3c70da48f1420b82fe082a381c5010e0557be19495eea947185c3234829842e20a2a4dc325294551ce0819472a54f140495353618a024d823b4c3ad0ed11dce1d6877287bb0eb41ee44b58b4212d2216c1e12935030e21680c2ac2f02741065185862e4612a9dc50b251d498e1c09262a68b13bc2999344a3df140c25c417582ea47ba35ec6bd231d11de23b847507ce54eab0ac549107e584e433867cab9b0a9c0c8818f2b99584637786eb23d646f43aa446f893e027e298809f08dd583e16782c70d461b72381c6e106161c0a406c441101a42e2a56c073295958361d7960b81f612e2b04c3552a11581eb0288ed06d6)))) (q (q (ReplayFast.packedGroup 6 0x4f843a28b7925ae132e05d93a0878b0f1c46e8431078a132c35586b31ba62dfc18b96b32aa5132e83084cb062e554e1be86f12d7e1d5c8268ff70d0654b67e4822720bd132e29e80ff0a02150c5a3812b0e3a4f84a96832314f64a2c3c587710fba22042658700aa5b2d1c09580ff0a86340c29187a10ee24a2c43c53e1883a107c4218b78a0c303fc28084312d6641841918a7b25161dc444087010dbe4642830c919123625a41bc9191139e4184343868909b61394b0885a108210f161e388dd05fe0c4c1e286ab0d66374c1658b7f054e51721e2c31305fe0f1c46e93e1078a51761be86f12d7e522c3ab8a6915161a0c1b7863121090f1618982ff0a7a150c48d891914f62d1c43c828f02561c743cc91a108661cd45bf86251ba645dc1e286c72add4f8618982ff078e237421896b314f625b6147896890f34f8453d44b78b5601441ee9552878f12dc46e83c710f242bc41e8809216a1aac95385c524020c2c37084f926c25b1caab8071139921e6857883d101242d4355915709f21b8418592a70b8a5b1c0819201024220e406793f10f9214fca2e849b0d6625b426a837928be0fcc14d8879155d5176857883d101242d4355830b020613e49008121251a1b8441c87c92a9a033c9f8853f08465aec1b891e709b64644aab8ae4878f12dc46e96c9078d4dc6421952d0a5610ac2f59370939f0de486843c782020c2c27c8535078e58fc95390b50b8a1aac6e989cf0e861d242978625029a029c1e9854b107620f43fc920126c254fc03584150906110421f84a9083e28fa4e7c10106161b8427c8535215e5174b6389d6878f13e429a83c702020c2c37084f90a6a1aac3598dd3215e51744e7828f064617e4a1d56c9a15e20f440492a7216a1aac6e984f90dc20c2c2e286ab2d8e20f49008839019e4fc43e481030a7e10c4b5d849b0d6620ac1ea96c922ae5b2e9458a90ad934d84035830b0dc247ecb6456c7851e5b1ab64c5c502060de4a2f90d123220a6c26d82df05c221e420c841706e206545368689220207f2b5dc4f9061620f4900928d26c21b8408188390f92553406793f10f8614fc211835d06e25aec57556c7864650eab5dd0d10c9e198c9f68b1eaceb02f4753563986de5662919c073185523960398b6a91bf01cc59f46d58e3e1b5225bc8dd11ca237c9198431096e0c5c98e96750d561b6c36384312d665aecb6288bf118258e2b62c71d2d870d5c8c556c1862e5afe1be83a2ad77227c450963986fa5afa25bc4f90a6a10c44f980730a9620ec41e84b7100248044e49375064659d4a958a008fab5ae41ab82070fa9237e91991771ba61b1c36d93670a0a5834b1c86ab1402237c857556fa37a1a64202869491cb2374919956f2d762392b5fc6f1237a1d5a472d6bf09f214d42a5883d240220e4067843111c95ae638e96b88d3b1a7434a48e589f2227407f928b2d824c74a4586db0d8e231c464889d2c222392b60c2ff064604840398a72ad7f127c21881332d7b0de439590d12d2214c432d8663085d55be91985051ba645dcb0686db0d8e58e4ab74107825e041ab1cc31706fa5af2ab7d23322ee374c36386db0a0a583424f853509f2152c41e88091072033c35596392d7e0bfc38086df11cb22743ab956f237a56641b788e4ad7f2274b5ed48b1b6e0b1c0c491bd2c221d5ab1cc13306f21caca36496d975a01cc4b65233ad7648ca7f6d6391fd91f563ea833aad770c5c21896b32d515ae61ab94faad530df437896a8ad670c5c1ba96b2ad6f02e4b5ac27101b95ace09982a7068e0b1c0a696b1812e5a1ab57c31706fa1bc492796a987461d5c7fb86830d125a168388feb044e427296dc6630e3e4b6c3a852338a6a13e42a5883d240220e4067923313f203fc9458a7906464f82a7bc631015610fa9f0c28f291625a444e5233ad0a4f8429a84f90a9620f49008839019e226c07f928b113a0574a388323150122761ae95992465226e44d889d140252568ab871f25aa1b14a4a8744a8e30574a458a80a7c35a1429a84f90a9620e43e180cf27c14f9615d9036a7c30de4a4990d11402193c33180ff27da2df2919c9ef159e347607f947092d30de41d148dd91ba48cc602896917c23474aab8b589a3b2f84039896d17fe03ec29a8be1096e2a7418c84f90a9620f49008801107610c4039896d17fe4dd4a959675181925b627c85350a9620f490088010bb60edc90783f90df61344976496991ba48cc60284f91a3a2d64185896901d65aa24b4c10106161b841f684f90a6a14fc4b4896d025a152c41c883b107a5aa43fc880925da4a9c85a85850d56374c5ff849b0d5e12a441585ab0842053405390b29a3b23749198c050a6a13e42a5883b0bb204b49f080eb01f62ffc92a94f7181a1aac9318b9b021610c41c3816f0de21c7c3ac87472a26027c87f8cd199a234741988d0ca7c323749198c0509f24f845ff8dd326ce1aac5608c0ca7c323740859233180a13e429a812d08624f84606814d014e152c4228781070e05bc059809301b601c454e831927ca1aacb4ac2cf2d0f010405853e580d6301427c854b107a202441d85d910b211a41da81170e021bfc36f85c5082a1c7ca898758a7c3237491986b32d0e3012560c535158148ce91993e118be03ec4da89b702e20dfc08253e1a36e2e14370830b0a0214e4a8d80eb2d2a) (q (ReplayFast.packedGroup 6 0x1cc40a4812f247a583c163856505620df4759c177074935f639884310dea02c402080372c1e441c16381ff0aca0ac417683a492833acc08b8d7c8f6705dc1d440ef838222cc398838b02a210c41e2862901de1eccb66864921551ece077838b02a20f1431481c111661cc421887b3059e1924855905f0d661bec851831303d22afa3d9d01504170a1481540efad7a0e2c0a883c50c520704459873108621bd468380ef06460e6c18b82b720f24214a2f93e081df1bd40e08731086222cc68386ab2d7a0e2c0a883c50c5214f4767907928d20e74077813321a21caca2f834d05763e0c11b85c11cdd03be37a84310e62341c314907920be1aac4a083570b02168c5e2942d1f060c4c185811701de1bc40bd8a8b1bd642743ab87a303c212542368ff70f521ecc7d28eab04163fcaa34d05f074651a4b5994c0ad9b0c8c3598abf062e172c038938516fd5af61c58151078a18a4459873108625092b56c3571e395aae103823ead53087c77d563d8b42010c8954d079a0e54620e0c1c12aa705dcab354e781fe50f248cc53d08824a6439a41c191660e2c0a88431078a18a448c901520f2070491e839f205651641158f8283830e2c0a883c50c5210c44598919202a41e437a8f350736421418b832327c2374c0e0860521454f8635582b727c240faa2cc2c12d0124661c58151078a18a424f88b308625a3435586db123240544a0813328b253041ce89cf0e56517c9d1861b0a6206241d9923aa983417c815830b04fa2b6a4a0c62920be41e429e843128d20d5c4a28941285a50e6378909d28721d5c3338494a8e31bc43ab546986ba0df4a16871d0e6a517644380cf2b3150b61858b4691371c7444d942ca84b192479a53e1865e2d1c545807126ed4bee098820ca58b212c04b853120c31ca410950158e621922757c59b0b3a12fa683c5650ae6190a681c72b2d225a4c1a64919871605441e2862911661cc4218891892db0c2c1898a7a92330524098814f0c9202c407c84991e5522de1858f1491670e2c0a8866b053a05dc2ab855509b6052429788b302ee0524098852f029e155426d8557247a10c405880410ea61d441cc90c90d0218c483c903904323fca459c3a90d121d4244ec12b10f1226e2a194248dab13cc27e8c24853b237414e83c50daa227427c80eb2d5603ac44d80fb116647ec355946910b227e2459ca01117e23045268375215e0a9c18b8859107a1aac90082c92b9a22ca45ac3e3083122cea6089d6913722cc984889a91674b14500489dad5a22cc075924f01f62272459c0eb01f64b1444ed32313f11b5644e80eb0a021b8418588b314a622e445a91570daa1aaca738a4691670c2c37080eb29a203ec523489d93f622749848a52913b27ec92780eb141a1c7407d8a470f9b18c47cc43c5853a03ac1e287cd020642bc18592032a7d1f3680a83c4878f430ca9f43c5853a23741e383c48c5f58f43804421812e02c21e3c4f901d642bc41e9201251a0bfc18983c70842493c1bc947088430f1c27c80eb215e20f4900928d06260bfc41d85d90a6a495492780fb12da29e21e3c4f901d642bc41e9201251a20e406783c72d5e227418982ff28e10f1e27c80eb215e20f4900928d06260bfc41d85d91072033c29a9255078e03ec5a28a7925f6522a1e3d0af09f203ac41e9201251a0bfcb5443c5853a237421883c502665af21e2c0ff078a246418b93e0878b03ec1e383c5168d0f1e18b83c6878b1c74095854315b62dfc1b783c4878f4184aa943c588661e64acc429d91ba0f1c1e296cf2d9a0a7219ac6b31d5d0a7645c88b5053a5254529429d941a5b4414e832313a2279c080830b0dc2065c17187cd22d24a2a14ec30b0dc214f428096d10e3a040445b88b308624134681967d28ba341c44690b50e6a21d443f862f0f9220ac8b482df05c616c414e8335024201cc21056d186d6279ab67c3c5078e405646e90152d9b04cc21896bda3221384b5e56819ba65a02b64d28b157d5b1e43a80cf28e554662cd86dca02b4054a8c8bd1128a2504a4a5519aa325aee1b6830b0a02040c37093f10f36202490087cb254e42d409082e30d5607248ab8ac6acfb0c2c37088090f9642d416f86ab05360b2aa8cc36d0616040c370828f06464fc43cd880924021f2ca8c967ca6e3198c9b8563f9fae3ee41158f50aadf1e6c900928aa0a30f9c23c5015aade0c2c08186e1202a0d7457694730f36202490087cb25160b8c5458195051e0c8cb3e501586162bb41b8827120a23c8c1cf9014aadf0c2cb1f83572add58fe1b6835720cd55be826931d87363c7a36ac6d522ad0f161e388dd08620f144fd96b306fa4c72a2ec6ab0d665a34523531d862e554ca45831313a14b1618b96a8a42f0df41d3487987ae59621e2c0ff078e23741e288792ade24665c4891912361c7c96d874516f24b5c265c41f099521e643c84312d660c5caa984312d66418618b831328b921e65b280ff0a0201cc83081210f22275443c832314f6173c90b92c490f303fc5b280730a024184090878b019e1dc4440879113aa4c7426783fd0b9e21e298ecb65086258843808b7f0d564c72830c53d05fe0c4c53d9061168e21e43cc91a12d71418614782ff12d10f161e388dd078a4184ab7c31708625acc9f0d553062e0c4c1be930929162b1a830cb8901fe246448d871f25b6) (ReplayFast.packedGroup 6 0x1a3c91c4e9b88620f2c147939d1d36518c5d4956b1619518e7938f01076e2f1c1038b2a90bb03fc44e826b02ee537ca318c67159601c4945879113aa1df442e8c352c46460c62d546382ee4f3404294a328c5537e44e817708620a3c6338e73186a40d4a8254c18d021d4244ec177086222742aa84db0aae455c38f86d70e8a1d44a5ac68127d5528e0388d7ea8c72abca2dc0731afd22763d9832302ee1bd47398085113a2b2c302945b186922760bb855509b646441918e73010a054421894d5113a40d4066946329462c4413b8f08a9470edc03b8ddea8c72cbc91980b904ee3582a2dc5cf00ee37a244ec0ff15222abc44e8abca88f01c4409c0851afd0f2e0ea83ca8417082c19182ff071605441e2850101de511c4098a7782661c9453b839b28c647eaa23c20b06460bfc280838b02a20f14077881328b6528c8ab815d0d560b0c1cd9447029221d406781252579528e54593092d7629ea409c0ff158e2cd414580710172048440980de94ef04cc91e94cd056a29daa2dc35d02b950b62cd94a298c718b433e420b98c6082ca2d949306164c240ae871f0e8a50b456d839d0a9a55aaa2dcc6304163c5c87fc39d02b93a6ead1967f0691318e105949304160e2c0a883c52612455c38f86ab0e8a318c05c827d1d1e400487f942d040e3ee2631cadb157e2bb245bc2070c5a574a105c0ef03f20e2c0a883c518c614e474d820b04d619ac218864928b618b445b80ab0a3e1becb21843ea8b709ac07f866b0862192431688b70df619f443180cf166a02e40a9420b8716054410583c49f133e24164420b8cd610c4324862d04153a6e077838b02a20f1433584311d36192445b830b249e2e2274dc0ef071605441e2850101fe19ac2188bd1289a2afc5638b8906fa1bc488e8649166a18b405580b906de3a6c72e94398126031aa0cc4bf1ba63abca0c542586920d32a10c0fb1ba54cbe35592e381f65a320fcd55303f149560d581ad00ca16fa80ac50323ce4ccc8f74f3381f6053a681c1430a612f1631682850156391a0fcc0fb03f129de392834f2b5e1d12220c3331f9107e624f81f902660de468141f981de07e418b832311c22f44b5d8b88887b10f4289844083f30e2c0a883c501de10c453b81f8957f42d4a1093f083f310c40fc89bb137a5a3436d866b0c5a22dc1858b8906fa50e253bc1f912db19ac32448b78c5a417a127c5c9212d07e636c968c8383080c0fc85b9217d03be077824f03810e861bc96710aa9093e127896d0c5205dc79a41c194ee070435980ef049e18a455f8bc5038229dc35986ab01de093c314866b0e6210c432483a1028a02ac73743a186460e8445b8b7e957f2afc2e580ff2d921e441459612978b29dc0e086b3178a03bc127862908624054799814506ae537a799c43101de093c0e086b314ee40545e286292d5907060778a771e6607028b6c2b5069d40c60bb8f389e6705dc1278629206225b479950158cd6405282ec4f324a940c6127866b0e6210c437a8d072d660af416295f90c5241e47c1820f043e3fca0e0c0ef038229dc127862920ba40c4855505d828a18a4335873108621bd468382c520f239bc11b8f82838303bc127862903823ccc818c0ef12db093c335843120291f3609987198e560d320e0c7cd14ee03bc12786290cd61cc421886f51a0e4b8cb5982bd058607041be837912da41741079030838314f4077824f0c521f3437a84310e6229dc3358d0725c60b0c15e96b30e3203ac2a1945f20ba04ac38e8fbf1f321cd4ae88abf110e0c4c0e0505d9516172c189905c8f9b03bc12786290cd61cc421887cd14ee0c8c077824f0c5219ac075873108621bd468396b3057a0b14997837d06f245b482f532fa8be083c78e96a91db945b6a16830b0e3a3e645bf4a7781f603ba3e6c6491e650a7627e9258849f03ac398838b02a21bd414e817701f61f3417f832322da140453b86b3049e0c5c5c086e11ce64cbc61353e98c2e084a997c5cf00ee4cba8b6c38b02a20a740bb93cd01f61f34191808514ee1acc6bf8aa780e601c45534a778716054414e817714ee3ce23e6c0fb0716054414e817701d61cc4218916d0c920e941be83790f990e861ba83a1054e516a8b6ca770716054414e81770aae0ea4347869122da4fa437d90750e66428a9f4c631215529de1c58151053a05dc075873108621bd407d82c3074a0df41bc8a771a0e1f368b6830b0f9a1c745a44a7782ee0e941be855509da136c2ab83a91ce614f4a6a8689051e1a3c3a8916d0a5e052c053830b062629cc53c8a7700e64fa292ec4db09ba0bda3e6c7cd170145b6318905ea0a70f8c03c841699fb03fc92e48b3817611920e0d05319fa52d472740ef886222cc07781c10c5205dc3989424a20f015c03e41c181de05dc91e88b30dea0704191814f029214bc18b85570aaa39cc26d86050ea61d441cc81310e6210c43249687220d35f61be916c838307040778177029204c40a784312d2925064a08f14838303bc0bb923d038222cc39884310dea341c0a4852f026235f4191831705824b8ca6086291e695af60bb83a6ad67158c2b986dca9830c8c0bb85570aaa39cc26d8751220e51a61cc8752a20f10c4864957b0926021423681b714d602e43188e889afb03bc0bb81c1029204c4097814f247a35f488393e18b46567a883c1770dea))) (q (ReplayFast.packedGroup 6 0x18123c6d0d7062259a407f878d2cfe597492052c98dc20d9c3e092958fc60e52920c31101fe59fc24096692ca2140421886f515de2b3c314944d11360c6452e50db86d209ec1ca924b0fc21484afa478da1ae0c44b3480ff2cfe2b9429e831100e645cc3c687910bb2219c86d86b3178e18a414685c90cf9436e280916b24822f1a86bc3112cd214f407f92310ede341c3598ba51776416603980bb07ae4f548b94d07862203fcb3f850115d22b9457580bb076e0f5c9dd48df87ae11a44119540878f0c44b3480ff2c3e591c28186ab0db61b1cb3f83c721b6237c3148b43902a2ba246fd61f2c8e1b6c36383c72462209a1e3c6ab2ca20c441d784312666001c004800d007a0f1c18880ff2cfe59a4577916b15c90f1e07f966902a21dbc06483c71686237c432c0bb1ad90f1e8de86f10eae0d741e34827862259a407f83fbacfe2bba132c36915dd070607f8827173e04ac0e08c0307f62f949188c0d10ca099248cc0ab0c5a10fa432cb9f01fe07040958c0307f62f949188c0d0a72219244dd0591a0e415a432c0ab050a435c0598153159203721fdc53901fe21e41db8bfb0ede30342e49294838303fc095961f2c8e140c0e0923121b63034132cbfb0176054c3ce88192cc62c0a0e0c6ab157e2d741da850301fe04ac21886f517ca446499983fb007a2a8418c807310f22fec3b78c0d03823b54135879b0ef62194b3880df2b320994581482781fe2464413923111362e5c5cd92c929e22e529aacf9920ba14849aa54f18c5202acb4182850f3253c2964c919104e226c5cb9231173614f40559683050a435c3bc80b301b9226e918853d01fe04ac38e84c92592126c359820b0f3256640a9836f01662be429e90d3083a226c3148afea5934b243cc951da3421f52413c53d01fe14044138b9717221acc03983b708d24cd440f85c9019e1f0c5cd93a70ede2e52964d51d2b314b0e09092c325921e423b7c663090a53543b78550904f1f5444380cf2b320dbc41386b315f55ae614280e0904f1f5444380cf2b320dbc44888270a7a1404b5c56c997ba2ffc14ec07305395ae657d8469076e2bd248cd61f2c8e1b6c48c5613a8661d42264c54309913ab605d86531d5924663558503123202acb09923121b62e6c5ca8285017654ac3bc80dc92331c7431883b50d5602ac48c56878de21d42264c41f017659640a984c90fee1e62b09c50308624ccc9ed8b91111601cc6ab534d876a1aacaf948158a7a03fc28080bb102a133c31787010a424d3443a48158176107c29e965908ca1484afa8814a2d7140403985c9024245ac37f560f81fe2e445ca807301760f5c95c551d86de2bea8b6cbf70b922f6a884c2171ee12596884834892871b841828700927f164c2fe47d58a7a5ae23e0c311101248043e592a7216a573c8b982df05c61a7c07187c084130d8cb094051ac1e1f54104831101de0544218805102661c940bc923d299a03dc9c6842122da32c23b0c28304de2cc2357c74508474b5c4b24051ad0e0c4407f85010a865b1c5768b47128624fc13786e124960e54b56851b024e04a43ef87e32b9e45cc26a80cf0f922024013805108460b7c85a87610d5e5472b63c3112c9d583e9278209062203fcb2795528f830a943e0825a911303ec4b047d584120c4407f80ef02a21f5444481792c52583cb4a8adb16525aee3599650ad2b0c44b44c0ff2cfd583eb3f8b34aba70b3c2cd960ea3ef0a6c8fb4f118d661ce21e3c53d06b20f1a444c2090faa5a1c18880ff25b245e41c8888917a21f8428b96888fab493c104831101fe03bc78887d52aa759fc5764f1182a205e418c8f1125b30d64b278bd0a3fb1f8429091fc8fab03fcb34964d166a09d456343c787225a54444420981de08241858b57249e03bc57e83c704120c2c5ab896712c62e64aa986f112ca2374acc879d0efa02e413e9666878f03bc104830b0faa2d5a104c20901fe03bc0a88afd249e2d5c0bc923d28e603ac1e34209841203bc5cc92d92cf22d5a96cc0ef0a020824ae98b9901fe0544acc879b24020474075896312ce1bc44b288dd15fa2e6410382730c5a05e414a814f1dd6085478352d58a5a05324b2c71f25aa4b643a1420981de30243ea8b5704122e640a88afd12ca2ff435996c7216925960bc962892c31b6c8f342098dc214f4077896512c203fc280812b0e3a0db41ab86312d72545c443888d0d561acc35886ad019e1f243e8880917fa056c171833b254e03ec2d682091ba61dac5ef87b10b9e369a3ead24f01de30240778b990256554c57e871d0a7a1f52b56c3670f16480406787c90fc60564171824907295a563f096898a4218c48fe568786d20d9c56d47658eca1ebab3fc2792cb559c62e4867aacc702fcb315645817e056c9cf9662ac8704c4298561386ce2d1aae9c0ef2aa555ae297814caaa7554c1b4836315d9554e5cc836f15f954161889668a9bf06cc1f285bd08f1528e2b485710bf921762b3856f0bf910ce0f393e08417150c095871d086507e602b80c681df03bc0fc885d04154fde2e483b7252b0a14b22485d90ba4a5433581770aaa142421885570926136c218866b22ae1c7c3a287510b361994323529590ba05dc33584310c9218b479a4e9b80924fda44ec5c92529217644e817710ba155426b85091d360214a6f94a32d1235faa6fc55728c7) (q (ReplayFast.packedGroup 6 0x1ffc48c4f57acae0562412c469104a17644ea887725111bfe2e586fe9e5f43f43804d078c4210ba67ec28d072d1fde13c83050206596a266c0bb083e14f42a1812b06c61c740ab84c90f3213343fb4b2b8fd22a5e140839291bf172479745118c9e506a265c3b52c8d108e20f942a854b04cc21141c188620704152923111be0a942658511051a48c42188649052a18b4815451189960c4407f967f054a48c41f681c1065a493c2888adc92d7171495342a589960c440e080ff054a493c8fd86ab2cfe59444b5916b15a525ae8fd86ab2ca20c4407f967f0e5604ccad895e3249e1abc56e48dfa3f61cac3a2859b0c8e4e7430883c789c21d42152c4cb06220704099832d01fe10c4211924f054a59fc14690d715a60f1c56c42a58382493c218813308461cac2658311065a03fcb3f88df0ede0a945888b2715c202ec1eb86e106ce1f049bc42a5862203fcb3f850112d61b841b396510f820a94359879b102e4e9c58f496b95a62b5c56c841f0176588436f93a091bf0c4407f967f0a022c345958add16721b84b10489d8a06479a40acd1519d208cc69e48118a120f7c24084128f8b0f4c0a64511aca20a9618880ff2cfe14042a186e106ce1f0486b917f0f360b8c16f851102b2014c34f851b024e02ec06b82a522e64e143e2878b0b5a0f74415462f8762450a265c1c10266132c284872b24622044317924f23f61d142a886ab0c4a120440a88df06162b4444e8b5291bf140407f944d11be1b844b590b519fa2bec57c887701d614e420f87f9253a053246fcad1152e227605c8770902b22745ac462f9022070426592310266493c46f862f06162d745aa8ad10d6618a429e80ff017209f49aa80eb022e053406f80a70ef21fe48d093c88c5f48c492788df0266140440a86e10c5e25ae07f9473017209f43cd879d24021df408e80dd113703aca22462f95f618bc581481581fe142428084310dea2d745aa853d0c521acc8cb8815289a03ac5a98a71029a0f7c240889b2aca58f41e9909a91bf2ffc6068b590d66227685a96a310e920460e084cb01f210c4099872b093e03ec9c6814c8fff03743c088108ee309f49a144cb838204cc2188423249e132c3ff830b16aa1dc45a747ff8996070492784310266108c28087ff17ba2d3c370862f17ca47ec57a86ab283a51ca317c5390c521acca7087010c5e03ac43b814d0ff2029ca0947ff81fe0f1c280947716a9132e0e081330e5656c49278431084603fc280889d0ffe0c2c1e58b5916aa2d741db84cb0a721acc46f489d8e56493caf186af23f62f845ac86ab00e64dda3ffc501086207040998423249e227407f87ff17ca0f2c35986e10e0221d4067947315e91ffe29c81330a021ffc053814d01d653948ca953e8fff0edc29c850112d61b84b108c0d0ede01cc3ff8bfa92d70edc5ac8b5d09961acca13489d81fe2ffc5ee80730ede0484aa18bf290f31ddc06e442381f6108a3c6c3192239132e3b7924f16a5108e0a683fb8a0654dc80a43cba49e2d3a0e0c1c10796108c1fd871f0e861d14355859b0c4a1c7c1888501051a594495d839506ba48ac3aa86111ead0fee18880ff099648c41fd44cb862203fc9c5871f0e861aacb3f8aef062203fcb3f876f1a0e14e45754423ad8e0f2e0e080ff0a02108c265830b167a4e2c5cb83cb17361dc45c890dd172a107c05d871f0de24e823b8c53927ed0f2e5cb80ff086248c45c883cb00e60edc845848527822e52265c423038203fc280938b172e14e42658b9b078e2e44284871f0aa21d0c24086ab172a107c05d93a10dbe1c0443c887689972e5c218923117220f2c1db960f090a422a211c1c101fe04ac3b8830b27161c7c3a187450dae1894211878d0a12154424084cb16a62d5420f80bb0a72054c3cc88798ff22462265c71f01fe1bc4915875106ba193cacc879d10ce19e413e84cb15f11e36335871f0e8a18943a186ab061603fc21883cb0f1a124c2a884db24561d441ae864f2b321e744338675099645b23c6c5010f1a2d3c5aa85c900e60edc29c93348f1b19ac38f86f50de248ac3a8835d0c9e199cacc85fd0f361e74404880110ce5b2433c889d04fa2bd2211c71f0e861b1436b87450f1a25ac20f80bb10f24e8421186f124622d624b5c71f17ee256c4ae86ae8f1b1dbc5ac896f12d61bc4b0947718256070407f85010e3e1d0c35586d70d8a1dc455f878d0a121544240944d152e02ecb2c8153099e507254bc15116a62a5c18c8af9019a02e4749478d8cd61404218916b289a25544a98b4f15261bc418c875120b650cc24947718e3e1d0c355874501fe14040a88abf0ee20484945807308461424918855116b22a74240831917ee0334a5b47718a021e2c3b880cf11025664380835d0dbe48aa211c95512a6108c5f043ff81721df4a5643c7876e0ffa0e0c0ff03820c441e3878d1685435e18880ff25912d0eb3f8af28f1b0c4407f8363233e5934b2587990f361fe42ec8809240254fc3c6967f12c30a3459c478d81d604ac21892310ede1e34919853912c212a406c80730876308a4b0c53901fe14043808469099e0edcb2c8c228f1b48c4b0f96470a0647644b090150d8e0ebc47293db001a1bc40a6852f237d0f1e0e0831101fe59a41e390d70f1a2d0cb3f965c96870c44b34853d01fe209c31490db16853ca67948f130632) (ReplayFast.packedGroup 6 0x1cd23afc0ff27da194c3af4a898b8a50ea495ca85248a2a2237ed3750df91f6e35586b323ca2eea3afc0ff01764ea49d393ed02a605641d684cf07b60f6432885210252049c59186b30d5a1ac41b98939273224aa1b9c75f26261f6c037936106e5491607d968e978f03ec25f4b23a48a1bf2535d70509f205442588839107620f442280cf0bb248043c08b2314d62f5407f928b0a6e2a349038aef0de20df418e80b9223a2f1c5d4807325da510408d4bc7884a11ec86c96ff018e2f1c9b186b326b129ae59184f9096220f49008839019e5c1409597090de20df4b1c8b3911fe240438e80ff2516054c53583170166447486c8b0d00e6046c07594490d565b0ab85c42508f65052591c4f9096220e43e180cf2e0a5c2c378837d16462efc07f93ed0c9e1d5a591c4f9096220e4067812b01fe56640a9836f16455c2e41e88091072033cb858bd516924c64aab830b178e45d45d4570b82564fc4a738b7aa40f5c249038b48ae1356649f8970786de2b72b82c4f92612455c0ae86ab06ba12c441c883d019e2024acc96fd81fe42d40ac80b9159d55a603980deaabf1e7406788191072557c2324d9386de5bf2133c15704ce1ef43ce499182ba0d7427c9599019e20e4aad815d0e3e46a43a281511322503c3a880cd16261a0405c82711d15264631a863b0e3e1384272874f2ad23dac9c6970325ae00741d98d9313215c0e0c183eeae031d443a9864f06ba5be40ab85170a3e152c9fa818ca43b15fc877921c8eb702ec06787c302b21d6c9f6550f8de20df43ab53f381764fca9b8c66326e2210c1ce950eadff0f04a9c814508ad5bf6138820704cd5bee3e188392159018e8fa84e500c6503ab7cc79d019e206441c956080c711fc295866308ea47d42cb88432bb61d5c031839d018e1a6434d801b0c7a58ec30156f781f603bab7ac46909560ed407596f3a5aa115ab78c2ff09f2480494656ef871605441e28c50addb1724b0a52a98b964aa2b75c71f23515846b088752a947528c86f56e9826656c28f6c2231de142fe07591ec927f463449f90bf0e8112d61b48adc808f011c25a56e786a64162b72c7970725507ea0f87e6adc706240c282fcac270d9cb0954258aaa136c9154cb5826632d4a125633834658cab70c189030e0d1ab6fd24f16dd5b7636c8746adb70da457256d987ae0fe2938c10306e249c2b6bc59d0b36477ab6ac81d0f42054ab69cb9f06de2c0ab67c56b0c895b36296814aad9315dc32256bb86de2c5ab56c0ff218a054ab51c3570e7545660319158a41714dc905566f9682521c5d856618a6e59ba19dd2d1067559761b78af6acb7015c01154bd89e652f2b2bc6b310494f1e29e93c6ac4313f4b104209ad8e0822a03d40708ad258613c896084130c44104524b86ce040c9254209acb60824b2b923d01d6140494692010fc6435e1408394841308245a681032cfe0a0486b565ba49e08245a1c0ff1685569602080972b4a0842b2bc209272d594656480deac1f02ec593554386c613e4a78d2a12b31539629d92d98d66470a413c27901bd0826aa1882704124b6407f83112c525394370923d01d648fca9f96ad16515396b1494f116fd4b66104831109f2551441e920129ca4a32104d5432ca2209c104831101fe59a45a392d907221f8cb3f960eaca313e407f9545107a0c44b34967f2c1e2b3ab09c369159d583e07f86e106ce1f02aa1d5432beb1404adfc3112a8a3ca67948844aacb0d64aa9c281072d550e92783112cd203fc4139552aa8314bc0a4551781d65372a7dc31128ef03fcb3f8adca88f2ec45dd8423174949de3f48392a0b30a341c94f1586b22a5a413cf152996209a794c359050249da413cf15288e140482c83112cd2209c79483110d6659a407f916b01fe0c44965967f15c93ca618892cb0dea2e942e494771e522d12a78d23f29cb03ac91e50598e5641641ac8f1aa0b304cc0a584450a620d646594f29a0b23ca423e8bbaa91349fc1cb54478c9a591c07d844f029d3c5695d8f15279a559c65d876f0aaa136ca2394e5062214042a180ff2cd22d045d894891741539639581330ea2052c298865b29c302542175447a49e0c4478b83192cd2511c5434f15a5763c54188966929c253945a096bb1761539607f8133029203ac91f953f16de1b84b568b14a9c359a4b0f96290d5659445a054b781d6534278ac311249e4aec07f85012cd22ed4a5b8bb10d663c52a5bcbb50a02587c3558f15a89a1924543862b06323c523cfc79f02a950ae27c9544a0bb14ec82e542789be14c2a0ec53b2385130618884c0a8270c448bc53f786aa1c74b308738a79346c4aa253c196222c748f28b2ea777145c2a5539786d20d9c570505981fe41629c2d27711014d563e193eca687131c9cb53338506571297bc36306d22bca964c6310156504c84d52bb8a8a014240dc81b0fcd4a7609583631ee54a261ae8394a32f0d9c8cb52418cc645fa919c36716911f661db87d8904b14e41db85c910491f66279853908d11dce3ec8772a3b32cc43318b209d1f39246dc80d31d1d46fe37992f69eaf02ec20f8f56a32f040cadf519584f20a1c534517f8de20e0ca0d482589fa20928b6d41b228717041a650fd87121d4a86dc6e12a2d426e29e835929f5416e29e91c281df04cc0a6405181de070402850158dae1b142bf47ff8156))))) (q (q (q (ReplayFast.packedGroup 6 0x193c33a40a99186063c2108bc481231aac18e80ff0416524c05b90b1107a4804945865106f21cac04880a925c62e0ca398b2e81530bfc191875315022b0c26d92b681230c742a2820b292602dcb7790b1107e219c41e9201107203fc099872b06f20d34102832d071613e42a1849b01220eb413587550ea61d6c32786df0cf620ac2e485c70df60484826806d0ee60d6a048c49b01fe42c441e9201251620fc41c854306465bc43ad8ab9150203b43af8129016a02a404843ad84160c7407f8545292602dcb7790b1107a4804945883f10ce194427c83ad06161bec5bb83db850a318a1d6c4a70d56524c94680eb09520b3c1d68a8128e629b21d6d101050a3fea101d0b918cd02de10580b729260c745c69557061630d48ba8c67217220e40679473167102dea498133216220f442288090f0202dc85a924f0dfa03ac42c80fb170502de92786ab216220e4067843102661cac1bc834d28be56c4a4982af07b602dc5c1955728e64f0205bc0ff216220f4900928b108a1e0440488390f92033c14d84f90a86126c10195570dc20c2ca3992a726c25534415928d05c2171c036806f075a03ac076819d029a1eac3d780a70eba0f7414280b701b9080e07f90b1107a4804945883f10ce21143c084f915020c8c37e80eb04064a3413586fb239e1d5237ec14d014e0a1406e80e1016602ec47290d916f9080e49280eb028a0ae408d934500d623941da82030be6109c30b845a87b704cc24f96f701f6451c25f431da49e082e18e812b04161bf42a280ff07b619449f896392b32054c1ae90b1107e219c0ae8ae102ba5bbc05986f12d32193c58e8675850a58d2328c0cf107242c21edc31d02561bf41c5854502a2482c1b783db078a2c621edc31d025603fc27c95451072033c0a9883d240214dc41d91a1107e219c3fc920b06da0dbc1ae871d04161bf42a291e501664a2c35586b307b618a4328864f2d32139423c841d0a5a10fc05380d324da0532328c629267619d406b9372820f03cc08343db87b629d41ec8b6e87b7194458a431d8a8a1bf41ed820b21620c7441c883b107a033c3fc880911ea42d448c80b9159e4c24579491981fe05640a9835d0a2e147c0ae8919177123d62a286fd07b6082c18e86ab22ae23d4495c0b915e523d637e820b0a8a0f6c18e86ab22ae2ee429a90b101fe20ec3fc8839019e0dcc0a943db871605441ed431d89f2551441d845f063a02e447a952b15cd23d607f84f92a8a20f4900928b101220ec3fc88390f9214dc35586b30d5a1ac447a82d12aae1b84953830b26c2171caa6806f01a624ac314843d075654a2495ca8707b259ba47ac6b30d5602e447a8a6f07b22d1247ac31725c62baa18ec0ff09f2551441e9201251620ec8d087f91072033c29b854302a6146c2908129024e1d7c8f286ab0d660c723afc83d2402202441c87c909f2555c37092a706164d8441585c72a9a01b403783ad28cd0c761b98a8717624b8c18e8b4086e7147c48c420b8dfa0e2c27c854502a20dcc095820b078a30ec05d80ff25dd082e27c84b11072033c1059639025603fcacc815306ba02ec0ae8b26841713e42588839019e20f4900883b0a6e468438e9639025603fc945815301762c4c532820b0c520c8c58f932f0e69194618b92e286e70e2c2a2815106e60f6e1e28bb486e713e42588839107a033c3e1880901fe0dcc989930922ae0574355835d2df90dce29b84f9096220f49008801101220ec8d088390f86033c1c580ff07b62b6432880bb0ebe0dcc5724651975e2ba431480b927010f6e29b84f9096220f49008801101220ec8d088390f86033c1c586ab0d660f6c47a80bb0ebe0dca1edc0ff25161aac359944712560f6619192e286e703fc0a9852106e61cd43148baf27524fb42678b2286e703fc0a981270252056435586b30d5a1ac447a93a927da0eb41ed83d90ca20dcca10893891eb50845dd46fdae0a29ac47a86fc91f3193c39e48f589f212c441c80cf2c724fc4095883d2402200440480ff251656640a9835d016602ec47a90d914ce2c445708a6d00e6172456c920f11f1299e27c84b1107a4804400871d14ce5b0a56cc07324b1299e94586b315b223e4530924514cd2b6656c924515a523e619186ab0de244749ae8073023603ac9ba88f911f651229aec32311de2c24478943a91eb2c9c56b88f711ea2994378831d223a5b1435586b3289203ec58f5105884a11ecb8584590c9e4db23afc0b90ca64fba37ec4f9096221143c0838b0ebe441437e8af326b22eb237ec0ff09f212c441e9201100220249f180b915ca01cc2e4811b07fa4d7407584cf0dfa2baa9f1c53709f212c441e920101fe21143c088011076468441c80cf02a60564290835d2e121bc48f2928b0d561acc4958323223a510403994ad02364f8c5755441864624b4a20570989f212c442287811072033cb479557295a2b3ab47cae528e62cfaa20cba5125e50ee07d9448a20b109427c84b1107e219c422878108f64364b8580b30c9e50ec579827d01ba19e40539104a87713e49ccc4b10fb720fc433873c8ebf03fc27c84b1108a1e0441e9201101220ec8d088390f86033c98985370fb61d7c5d18ae926b302e4a56531397862bcc32993ec8fb703fc27c84b1107a4804404883b234220e43e180cf0a6e1d7c57487db0172054c29091e58c56) (q (ReplayFast.packedGroup 6 0x2f5c29b954d151e4d3c3524a8f929a252c9b896c317a642c45788845107e09f43c0886722091a964a6894b09f603fc5e080bb02a605642a5812506ba20e442287c30f024ea49f683d50c9e1d543ab85270a561c9c39484db09d21bc437786a516960f0c44a8a8f28a617cc244841717a601acb62554d81fe05442a281790b421d6c5d596130a9255344228bc10f02018c5e996c32d8b0a1406f53e7a7ce1d5ab61c0b915e15afe06788392a0e557c85c8c56aa0f42e461540f9878203e4a9c850526c603ac07a862f2a0e046aaafc0bb2abd5ae6ab58742ad5f109c31156a380d65a862fd8416ad3301c45425677819a3a9a9cac4d92729584e0398baaa73f02ec05c8b24a20b03740539104916702ecb0984b10a2e144c2618157273e22cab39c4c72ccd59be28b90acaccf02ecb6a818cacc351cc06787df1e29318e29b8c63215958d605d9613215a0d7441c8759019e1f0c9f7c64f27dd58563a9835d01765c0426384c32742147ca524adf86ce0da456f5277a4ee2112aafc3d72abd584e8569325107155be05f9700aa9b02ec27b854907ae21be41c955f0f8621baa96c5f70e2d54a62e69614a93b01fc1004e1d846a3872a48c6e70e2d523ea3991bb2159522e05d9467819a3a62902d205216151262f187169d170ecc1d7845a9bef37dc06c8e8a955b01cc556544786b24162180c3010729510636691faa8772dec05f8adca25b02fc8965427a3ba5512828c42520a1508605f86532df205622d0c1510a8a16840bc53e386f244029e3c5370a6631a29e0c3232ce54dce0389372a703046c075814d014e5ae244dc11b113603829b9c30702414db600b801d0762031c239535d819e4c9468e8ad6a64b1f0c06780bb02b2055c2689324a6a303fc0ac532f89f65512989c42508fe509c91252f189ae259292cc0f7029947961b4836315cd473e1408ffa8d5f1c7c357874500360034a765175ac7223b28a1c04326a144b61b48158a23b0dbc59e51018e5604cc1a689650b821384a0d50bf8a6a46e2859c5350a9621143c09666a10709dc06f5077815612a4859431d8d560c727fdc30506ce0e5256ac72b15aa506a7dec35318cd3ee625094909ee708947dc4e9381fe0c44b264c6784de0e4a2e3c6630b8d318e42287e91e2930fe14696ec98770a0406e46ff861e1bfa5ddd48f058d2cbe22d845d084a125a591d0771faa08748064aeb8c7e122422a4ad58266450a561c2852dd92ae60c49676956b1accb7a4a9785060e52543d0b9225929ae07f95ce94cf1c74532c5372a8a298e871873a932314cc234496986c6584a49cc4a509460ac2498c3632dcd246614a902e91eb14dcaa2882f907646843fac71d0c565a8a3c2d007203e089c7d8478389522e0a3b9c3590ed318ac83c4767a056089c7dc475f86a62a5a3adc1510a8a02440bc46fd8bf210422e3c42529391686099872b06f2171a24ec37d0de21d5c32f8753062e561cb5f86830d1212721e2d52d209902462a2838b02a2024433583c50b421c7ca49815d0e8a5bac1ce8635041e1bf449989310d5d1bf60ae835d09f204ac7b989908b43168407f854507160544048866b078a13e43ad86fd0ebe0a3c191896916822ee4aab830b2a8a59bc5d096a110791d7e07f84f90ebe551441c883d019e48049458a6328e629d23afc0ff16ee2c7455c956f28e51bf604885450716054433583c50b421d6c07f84f90dea018c3af9545107220f4067920125161bf41ae837902b202e484146fdab0e1bf4537947314b91d7e0a880910a8a0e2c33583c50b421bd403180cd0eb603fc3af837907362bcc5a680b906163a4a3afd5870dfa1d9a3adc12b0eb61d7c905836f06da2b523afc4f916ee555c3af475b825603fc27c86f502a2018c3ad832329160d74acc8f7324161e6c5be967d061642fa3b3c4f925e25b2a3afc12b1342267c5bb8c1906da4dc47b98c3e8eb704ac07f84f90dea0544031875b2a8a482c41c883d06da033c900815325163ef23adc4f9096203fc41c883d019e48049f8928b15011bf6099872b0b8f46441a684e112c91686b578090893b14ac22a8459075e36dc0a282cf058e16840c491ea87bb109423d96fe87b301cc98b43ad89f21724258883d2a2e1e0a1b9c6ab097e114c22790710e66427218ec3b5278d082e296814108b504a63f78852816f09f405c8e8a81531d9c417409189f20244aa2883d1012082c1c5854502a202dc05490b502520f149278b728253082c1bc84f901225514093c72b107e219c47c8754815302dc27c80912a8a20f490080ff25160e2c2a281510d561acc05483c5156a0f6462140a984160de4a2f829b0122049c35580b709f2551441e920101fe4a2c099872b069a493c05492e301f60bfc1918dd30f0629ca054c6b309f2551441f886716de02a413587f52675049e35980ff09f2551441e9201101220e43e480cf0a86555c370830b28e64a9c9b082e12cc2096c2e3806d00de1eac3d8878501e21274093882b02a602ec3b440a98d661aac27c9545107a480407f928b107e219c41d87f91072033c29b8b6f14f218a40548323059e03aca75811b0df619f41b980d702a503b62138210816f082c099872b06f20d343aa875309c21bbc93390f6816b02ec9f740918416524c2a280b72dde0c7404890b1107a202485a8b77107e219c1bc872b0eaa) (ReplayFast.packedGroup 6 0x11e2854c6710ce642a2aafc0ab215e5536ac180dca9eb0e1409c93a321a213a49bd816ea8fb04ac081836d02b551b60a29618a8ab161c12d83bb0fde1eaaa29c1f100f91e963d2817aa89b027410953f38012032a70ec28d15b9385e70e8e16a7df027ca3c43fd898e13441fe531582721cac8f4937b06993b8e98a8ee3021205ba9f6c17127cd045627f84d1022a0ff29f3c12d2c4d4f061ba9104a77732dc298538189f212c29b8c50106221c029aec12d2a6a4f4c0b353558cc64ffa23ac47108ea0f9c0634e2980a609240ce4e21825a05aa70ece1d1c4208ac1168e589c43387472382371c51387611c823b045e38f270bce211c3a385c11e8e289c3b08cc70e4e219eba38841188f6ea69f187c107486baad61d12289c7c3019e4fca231c86310d61f0c8ee90ad0962144c2618462a66b0d948e25329a69e51ca988c6e1061249c2977c6f10eb11afe05a88392cde1afa3a5d3250d8620e43a5520782e642da8d4c72b0ea143260128583086e3dae1fa83ba9b270cf48644c55865257a25ddc35f24a12cb6392946c963f2eec1654ae9821a0bda4a5c12b06c6055a47fc389261522ce9528678913717bc2f191ea8e9705640ab84c7277502d63e180cf01691b0e3ce96f91032130c23346bfa15a12c428996728a9302ec06787c3264a0d749f78756879359ac59240f986de2c0205bc36915e1021e99288391165018e2d0854502a203fc0bc80630dca021c38f930b0e8646a49fe874506ba0e6c1ce86cb0c9e1844b0a80b70cce03e421290d908f64db48c083c3802a006c06340f989f64a842d080ff00c61b942a2815102f2021c984871f23524ff4985835d07360e743a186cb0e8a18443279615016e13ec95e95990a2e15242a540b78a8a054406686690b661c5c286849701f2033c41c90b9163e02dc62a40f982b2566405c8ae8810f054403186e501fe13ec07c842507924364b85847b0a1a02cc333936d010e1d4c1ae95c0810f149c04380c700364d8c1e191ea893b4fe438b43dd817227121e4c4fb07920f741ae94f087ff02e46c943dd89f612c407c80630dca15140a881790ea60f2424e80ff09f6168441c883d019e4804b1c83dd1076468429784fb050a0ffc03987f516210ffe4228781107a480444d43dd8dca1d5c33387530e5203fc5869207120223fc0399455063e046c07591c707464f0414943c982a215140bc806301f2127407f84fb0b420f241ae837d07fe0f742a543ff81fe145c29b815515e62f545d683ff0f3915262a2815102f2018c24e80ff09f616841eec839107a211406792010f024af4b479207024a01cc9c043c982a215140bc806301f2127437285a10ea61d5c29787270e52199c2a485370a66253c4a88bcb0d7e47ac28383c880c7018c38f854502a205e40ae8dbb0e8a18e497784250e961d44327835d01fe16843ad86c321b20f7405981590f3a033c3de883921722f246c98b2c8d87018c2a2815102f205741ae84fb29e24bbc031871f0a8a05440bc815d1b761d1431c84250e961d4433387430b421d6c4a6894b2a9a15fc29986c317911d2e26d84e909c213947b5874f0e96562c23c52ef8eb6018c2a2815102f203fc0ae835d273e19440ac48218266208295bc4ef29e9264627789908dab13e436a520f89e2586a8e6c30b256d047e27f811ea22713fc90751058306573262dc50128992b5e0809328951f13cca3e49c183da473247cc4f1266923a627a93108d9314f4b044549a15a21143c080ff0b42152436488e90afe520c9fc8293074523a64a3892d26b223a2364c2ff06520fc4af68a848a932524497935911d5127637291f50b8e198ca0784d907620f9c3ab8727018e0e6c00d91890e2d03e603186e502a215140bc84fb01fe127407c879b019e480441c85490a1a1b2447c837d07361c5c2fd932f157a4dcc5be48f98a1a1b943ab87530e5219a42f183250e2d1b2628680cf10721b9405d96f92e02152c32787270e5214dc3ab839b0e2e17bc2f189050ca627044e191ea8a9303e406788390f3a1df424e84fb0a92152c29b8c5b18464d645934549819e20e405d955f2df2152c29b8c350ca62c4207cc49d00c61b940a8854502f203fc2d085490dca03e45e18537215a20e441f88670d920d741be935d28e62ba2364cbbf0dca23e43ab4549825658e49f8959902a60d7405d87570ea61ca456b8669063e16cc2de91130e2d127627d81510a8a05e403186a5093a033c41c854b0a6e12ecb5f449d82a215140bc80630d4a1b9407f85a10a9204acb1c93f102a602ec24e8ad68d4b1b94364454981f22f0c5d18ae90a6e01cc2a480b9108a1e0413880de81f303fc05d815302b2145c1ae90ad0eae20e4327935480c713ec07f86a50256018c07c90d901664bba07cc6a50eb62a3c07c80cf10721e7440c90ad0a2614dc6388c5d01763d9459d40f98eb61a9454780cf10721e6c900806309f603fc24480f90a9527163278d9281f313ec29b93c7138a03e2547c12b01fe2a3a031c6a502a215140bc875b220a018c9b8879d019e1df441c90ad0a6e30dc638935916754dc6212812b01fe58e4acc815306ba02cc58793e70c9e2cdc59d85370fb61522882c12b01fe2a3c0678839220a308479e8c5ca20b033c41c84fb2abe42b429b8c36951f4e7c0a947f58a6e1fd2352c4fb02a215140bc85a10eb6))) (q (ReplayFast.packedGroup 6 0x2e340fd86cd17161b1436b938b138a2d6448e891f02e627f407f871f24561d141ae87510c2250cc1c49015287646340ac90c70f3601ac039920116ce29ac28490cf01d6584cb1e80ee83f75a9c082c9c516b212d40fd82ff14fa2b7440d8b8b096a04145a48b850eb64e944fe4add90362e2c0fd82ff09b61b7c56e8b85265e13e441e8809297a1c049708b8095bb27145ac81fb05fe12d453ec17328ee27f240dc1fb15ba0c9c53e41fb938a2d6440d8b85265e21143f481fb17160c44ab241fb8dca12d440d8b85265e21143c087e9107a480440089c502f204145a48add14fa04cc5ac891d123e0a041ac95651e2a0d7414a872b23d23f9c595945f1dc6187480682af057607ea40dc105169212d456e8a7d026627145ac817313fa0d6448e891f28ee0c445c5850b0dca54ec68c871723521b0430d93f8896b12d40828b49103613a41c29117a62a388240dc9c516b2206c5c2932f108a1fa425a8105169204cc0b4835d1e29206e25a8105169204cc4e28b5905020d6439590bb070a463c26e84e309d23884a0d8b8b0aa614c4059864f08da0c4420e8b7b072e206c0c644b58e6227145ac89fd04122e2c8d989c516b24cbc42287e9096a3c52889c83b0ff246849644add938a2d641ac8adc9e47480494a4add938a2d64143810516922b745c2830d00e20e5c3f19201023203ac7918b8109ea048491e80ff02e627f2791c1b5138a2d64143830d052e12ec1958ff895bb27145ac8287265e21143f4830d072d04164e28b5915ba0412595c6ab025a0d744e28b5906220e345c584bb0dca2e048a98b6700e655a488980b30b8a445c0b74105820a27145ac83551e4605cc5c2853709f6152c59588449e473c8c4fe546181fe0c348624f23825627145ac835501fe0a043cf4105820a2e2c79191b3a31e2e12791c105171612ec5c0853b138a2d641aa84ef0a9621143f48f2315bb0d8456e4f23938a2d6470e8392820b27145ac8311020a2e04359941d11261fa44e28f2316b104164e28b5906221cc410489fd06aa247448f80fb020a0d74ab38b85236650aa791d70115b91dfe3bf87e6898f131caa24dbba5a25c125b9c12b24152716ba389fd01fe3c8c1ae8379169257f45c2812b138a2e2c25d946117012716afe8b852e8e27f4791835d06f22d24acc80cf107242bc5b9879d0f7a2b7405c891d123e50ac5c689c51b7557f6ba389fd1e460d741bc8b492b321e743be879b24022b7405c80ff235605dc5c58e730a022d9c039811b01b603acafe4f23ae8e27f4b458b8502ee0e845a497071e455a2eb458b7302ba2e34ba389fd09f6018caa28839019e2b74b1c8b49026644040a5568bae8e27f4ba2815d171a14f4ba389fd0716151446e8b8b23265a2aba3c91f123a5c32ba2cb85235601445c556cdad9a116aba1c189030a0bca7b5c5871ed53f9e09c872b070a0d327d0cfe704aa3e82ba0c19d1f4e174a6b4cd6907ea3a726d1cfdf07ea368a7bcc3f51ef15cfe1c2930aae7b1d6c028573b8b26190ab9cd07b1fae095c7ce573786aa5bd27dec3611f794ac6958854aae6b212c30b916304255cce36693ceae63194c4ef572f981609f4580572d84f22cda70ec2791c395cae5f68a1f2e5301446055727850a25ba54ec28104fe0a1454e4d759c0e034c6ba57258ae60ac24ecc53d29ed25a64b4972313de0d844ec572386be0d944ed523386c648cab90c12d114a228c873409b813604b406456cf8ac25b3ab8fd6b326b55c7657189dd06da2b42b8dc33904a60b64567446b88a21922217c61b08d610ba7b7c133068225927aac4ff29d13d2e9a78ff70ea120a67a594f910523eaa7a5cf551ede08747a557198d0e5be2862c07109ea4314acc571781d6546ab8ac00b05610dee1bb837b05615c4e83e86fb20e93cfe0e781c51e7d23e61db88f8a94b0f5c05d94a4ae231a14b7c43bd82c60332013c0270b0a0fd425483bd0252175ab87c4fd1002480493d86f92451572e38f812d02e6155426b84db09ba1d4404f90f8a2f70dd4192917b0dd20a9c8c292130e2e1b4409985b92b95509ea138890a2cf078c8b3570d86fe05c409681492a6a51b607b946cae1313dc3ea90e32ab55c1638e83572cf5507ea0f8392ae030d541b0839083f74fe40fd5357a6ae15fa033c067035d5bfe28596fcaddf0e1cb7756fd82e61552b0dc0ff2c355be68c4872727f959be29b84fb283e59bab7ac27b06c20e4a42fc85f0a615bc63ad8208addf042c90356e78e4a04ccb7394ccaddb142c8ed53dd825a4f72b73d14d2bc90476080830b02395b5683c8f712d97088c7eb4dbb8e3e36ec31c87449b771c7c6dd923b23f151e6a3c8758ad8718f42bf56bf8da2164c38854578756515ab54c6e50ead3abe75784bf23ce114c28293da8c0b163c2549141224a1aea19bc69108021812174c4dd05d20cda875d6a91e390cde87581b100ca13aa0bdc33702f53dde008800901013dd6008800900f938567bb8f75047a089c70a45918e1a102c30242a38d3e0a8a018c591006205eab47c58902f559ce297816eacdf0c0c5dd54e9860653a2914c4ff2451204e0398812a06b0dfc0ae44a78862129c1db90351af521e605d80b510f1586e095879eaadb3c8cab68f0eac3337441fa906aac270f8420b5609803a003c05855cd80360034058558b8a1a142c24c55838856) (q (ReplayFast.packedGroup 6 0x21fc4ea916907f954b62988445271929f63628a7ca0370edc80d514f8dd20c848a7525f82ee497aa3ac37d0de20c7ca3a8752a2df0de48b7543d89b646928a7c50b2a590d468bf83830e5604e4935937b054e0d423fdc7fb2a11436e27986b321b5146e059835d1c4114668a7825a89ab146426a851b2879483627f920ca95b0e1ca3853d581760f5c07f93d52451056e07f80b9295a056aaecc4ff00e64f2a1fbc4f1076e0f5c1fb55b7a9621802ac2c40f09313e1e7c382b1059e002cadb5561abb20b22a56cac929594ca629a93289ed700ac7b5547b802e00840879636a8ef0df417d54758dca143444d8716a6bb3cfc6c851ed8dca5aa4a3d87529f7755ec92a852727f93e9e27d8eff82024dca0b6c16d02d613a4297950c9df3120ca0a4ef5825a54d49ae803f02913bb61cd815c91f314e447c4ed180e2381609596ac9ae713ec0388277017a037c3bb877d0f8620fcab0487381d653a2438d20329d121b6308868326b5215630886830c8d11d623a80cc908f16b40e3805304aa5d0232cc5ad0cb120c62d485d510a21ea412b825a8d7316b40e486598baa3e9c6d346559062196220dc1c90835162e4188654883716b41fa802b0b1a515412d862d1f750a8e41985d4800300041138f1e800347b43128ed12bfa0fb42c58ef500023bbc7028ef104663bac0f286b9057e3ac2000c62523da3b44afe83ed0b163bd42c6884728ea3bfc7028ef10082568439981931df2158437d86b91d620ae4776869f0d6e21b443987a90f7e1fcc20d8ee110aa0eec000802b054635cc168958490ab18948f68ed12bfa0fb42c58ef50b1a211ca3a8eff1c0a568477c86fb1de21ccc02086b91d620ae4776869f0d6e21c442a84310c5a156c0eb80b11eea35ca35cd5a11df200cc35c54758b46064c0208e04908f47b47688ef104663bac0f38d732d4a47b47688ef104663bac0f48ef903b23b842d6858b1dea079c6b981b5108e3bfa8a0c0332281162e8f68ed10b4a162c6b98f412cf5162ea3a8eef23da3b442c596a6a8eb47b47688db703ca59ea2c5d1ed1da236dc2c58ee103b259ea2c5c04f28ea162c8f68ed11b6e06d4afe83ed05723bc4776823305aa3bac0f48ef90df616b4a3b930eabfb47b476886252bfa3bd488c8ef7089e3812afed67b23da3b44b4581e91df2076477085ad2bfa35cc0f28eef036a3bc442396a79dfe5a961629475822e3ac2423c3f50b061bec39980270bae3ac442982b9108e51d4776568ba3da3b44312968b1df25684702568babfa35cc8f68ed11b6e3bd431283f52d160b1477f82bf1de23bbc39981d70e922abab45d5fd1ae647b47688db71dea0fd401586251d621ae470246bb809e16b40e4819e8d7336dc77a858d27c23bfc25491410fe221c477887330d761ae437d869f1dde0acc77655fdabfa59ee77582331de157f68f68ed12b9f079c042559b80b201f290dc1e3243553ee1f6844f27b54f76071959a9c0b4f747048e05044e383aa7bced11dba089c76b4dd380860f3c6e9912aa1d743ac8f6c23923d91576346855ca9db16b4ba04f4180763d02a6bd4d71da208dc77854d7844a088476b5481857e053aa3bcfa70bad50ee78082251e3d50960f28710a7bb4f7477d82251e394f7611e82291de13ce679c8f310df63c5a9d8c21b1de14e2e70482191c094e1e094855aa6eb15cc32552e187da01fa961c6490c8e1c8c04a52959e023c7c10c8f08a4a748cc9298efb04323c72929c233043a3bc2919ceeb1e0e089c78151cd850e0c028d9c0ff0a020c442e4807325851f0637087c0a28707c404250c780e60c442e483950fc6200490083fd87fa48a2806c7312de1387608091cc971b0d4cb3d4b8b8a1a1ba41909442970b4cf42754b8182560d543cf4b7b815618c421e4b67883e53da5acc09329d92d261aa93c907252cae1828bba95bb335c66a82d5198929f6390938e94d71b949d149fd86864e1a4e2c3112686573a48ec6e52749206e14380de822b4dd4075811902361bec08a44b589fa1acca6b44678b6a1802217d54d215907ee1db96d8820b07ec26d842f13fa5bf40fd86e5171627145ac8b85062214040828b8d0e3e1b7c26d9253170242e441e88092c4a1c02217c9c516b207ec37294fb171507ee4e28b591c3a27145ac881b17160c440fd8b8509f212d44fe812d020a2e3448e8839107620f442287c30bb248043f48781072a0d745358b810a6629f45b3871f0eb2193c21780b301ba037c053806b029a03acae794dd095a13442e283b508ce10542368b7a885f04145c6871f170227145ac881b17160c440fd8b85096a27f4096816f026a137407e84e309ce0424a9f92eb01d601ac0a6842f012a02bcb52442f8e3e1d642988095228610bc2094a7d87b255a407e93b094d724744228781096a27f40968105171a4f0c9b380a716ce247e03980e0923b07ec5c28105171a42e47858b8126ce2d9a42fc6cd0e921d0cb5f94810e2112d60828b8d096a23845c044b583f62e1425a8b8b103704149738b8c896b1d6c4e28b59217221143f484b5247a2d24919875e896b27145ac90b9107a48040758a6a83f704145c681fb0d9a2e2c4e28b59062212d440d89fd025a4f14658871f2b964f743a2481b896a04145c681fb0d8a1b5c4e2891d02a2509438f85550e8a1d4426b83890266217ca6644b5820a) (ReplayFast.packedGroup 6 0xca4a2141b18a1a246c1d783b10ade005c20b85fb11b606c40388d991bae0b646de53738a1a0ebc00783b1235a17d4194959b082d359e38386e507ee259c08f92c706fe5434297932b1236003c00e801700fe261c03980cb11fa02f41b58d66a657007400b810b019605ba963c6e5001e15bc00b88b9025602ec07f81530f364804963864f2a1e1d5c48d947b06ba13b428688fd03664dcc03f898702b6236caf789b6a58f22e407f812b0176054c3ce8867103253dc18f932b130e1434a628b8b0e2e26dc46d85c5258d53de45c80ff0256246ca3d836d2a3d52be372870707ee047c98593ff06ba193ca7b8967261252bc48d88b928f60404095951f8a1a52944c354f7a7fe193c38f86e507ee047c007856f002e53dca8f9309295e55440d9947b0a1a01fcaf78535001e008400e80172c2a58b444a8896aa3f4ffc32790af10721f0ca8880bd11d953de08f93ff0c9e1c7c37294f72c2a3ee409688a4a9ef047c38f93ff0dca4c24a57955128f613b4b7588ab2ade23caa69d1b72e8d52fe27785daa8e301cc4c753e78256539a9e4c1710196388270ad55127fd062e0c58e14a2eb032c0b3470787ee1c1c8d596ff11491c1e1fb811f27921c1c8d583af1ec2257c29c80ff083e04ac26496670e36193c9fe4707a35625d42a0812b083e1c1c3cc91748e0f1c741d787072c8e257a264c0ff09914f260a883f7023e003c00e8017017603249f391ab219e01fc9e453e7a35625629e4c955265b01cc6b652278dca51ea7c8c3af076214342fa91ad082e0c9c7c849158dca2454ba75211891a52ea8dac0711ba124de2859210915f0ebc4de8f6113590fde457893707ee047c00e801701920d54a6943f78dca22bc49b91b5023e489c1fb88b89127034c6e843f78a161b9425d831b116254ec38b853b0d561714a0e88930fd24cb445d91ad242222a41fb88aaa65b5cdc44c522789f6551442287e9244e0d8444c522786aa0e4c13c8898a36b003c010801d002e043cba791b52c5a59bc45c51b586aa0d8c095917924160c0c48d4937915e1b940108017126e043ca3d974f0a0e46d41af92e7118226f44d9812b2a3d46d69738924926f4b9c45788c101fe0d8c8cf879d019e1df441c84bb136642e44de946111c6453c5c5890713864d644c748af926e22bcaef895d12493a7e1c3930a93570d8447e48af926e5bfc08f88af09ea257448d88e727923ef24d3c3af076611524d1d60512bb0e1c00e8017021652fa49bc11f115e0c0cb7f89372cde13d41d7801d002e2eec3f087e323424804a0e94e90952032c47e80bd1d3d24de1af83032dfe047c45795df137a0d4c8da48afadfe22ba48ad30b02c2463a457c8af122a577c4d94915935a5804372966f2a8a245c41c810b2e924a7c1c387c30a1a14bca38897f02de193c99648f7adea23ea457c5072c19047e47b8915134e142c37293e7126e5d3c07e811f12ba0ebcb7e88af28f6467c973879913564684b23831b13464a3c355941c922b23dc08f895d075e0c44a7b88af296e24dcaef81731356493448a86e12c8e489aa7bc11f12ba0c44b2789ab2cd253dab27c11f12ba0c44af1964f126d46e606590f8934b1ba4ba748f7ae8a577cba2811f12ba46e44d38311134a13ec4d59545108a1fa446b88f7126d235e39588d691ef5c0447b5745a372269c4d2811f12ba22bcba2900d13555d1608f895d2bc6550c49b51b9934a46e4a7bc937296f1cac0998fb8a373047c4ae801d002e46e445794b7135659bc48a810b070e52fe06591d2a96f46e4aef88aea7cf493c9d2947aa4bf122ca5f52279346379ea5e86b310ee25ee8d0941c91af04e47dc411f823e235ca4989aa91af235c4d294f7134e5d1408f9629023e04cc46b89a529ee269cba2897b1b2f03ac0a4497ba9ee269c4d188d72646269246bc11f02ee0e8208fd227135653dc4d3925f122a1b84185811f115e05c49f389a3296e235a08fd25f244e26ac48a893706da04ac08f920b1349235e91389ab29ee269c4d186b30af2159c36e925f122a0084158800f0ade005c58f832311ae06c403e80712ea6365a08fd227135653dc4d383af2c8e268c35985790ace1b740bb925f122a040c2a186e100420ac4007856f002e39cc185897b023e03ac58f832311ae180c04185cf00ee379a913d4f7134e497c48a8937244e2694185810102ea0574457835d2b3205dc3cd8e73240248a44bd5227a4be245449b903502ba1c7c457835d244e04aca8f89a2a4bf497c4d28937236e22bc095930913565d34905525f86fa497aba9c19711ed5d3e2859636a9ef5d3c8c98936a1d743aca7b574f864a5d3c45781712ea30dfc1d2574fa35626948dcc4bb134614cc27791b911ed5d361b788f6ae971ba4ba4c10b2c6d5d160488171115d5c1e29384eaa4f713dc93d56f1aa9a152aaecc0ff2bb1478689091e0ad5b16141fa9140ad4f142c38756a581aa3a62b45c04503254fee9fd927a9a8b03546a253f389ba46923fec00727e511961eb83b7083e5b643fe8464acf701c40398a60a4070404185953f2406558a49dc2c11276064a90ad291242957f60be85af0ed54e461819334a2d33dbc1a7493f820224fa365c6cb0e853c8e91892110916140c9c847c18f821f8a4eac39524fe48a249fc07309fe0c0c43fcf23024121f638f893e87fb01cc2e4922310fa)))) (q (q (ReplayFast.packedGroup 6 0x84c478866906c2598c7d0907f11520e1c0d9409b823e093443283ad11ee1b5404d95df135a4a74458409b875a093443288f7023e026c4c395df171a22a204dc3ad013614ccaef824d0efe21941d688f7023e026c36a83af0766125c22a8625253a30fc45d409b875a21940d8877f10ba072caef871f11723ee408f80170136125c05d8ea091ef06c408f89b9136242e441c80cf2bbe22f44a580bf120520be24b9406875b21940d8877f049a0eb44bd88f71372262c9e389c7105e3cf247bc5790ace21940d8824d0efe0eb436e885d11ee072c4de95f1135923de2bc856710ca06c4126877f075a25ec36e885d075e23dc4c789b30b9242e484690a7107a12a418894dc91ef06c4126877f10ca0eb44bd86d506aa14dc2a5883b108a46843f491c30d6623da4bdc9bf136e270c4d790b90d6625ec41d43ad83620eb44c489bf136e270c79e88450fd20c44b808900875b06c41d783b3075a26e44c589c71e7a1c741aa853710764684364873b133a189424b8454875b06c442e83af075a1c741aa80fb097e1aac6b4918b03950eb618889bd075a263a6b4c35320e91fee38e8541083e1fea6afc303245121963bf824d036221944c589891abe577c4548d63851a3a4a6afc98b0a0235944c7897f2a0a1acca0e88a9111a05cc926880912862442432c77f003a005c6af80170362047c00e80c9001e005c03f885d1ac601cc4324d63917a22ec03985c91bd11dfe12681b1023e003c00e80170efe35cc03f8d63019235a492f80b11b7a0c446e08073050202ac6a594631aa535a62bc85671aca1b74ac8800f002e01fc1d78d7b117a36f403980ff0176122c6b493ca9af7003c00b807f062235eca8288b100e61acc6f64d7b801e005c03f83af136651c49ea88c102e6532c6bd83b7134137069ea88aa9b7b0f5c4ce831f117936660398dd09ae71dfc12681b1131615146b188a900a225dc92f9505131d358e00e80171abf05ccb7e84dd23711dfe12681b1023e1dfc4c58987171a22a40d8898b2bbe263c1aa871d075e462c35586b3178e25fa5c6c4f925392b665e388b093470ebc5e389168eff1dfc27b824d0ebf12c442287e91f7a1d7c1b189a3113123467eb900f043a41e23bfc1b1023e1dfc12648c986c22e323bfc9b9062201cc47e836104f202f4413877f0729118eb0689ac87ef01f4209424d836225c41fb896709f2047c56c824d11a2118c2a588450f0223221fbc24d11a201c40d889710626005c007807d15b215bc2b383f702e649344b785ff0656172c6e04ad9849a23440d88971023e2294486c0bb0a020c4c76848058a0a5832231c5372bbe25d2126c1b1023e09344b78463100a1c7c1d984a10a6215144b781b112e2047c007856f0ace005c56c97210136243405d89591d52433c2fe4ad98766128429885450b9225548678959121b003c00b80512e4120162a28971075e003c1d8801d002e25d438e8d6512be14ec40285c50b9225542848411090e256402886291abe22947cc817301d658ba402c97112ea35944af86b30a761c742808d630e722434448888d0a1220144048ad912a9358e1ab8974921b140439c8d63110e1b7c26786e1019e1f0cb1b93a9121a042c4524d658a0658326b1c73923424afa231c24d12de06c408f84630ca623b2231c11f12e225bc4b3846312be42e441e88090d7e2294aef897526322574486446392e2259c8588463107220f43e188011ac6583428289549ac713f42e483d727f51bf61d783b10df9093612683f712cd1bf6284848d0df90fde00780172462255403f807307ee25642458de287ef047c918895507ae0fdc4ba871d001e007400b853d1abe0c7c45296fd02e613748ba431f82560c7a6afc12509925c821fbc11f001e0ecc250801724621c7c92f853112aa256409283d72e420c7e07f9658849b0fdc08f81b112e20ebc1d890ad063e20e441e806b00e61f0c40489550bf2105c20a84db0a0a12244af8959083e357c4ba93190499357e38f875111da193c05e818c87ef14dc29a89752dd6256218fc1b112e242b441e920126c2093648688ed10b6257445241b1865a047c0078575003a005c1fb86e5295e06c418f89750a6e42b442287811abe23b410980cb017a216c4528d6301be09ac6b28b8b070e01fc1264d6591da42b442287811ac6037c13e896f0ade005c48681b31ac9358e0398d630a1a25526b2c5f7020242b44228781001e005c97680df05fe09ac7c8949c9ac70ebc1d8806b00e65a844aa4d5f823e42b4422878111a2232603888ed0e0f02f4841431f865a1c1ca5781b11b320c7c464800f002e01fc2ba8579004200742b782131abe0ac40d995ef092e40f26afc37d2a1e5234aa848c98dca003c00b807f023e007499580cb064a15bc00b81af0aea00741098579004251dc1588dbd017a357c6b28d5d1ac60b5412b8d73119136f648388c5286a239a18fc00f002e366403f86e50ade159c26e8dbd063e1c5c96386010cfe1a1c342932b226236c2995c07300e2234a963c6e51b7a0c7c26e87170aea15bc2fb8668863f005c010831f021e375e1bf8017003a4f226ccc6e50a1a58dc6cc8dbd8042005ca87875706fe043a6ccc6e50a1a58dc9b995509acf14346cc41b18dca1c1c1fb832d023e003c2bc8021002e259c963837f2a1a14bc99582b11ace14340d8807d1b33) (q (ReplayFast.packedGroup 6 0x20c04d852301a240d445e40d182a206c404182f5137e047c2ba801d0ade005c33480d112050bd604181b10a460bd423189b92dd62674a4b890285eb020c0d882f51179148e041809b0362148c6eb88bc8a47020c0d885231372271c095920b06de240a291c09b02ee020c0d8811f001e007400b84630a464b2c4c58175117a01fc064807301763562291c1b10106026c6b289b102ee271c2ba8567133a190c4df8629075e39cca18898a88c7026c0bb80830362047c2319231299636f44c543ad8d6626b2068c0d11d5909b6103826c8107026c0d8811f075a020c2ed852302ee155426d85572996003c00e87d30d1202c43a888978a5e052a3e9c0170ade05dc19687d306fa06cc01085790562159c6b286dd07ee1404a6583a90646180c44b82bf029e029c48688d291ab03fc86248d391a6236446a84b511c5225e007801700fe0b340db80eb27ae234a3e9c1770aaa136c2ab87570d125af2291c8db075a04ac2ed89bd0a464af43cc87d32e0a23f22edc8db01060eb404d80510bb65bac4cc45db801e005c1fb8177299601fca2d897688171aac1d786b3178e26b2041c083075a026c08f85db075a054408f801d002e102c3ad86fd819202ec73d440b81061bf41d681b1137a054408f8579003a15bc2b38017019202ec7548ea70bfa102cb0686dd066a26b237ec083075a04ac0a8811f0aea00742b380170dfa225c46d805101fe266405d80c902a61e743be86451d163aac053867301b9236e08f83ad270220e406793e6912f04ac4db89c3241614dc1b690ad020a20e437885488dfb020c1d6809b023e176e2ed93e70f36455c98488090d5642d448d45db82564e0441c80cf25f20572041c09b036235942bc85670dfa1b7404185da90cb26bc35989c2810735942bc85670dba05dc1d7800f002e3c9c739885d1e723cc419180831afe2a9c1fa875f8d66263a37ec09b02ee15d42b7855509b621922edd0310135148e1b788fc875b0bd41d6809b03620cb408f800f0aea128400e80170192148c46096eb0e3e22ac9c68213113202ac05e82071be5148e1ab85db117205dca6585231155176e38e83af23161aac3598ad88a471cc41d7800f0af2159c00b83f71aca22a403f88b10dba0edc03986b31bb909b60cb826d1f0913067e78fb104563d32231c17501350eb604d83ad02ea22ec0d8809b075a05dc08f800f003a005c73988a910ba1724064807f00e635ac220c0bd11310eb604d82f5117222ec1d6889727020c4c2e584f9001e008400e8017107a202495487052c5a134c98488c10a6e57b21d6c2f5117222ec27c809b075a4c2447a88c0875b0bd404d832d001e15e4010801d002e0ac4b16830b06460cb42ba801d209a40cc109844085eb375c04d424d8aea159c322409b8ebe1bf41d6809b049a047c17a846302a20d8c46d80bb12961e8409583630a820ebc1d885091ac61bc4280964b01fe130403580eb082647bc24389af1336126c29c841f275e148a231c09b08c614242aa809b08c60bd437e83ad036205cc37885750ade433c2ed88658cd247e22edc8ab117615d42bc85671aca230436e86432bee22c2231c2f50ebe257445c42f58ebe1bf41d6809b049a047c17a83af076202ec4a5879b019e20243ef8463020a26dc3708305165614244e1871f0a02592c3a1806b0d564a8c20b44638176252c06787df12610bd63af86fd075a026c126800f0042007400b82f5020a58b448d817325960a3448983112ca626aa17ac75f0dfa0eb404d824d075e1b841828463117626dc0b992cb133625ecb23853d05ea26ba231c24d01360eb43af835f060a1b8454b87e3101248042ed8c3f2bbe26f443294bd09da118a61fc5092df9176e1d783b11172142495385db26c12e361468aeb860a0e524d5c00f0042007400b962d2bbe24924bdc8bb2bbe270a490c361238923de1b0922c8dfb1bf43afc24d075a13e43af46fd81360fdc12689ab01360fdc37e88f70a0a26b412683ad0622236c96e89bd06aa14ec1c8926f25b1236e04d88f70a0a26b412683ad0622047c00e8017117205e406480bb28c239d418c88da91ef09341d68311023e007400b86f12e9258dc45c817901920d8c05d8e7505ca39da37ec3ad0136093437e83f712360c4447b42f585ea4b6247bc501075e0ecc43289bd15d626642808865137a0144aef88b890cb1b841d78b2b0fc620244a194bd0d561dfc4d646fd875a09340078021003a005c27c86fd096220e441d80cf2342475cb1695df124a1c741aa853725b21ce435589a28eff14148ef46fd8daa1bde3f391dd27011b56182835f21ad0fde1d7800f0762005c28486fd091a0fda2edc06b27250bd617a94bc875b06c412683ad1372026c40289b1217220e406791d7117a577c4e3966f12ba24821d6c24d0362026c91889bf0a12047c86796fd133a22f41b1812b01fe5914481409b875a044404d448f917201444cc411181f60ebc36c84be813721943bf809b091e09341d688f70daa06c442e811f0a820ebc4bd8989136e26bc4cd83d7093642e42999409076e176c41c883d210e1bdc400882b02220fe24bdc8650efe026c247824d075a23dc0d8885d023e25ec32988f1075e172484388f3076e23ea4bdc1b1091e21744bd85c92aa242524bdc48f130e25fc4bb90b910721f0c08f9511065a15d400e856f002e) (ReplayFast.packedGroup 6 0x23f49c0883d108a20fc404878110ce05a2459d493206a4c24475889927e2239a0b4c90100ee0ecc2ba8579076215bc2b3816908f219ec32788b3120905a61d7801d002e02cc06380df06fe46dc096817100d605a4473896b2a4119ee03b83b3076211e486c864f267623ca288c51111fa35644818d732162143468388ed12020ebc1d8801d002e21143f487810cf602cc06380df2e9601ac4739607082e4a4c2fd88c48cf720fc43388450fd220ec8d0850d120201dc1d985750af20ec42b7856708f2436432788f30cf61b242e2890526ca4c2c17f92889ae723f468389010ade159c2ba857900ee0ecc1d888f11e16211441f87e90f02219c6b989051af611e432788b38e3e22ca6bdc0b32ad135ce476835507260d74b0383631132042c8ea95689ab323b447e9381108a1fa4683835306220e5a3edc64f11fa14dc3ed8d589ad35cf444c4d59a15a23f2683d727051a09e44804c3f8d1a19225b3c6892a251816019860485d313a41744ad992d25c724d6c385262926ae015945487b313fc1ec48d984fa2362469c53b11a50476280811c934b14f45b3499b89fe4f5a0b6c37f02d9262e1b3972292ff14d4a5f48c1803a23024bdc6e52d4d25762c7914091570ecc455481b821a206a104c7310411028e0518d069263576c03b4929a58201da486c72b22d9242e080967c91c75d0c88f47ff850a1ffa46dc4fb29d5236605e966491af0c64882480d8a6a2032469c4f324851dc605e8770919b04f4b4848c180365142455d36d00ed217627d928c903701e4b19477f81f65162032c1b300ca44a23afc12b2c720dbc6dd46fd825614dc1aa96e487ef0a3492583950a2e1f9c8ee90ac875b3cac21b8f24854b0a9477382471dc10a9612582411df9047e7908f0d1df65c6c77240cb9446286c3598a20813742ec27491e881230eb44de4077a96e01da041c4db23f101de04180cb0122026c03b811f128a24a402889330622433c9ea892e819701dc04d875b0549024604d80770106024406583f701360544041811f003a005c064892f0176003c00b807f265902460488944888314248d240cb8196020c03b89450136024604882a58136054408f801d002e1bf2065c083129201dc37a91a502ee1424497885d2a15026e03b8083054a14040658945013604b40b995dd088224a4188871f266225446b2890b127a1b846cb94ce8883026c04180cb054a05d44a242a591ae026a065c09b054a01dc0418441019624bc8db955712151d2e3708101105512f68ef82c50971118e15c82bb097d11060658077010611042318951100a24f48db94871215118e23193671279118e27c9717264111062209717010624f485c883d240201dc27c811d236e242a220c6ab075e1dfa152c09b00ee13e4041811f075e0ec446b892906220a94220806b08c6152c41e874b0d561d7c49e8505082e12f42e295168ebf235c041892900ee1d2c359881a8e9701dc27c808308c6152c41e88091286257448544418882118e29b881a88830c4427c83af0a964ac441e80eb101248048bb9173127a134ca5e881a854b24a4188892f1e1620f4900880110120f5c27c807307b20fe408c93430952045449e41fb8ebe25fa04dc083296e228203bc0770882020c45081fb01361d2c90888a9126e22ac1d7800f002e01fc0398ddf076e0a944584077a96e01dc04d81fb010646ac494407783f6026c041811f08c6269407e88c111a62524908914f125e23ac46683d709fe02fc18680772571234e37480bb051a15243bb80df00e201cc4668b8b125d230692784628e97026c2ba856f0dca19a48d44511a96e23aa231c441013607ec285922683f707ec04194b7128911060fd8463010611044a24463adfe026a220c91d01350bd627d93912362556a0fdc2f50136020c08f81fb0a221104231864f0e961afc450474b8c9e047c37293a306ba1d2c45588c12a224fd4997446388c621cc450446388c621ce37291a888c71b942a4883908c514462888017003a03242a28083023e0ebc1d888d3092214342fa841700d621cc1d78f612bc624cc49e90b9108a1e04055943e91a70ebc7b094bb10e602ec74e95e3126624f41db892e90e7578c45045119c2a151424a8017003a032408f80830aea159c32188730dca1cac2208ea30a2222ec4cd85352c69144646980870d7e0d7428848d3915618a446048738ace15d4321893312a222844a480bb0c523a8a0fdc09b05ea07ea40dd5df12a107ee6eb811f010624740fd45db8a1a105a0fdc9331252118c41e8845100248043f485db127a13bc40d890b2e961434497807303f5206e47587d384f20d948e845db875e141cba595d5121613ec43940cb803a005c1bb81710195148e431873c888302ec22042f585ea026a065c0cb2a450bd6a5b8083023e148c4a485db125e118c41e92010fa6228417a86be8fa713ec28683af07625d2c48581011f4e23342fd841700d6046c09080eb0606546c49445db8a8a0fb424b80831292047c00e801711d6032caa88ea48a47020c08f800f002e148c49785db125201fc0398dd70106047c00e80170192228405d80631ab1176e291892f0502176c231c3af265e118a2edc8450f0255a405e88ea8a471224a5d4463a17225447b0893c85eb194c47541b180e2206a068c1390e560e14a3c409b810652dc4a640838362))) (q (ReplayFast.packedGroup 6 0x3fc92b871f249e0d7458a96871762193c0958e9318861dbc9188c39294a3042749c27b1d265bb4622482190422b3283fc0a3068140f6ad18e16a0734d3c4b2503382ee532a818d1ef089e4e220e8cdd11ee2074483a50059cb641e47afc2291fad3d7627d92b0898313047af821f1eb93d7e7af8f6c9f5f0c8cad34e3b89b2136c2e14dff9bfe352c08b8e3a9ee724048078f731c9139068028e41044a3eba480c9011fae08c471c4f5f898208647ac4f5d9f9e085c8034f4fac7e3d3c884900e9e9f53bc10c8f5e9e8b0ec41d9847100ed20a641490311e8a08641198f4e9e8b3d741138f44a06320a4a7c82392071402e0f695a09fa7025c10a8fb9a0c21d127dac725269d3e8619293ac9f3353640c94f91842202840a54f858a9a4d3c3a24e3781fe4baa716c6cd2985240610d82191cb523f647e8e2d1c6e086c4804e379c5a3f4c1188e369c5b08cc11a821d1c5910f61db843c9df7000477d4f21841a585c05081668b2f10942cb4f198dd249d417d4ef38dd20bea19dc12b06764fc276cc26b01ae37da705c56126f932d6a4983790e5632d47908ed90306167c70594a90c2e584400e82109c170de477993e31c16089478c4ed986f23b647c28ef3043e3c627c2c3791db232d479095af1c1608dc78c4cb586f200043958f19047a382c04b8cb4869b04cc1a6415786de055a041c0830aa93d8603989cc9e5752148584ae9aa9a42c2565c2f30b7a2ba2410cacb0b922aba009c2c72c620524009882090c7218c33c4ae9835a06bc3788ae882af02e4095815723764e02792c6e12c813c36295874d08f13bf615786a89dcf09e41b296549dc3480448580eb023904f6108946b041e04f42984ad9a926083a4b4c96915b23b841b5837114053b8688e89f09da30c3473b4ead89c24fba754c09f02dd3a9636f84cf26713a8e80a92b50e850ca619493f90e213a8627f880124024ef41fc467b870a19ea74ec58d005e0eea73bce7714e20c2c54f4e7786060c4453f4e758b3e3d0422687891b6e07a420c4e598ac256326c9c1871b2656b2706c59903d218020b2c05f02c917fe2cc81e90bfd0eb61d68e0c9c7b419c71e90369c8f1c9c39491bd2a6538f619c8fd69c5319b439d4e27834a0bea44cc3b1113201da70cd0e30e6938561b78b3a80cb16fc032424980a616b412497409be71b94285953b0b2a1c5a6f4d4051f3937861b48361142534c61b28af29a5b34b43378d309bbb138429387589bb70c9c70c43c78a4e0f1a3b2c0530ec9375e29494449b8308d46884dbd84623462125c24b1a6d36ee6548d3d09523492125cd3d0df633fa0cdc24b0335365e16a81049a731ccc69c4d7b8a4a127c74d8789080a11626acc1870946128430b859f0afd06fe0e18d58833706fc16a85af033535ce06a8ca08faf1ccc63d429f8fae0a7a6b4c49f09be135c20b8419089e3a6a6acc5ad1c5134ae1f6808493570fd44d54c7589ae529a28cc5192d1d25ae294814c922b00dc25084a50126596a483cca7022e31ea482cca5022e31d2481c4d70a61240610c8e5891fb23f44808e27044e38f2480c23d04523eaa47ece471f6a089480548fb9a420fd469548f3893e14c2478c017003a031a173c2e505ce5c1a476d08b213a10dc73448e7877a22cc3b788e691d75a2458748e782c60e740bc48c5ad0e0e22459c39d05291f6e75e8dab022e3f223ecc01100360074049910e86830d04af3467b8272513a33bc0b92c1d05a6459816900ee198c33b88ed06fe1d5c27491f08cef01dc0b487d9090623c4462890708fe23cc3ed89030cf623f427c85370a9620ec2ec867711f620f490088011012239c08a8311268645ca473c16900ee1f64241807311e12316aef88b380ee05a41d983b11133007400b80c70cc611e23edc07702d24d540b480770cf623f41d983b1003a005c483866308f221ccb5480c711d60e1c1bf88e72cde23b23ecc93102d1121603b848526a519ee03b876f02d119de35987d882d301dc0b4867711e611f42ab807702d219dc479847d02e622aa33bc1690cf619dc48181731ad119de4808677120e18a42b385750862190c33d8169001e005c372974f0fb623c403f80731bd51f6e03b83af07660074869881102be07e233bc67b02d2240403b83af0e3e3ee409287db0dca4ffc9a9850b122a3d84985974f0c9e120444c88fb06ba03f4478853909e205541db87990f3a176443384690d5654ec33b8eed1a0d1f6e0b4867b120215bc2b38903116623ec46285510a121f6a462c67b120622cc47d8169120201dc2b7856709021f6e47885fd0b920edc3ed48b382d21c7c7dc83af027e47ba3edc3af211919ee0b4890100ee0ebc00780170cf6463c2aa89032c46140c43e88f111f617241db807f00e6376a33dc169120201dc483867b12063594b1188fb2cae23c233dd18f02d114461fa8de082d3144433d890111fa05a44788f0b107e219c42287810fb602cc14295688fb7240403b83b3076211e432790350e7a241a33dc9010a2205a447888fd1e1620e406788b3120e0ec403b83b3002e007406387db08f105a648082850a22007400b8169120619ec46280c68cf723f4288890100ee436447990af107220fc0678867116619ec48348c58a1a23f41d783b106fe46dc0b88e2111ce02cc858883d108a48043c08fa701be5a8c46241698a22) (q (ReplayFast.packedGroup 6 0x15cc3225315972e2e743598b9ea623000478e4ed7845a3b5a8d1cf1d23463b5a97cce4d1ece08ec82352d98c5618c462452cfadae13c216cc2d915b54b1e2b29374a5834b04315862d17e14b06606863117d94afe3188e6ea57309f413b8ac4a563413498e9066a2d701cc0388a9287fb0ff4269916aa55f02f492152a9a5260d845a34e278de6389a951c26f072d4a8608083110f820e426f4d07b1bd23a6294ec6e1060a1c128ecc0b90176476209bc13702dd4a4e1af836515d94a3658b820717654a2637d9008a5070c146204401880217f2705c38920cd1bfe37083051e5d0c3eafe87b085130a2418746699c165acc334430f861e4e1437f5281962a1152380c6e1060a4e14380481990321e7293ecba1282628926c3c3911b0e4dc237ec3630df949de790972ea4df578ca4a518186324f0223bcf4508ed376e3688dda9da30e2c76847d980121f62174c4e305d13a7621b8e9c9dfb1cb477e48c18022230286dc65f0cb6198c03b857ea18f4ffc32d865f26aa01dc8c0411589fa045277ac1711de9129e1f684a690270fb44094b2d82662cb26f7c53b21b520c60e4883090bf0c9c42f474b8a021d2a6bac28d218d35166f78d7501ae3512882c28d2209206640c92429adb03546b6526593c202f4519525fa73e27ae4f580bd1485490e20f935ea45b1a3c498492187620ecc4905227a4ce4c7a233c3630f3d068e31487f9234210e49a68736821b04340d182f885cb0b942334d7780e235da6f0cde113d90fde181836707ed487e038830d0241484613c836127ed477e3449070a3b7198c9fe51d1a1de4d5a8e4d6fb2a214716374831b0e2946f624f96d7224546ee940927c88e711cc03b44f1a2421912232c4f108c946e6137941ea34708ec704518b86ca319a874c5f50a1a43a28bed583092516fe23e922480cf13ac2df8066a2ef4cdc33e51758cc64352180c36504ea0c02790c28d2e593bc67908ef0a2e75224a7441e383e6078c9b5516d8e5251328a0c901201d44c61c290d0a25b1d5c3aa84e92ce544a69d2838509d249a288fc4450a6122661d98898a23b0c6c38885dd0bd246248f5938ea22f468caa250df802a003403f90dea21347ac9fe510584f227a286bd43301993d9605e8f648e834ffc38f86cd2a7625ec3a083272279434ea74927f26690b8e18192af29d10a8e13c850106220d9408086e1127e0e547738f2f0fbe1f8c3e4880924020b8cb2094e91dfe06642c293dd05461f1a862d28301b5429e1829334a13b07f4ac48200831b194c05e8679031a037431292ce900f172c94584d32c811e563ca88068ddb1bb417b50878dca420e7a395c89c8f5a5c24a4c478a561d0a622ce472c21310e807839d20cd310627c90a698730d846334c1188da05ba0a3c14721592fa6295845697634a84a394b6f850a10ba58ac6372d852ac68be8942946b16642d18714932b392c4c9d5af1e9d248623c80768d9f1b3c38846bd862e1b3493a86bc8d871b943ac46bd862e1ba48ed949b0d9a580c38883a305f61434b5f921a81371af4620809b146a420c5f486c31762464c622875b013628d48418be90d862ec465a809b146a1b0c5d8924f162a0dc45b746c3813628d435e8c410d86311c095920b06de2c52361c09b146a04ac8418be926122dbc0ae835d261a1e6c3e59201162a1b0c622811d262203ac558832312151b0e35e8c4109f6026c51a812b21062fa49848b6f02ba0d749868103162a26544c986c327fe310ca108c390cce19948c09156813742745f48c11176226544c989211886026c1aa9495188d24866088bb1210e311484e8be906221af462084f9096221143f489211629429e25891b1152d421e8438be9213b26544c9970ca10f30445d8809b06aa4b9c6234c11870a3044749d1f102e213a488b4c11adbe2fa448e8c4506221b84080838528be0a6c7738b148d7b421c7498be9182228d435e8c47211a2ec41aa809aa11b42ec27493a4a10f30440b98a3493ab1cac4ea4ead82e6155a749cc1102ea28d2608ce9317d21af46238c11188605dc324862b1e693046608876f187130467498be91d5a11046084ead817603fc2a184ff00e60f5c9bc8ead188a5c3c26a4ead9d2646ac5f446bd932a264c75681750d7a4c24a498a35188a2dbcb3c8bb09d5b2fa484195cb1469275609c8385274a3ab48684147851a49da04fc28d24f1026e8418a35025a2c5413c809b17620d8404f8c4102e6572c926918f188e2dbc622830302022cac4ea87e30fca3044900877d2c46047461c80eb017a487c0a3409f962a026c5d8836104f249941c9409ba10628d404d90871881026e1c2872b025a05cc903809b1c42138c04f508784f2421c62384fb2a8a21143f48c6706ca5b7a843d083146a5cfcae58c4518820c449328396a107421c623908325ce3112843ce93188242346218b1506d209ec37e8bb1210e5b7a361d3ff26aa193c61c8b15017e1b0a846ce93188213ec84e80cf107255148468c46a13b420c62280ff23ae2ec44398b150cc644b461c508d9d2631048418c4501fe4ffc9aa864f18722c5405f86c322593a4e4ca89931d26310c8418c450a161b949a9971123924232749d08716de493c5d883631d26311c07f924f176242561468b80a11b1dbc61c93d5182212349a950878606040cb3f8b14a1070c44b448b149d27) (ReplayFast.packedGroup 6 0x2c2c0d18ada80cb3a64128917507da0b6495480bd20ce2ef45bc81610606413403281df1f3a081c1318fd71fee41ea032cb791a320ca455d86e50a1a065c0328f9c85b309ac3358d171a362bb456d8b2106be0e4c83887df0d1e1a24348907920f641d4305858308c216a43a586572b261742128cafd17322d5c1b5906702c63a6405e8bf50cc645d483d8bdf067609441318073201e3e740f08dd084bf2d5c57e95790f262a6a0d1c35f127d031605b80c5026b05cc78f40c58a9e02dc0d180c5180a1d8412340c5a0e203143728d190932562c969810b1e3e05840af8134818b41c409680c5021652b41c38c10818b068c3809067026a0314a8987570eaa1bbc39481b3289a5ce457e929315b504d683391d3225a3a6409a84e90212199c3a981b30e4e3e74158825f05b240da380c35d0e0209f4123470195fa2ccc56d83290ec20c44280870120b21b84080900f209a0b8c35587df03ca03ac8fb82cc8a9f125483841a382e23c7a05bc0b703461ce498f92311e3e1dbc37880cd1d321a742a78737229e02146e887dd817259ea39bc0b901764e7c0288b128a9f153c8a780851ba21a960388f608a9f033474c8d1913d60c4482686a5017a277c03990711ba2153c042888503e201fc807803701aa396a352c9e3144e09e4039900f2286374234ec69d017255c234eca19017a277221ac36725410cee042916b1ba10ca6768832b2099074e5b88051170d068e0d191ab016e068c78f86a503a6124483841d391321b949aa8663281e5aa4393872906ba0e6c1ce8c432562074c2fb90df06521a742cd864a83a702146e881d3048b01cc55441a3a656068c21a87371f0a01449468fd6834702dc3fd87dd132e3c7c0d18c6f170e1c741b6833b1886091459949978cd6543c33180cd23b23a620d1c05103451fee52889972a1e198c4f38a41019a1fea4cbc9fb06164134191894793a201c46e889d113f6279ca7187928ff702f474c44678256119a123c295201d02de05b82470ff524aeb948bec910f2bdc0288b008ff71c7c3a291570b361ce49f596868fbb2ecc0288bce8f4b088472d4247a6561e92122c241048a091c6f447a5816e10d497391570d564c243d28bb318962afc5b847a580a21cda21ac43524711ce64b48e0a8e6f3e147eb84c9979e081c599443593ce28342a69572816f3c7c21a80b702ee294c51b84c8886b02dc21a8f1e8a33192496c9078886b05dc21a89bb137a31340288c6f20e21b9424c958b28ea359c59a8b89158e3eec3c94435871610d46248bcd11ba31ac3728b3106de310c95c8d67072110d621a8bb300a218a45e7851920f110d621a80510c52542483c8887019e1464b1c8b328a331b94ae48f472b1641c221ac391086a312c28c81a383462dc228cc37d2d76419a21ac999132e1b94a3a8d6716e22acc1b6828b18850e4624c907083470db418592b081f31acca0640b79e3e4c7c07c80b70346295c51c8a0f07220d844f44391886a295418883910fc2468482d94e50d56587c52444358a7a4d4c21a8105220a403c9fb82970d560c84a9d443586062eec08087e10fc64684900905b24521aac516897b0bf6103c8da89d2834710d40d18de10c5213263249078834710d498f906703460a3482c900f20e21f8c473854f1012480474c84c914b20c446ba8807209a28c44eb81df21ba07c40f281f31f3a29146e88f7120ea02f403785188a3b16243d287aa89930a34807906707121b9414b832117161c5c51881f51b31068e314853d20f2420c82c87e123421b2439b873b14221acc28e81a3141510d6503843506c2278221ac28d201e4c7c83388e71d3210d451d8d7524fa43749324435a0ce0a348078389263e142c372829706422e2c38b932d03ea374205bc43500a202dc2648bd50256478c59c44c9899209961b18264899313244a4894717a61b94285873905fe0c349478df30e2e2a3436085e50bf64fe48f5935f0cca4ff239cc0ff07221f7c3f1932524022efc91490dd1751132607f917923ae2e0417f87992342416c93b86ab2a7502de21a80b725ee419c264828d201e239c4958e98816f18a483c90830e720d8c05b47398a7a18a407f828d20b247f43cf4435886a2ed4628966b163110d68f2843517721326146961a886b419c21a828d201e239c74c80b915cd10d607f909481f34c7c68b8d1b01f2287c99a8a171446280c83c853d0e3a542483888870a9e132409281410ff61f7472d8a19086a12048358a150b3a0f3c039803d1ba1132650f933520f234648909123237a5cec2cd907d12f6032a07cd31f269a014407c8b9b181a302c07f812b0e3a14f49a9850b09922fdc2408be109fe01ccb4d87990f364684900873902421aac17f928e81f34d5cb69835d0c5241e47b180f917393d8e2858f62a6bf124c8384f638dca3d1c7b15357a6be4d5c5f28b9f0256056c58153578c5241e49ab8b9d21071b942859082a6bf419c28490dd00ee4d7c4b98c0f173e2fec37280ff0256107c05d93a12cce3a6444d88e720ea19c4807535f8c5241e49ab908717394d5ea2e9508a69b2e4cb2e812b17da4c7c9a68bd902b62bda9a6d0dd29162f9a99cc085266f03646e85335942e18a4511532d80e62892995c1771e3d4c864259136946f293c3148a36a5b34b64636862d18994c7e0bc8f1e823f000408f531d8aca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14746d3408980620224acb90752b4e076c7ce81b50b3e403c01b85451a3210840588fd701264b0c1208e990cd606fc3d8883520e2565c83a859f1f2652d4835907b0b0e430432c845f03310226018803708423d3a018cd19011200c4020859f20e204d634792c3016100c68388f71011215143478135092a1924018885504a3166c8ab413f9b1e556a018cdd10c92094483a813f0b36075483e874320d614acb4b8093016200fc7638031286e5ab209fcd19027e191a128cd190aba04fe89081411e3d02260448041201e3744058809304a102266e8900f01ae0e4c7a7400581aa001401b82e90112079c7ba80b0811302247b840c1809a41d40de842d1f39022683c803708425b2a026c6912b09001606a80291ba2097c02082e92bae41d404481b50392075c9f08db703263e74826907d20d6158488a82b3057e0eac015884f1fae40dc7638e9902fe023c07196ad009a0012044cdd10a8a41e409f83ed2bae41d42c18041084202c47eb80931d32013412e8f9d0b5a1ae412a8da70cd6106c3d787b120d61dd441985d720e2010405881310112151424a845f109a03043ad814884bb0104058801103b2064c2b081ae827f446483595d720ea160c020842101623f5c049860d1d3241c424c84910cd61a2409f845f20f621442d4825d0ca90ba606a825f00821084468425f81aa3dc483c8d1904463f5c0e8c097069104d67b88dd11a3206d40e881bb039e1a447ce904d092a12642dc859105d20f7c09a84ea84b319b48cd413f8cd61a44344907520f60fd48cd413585d6495206ac0d5026a41ac12f813520d6096474d813f1ba1096612c8e5b1ee237441108fd71f460fce0698e9884b304d483580d504b2097e203907084b341e472d8dd104be04d48358e5b01aa14640248e9b030637441d783ed0052151468c9071080a41d42c184611d322d9c83d866d03363f5c4188f9d00c203ec887419b813a0d2209fc77f01f60fca09ac0d507da396c09f8259030600ec09a900f046a41e42cf9071081e41d42c391410326230c0da807903b607ac24186811f3a413403b907b221e4a5c15c8851206e1ea40cd413584b204fc09a90790723167c7a0413584b204fc0f380d51cb604d4838840f081a41d41148f411fae168c444911520fa026c7ce84a91d8e0afc8268711038e5c4c55b42599cb63dc412c822d201d04fe72d8dd1027e097e06c900e827f374468c825904be167c838868f0c92191c1c8861322421d0c09f82c107e73b1c08b904c84bf09646e88e5b01aa0fb483c858d1d3a1fcc42b82291fae44547ce907104be41d40e485ad01a6175474c866d26f641ea12fc69103d20a4a12cce5b1a323dc428c907920e21a3c11086491fae4e742a640d584be09641f9803b201e396c06a93ab1d310fce12c8e4a867716cc0f7880284bf096480793371cb5096612c825f0676396c83c95cf0a310cee72d8259067619ac014854520e21a44344907b07e6117c24843f3a0ea37441f9906b2232146611d8f7087e7182c2d490c90b161fb21c8c14f0c920b14046d2090295022e046808b07263f5a12cc0290a8a0e420e9c59d27b504d621b9071080e41aa032c2d7261d00a6014806503a648c412c900f071e04d41f3d5af2b4e3d3a1c7d00f1a3241e4468823504b70d2404b8e5a84b34cac148425181ae3a620e9c293201e4cac54e4135a672396a032c02900ca074c09a825b071e09643b78250871f068c12dcf1f04b604cc38c8d19119a0d2212dd2310cd634644738f6f1d323f5c12d833ba0f2097e347907084b7088c7b881e703d2076488c8dd120ea3e74b0c85830d71074e014825b04b2096c80780650052074c09a90dd019a3a6434e91050a1204cc68c872b0a62028c1a787370dca17ec4bd82b70e2d074e9af825b201e019401481351a32097c0e9833b13ba09f450f433b925609f4443425fa6be096c80780650052346439581d31e420c4482681331a324e744b28649069e0acc414425b80524cac14a4251819a1a7474c41d3a6a61b949a4402980ca493c014419987da1242014c1d300ca00a405bc3771d2500a605b81d300ca096c5ab8afd0052097c54d8e99032e02f41288f9d17ea55ec86a4029923a2bf46038b570cd60c2c826833b036a07cc0ef81f103ca41d47ce8dd11ee216240cc802900e6549a12dc1d300ca247405b825b232a0a44807425b84b60f9c826425b8cd6068c17f81b51a2e346c13581f103ca07cc0ef8dd11ee241d47ce804f005216242d6968f0f461e9c3d48833261e096c2e985d506ca0fcc1c7874b0fbd11860698e5a80ab16c402a819c87cf0c441818b8687273e8c74c41d380ca074c05b42d9806e05320e9d31f249e0b641c9837920ce464c0e98371162e0144599439393ce0cee138900e85b30b6498f43298cc621ca16cc26b051e3c7c1cf839d18864134b7082d9249e251c1b8919303a50b660b48a6905b20c1c56d40b7816e019216cc9e7162e01448bd8b32816f34649ce851880cb02dc09a806484a302146e8824580e20912062c037220d019606280b700ca4bfca56901120e22d9c34088d080cb031405b8f1f02e20944032816320ce4a4c9548ada80cb05c4128806503470a04807406584a209ac0328e9903464aa405e82d916f224fc60e42d99d32198c83d825d04c63f5c7ce884b08f20f9ca6f41a395da) (q (ReplayFast.packedGroup 6 0x279e9ea91cb2bb1278e6078bfb0a82288a4f0d287023115061eb85410a0203fc05d93d52bb24de437c84d493a74ed49bf405d80ba43ea401c53b100527469f38ac9230526ee058938d0126138c87c482d905a1f824cbc501062253946f3889109a6512a4a3c30b02092506189830716b503e607c87fa9257127c9674907a3421fea3b6c5c900e61db491149019c3a1f8c5954893a2fe49ac3279346910f1b8496f479f8c560a0ca23879f0a2e47f2442c30d1aed220e1828dee909f00044a0484d80e60a546d8483786be34c2233c0ff08cd20d63ea9299134920b68d0909a900714f404d47fb8a763c420decd6b1aba06f46ad47af89522f723c9c5610f251e9e25180248f47167c32547938ad6192a3bac12f0a611d761858b568e732ae48e34737a0da37241fa90688e33086c72a447387620ecc23946338b2618ca386cfa31242185c0c3923b23521532353c6170d4e1532384c2bf2d711c0600894b88d730dd4107422d997e33641168c908d4f1c9409e468581264e6a32ac655029d1a060208b588c6748ec3194135826a170a32cd2d723f1195ea6b8e088cab053409681788c6758ec3a8460f80e635e2306c7512d5e48ea305c3f5270e3daa207cfcf1e763952201c3ed0931016602c888281131c24386959b08060212040c39f052d00a601d8029081e125c040808920a118167a095970b461c42301c5070a1a1e222ffc37d0749174e28680848ba3166489345b98b82273cad145b185aa33b22d4c90719ed088e7e1904704463d9a2c8c59126ba3e522c8c59103763cfc7b345919b0a06e46df458d94c202f4552458b873a43aa2c4c14521d516060398aa28abf1b0486d442d885a41ba0d5c2bf073e053a003c1ad0356158400381928a9f21cc8b693fc84773a5c6fa823b1cfd1476868934f0ea9146633b89ec8923239c0a444619cfe088c742445f9a1a009478d442d9f9e088c7b6441b8e4252c4ae344058282186c1c743f381721a921e7d5a103260c94a4143bf850209c413f8a5e87274cf40b7438fa9c2009219dc5b30b32180a175c14507f50ba61a286a70561097e01d957e84bb21ec17c425b8082012422d41a58e561ca48f59533034a0e22120c4d909b6170ca3742219bae32420b2c09d02c9075e0bb814e83ab3a6c20293888333136423c417d8882021209ac4d90e1d03560398aae8117058c0bc40359a2a34242548ca680630fb4249402b87da0f3a012c1410a6100160158005011600142188031004a00ac09a83911ba21a0c2cf86110c8a00d483a80d51f3a34640268fd704d641ac4d58253052a310c78f40358b6600d209acf7120e200ac01280051a32114472d957d009b18442a6802d8e5604f2015c135000a00c40129079005a41d4015804d1ba2079c0be8db708b905f60f3817b8d120a4a026c02d20ea0014018802520f200ac72d83f3006200940029079005a41d40158e5b26f63d7a015c02b1ee205ec6e881e7009905ee0158f7101aa3e7483885c11fae10c4227906b1356095474c81298d1211b492382952a5e04248f840d583b201368ef8292805b00c4012802d1cb641e40268f710b3207a47af80c18c3a3e62026c031004a00b4025ce5b047641e2016d0792bae3dc4015c5c12d9500960188005086200ac01683911ba2009483a804d1f3a012c72d80d31d323e8cb9c89ab20d6022e2269070809b00c4015802d03b20662012c031005600b41c88dd10b3e41ec00284312bae07a472d81931b6e022c012804520d63b1c1d580d51fae05fc307804d1f3a5ce42d7804f02521eaca1481c5209a0b04159907d206e163c060412982fe0eac3f7875d077e038c9f2907c809b00b401895d71cb6456c0948e98805b00ac0028f71005a3a647d1804c805b3dc40be907503aa3e740de8589005641ec002804b1cb600b40bd41d59ee200ac002804d005600c47d18e992b5e396c44981e1033341c4347829282fb3dc40158005009a0356018802b1f463a6406a8e5b0253034c6e8907103ea103c04240d5ab5e00aa026cfd70442396c025c45120e100ae83d8031000a10c483c860b005601347eb817f0452088c72d8f710082575c21981e71e8241d483e8db70ac216042d4906b0756012caa380d51f39012e83583ab20f241ec83a907d086210b47ce97390252012c02980811d325c2ca97404da0f2182c218804d03ce565c7a091151b6e41d42b185810b463e7483585a922a241f40be83ab1d32014c131812901ab071c82682bf05660354763412982fa19b42d4860b217a53b43d58837105a1ab4319404da0f234647b8823b04b500ae83d90790c1600c400284311ba204d40948fd702fe08a472d95d720ea160c2d4819920d65864026802b28ae06d40eb93e1209a41f4159869f206d06662279070825337440948e5b07e634640cd41359ee241e41118fd70476396c094cd1903a101366e8804d20d5035681b80c1877e1a7c2af4031a0e20e3c00284511cb6403cb52838f000a1144018900e8113015c0404029881e00a2026d6191ed604a412c40358e6207a470685ff032636dc1f686f50d9a0114835907d0c0a3b1a018cfa3120100a6342833a800b00a406a80050062022401a8f7103ce569a01ad071011200c401b80b101263a6404c84211fae151468c868f009a030409a8649092a41d40ea969720d6504401a8f9d0b5a) (ReplayFast.packedGroup 6 0x578c1db8dd92e66064c058816c890b12142ff42a591a214dc2a2800f002e17fc458807f018e01dc2bc857d0ade159c8ed90db0e562484b5480b30a9e0d7404590ad10722114067878126a227044528955249a55a40b481b305492706a2d88a9125e4934b37891091a315142ff807726aa003c00b85ff116201fc06385790afa159c4c790db28b6248404596a8917301dc1d891f4916301dc1d790e88d7b0d5461c45ff8aea159c2ff92e70c8917fe2ba801d0422031c14a876682db0074a7e868f11a1031e1d7800f0aea008400e8567002e46ac35e80c7232656a40b68171073e0e74372889902d222ac32282931ace12640028b2f028a57544588e7d2bae1c4438b82bb24ba17fc03189448bff0d5ca80892482db005c010801d001e464cad486bd0aea15bc2b3816d000217fc0b4889911e206cc3228e791dca095477d416d864a5d42063c00f0aea00744e080c7016222e2063d193075e0ecc4e0845502da005c010801d001e56a4745807709420ec47b180c71eda3c3401292329edb005c4e0801d0042003cad4856710520e8c740c323032505b603b817102da0dfc23696a893831af403b85750762159c32591f50c891af635e96092c061144aef88aa8d7b3db400b8021003a003caf195a90af215f42b383250d9a3e8435e82b12ac23dca35ec6cd2d720c9493a8fa1001e159c37486bd073a3a044e081929edb052c36692089d03578c00e94fc91a315d400e8211031522e610888fc9163003c010801d002e22c445c88bb2c561ee445047679d021d9c4684f679bc242b27b1c27102d13d8622885509ebf109c8908454956313e4558942a971b0d7c5c64f578e5604cc8b4945e9e4304cca668725219a114479046cb8e3e1b2a7a8d1af2a893cfe06b95c09e7721c485c4c4b8322312a790c44b27753c46880814c9e1f2234a72455fa79e21cc3da855e88cf0d542334b5b864e2d6a326c6ab0e6645da1fdc64d01f6591c0a7844f07f53bfe0b9908c9dc31f7c3f387c323ba3f62437c3d709ee03fc4378f0a8ce309ac3388f5a9dbb08cc10e8fd11faa1bec7e14e8191a208641198ff29cfb5b5473e8f83044e3d4273ec21f04723fca5dfd01d177e407a338c671213137e61138e7c9be337e46f8823d1d0137e611c82371bf1380e7018239046e383a701ce03047a3b72760c23d20553a761428ae89d2f08947d64e939c0e38241158e029d1f0274a3590f30a613a161a192f09a530aec6944e7fa07a20a225ecdb70979195ea6b95770cad1f7631595288d4b1f743524e758aae39cc2494e71875e01dc23684549bf748647c443c3878623c486b45cd8b9a30da594d65126a128e60b4885b12910c4e1899343251513161838eff098a13d49388b2881b33a3c51c80d701b237ea6fac3711bea51ca706d3210425382e2f29490916b01e445a4df59dc21e6a6f9c2cf01ce0b22544c6e1107a52845444def8dce1434a244adb95b6283456d8aed06e22d1a6f4caed017228326f0c5350a66026a261c0ff264a3d5c3c584c30241377e27d8071262d37265298051189923561b688d495b737244fd836f15b537261b696d09b4f563c81d4d939bda377c2548d7089ab02ec26a4d79a4764e8a6bbca53189a01446374d6d9cde1ccc738485dacda21726aed47321863bfa698c0710a8f13ec07f85469a530ae48f34d1b88aa56bc22b4d17975a5c2c5e145ff862e17fa628c235200d0ee61dc86b51321312e36882ce98871e2402382c8987742041988fea982306249484bf79e2e3c3c16a8ee8977f19b48104bb39e9e3f4c725428b80e20a2c79546ed893e499a155c2ab0dd92e2eabd959d0d292e1eb89904c970336dc2314b798d5603ac1674a89907a20241858a89254d1d76188875c81db10a407643cf80820f3a443c30b110d250618689408eeb12943ba42598b0609620eac1d52231097e0ed825e83a7114c0e9418d84fa06325b8c61d1b25004e91e80128f8304043e04b678a6a4722124ce751d35070e0e1824896b73bf49fc8714950f212c2a6820f041a568c050845b0ac6002447983d0918b1c7c46248c9aa7e2a1c9b04137ac2e04dc106451789f60c0c93c95448a2b145c28a88c896b31d7c59847b5864e1b44a3f41a58dca0c9c3da93cf0bee43f43689365188a1d340d247b58bee1ed2599cec1203212a48144b21830e52cc8764a638a6618ac53190b8963314dc88b451f8a6e147a4ecc31b0de2447493a90548f7313bc47a47b586321bc49e791ad21be4d9436086d11132436c0d293fc8a3f509ca98423f840e18c4055823f0f6a1ee43e8880f2e0a147c4ec4b17a22642ba565cf2928552b261858fc8957702cc97f4a6986da04ac05c8a692e092ace3fa853721c642b214ec0011e69045603988091002480408a829c95475adc57a47ff89ae0d249a7910c8a270a1405580bb083e03743ff87770a2e144a462c8c526352a7605e89e4904f209c5649350951b07c438b41bd817601c40de49e393c62f92534d2d128f912d605584b494c32b2ca874a5f9fee147221fd299087d29466948d3f086e3272520c0bb264a1ddc0558c3a8f2b13fc3ca96d8947335b46ab4a3781564afa4f0c4ff00e64bd2416d5f3113a0ed407589e12db113f6416956489ab0f5c27e854302061b8426a9378941f0a5481341a5834a09024f5c65315e927a687d965f280d))) (q (ReplayFast.packedGroup 6 0x13b4282807f0bfa126484b908b1bc63d140e583f50c9e25dc4c4828d027d07ee00e8567004215d4321809112ea25644b792f3100a1262010c01d0122583426d8d65004207ec045875703f622e41d985750ace191473841fb812201dc00e8d65004205e4aee812d2c1a13741d88f0d02dd00862b3856f0122031cb068505117217f41d7800f002e01fc26e8d65003a05b401090f91e623c9c6bf81cb07ea25544c7900d1151008645c85750ace19148a8829c803b007404880c7001e15d42b78567002e58346b282f50b9214141e18987117201fc32285fd039601cc6f2401d812258340fd82f5049a20f4404816d09f20ebc0078021003a005c5e386ab216a0574239962d230a2282239c1fb02da024417a824d107a11cc29b800f003a1d6cb148f330162045445c8a3888e70244b06850502da13e41d788a90eb62f1cb1486ab02ba24ba17ad3ed012109360fd942b02d907ee04880c72c1a14144c7816d001e15d4010801d0ade159c00b81fb124a46dcb15875b0422226400089c30c8a17f446f41fb81225834282898f2aae05b60638111138e02441d783b32c1a359427689b90a6e2f1c355816d12e2551441d91a123862534099872b11e505b61d78091178e1aac06381111aca26e4b0684ed138e4fb445e815d129a1684b14415d86ae147a088c111012302440b6815d012215d42b38645125257fcb0484a082db1dbc03b409182ba031c03b83b302da024412681fb12ea25c44af89590d6625fc4aa884302ba05b40fd8975018e25c44af86b3049a25642bc85670dba15d432191ff12dd07ee0b4824d02ba01dc1d783b307620bd40fd89b3134209e4247847908e64da4344901b131d123e0ae809103f626cc17a90b9108a1e0413c8077076602cc06f884328e107ee17a854f049a02440fd809b0d6613e403b9545156220ec48991a129ca490449941fb85ea02442a784f90a66057403b83b3091e248477c80b30a9621143c085ff03f609e4ab445ff812214cc27c854b107a202441d91a120b6250c2ff897f127a45fc48b45ff925e45fc488448f8bfe0bd617a860f0c9e031c0ae8567049a02442a784f90a6615e436e8077201a1d3c4d7848f1176152c84f883b08da468489494e5129104fe09f933a8e9f09ec27c9545108a20fc3f488672e6e429c99d8933249e244a17ac0910a9e13e4126815d13862684aad827b108a1fa417a8311124a0e54927836112a1183e048854f09f214cc0ae89210a9621143f4860f138623c4a5690a71249183e063815d02da0244299854f09f2152c42287e9107646842b3824d0aea190c2bc86dd1a0e183c4d7809b0d92429c49e924f1345183e49088f109f2152c41d91a1075e1acca7290912156183c89889328c1f24840598437085d17fe33180768a9f0934063899d02ba271c58b8090849b01dc1d891f50aea159c0ae8645049914ce0ae85330a6e26ca126c0c702da057403b856f0ace093424789a708f617f42ff854f138e1dcc4b845ff9a0e283a126c0c702da05742bc85670dba341c48c4091818e05742bc85670dba26e44de80910bfe26dc126862b215509360ae824d0bff05b42ff80c713720574048896700ee0ebc865816904de031c0ae85790ace1b74916902e82db05740b685c9018e26e404885790ace1b7403b85750ade183c45c8645134e11ec850460f82da17fe0ae85c9018e26e404885790ace1b740078575003a2664058864b015639b22e4c9bd00ee0ec43158631136e47d44cc454f82ba17240fd448f82ba031c43289be82db15d42b3815d02da191424780c700ee153c4d394b708f617fc31589bf135e252485c871d06ae241c41d45ff8a6e057406385ff137e26bc4a4886521721c7470c45ff818e17fc4d887b9129917fe29b84f90a9620ec8d087f5158624ba2dfc6fb2051153e0b685750ace0574322801d001e02c424795fb094315d400e8e6f20f208941088ff282db15e42b3815d00ee003c2ba80210afa0ec400e801723ea24c486d80b10c96273cad488fd051e064c0b6448f82ba26cc2ba8567091e191425080a701563a2c4d044a182ba26cc24789c30aea159c3228533018e271c03b8285217220fc43384a1134e11ec4c796710c9e24840598b6e894315d42b3815d0c8a003c00e80b12bfe39ba247c077075e003c1d9801d1172210c05889a1131e02aca6442a5825a05cc0a5415d8e3e01dcaf1815d075e003c010801d002e0a94a6395a91a0e0a5478483b3094200947b942a5854a577c1e195e30a9e2264247454f818e26744d8894d117a13bc85f8168891f0a94aef83c32bc6057438f800f0042007400b848f114a22ec450828d1ece21143f48b8d2c5a5a1c32792a51b01123e15295df0786378438f84a1076614c409295e302ba42b441c80cf257a12161ae87530de225a21e1c0c7091e26e2152c0770ede577c152871f1b1a1d12152c0770af20ec42b385bf078643ea0aec485054a057424290352612031c03b83b30aea0ec42b392390c8e22ac478847b08f21d3c287947a890b40d444c42a580ee003c2ba801d0ace05dc2ab847d0c8e02c40e6814a818f01dc1d885ff23ea0a94063848512ce17fc4588987001e005c03f80770af215f42b3854f23b6436c39589212d52251404583550c1d153e2ff88b1054a12144c3899900e6003c00b807f075e00742b389bd115e) (q (ReplayFast.packedGroup 6 0x2196a7a8fe689a704b4269814a80ef0da405c807718cd141e14a8cae86ef05c4a9a837709a5131636690cc848f2fb446e8c0a847f141c36982cb1a520b3a090c35702410566b73939c824309c411f40b7848e02dca698a4f020a0484636916f16b22f3205bc12118da091c5988159149e131405b8bcd2b460d5cab944c5848e0564a9a8a4e82b30404598812118da091c53480b906e22f340ac879b24021f2c43296f7098a2b141918df5232631aa432c86516620484636824714d22f34434c14502660de4788486596620dc40908c6d048e29a465a8bcc86db079c1494121936a091c0908c4907162374635885f2c063e8419288651cb256da0aad6bf0d9a21a43a14121848e40d4527899d179a091c4708c5f02420bfc1918317158a23540824121949e03fc4ce8bcd0256048412383a306ba05543ce87bd16623e14103827101720ffc741864f2cbe0334b858c2d275601cc6cd4121933a2f3412389a1134e0b44080893b11c2546c460814918be293c4ba8125025e482427a836d261a1b34362879b18d60ac490087cb0dc20c2cab6812105be4ac41cc8333131124ee123893b06460a4a49dc99d179a2cc41038f85134e26bc49d8fd6935f0b4412389b524323e2414f885f159231aa49dccd30d9a0b14635830b1e9208e411b8fc71c561cfc49d49a7848e268e9848104934343fc123499da926091e602824718da1d861ac8004848f091c4c38c0516620cb4151944118d5091e6028761179a0d4c123499985020d4c1cb498f86ca2baa4c3d24f0209085e66989870432085c65f498799b2087c65e4951857e25424b8cc6f06ae2f3a4b3c141229924ee01f814324b521ae15382c886b705dc7c842d39c0e08cc707429f92ce168caca82c512a200140c980092b3e21ac07793e9057624ec3988971073a0a7c1698225130d0b4e9f487da853f0e2c1ad82251b3e35bc6ce8da105a60cbc14f435b9a9a35246a78d431aa20ccc169829f853e0d6a4b8c97112df25bc11882191a9125c64c78231044a25c24c7cdff043238ac08b8dfc93133ac408b8eee930f380408b8e5092ef37446d582251aad25d69f48fb892e33ea408b8eb892df352c1128d9a92cf1d242cf95a703260114b5c495f80e22ab24acd0470df641ca4aac2271f5924ee15f82c112760104b5c45bf8b7e25541138b2325123fe24aacfb71f521bec7d94951829e0524ad3959f0b464aca4a6c61d0afd003e00795589293003c6bc4945801e27620d2c00f034924f60078b209267003c5ad4633801e18ca20dc00f08351ce600787388cb3003c32c460d801e1832120c00f048124c6007955c84bb003c12e4393801e0e4a497c00f221124a600791d0924b003c9404921801e2c52367c00f0d9d246e0078ea29233003c5b84917801e3112489c00f2559244600791ec90bf003c42f4907801e4052478c00f2679238e007971891bf003cb7c48d7801e5c42468c00f2e19232600791809137003c44d46af801e1aba45ec00f243922ee00794949173003c96d48b1801e51b2457c00f22c921ee007887a9157003c46b48a9801e4fe22f9c00f0be5229600793029143003ca014899801e50ca434c00f2569219600792fc8f1f003c3c74843801e471a402c00f23111ee6007923a8f4b003c8f54773801e21a23a7c00f11c5190e007910e8c1f003c87345ff801e43ba2e6c00f21e115fe007857e8047003c01145cb8b9631c42e78c348b97172c2e645fd84323fb22dfd0250b7e3ffa0e7c5692d9106ee11e8f691e8607146c441b9847206ec6e181b91b2906ee0e781bb1f2d172651a968a8afb15f411c8d55039e393a2becd471c26071470d4579867a0b222baca4700a231822b7c1ad0f262e2a2b3c239047a386a09dc58b1051017e00784e300be04ec88180228a9f003c2758b8502be4392269c0ad015e134a299ccdb259a3292276cff51d7a12a47f044d3801e4cf485b44c789c21c4a250c1d92b3d127600796cf0c8a15dc30891088817102c10f87a488173dc41128e228097012c7b88e23047a3e0a025c04b0472102a247cf1f08e73b7c10f8f00881708dc73743c39c06468a1d9c1050c5a18ac5bb43b1ac922ed43158bb8833346940bb81991ce90ebe26d84e5082e113420c42fd9f6638d41188fd0813f027c25842f5840e0d4c7eb424f92120936378818503120e1c08582fc83f71cacb7441cb828a05a20b6c9030aa505a60c39702827f1c94b74411182e65452063c5612a9d02460078323093901de3ef87e7019e477426381588043003c0c394b2803b3e2490a97150325005e080830b1191003e088816d01220074010800f134225d4b068d650a0a26f418890af131e0f6441e84d310122004900924526e1003e063816d012215e42be85672c1a3594282800f002e102c4c3807326ee246c86d94ac802f005c0b680c7001e05a4048942b108a1e043f4812d2c1a141426e83112e0205b418881690cd601dc1518279072a0d740b780b32ad224bc9208910802f0244b068505004200740b6895912aa3c2c41d883d10024804922952a801f024400780172c1a141403f8d65003a05e409f945b12a904fe00e80911aca05b40bc800f002e5834282807f0412516c45440c7812235942b3802102da0244063856f03f65834282813f0bfa12644c7824f138504fe04880c7075e003c2b78567002e) (ReplayFast.packedGroup 6 0x9462a95a7091d2abe26b84e11a32334c38b8219043e1a342fb95a719792ab611882191c5d2a9e890864a94fb02bc056802294ef22a40ff474f94fa1d3a534d047045239324f6ca691b7d275e6ca8d91044e362a4e9cde51b96089c6d249518296533497d48cd8b3e1ffe2c881928d4b3bdc78d821f1db5173e67f81c7199916460228041029d163627184df094a2ab22b3c4d909ba01a2230ce8908c208e42b3442d885a163411382391e9916367f2821f1ef915be24b95248acf37e474443f39cce08947f243e7829e052c01c860e86b7334c10f8cac8277167cb45408382ee0d6c09d83f301060f9c11143f386460fcc03a829286b70fcc09d835b09860e7c1e1451d8eae136c2aa44c38ace4be21adcf9f0c2e0d6a1f9ce4b02ee4a541f3d5a302662d6a1bacd11193208dc660433f9162044219ac04b04a3568c73e413b810604ea0bec6490c2a311c2cd8646810701d432481770106192412893ea82770bfc0be813a84db147452f87531b5e138446641b7a8d60d042be417d82ee46940db83a4827705dc8754075891605dc03a83a5075246942ab868f02fa04ec0dbcb5b067e1ffa0bec17700ea0ea414791a50aae1a44347817d27c23ce20bed4cd029e012c3ff82c5170e2f3c11e82251fd901d62c881772ace0c8c9e68ac513a6155c0be81b704da1a443478335019a1d244eb851900ea173c6b5426d84da0dd413f80750b9e36b46d9868b1b6a271c11e900b1a950dd619189d712a229dc5d9426d84da01cc51c426d864603341f38d44836f05dcab3832302fa155c4e98ac50b220bfc9e6848b04da1cc419a83a706ba0fcc51c868b0f2637441ab84c3299a0dd406681ad2b4e27b40db858c87e72a9c35980cd2cf61a941388e8c866b1a3c0668a392cf60fcc19a8aa684db05dc2ab91a509b609b41cc86890ead09b60bb93cd06462b141d385910a0209b48fd837516222abc5188d5d16d509b60bb83a706ba46944e98ac50b220c8c17f93cd0916130c8ab92170ffe2c44557856f04da2daa261ca0517422a145d18071098516460bb82c10aae2c842c881cd0d1e4a520e6c1cd27892c868d284db02ee559c24582c10dea5acc48193c5058648f42978131042651a44144903a58e54622c8c55529aa122c2c880a31642048c39f80a1120530b630b87a2897b140c19184bc980b240c2a84bed843239122b3c5671c9e08dc7b44bcf9c722f361138e6e8b233e14af28c750d4d15f6a35934f22c608320dcc1b90b2108ee6f8823a8377403c7608e48837315f40dc81ba977f3ed43a24bb58d221a2c70b4b21abca3f4c70b47058e862c843a4401782020e5437f87df0fc61f9c3e488092402477416f87052a8a161400b487189f621c49974b8b8502247a5c2cf1f1e6a08e476f42d980ae0b6207ac0f5001d2dc6181923496df1c7c8638742887b483c9a5843c96b705240a5803f0841263ea1591b1131d0c3e18781a096b356ec9724a358af628d230dc7290c3504d637381348b930afc2e44821868a3a122e5c5cb10411b3e60886ce9663083c4144065838e0192426c18710992ca61938c4a8d0b0104342413f827e49ba530c04108a602c20aac6cd0e9238b46088154905b13fc4164435a82610d23cfc3111b0d06962af81a483ef0df453041ef86b21e7a044c1f7011100a60f78028964f3044ab049bf817e206640c93508cc319844df4b218e42244a58acbab00a22e82575c07306224312564c1730aaa13742458111054a00fc9e990f8958b122c9f98ef4957b04b40b99626941f2b8c05e8b949283250473b49ed941e358233bccd3043b087410c822719c9087666c821d1a21146633b8518926f041c011448b89163c8c3b79231157a2b1449b89ed06b241c24f6cac913da2c442a08b26959359dc33bc6772b6524de55e9231158a0a043b789371e46497c5648a59186e2cec1b4807316512b263b7848b158a2af449b925f019a0d6474a4ac582e6532a561c3591d312af6245876f20663ab455e869d1d4d2af63b780cc955b01a401149d793ae150455e44579b6e117422b91a70a5a4962534cdc3044e367a111c22314d23d2411c8fc694d3087c1138f68949f293c4f1835314262f5c5e185411759293e1ac8357172a2e745018541172108be1178cbd198208cc65f422f845e08ac11c8ce4845f34441178cd8948f33346678733198d25362938525129a34e46874a399ba237b43998dea934f269c6f14a3590863bf2507c22b1ab50b669c182d900fd276607b80f30045271e4ec8a0f138e360a507c22f046636124eccdb51b1208ac6e649d382ee53524e3c2391b59270e4e18e9304623b5a4e1ce931e0608dc76949c181e603dc01049bf87ca17849db49bd9cce08cc72149b9813a536cb0b494d9a6e14c2426c5b31299017614283ed084a11f4426805d13a601fa02ec05700b926de8c18777019e1f0c9d3461b8c364ff24dac7b9235118ce33f86328aeb15d404d4523a242167432540b5816a148a4d9c663295926c627d94f081d303a401149af8e4a0d322c1c5830b5a07242ea49a79db237dc0698e4292ab269c4aa901304323f6a4aac23312a9269e8328fcb043a400a4d0c21302720e4a4cec59f2275264668c8c9d046233aa33ec67d1b1e12c2338cbbf0ce219cc7ad49898a9a439249dd0031ca6086c7e548dda332264246ac4511d59)))) (q (q (ReplayFast.packedGroup 6 0xfb424f8ce919ae3354672869f07a6086c6698d590b4e179c67186fb0b0a175c89a86b68b9b173467b8cd70006169411e83b31e8235a464745cd8a4e18943a380030b4a13842718db722a60ef41d98f4103b235a417c8029047a3462014cc9b191a325c0148c888a670b545c743bd8006189424f8e9b04ae322c2278cde86db1f5c6404333828a32ca047c4e109c60be426b87151a4e33e46778cc91a461ccc014c2d50df62e3a010c4e109ae1c546848d1519ee343c6488cc7086e1bec0e38ab68007000c15c82c5057e137c26b80210766105c1c8802109ae137c00182bf058a0ae41d9841703ce138438a80290666023c11e82291a12345467b8d0f19a610dc37d9115156e071c663408f80060afc16282b900420ecc0478d1106da087488a8cd287671664593436d80060afc67f82b919e6333416a84e109c60be416284df09ae105c38a824b1a6e079c2e78a7e8667000c16285270e8e008404782b9057e00a427084e3193632446468c8f193208743998cd3222a0be464482d507664c145c78c950df61a4464b4021811e000c010813b04ae32440dfcc990466322a010c4e109ae000c15f82c5037e137c2088417011e086c6698045005212940c8905303b600844e782570ee6356212bc2571b82336212bc231047a33920dfc08f0436334c01484df09ae565c2098533187106765f68d3e811f00a4047819d2d6219da047c00309be135c09d808f03d20e4420b408f800600a40a296b12529000e26f84d700060b0404781bf082e25acaeb890519ad08761138225193106fe00182bb011e06fc1c88cd519b20b042d18029030614a426f84e109c6135caca959703b6104466282f915ba52d467385c31ab21734669833304ae2b3a0dfc08f0006168c7a08cd919ca19dc11e836d1915023e00182bb04d60ef43c38cd312d6023c10e417f99f60b54665408f830624540bf95a70432565c0ed8ca71a12343c6768ca1198e00cc1d580e3011e1d940df47878a520db40a64773a96a170a1decdd70052137c26b841708260ef41b682210a6608cc64c45338d16230a1dec00305820ef42d442558a520522001c255000625ac1b68cd319d2086468a425592d606761b68cd309be135caeb8417072234641138d3e800725ac1b6802907da1dcc2998ca519b6257401987ed0fe21ea43c38ca519a6010433b93d32b4e327c0da80f10006038c66a82b319ae2414acb81db19c633142d6825503391dce4b58773006a127c1b680290cee0a04138808d15f51dce4b5836d077b0864669436d80525ac212fcc910e66326a014c52900520534014877308f6060c294852709461384020845104be565c2cc95a103ba07a433b8097109a05242c683bd0eb1097e3b98451008212240c184a509be135c20b836d0cee025c56c80228053060c29284d70052116c05689d904be2f3c61ccd3f1a322fb61198cea979f575c56cd0532b49097e292845b0ee6122426b86772bae414c149402985720afc16287730306128c26f84d70b3e114409d8029082e17cc5938617005f086c6694029858a0afc09d877308a20ae4243848908620fb4014825f00f20e4410d8cd3138252a439889cf15b2336c6748cd719aa338c2c7802f0d3e1bec1dd91250d6d2b661188d72939f326c6498c8f1916322464b8c850b1e1bec14281c28437086c64882191915086e112821b19b11dce26f84d70826565c20846cf83d21c5a0bec54d1f3d0236046817d0c9250b48fd854c82fb05f4046854d0d06273a0bec17d011a185c56c46b98ee608b20bec17d011a185c963864b0b3e166c1d186b90d9d05f61918bcf02fa392a5e7c08d0c2e167c14f864a85fb0bf4112821b201102360be8f7302fa2f3c0a78bed0b3e1ffc162828f011a19225f6c17d0cae2f3e0be839d21fe19247cf81830b3e245a5d9ce41043608c47e64aad955a3a5a5d0ce41043238c25adce3517da395a590c93b155a38fa2bbc5770c952abe64e86a69517330c2984773991608ac6434719a00e08dc7ac46cf85920cf47c446a59f9e1c64803465987de0ea4239c323053d05f6352817d0cb2001401f8421073e3ebc23946a582fa19641cf923d042a3ebc2474659ab5e1962340cac706ae2a2a32cc17d1f5e3d3a177c52927190bb675f82191d7505f6176864902fa455a176d5af02fa3044add82ed05de01043d195a70c1e0a3caf5840d8c2618542068d19224110360128cd3043233aa177c17d059e051424742ed82fa0bb4167814507521a3c35242ed82fa1d0c39086cf0a4e304438291fb2b76010434095a701620a3cac395e90bc200640b8814505960ac417782ed0cc2080403f91bf081a066474c8b8724bd06667f58219204505f62cd8aaf0e7e06641d487b3028256bc0be86590ee6573425190da8ee719642cd8aaf0e7e06641d495cd080a1b143b94659955e0664ad783a9028257342cd873f0f6619640bed3eb0c8e05f459093d30082085c2984b2182fa391c8388ac5a242334c10c8cde83332abc2cd885503320e7498d41998b3621545578ac51572066432c864683332abc56281490a5a14a4a8d95af0b36215439f86352b764e34a1c85910332391c3524ac5858a00fc55795af0e7e4e341adc35b1a312abe2cd864b155e5acc24f86130c2a185c3248ac52b4e0094af54ac5893e00942474aaf8c26185430b8649155e) (q (ReplayFast.packedGroup 6 0x8a010c6cd1822217a00bc31109f20d9400b40018002149c2708021073a1d4a010c5290a4e16440a4814b058a0ae401080351199008668c808f1a7e086c1138cd28003000cae78021093e014c00095d70082029c0df826b0306138427184d7028a0294014822719a6445404b96b10b1a02cc47380dd05f60a543be848b0e2e20fca7984b11a0a1d74630402980a600040a28029037e0922052c1bf0b510006029802904aa0ae40478d3f04360002029c029093e000c3c48021093e149422d8a51013500a614a868f1a6900860df8021072200a46558d05022e320a014c0210a52149c022813b058a0ae40148145006b00d41a78617021900d60df84e109ae07a438a81d90b3e000c0c184a309be00d40298855014a170c48984df01624f4c8708493196d029629384df0c92192c347865d1a3226ec527405388a232da01ac1bf03b20e440c185270a4a02341478451015a0e943a1858d133a0dfc23a402980420b142938035005218443418743227100d6294814a8053060c0108391008a04ec0ec802900a600d44738ddc806b14a4292803480a707640f484df09c235647fb85c28053138415c813b03b207a416285290a4e137c1a78d590b861a0c3a194a88043008415c8028806b02942c640298a52053424f80030f12008415d80350a4e00a4270822719a6170410d833d0eb100a6010849f00061e2415c82bb1b7500860108cf302fe14a468881dd19a6053488a8ccd034206fc67f82d50302127c00187891a4a0eac16282210b1e1a7c014832d05421f1c3b187ad0ed6014c30491511945068625185af0b5a34ec69b85991099014e66680530006138426b81a1033e098c0da85cf1a76172419d8d3680531a7c16a8ff72c2e34ec65185af04c6014c1878609041d00860bf8021222a077466940218042095c27084e3037e0be4292849f00061e240bf845b0a52149c0f6821d04960b1416a8747005208f46848c7b086e2d7c5bb83f507662532014c49f00061e24649825f16ee0edc5b5402184ae138427181bf05f2149424f80030f1205fc22d852709ae079c16287472b2e092c2e48021044208f4399802884af05fc4b5424b991e08f467b421d99da08f464641ed998e08f4644417f837e060c2948527008207b4047821d069e0d2c88a809709221632047d5d7008206fc00181830a52149c25284df09c60b143a3834f0696043488a80970b82158c01195a51e8201a40da93d311ce10c40bf8cb909c2135c38a849f00061e241258257011d05fe27084e305f2149c3a38529129a31f4678817f11c9095e12b833307ea3dac3f9885704b2350437d8d00866731e437d8c8084af138427182f904ae31e463b8c7306da14ca12bc3f50c1618ac61b424b99ee34246878d151a2631ec37d866d0c1507b610d8cd303da34fc113833283db086c66981bf043a07b4124c25719fd07b611381ec843b10cc165421b8082060c88a80972ba2585c2b18f410b1907b60df849f00061e2401a84330b5106fe0f28529057e05241cf8290821b14a4293949f069d000e00181bf03ca07b2001c003021a36da0f6cdb700050436001849f1d36137c26b810d037e07a40f3841909120a520eec21d1a2208a464841bf9872000c24f83d3132104360ee81ed0e62127c0018e9b0306128c26f84e1021a092410d81bf0bce52a449091ad0b862c7c7fb833d074506fe001810d0492086c3b281ed0092127c74d8183094a135c0df844f012e008c45a8079049620542d4873304af32a408b8c7e8493000c0f68731093e169425184df09c2135c1248f4103d235a46b380050dba095a086c00303da127c2d284df09ae0b1415c810d04920ecc7a08d69000a095e11087331a7d088664d823d1a79043600181dd0092060c252821b021a080403c8023012e2642086c0030eca138427181dd05720be416281ed0bf2179c40a8a47021a18ac39985b1020904360868ce483bb07b424f80031d36137c26b81d903ba076c6b48419089a06fc12b82c504be32620f6c1ed0442092e001849f08120b041628db70bce0aec0f485a904960ef4672424b84660432110c1ed0006012424f8e9b03060b143b941ed8006088412581ed1b6d092e00180490442127c74d81831b6e0afc35b422184961f143c341bf84ae06fc11047c58496127c001852905721f143eb45e789be127c26b8003049236dc10d85e71ab11f5e12587d7054e000c6bd95a3000635ecaeb86768faf092c00187d7094a128c15885a509c236dc0f4821b067a2134a0d421b893e334c33b83d304351d963b28cd68faf092c3c3c2b90006012424f8e9b03061dce35b8db68ecb33dc24f82330ee60f4c67f46b78a52129426b814d1182113c45a80228b9b0c2c5ae424b849609ac001849f1d36173412b810d046632442278d0c8b9b000c2708db722a6092c1358049093e3a6c0c184a509be138c26b83d3089a086c6698d590bce106445a81db00460be43b287730d6e173416a8ced046232323b9ccf70462323a3b2cc890462331a35bd1111b7a00a22e6c285020904360018db704d6012424f8e9b0b4a060c25184a509c2135c67f8cf30cee095c64c844f012e008c08688b50bf207744268ccd1a5a365a125c0030a4e127c26f84e109c6135c2e68db722a61adc12483b303b21d1c67f8cf304960be42998ccc8d6f000c2e68db7036a) (ReplayFast.packedGroup 6 0x446a0e7cd19198608e469f41cb98ba0d645fc41bf9402018c5c441bd844e1ccc2768c68830b0d4c1ac894e8303417c11e8e508107088cacf808282ff1c5c161870e82f736dc0a684570d1e082a0bad5e512e9058611b8c9c821f0b14077410d81c21df441f90ae8107020c0868229047a3f0a086ce2b044e29a2047c7b110661eac3f783f51ed618b42c140839f8e393c112904680ff214c3f780ab1ed5006e14a800d801a01fc15f81d7001a01fc15f801b03060104add8177114101fe00d807f001a007c041810d1c2e023c01b89c7064611044af410d80fe00341cc839f0a3a0c8c086818b021e136c0bd8558821b0584006408f803601fc70b84211051006e086800d011e006c076816180fe0e7c2dc90ea821b0034047801b01da01fc0bb83a11cfd03b60208e80811f433c03f800d011e385c47e84bd0f1203b422d408f80fe00341cc839f0a3a15541d08ff70646136c0c587531b6e4ee200dc10d00fe48e4006801f02c20e641cf85b90aaa0e8419184d709b6137419b90eb219e0c8c042848b0582006c159956d011d05862b1807f02ee0e84ae89252821b01fc00685510aae135c26d839f073646443a9852f2a4a44bc2d292c5105101fe0bb808d091601fc8ab800d0aaa0e842ab84d709b611440b2859f021a1d5c7fb8656821b0e640db83ee80ff0234245800d003e166c03f95670aae1144b8f855509b6003419183a1091648ac7c291450cb101fe776839b00a7073c89d8930801b50f40068eb2803728e42e589d2801b00343d9839d0036158c029829c80eb2e1c0d982271fdd014e8c8820e803746442a6800d0b3e02340bb855708a23e7a006c01f00a6005400d800d0306061c03a848b219e01fca5182930f6501d604680b10315014e029848b011a1dbc03a919102ea007c92f80cd02c2568c23091a502ee04341d4416182ea1dbc066801f00ea497c245808d047605dcaf487fe80a746440299239245602342a687b3073a155c228943b1c21014e3d9816500a605840c0875702fe0e7425095d7048215520c0c181030906ce1e281a1a1561bec851418580a6433c0b08f41000205940ba8753073a559c2aa85570f120a4c92381d90ace1644b66860f2a5906063a68eb282ff433c3ab8751073a4ee4ab3878882c3043c0b2816103150596322913b0e521d420b0c053021e3acc1ce855708a239f2029d1a509ae137428480531d6602340b0810f0316007c1ce837d0aae124cadd936f0526199c0d9840103fd0586087858b0ead014e8d2810d00a5043e8c88f4a821b135c25095d7008209040588177012a1d341d2405380a61d5c3a8839d112d014e7a091a502ea05dc2ab814b0ffe1644923860f03b2159a00fd1ab00a6007c14a408983ca1b3a040c1f51519014e086808100a6142c2a8810f02c2059404488291c2e1b043688899166229ac83f84450681059608681611052385c04b86e5235241849fe41618a160204372816105821c5a0b0c0810b46014c488870b021e142c2a8918f021a007c36986c102c215fc454918d0b6616dc2da8def0a561e240bf816508f2124cad0845a82ff020402985a30d8204348c7810f02c222a4acf88fc82c315ac394861b125e14b4426802511f9043e086808109460f1c0878595109a19da087c0810dca142c38b82c1078e04344148089293e385a086c50b0dca3d1c040801f0d9a1272052c6b9045a08c411b8cbc810354ec193808081131874308882881030204044897b003e029493993fd02c244f42e88e1710520cf41668145231d0296040808912f6007c3958729014a142c8c787290e5614bc2938081011254ec4bd915700a6007c3a6839b23c204340874161803e4ff4893913d0ba2158c598410f96620e242cc82e4821b058459885b50b3224ba052d6a9227a17445984081aa7625ec00f81f30102463a047c0732d310226a9d897b00a6007c2f785fb12224514372801f12f617bc2f1805311362444497808f0a16455c867908711fa0224739408fa1ee246404e91708113007c4bd8053113617eca9d85ef12220e6c14b85e3125e142c8ab90cf210e1b94047882903aa0104001808910221012047c0971231014e00f850b0312060c0c38053219e4b9c843818b011e39cc0a282cc811f5bfc0c381830a16007c02990cf25ce421c414826b031646ac0fd8e7321ba051455c8327011e228c493895b119e01c44e8408f8a16007c9738053219e061c0c19087031639cc0a28ab90e161b4cb1e801510520034a2985db07aa0c9cb7f801b21ba03240fd86ab04d60614047889f119606f449a408f830e062404788bf133e0c7c4d4408f90060d547eb903706724fda029c1870306007c285874100a605a44148f61210d014eb7f826b0e82061c0c1801f0a1646ac8c780532b02421c0c5814515720c9c14b40538a16003400a807f03f646ac3a086e500a6023c08680a5125a119c453410d915a119c49a40a593ce01cc44f83551ba1023e4d488bf13ce2632029c95b1146279c4a9401f8dca142c3b796fd26a6463c9188053002a15c400f83eb011e1a2434893fd0eae4d94b8382e7021d023e0c38183003e005437288290396530455c97070636043a029c08f0a1646ac9a996fd00a6235c4bd86d10712245a047c72b2dd21b94439865f0cb6210c51a880512f5014e18d878e806b0cfc152402980ae))) (q (ReplayFast.packedGroup 6 0xc5416286fb1fe90136009829f08e606440c1871f2472455c31c82c50f721d440f3804d267e3c5a009ce7d088205f40098145058e0b3c0a080af015a0f0c31c844b0e7e45343ba821729260e74047401388ae11040be80af015a0f0c1d488e121d618fc31c864108a20a4c01081a90a5248240a186c51572004c450891b10f61bcc1f484eb0a1e17cc03c969e835311041e190eb0c7e0ea40be82930896114432086392926115c05780ad06b605240798021074a1c8439f8c11059237ec178891b115e0dec0d481f908ea106c0ff435b86b6453222bc17d078605dc19d90ea88830f0c21bc48f073e3d3a0bec3c30316524c0be44298852590a202d06d1fc6087c7bd40178dc2005a178c319020e1d3c470874318220b2448d802310f60bc440d83e90a1e5c1a1e1c3c3052a3d3a0b6c111054a1144225816c878718fc73e43a187de114441442b7880a334a129c71f078508de0c482cc811f1a8c15886d7056e1d3a026c1d91d6e079c6b881e91d9a013475e8ec7044e08947678e010d06167c9f5843108a63b2c4d582531d9222cc75a404d99563b1c2e08e01047a0134767407f9f3e048c050854d28d61c945458237155d01960da81e903b2079403f8181074208f47318e6b1aae3894027808f1c2201941ce8e5e874337ac1d08117058a3b3a03fc08d086210dc4bb8e391fc23f247c684411ed601fc3f687a906161aea220cfef044a39aa21bc0010b3e1a9c19c440f8dba4d0425c4409870a0e4a0d1c76f003e2b240d180cd24be3a620d1c40f15921dbc0d184090172519a204c54500a210243b7848b0a82504c21a8b6d249e2eba204c54500a248c42458b04834748c491c8ac9091641e40d18a310c6228920d1d231081e122c0d18d1908123662207d23124722b243b7801f001a122c83c89e30c622f9c5f78a170a822f62204c701010a079c9b78349031510061f6804687d71a0c3a8422b870a138c27089ad24d108a61149574841f0fac16283ef0c2e0294016c02d041d08a6114822b0462387a1f5c2c5132505560aa86cd0e110bbe31c808d0c6a0a5430b929505de18e404686170c6a050489083eb08011016661821f1a31100614a821687d7137c3088685000645f20b6c143028a05b21e1c55702823012177c6150c26117c309863907860fac02082ee87d7185c890800115890f0e30b83bd9efe41c410f8fea875b27cc518888314510dd673e85c100950bde34488b28533012c73e823f812e43cca3581cf004a2e1211cc20d041e0064b9241c582ee052a0dcc375047208f464341ad859e05142bc83a4818314a4099857c80171c442fb800b2b420b3c6f980c1059206b4a3595a305d2340c41084c6835b162416740c1859e1ba438984d7028a21ac2be90ea801717a42fb81c500161ba41f5818b0e26135c0db400b835a030414c81c50bd217dc47e8e1703260114004800b10920b2a0d6c1c50bd217dc3488bb511fa064c02282cb067a0072060c1c5018217d42f485f7035a1a647a0818b1be63ddc4249214818317a42fb868711fa030470b41ad838a17d42ee85e90bee1a641ce81ad05ee06e411f8de283731ffc0dc42f788ba36dc1e1423f847e36dc8a482ce847f0eb42c041c58bea17742f485f705ee0ef41d18691035a012cacb81931b6e011411f845d038a378c4768580838b012c6db804508ba23b4838809b1d86364c0e283f39c4a08f47d242f78bd217dc37483eb1c2e062c93a8f1905ee459c153801104190fae0c9804505960a9c00e43bd83760a662fb829084e70fcc7f9823d1c7100760c183eb11c60fac1de82cb0b32064c00e921b04e63e1c14c8f19073a164214cc3bd05320faa1f9c225179900761f583bd0b32143414c92130e261b8c00e43eb877a56d447e43bd83d206ea1d5c3f51fdd0e866f5908f214639bc7d281a100fd00a601b809300510dfe1bf90a5214619bc813438f8c3a25221bfd0a9205619b4339902c86fb136ca0b436d8b360ce21a5c35d07490cee04684510aad0ce630b8644847741147fe82191f8906ee11d81ba866f1e4c32587a5230d0cce20783f3047a089c719431f83d25092187cf791bc509ce2b2856d0c0102460c192730e4e149cb5486190c9e4c2c00f86e514d60aec2d182c50afa226404892d91f7e2bb45de82732ad623440538879141902460c1852b04b6064c0488d670c0615ba17ec63d122d0be6493835712e50b9e41488fd2b3e56842d185bf05ce3b742fe895885cf2c8c11982191fe10b967d882251c850b5617e8b5a85a70b4c16a8231044a3baa16ad3b11e050b4e9c58e06846b08d478e8f070462383a11ac235047a0b4a11acf03046a3822150c93b155a2c8212fc8291c2e025c117421b8436302203fc58700fd096627d920484af060c3728385027226b433d8fe702de0aec30e84dd1265095627c810306ce21848e6424b8c7e0232124c1331251090624b9267093108ee11d8235046241e211dce6f0466396a117c22f069101fe1fa85ad00fe175a116c183030e20a2114c7191c85088e30887b880bf017c07290ba80bf1cac1c290bb00be3882110cbb3174105ee09d95a702f62332109c5630425087618d8ef284371d6c511420b8e8a1d2416293e12ad507d6890914d071d07b65f380bb142d07767bf82371cd106f61138ff51fde1bec0de41d7a10a089c7ee41d5aad6) (q (ReplayFast.packedGroup 6 0x8fa027c04f009b0084046811f009a122c03f80d306da15341648343038901fe0468021023e01fc009404d809a047c01089511f3d01fe353807f1a310136003811f02660534026872523f6083c1ce82bd2235013608f804d004204bc0038133011a05344ca8f9f073a185c88d872d02b64d6c164415b8c7a4d04164412f800e04bc19e834504d904be069811f825e56bc010808d0026047a097c1770675047e003872b000e008408f8007009a008424f82b7293e5acc0d6411f8266453414c410f9cfa112c076c2b70a61034e0108f9e80a751ac02581cf226e527a027c04b004300840bb8007009e014cafc404f800e21a4010c0ed01a60ea4010829f009e0012076d48101a70084acf8563293e034a03acb8703660f1403a811e81a703b408780d30749043e1cc82b3068e003400340ed8042569c92940758df601d2027ce11047a089479a804f1e01008601080d3801a0de4003408f8a621cfc27840658886212c47e4021ab0e00840ad812f02ca014c19183a3000a079c1a382052dee3a6c032402182b604bc0b28053021e0d1ca548323074600140ec81e700020e94464818300420ddc0cd82c5011e03b40df81050c5635b451c80d31d5505960ad818302f605f40c0809702660c8c10881650745060619183a5074605140f38171800a1f6c0e38171078905f60ad804108421f320bdd5af069a26bc397913882e3089c08b8ece82cb158c2b58573000224a20adc007025f0c8c759410f800e043c8fd40ed83520b5c1f9408f83024132032c0650525014e00382b901dd013e2cf94a90c2e0a3c7cc404da326001a010c14f073a075200ec06b0121001e003801d0306167c0108001009a013c029828f03b213c44ce931d025e04b40ad80ed2a1e24c4158808f140103b6027801d000e167c0108391000a00040468053051e13c40968125009a07a44ce826b01da018c1d2835d0ca24af20adc007011a00742cf802104d60e44002804f00a60a3c0f4899d000213c4092812d01da04bc98e81d9009a060c1ab815b2a1e24c4158808f13dd056e031834b241503b605b80ed06ae37a45068aed01fe054c3ce877d26b22e9c1d7816481db2f445298b3506de081c05c815b04ce30c4329970b18b1014e00e80070b3e0084027808d0ffe05ec1ce8052811f0e745fb404f8042001c0be808c809b3ebc0d54021803a0134239829f00420ea447094f302e2001c125808d009e02dc0318a4914aa42e454489a2809f001c046804d003a11cc1d4824b050a33ac047404d800e0074046804f06460ea41d180ed0b3e060c10a8141081a013489c40ed8a9a3dca017d1392952184c30a802f0a61013e003801d011a569c09d88c127d23dca026c451089618dc319869b21b61d343d3401d809a00747a7404d800e0854725801d800e1534003808d009a0adc7cf848f073a0e7c0a2801d15720bf200ec45108a605148b0935b059d001e0768e7d003a085caeb81cd028a0e7c1ce80ed24720f140fb82bb0e22001c6db8b81009e06f4002404fa0f206847f9908521563b3c847833109522f22003c01d042e575c0e6839f03ee0aec38880ed078a05c41ce80a72472001c1c581b5051e07640f3800503ae013c11381a1033d07de00e82172bae07340a2839f073a03b41c582cb0866168c9f08005094206d40eb82f3009e089c7d2971b207d0736076829c838f00146d582271bd506be27082fb1271067e27d819f14b2295447a8a10833f067c1ab8e14833f2f4c578828501722ba2076d5a30039024685780ab250900760dd81f9035e012a005c00b003a314472a401d847a26f2005d079203e08c47334007a472001c100801c800f001c05b800b01da00747fb8091033e0e74b54419fab46053cada82c5063d02460cf801d803a43ac00e8007016e002c91c80ed0ece071c302884f058a0ae41d98710803b001c05b800b247203b43b381c71cfa024418f871107660f3c15c801c8123001c3b39239016e002c076839d012239f20e3c00b000e02dc192839f01da07343a440ed98de25c43b4400b866a002c07681af800215f2076c2010017002c3b3408386ae41e2005c00b06460f1400581e7000a07a40ec832301da020c03a40ed801600140f483230df603b40d9811f844e3fd2076c00b03ce00140ec832301070b1415d9239109e0c2c1ce82f3038d002e00382932b6a0b9c18b81f701d9001e002800b042e0a640d7828f000e56d410581c70d020c241e282b3073e0e6408f400b8532085c14795b5041606bc12881c712e21a04192800b0da20c1c0414251ab6a3f5c0fc83cf099107de19182bf0736053c3ff8563293e1d9a076c3a702e22b6c1d1906712aa09440fb95d10ac603b2128c23d0462404a0fbce531c7e08cc72e41c797120d5c5a341af8532085c0d7828f073a56d414e41af862e5b041478251035e35f40fb82b92ad506be14795b51b6e082cacf95a10ac20a3ca878d7d0d1214ac22a95bb16b206bc002868100e227b44eb81c713a509461288a5f0315085e3b38201ab4606ea0fcc273200906a6842823d1cbd067ead1804a831f3fac1128e6882fb3e14026408f853e063c0c881830e3e48e447087430c721b1416287b90afe1d448c688990b7a08044b3814d0c8614b403c882e809f3f247f78f8d1b5616b416b804f011e067a026d0ff0099023e3d687cf0fb6) (ReplayFast.packedGroup 6 0x3c46178bdf249e02a45b240f1800e2c2c5ef806f174e493c5b2836509763094372872b0266260c13c80f114560e148f48fe70cf63b8c30e82af09ea0c0c080887f00d6091412b832714ed03c600380f118622f7c585806f174e493c5b283652cc1078e933806c81e301bca208ba680df001c5ef8353000e01bc5158bdf0256478c585406f800e2f7c1058c310e3a04b40a8898300de041c97f81e3185e038c188800f01ee498407841e3800e2f7c03792ff0166260c1c3810b041630c425d831b043a309445281950a7602dc1468b0b000e0e1c38e835506c25bd480187df0fc20a5c0f187bb2342418c714826880df2d94003810117be0c0c1af820b18620d545dd806f0fc21f8c61791a1240212ec61284f5283a0b8c90f86ab01d612a4554832720861e24167420b800e2f7c4c1871f11764b9c05b8c2f0a020a341058b6506be589437f420b800e2f7c4c188bb016e0a349738c2f06221c7c97f93b30166193c5858361072a1f7c3f187bb101248041348807032a2aa418c936a840b001c14a420181f228bc100801f1455080607c8a2f03ae27cc25d924f1452281485c88450fd21af44ef41f7a49e28141aa8f1e83af03e4517801f14564cbc42287e906b2462c4ef41d5800e4cbc42287e9114e277c9c88301145a06944e641cfa49e281207cc0f901c60736afa8a2a83473ca499740f189fa304a071c0f900da038c07881a306aa04b497f82d9070e07341888b0b06c241046e3831904890736a1588450fd20c444cc41a380da0d6497f80b3253e1cac5d383111dc20e5c13c8ae481e32d94188932f107220f442287c310121fa40788b3f0e560e1427c853715a602f413c8ea52de252f405396f716c503c61aa955281c7068c0378ba7015319ec14d81010dc20c147738b0a80df001c0808501130a2604370830506aa379c1af8b2b0f3e0b8c61287df0fc61aac35886ad01d61f2440492010caa221c16f929d26c23abc03785ad01c641e407886270151068e1828aca81f3068c18881c714521acc07c866b039a27cc3708de70546277a0e6c53b249e277c9088a0481f3068c0e3806d062228a435985010dea1cc451681cd039e27cc9278a0506aa1c7407c86070632412c3349048839f1acc4a188810fd2429c4ef41cdae6228b20e3c11101d60a9401f8173249a071c5b1890f20ba017c4118f0f167d071e08880eb054a00fc0b983110a02540c4be833f00be0d745d281bf86aa0b8a0d1c1a302661cac47980fb026603bc8f7814908920baa0d1cabd140a2af407d889d0d56140c398888906aa229c188890113e6068c5168289209a0c644e641a38de2122c19b81a283670d844ef41578c6241e2036c00717b601b460e8157184606fc61083110366289c088817301d649345b0950301f6306a0d9c00717b606fc0d98c20838b41e4281892a837f01b40e2415780da30740ab801f1841055e0038157144e2f6c0d9d695160d055e003806d183a2f6c188897915920a94088833f183e03ac1ae8a970fc6480408e92dd16c101b6003806d183606cc2a280fb0db2195475793de80db001c5ed81bf184213e429f849b217220e441e8845101248043f4815716c2250c94e8fa726c21d2c35a806d2aaa429c5834157800e06fc6108bdb062206cc0ab8a2724c62e8c47b8b06837f4b9c0d9c1bf184606cc5d18157123a289a0dfc007184213e45ed95bf184506ce0038bdb265e21143f486bd160d055e0038bdb037e2e8c0ab8c23201a06cc6104157837e2e8c9738c2102ae2c1a0dfc00701fe2f6c0df8c210eb60c4491e80eb04b106ce0d981c5803e30720d9c00717b6475c0678839217206ca0dfc00717b606fc1b48b06837f03fc27d81bf183e21840038bdb249e2d849c88b06837f001c395815112f22f6c9279273160e2d840d2835d035209d455241b38976306a0d6c12d276611bc97f41ab800e17320d4c10309f60c0cad541a184f650ba0cfc1011abd06062cd8aa682f7210c3884177825a0e4a074c60f01d1059600388fe810b059404292e7150105960b28105010a2a0446388ba82cb001c0b28a7b14e229fc27c808515020a3425888450fd20a440bb8c4113320d745378133135e1c941958cd712c905de0038ed114e105960428a8102ca05dcae589c882ef059453a8545003e014453f416582ca007c53f4165800e05944e48a71091604148d990cf14e50596003848b020a29c44638173054a0cfcb7f92cb06ba29fc6ba8a72810b059453d801f000e25041958a71010a0414146829720010216003816514f6007c918832b128229cc0428dc482cb05dc4e4816502f505de0bb8181123a29ba0bbc177000e0d64538419b800e0caa0bbc00714e23b440038a7f285621143f48a7102ee0e5a0c0c00714e2060453f942b108a1fa44a089988303001c25d8a7909de29c40c08177169106060038a7106c2296a0bec355028d05ee0038c6314e105de13c8a5a82cb001c538836914b5056e2b48576825f2cd459c848b1639047e07f922881a7392c2d18f7303760ce430b873f132204f2046c0070306061c1e1407fa2620e141c78fe6809f001c1c4404d883e3d92010c99504bd001e0268007073e0084725804d000e0e7c010825f2b5e013a006d5af1709001e0108b85001a001c099804f0c2e527c0a5404f804210dc026c021009a39f40278021009a))))) (q (q (q (ReplayFast.packedGroup 6 0x3472045c05f051a011c00f808b042e2eac5b4812b0606492a045c05f008e0cb404583112d2a06cc54b87c115a506ce02f808b2d2a011c1b38ad28117007c02f804716d20c0c475404780be022c0e080472a0a011c0e981c0808f07dc0d98173008d06ce0e7808b00be07041888501041601bc0d98f508417070402f83110116082c07c8cfd0fc21f8c8d0880924021b244038a25139a11f418c904483ef022c92681f68417017c1aa81ce83ef07dc02f41c18382082c023808b00de14dc02f90ad108a1fa49278a052e6e277a105c01f2dde28ba0e0c05f0116082c00f924f17560704233420b8116017c037820b043a493c11f4243851a017a11fc05f2db601bc25d8ba5217220e4067935101722b9210ec36316e5082e037808b00be493c5d586fd038309ec587408b80be022c10e806f008e07049738a2f04160d8c4d841c181160874023806f00be493c188823f0382281211fc05f01160874037954303a7493c0e98ae4843b1c7c96e9257249e0d74b43864f2472189400f805f043a28bc1468311152e552c3f2421d800e007c335821724ee2c3c5d580b90256081c133421780be074c6b18ae483a75a5402f408b83a6085c518808b2499085e02f81d3003e30dcb4a8b1083a7017c0378047146203fc8588839019e467c0e942158976541a105d24f1755074e9278bac838306cc620404780de017c14692ff0166093433590b105162ba441d8845014e46843f48047253e1cac8b6956b03821fd45428319020e03dc9df800f0572125c7c741c180be2c447de8bac808f001c037805f216220fc433883d2402202497f80b3051a2ba4053812d0cd61c7c74f8655276603ac32786790c4a1d1c355804710b22714597846f1851063613c8b0c826f017c181835116d102d66198a2d2d2a2c32045c1731461017e00380b500be2f8c04581c1025a0524075924d169e01bc080830b04b1017e003805f25ce2f9202fc007011607044a9812d0292052c01f805f17222bd409b8bd9015a0d5c10388f11de104de003808b0382254c0968149029600fc02f8b91016a01bc85780d1aa3a20ea045c007026e0704096808b17221cac4ea93a509c2499a045c00701162f9405a806f01a22acc5f04137800e02d4037808b17ca0344858883f10ce21143c088390f862f84036849715ea001c46c818d17b1022e00380b501a204dc036849703a62f8c9858af5011659d20e9c00701a2070405a8137092e01b438f806f216220fc43388450f0220e43e18be103a62d3c97f94ad0166193c5b38bd9031a2bd20e9c007016a01bc0e090b1107a4804404812d216a047435580eb0e8e19540e981f51d5e1ebc690413783821c7c068813703af0e141158b2c826f001c14a8be115ea09f405a81c1025a2e4410381370932499c5438cd2826f337c4b28fb081a3001c4a9813701a222e45f240d1800e02d403781d717c650ac41d91a1038204b409b8af50cc609c40688bd90b8e4c4c105808b05b21cac8b6916b0522090a068c007038202d403787d52abe2e4405980d08417001c33181c1025a254c8fa931307ca1c9c49087a503220a6209bc007042a075c5f181c1016a01bc4a9806d215a082c41e88092402085c5f2821d17b204dc5a790b5023a521c0758bdd06e6195209bc10b070e4bfc3788351063204dc3c682ab1c4e54bc49081f8843b001c10a806d042e2f9405a806f215a20ec3fc89a4842f001c05a806f09f65bac57a8bd904e202f48594215800e02d403785370a6a2f94b758bd88417001c8b58a93016a01bc03690ad108a1e043838af483af001c05a806f09f6254c5b78af509762f945ee853703ae01b405e90ad107621142ec878104162a4c8b5870684174f3c3da86ab0d8212ac86d80eb27fa55ac05396b483af001c05a806f12a62dbc5f28537038226cc33191db169e5aa446f852b112a022c23c8a9309b24f420e0c007038204cc50a80b500de075c5f2932f108a1e042d0814b014e2a8a0ebc007016a01bc0e08a1503ae2f6429a8af5291e0f2a0ebc007016a01bc0e08133142a1684790814b247a1aac16280ad01d62164009969317b907060038a15172202d403781c117ca14dc42d8af48383001c57a80071722285405a806f2c72033c41c90b917ba1b2c9c08be2816b007c00380b517b2075c50a81c117c502d60038af504162f940eb8a15016a1d7c5c8420f8a762ad205ac0b5084a11f4099872b1809082e05a81d7084a11f4ac0938904a613644f440b5800e075c50a848b17c2254c0368285016a48e431286410c721ee48fc85490c9e218a05ac00717ca001c036848b17c2075c50a89eb0169075e00f800702e60fec5ee8be3022203ac9268b4f0616540c5f280f1a4721c7c0b695ca810f493c09f806f123a03c40438a310652075a043c367010e0ca403640f193e61cac372887323b6193cb0a806c815319ac196813f01e202a41a88b6b05462c42054c0f1015201bc335832d01f2493c33191e92856136c27286df107647d43fc91a104164b245af420ba85620f44048305156252f4355961d05462c22078c13f015201bc518924f13e6277c13c898e815301bc806813f0152493c5b540a9a01a1fdc588406f800e2f7c0548a2b04162d941b380f1185e0c4403796890f82473a105c00700de2e9c054813307061bc40bc890d029502a6003806f174e) (q (ReplayFast.packedGroup 6 0x2a2c0b08d188257001c14880f5225e36dc1f7872b0a9903d607a812b030616943d2865f025636dc2f0844f08a61a4a095c453053103d622991470532000e24f80030f11038e35580d5a2aa003a05ac415001d02a6003829081173dcc0dd94a91c9501de2b481830af61b7411b406f800e0c44501406d9e26413c4738e9080bf04e41c091c0808f54e4007403fa82a003a00bc0071601003e01f8047001e24b4045800f008e2b94023800f007e01dc564806f00be4cbc42287e9125a005c5d580430fa62cfa021c3870636229200bc03f00ee2b24037805f265e21143f4835900be0c44951400f802e1c7402f8355007e01dc564806f016a13ecb378b190d56003c01f8b0f128a2b4a007c017007e01dc564806f00be02d4997883b23421c741aa84fb16321aacb3780a9025a01b407187fb16122b4c07d8bc725fe041c0a68043001d02d602f8361002e0d5401f8077159201bc29b84fb237102a600b803f00ee2b24037805f049a59bc487401780be00fc023801711763e1417a88ee802f017c01f8077131a2c441b0801716d60e1c13c80a9072a0bfc18888a5186d02a603b8b1100be00fc564806f09f61f7c3f387d123ba14542a5401780be09e402f8303007e01dc564806f072a005c3f38c3723ba085203bc00700da011c02f8a05015201dc51840a980da011c502803f00be0d54100876f00de13ecb37851f13e61aac4a28a2f00da017c01f82010ede073203bc8c51fee0bd44ef403f807e01dc619850100be011c5d480b5020a0d7c0368a2d0152044407880eb037e30d2054c05f007e01dc0548c32816b00fc03b8c3300be01b4516812d266205cc054c06f062202a458682790dee0e52054c03f00be011c0548ba880ef00fc02f8047175201dc054c361161901de02f801f00de00fc0238ba900ee0414b3792e7186901de02f801f00de01b401f8a2d008e2ea474f8c3509f606345a4406d80da00fc0238ba900be02a403b8c3506c601bc09585370f2e1af458640a980da00fc03b8c3500be011c5d4801f2a0a30ca03bc03f008e01b45d4805f06c61c7c03b801f22ae30cc355887d0622592c07f91d700d61e6c40487cb015204144438703032a0724555909d04d65932054c03f008e01b45d4805f23ae1e743de871f2d0e0f74586407780be01bc01f806d0e3e011c5d491d7019e20e497390b91866309c3ad80fb1e661b6475796dc80db001c036815102f201dc02f83531e3d01de023892d00ee022e45d8bac80ef001c07f806d00de13ec023892d00be0544806932f175620f40d29201243e2a12036c01f091615140238b150ede01b400f848b00be01dc04584cd2a0a305a045c05f0ede01b41b1848b1482306203bc00700be1dbc03680bb12961e743de83630916054402388c50c9e29041ff8b04808f02d406a804700be04fc0458359015201bc140932f108a1fa41cb8077026e28ba03bc0b500be0354054806f027e022c1ac8077161d035605a806f007e03d451685a119760352093c64906b2055a06ac03f01ea28b406a8c330dca017c099872b016a01bc0938159186a2c5c29b8c152c6a078a093c03f016a01bc07a85a1145903d601f80d51866017c05a806f2e7e0d441408c35020a0d6428b40d5807e03d400380d500be04cc39580b500de1d6c1408241052a3c1207ac86514590356003803f00be02d4037822b145a2c343ad826f0a0d02d601f805f01aa007c77f80b481ab122c02f876f027e493c77f806d019a03541008a3081ab017c05d8ac300be30649cb8a408117017c0548047186d021e8578839019e06ca023c08700bd00fe02392e700be00fc1818047011604b402f801f00de1b9407a803f0cd604040938359175a0e147f391e9135a12ec0b78c2b1bbe137497580d51bb6095c1938339121a130a093c05f09f6027a045c05f003e01bc01f808b25ce0754518404780be0a0c01f808b0382049c51785010dc2011c8ab86ab13be0d94797404780be022c07a8a0502661cac023866b146208043158359075a41e43768648824f219402f812702e601bc01f828301ea05b45d5412780be0a0c07a803f211a2eac093806f02db005c5724127825a03d4335805f01e22eb40e3862b06b2071207ac007007e19ac02f832d01ea049c03782a5022205b40e08243052a568c1a9817d1ff1073e93f811c83830c0c02f417d857e20a20b6c16d01ea049c03780f112d905b607a812700de0a9446a832d01ea049c0378173054a02b40b6906100be0d4c988416d80be03d4093806f06a60a0c078811101d6007c01f816d20f22af43158c2b186e13d41829172824f090c02f803f06be03e65b890b081eb017c01f835f065a022c02380f500de4a0c5178165146214dc0be40f580be022c146803f06be007c5178501171a1bfc3f086ab2342455cb0f8a3129ca28a201fc047011627cc56980f5167e00fc0eb8b6a807f00fc0378047011627cc1c28127216103d601f806f00be0a34023836101ea2d8c85c84ef108a2d243f48b6b072a4b9c0e040f5807e01bc02f828d008e13ec8588b49108a2dac3f486cb03820e5201fc047011627cc096890f00be007c152811102e62da419f803f01d60c441ae8a970fc6202490089c52a7e1aac07e915702ce2dac07c80f5038d022e02f8047011601bc8588839019e0fdc0d98ad283830c445b441b386d2) (ReplayFast.packedGroup 6 0x5414b358b368407033c41c84bb04050b9699784fb02020c0c9744185830a004c3b08a5685630d146f1418f8bf6003a0aac48d001d04fe243800e802704fc00987450e4a05547e9876682ab0554009c013031d066635282e5046208647194175820a0c0c1858142811b04fc00982ef02e9004ead782b1027e11440098199200d004e09f81750562023431f801308a2114c225830f2b4e076c1bc95970c820c940ba80290e3e1dd2192c23b050a0c9410c8fdf1d0e3e2c7f1858703863bdc37d8141011e3fa2192c23b1e3641b48348e951f363f3c0a08587108e023c5c3430f99a6337c10c8d0c856304fc7a782b12b9a22ea0bac175027e0082158c59f0561000e292800308a905d61878325012e05d2192c30f027e036404e8175824605d2187c13f1ee60c94ad3830f027e06443b382b108a20e32192c13f0ecd0c3e09f830f064a1d1439187252ba21d9a192c155061f1abc0c742efab2e0c92162c415001e0d6c6d8418f827e26443538f72827f0b1409f8205000a07e4347818e858b51ac7da8745058a0004af09734858b1d1409f82050d1e07760ee907085430124a358d1a827f04fc04b81752b5e04fa10fc005080a10540078da3043e0c3a09fc0a9027e0d0c177842d06660e5c0f382a1001e446416242ef868602a409f83bd05de15740f382a11bc6003c88c8345a12e0fd48454343815204fc00981e70686378c039800e858b0d8c002413f868a081434486910e8a1c8c3a480a91cfa060c0f381d903ca010416285a3027e241c1e28e3b073a0124895439d800a584c007839b8736089c1ccc39921450e6e75e81171b550e666f583f5211d0e5e7f19093044e41b2199c3332bae10b21c9c00103710e461a9800486870d0c1c842a1abae0a8420a43918152079c0f48414871f079c054438d833241c2194ce611aa6399420a83288717120400743898176108c9ea8819103a0e343c095688707292c92f846486fb0c1405b4373804230b40dd41df8c92012a09ac6cd026905565df81f8826b1d2431d863f02aa57341b98705132a177405488552932077c09a415582aa5ccc054415582aa00821b9d7332b4d03ce0fd80f283ab0dcc0ea4007800e08721bdc20106ae08721bcc1eb2b4d0dde0f5819a86e70d4c1ac8bd086db04b40a682712601075611b835703a90b1e19382c686c7368c113851121110d860248be885ab0fd416a435ba02e0fd480e434d8d1208121a5c1e901510d16347820486870124102433f8002009219dc417001d0ac632382ef0c910a869b38e9a809f0ac402782a0855f1224007425d8f4a0252109c04f055e097209dc14b026604c40a794fd0b2204ec0c9821311f90cde25490688657105439b800e82b7060c0c3815b1cf90ca61fa800e864b0fbc05286a686474d9c007407980f2003a18bc0f7006e053a18ac12d0e563f9c479862115aa136c44487b8861303ec0234305a46a42c2180c3df001d086e027821a85fb142400742fba45e003a17cd0d9001d0bd60ea934504a1088e1ac92a2843748e48ab859b2456088c98d4007800e086a0f6c00703d9072e00381ca85e3001cb95405d800e0172175c007141d091e003824685cf001c24241a5800e069216cc00726290b5e00383be857f001c99a42bd800e1a72065c00701950ace00392c08563001c4b442af800e4aaa155c00715350a7e00388a2853b001c4674297800e258a0bcc00702f10a560038b5c8527001c54a4291800e2f9a147c007142d0a2e0038bee8513001c5a8427b800e2faa13ac00712ad09ce0038bf884df001c5f9426d800e2be2134c0071729099e0038a1884af001c5a94253800e2fd2128c007172d092e0038b54848b001c5fe4243800e3002120c00717f508fe0038c0c846f001c604422b800e300a10ec007181d085e0038bf0842b001c54c4211800e2a7a105c007154108060038b9c83ef001c54141e3800e2cf20ebc007172507560038b9883a7001c49341cd800e2c0a0e4c00715c5071e0038af6838b001c57d41c1800e2bf20dfc00715fd069e0038ad0831b001c510418b800e28720c2c007143d05f600389f082db001c50d4161800e280a0acc00713b9055e0038a228287001c605413d800e301a09bc00717fd04ae0038b9e81eb001c5cd4053800e2d5a00cc61704223e8c004801908ed0126024805303060a62029c049030e060c2298f9e8093014c024852f01ea167431b87b907d503d602980490a5e14a407a940b0d121d540db818b0b4a183207ac0f50092014c0958143028243ac2d281e51e82213a095c0070522014a07ac0490a520742029c0490a5e14b429480530c6e196c311857d02660122029c04900a63dcc229876680a714bc294813c8093012402980f5000644ca07ac04900a603d409b40f3800e061417c4053809203d42ce8053132a1a0c3868f9e80a701242ce844d025603d402987890bf2060c0ab80f30d35055e0c185f903b23d0434181570bfe15340c7907082af38ec8a5405381ea03ecab5404980a60124244878901ea000c0fc96f70af904fe36c874881e71d3448b404981ea44bc0298003009216940c1812b029a116421480f301f60ae415f82c513b2310c213862f00f217e41be86a921b615fc0d385c280a703d4029818a8257001c07a8db7025611341488e16825736dc07a812b009604de223804b2266))) (q (ReplayFast.packedGroup 6 0x65e009824d070e00d40b392ff0166049405b94ad00ba0a34327901117ae2ba46c080a70c4a07e209bc125026e2edc188824d070e00d40098bb90346059a09bc24d070e00d40b384fb25fe02cc097812585e2080409b805d016e0b940b3812502c204b4926819701d6051499193c304a1065e09b812502c20b7c053819685bf080409b805d016e0b940b3812502c24bfc059942b108a1e0406e827103910496100813700ba02dc1728167285620ec2ec875b05be049432786630d7e09a2092c149024a14bc905835d25dd0b6694d8268826f08040f182d9016e0b9c18586e1244204dc178c01302550b9e0f182d904020bc40b382fd05b202dc100830b05f605842a1805103ae004c09f812b048e0b9c023825085f70c2c37080f102222af409580eb29a20942178c0b72a7a078a16cc20105e20b640b342f184020bc4009812b0616040429b83f085e3004c09582ef02ce04de2809545290e20f409b825085df055417d42e58a8a0b66564848b02c201440eb420f868a587202ec76100b901be037820e813f059c1ac809e849f5a54573420f81d648fc07d8a0a82a706cc578411f913211c202ec24f0e62074c10081610a0203fc172816700a2075c17388c105e2017417e813f02a6047c3cc825105b2176429d8c5b041e11a40fb80af076a041c177802280bb19ac2a0805c85e303fc335828505e201cc4db805d80ba09a2178c1250c56053429080ff040214040e9873105fa04fc08f825105b2099462d83b503ee041c53e82ef868601e41d342e781d603ec07f82010a021cc412882d90a764174474881f00e6033c0a985210c5621020a9c0ff29ce054c13480b3060243ea172c2010a02093c0b085370eb6152c41d85d905be0524092852f05ce482a16fc0eb20ba03ec128424f8de20b441278387006a1d5c0b3864f09f64e62151c1b906f20c6c9b242658a764f6201ec03d0759091e359849b0dc242d49bb88d310ea01ac56b83b50e960f541d3423f891602da103c0b706f20612101c12d02f107be29b87dc820700141ac801302ce040c335810106060f641038bd700aa2f2c07d83450972479c1ce86ab03dd015615186e102020c0c1ec84fb0a7e126c85c92eb040620e441e80710f9220ac4048943253a1ad42d585d510a21ea43df805527ba0b82103c16707b212ec0dc8bcb07ba4bac0388a90840713bc79d41ef82ce040418183d9068a3874558883d215e2ee20dfc3dd016d06a653193330e36193c3614197aad64a7a082c30d06ca1f4c0cb91bb020906161d18301075105d62e288f906f1059e0ea800482870d9c18181012cfe004c0f78af2826f0d1470e4103816e0a3407c80130ec220da07ac1b90602003a05bc01301ea040c05b412f850242ca08fc39d09710416181810100e20a1c43f41038ec200141a98bd481eb493c0098105016e1d8405b830301ea258459c836506f903d605b8103025a05cc08882a52dfa3ab4b7f956701d6029c26e82fd240e059c03980b301b62bac3bc877b18ca1764900920f1eaa313c08284510702585c1029252816f004c11f80b7023e03d41ab8d18816f02dc08f80f500260f0c1598083047d02de05b811f01ea004c11f8357037e081413882071f5502de081812d023e03d40e882a5029a02dc07580fb09f604dc9a283b5002608fc1ab8e0d2802299a08fc10302721cac77f93a5123a44c427085bb244e091a081c11f030a06fc0818839019e58e4a39898701e9040e08180b70026047c997823e823f050c08f8013025e2f5408180b7030a2ce410196388287061408f8013025e2f5408180b72a8631c2097c987023e040c05b8185002625840d4411f825e061407f8103016e13ec08f924f020a06a479f82e4825f061408f8367130d047e0c28265020602dc0c28b73265e20e406781b315dd040e0c28103025e04141b3801f05de05d41409249030a040c00981b31671040e178812f020a007c0a186e1002608fc0c28103037e0dc44a383eb28e603d43cd872b026648043e5811f023a0b7c09f80eb053603bc4608f57069e0814ad78003045d0fae37095990f362024900811f05fa570ca5e813685e3007c2a282f0825f04bc1f5924f01e90fae0978013047e06143af81be825f007c2a2801305de31c41888013030a0144b44812e86e7004c1b9420f89e6083a017c013005d08be091822e83eb05040fa43e9830e26821f2c0c112c9077e00981de83530d9c0d44019830e0062045c01301150f8e09c840885db0bb4762437b80260dea093c431024d019622280648397004c0e543e192de00121d8c01307610f7e009971e83ab004c0ea40f3802603ca0adc01302b50f762fb93d080870934021433980260ce21e8c01308d50f3e009913a8567004c15943cd802621b21e5c0130c950f0e00986488783004c3c943bf80265b3a1d9c01326390ebe1f683d0875b0fb41e6400f8832003a1d4c411001d0e9e209800e874b11ec00743a38906003a1cfc407001d0e761e0800e872f17e400743798bea003a03dc07b001d0d8e2ef800e86b717ac00743458a0a003a1a1c3e3001d0cce1f0800e8373143400740a1841a00143f591152b4606e40509038864b004c291430f802613c2046c08d23c10bbe177924f030a0414187969506b210d2187c01f02ea0614b448b3685df061400f82ef17a65a5457742ef830a) (q (ReplayFast.packedGroup 6 0xc6c02e810b0dd201cc0dc92ff26d60e1c16e92ef0a4e019a02ec01d00fa01c44e5805d02ce021c8588839019e03f203ec035003e007403e8087006a059c27d80d5016e04d454895451072033c07189cb01fb06cc52e40e3803a01f401a80d5016e01bc021808481ab059c00e806f00fa0214043828d1e5602cc97f8087051a059c85888450f020384053883d240213ec03e801d02f2272c0a780ff24d901f606a808700fa037e27d8287061a42c4182883d108a0d749008781243e06c407e91d480fb151401a84bb010e0c3400e817901be0c6c03e85d31109037e0378b451c6e27ba03ec30d0dd20c6c4428cb100f9021e04381d700ba059c00e81f700e2037c08682770391037e04380ab03ad01f602c831700f9021e04380d580ba059a043c4fb002604acaa288450f0200740fb827f00e2035404380de81ab13ec009812b2a8a21143c0801d03ee09fc05480711a5607bcab48db1016e11fc17540d3854602da043c0b305f20baa00ec035010e0074050c3210dd20f7402184dd20aa069200ec0b700ba059c00e80d30026028406a808681a73a7411e8004803b017405b828502ce13ec33e85c5002600740508bb9006a021c19080e321ea02dc1428167216220fc43386790c9e004c095820515e6034c0d081371a2d038e05080b700ba059c85888450f0200d40438013037201ccb6280d595e602cc05c92ff1425028605b805d02ce42c441f8867108a1fa441d91a1050a021c29b95c50c9e035405082690ca6072206ac0b70c560d6478a873b06ba1c6c97740a180ba02dc0b390b1107e219c14295c50c9e14dc31588450f0220ec8d084fb006a021c19086e9003a075c21280a114ca1cd4355864d01aa1364039969d2d8902860b3871b25de4ecc1ae95bd02c1021e01a8087016e047403781e300262d341ac803509f614dcaa28147107e0d7443384bb03522d12043c06f03c6004c5a68359050200745a08909006a122c0b384fb0a6e0c9ca0f835d1149007603780350862004c0ad801d03c62d3458b812702ce2b240d2401d802600d425d801d04a22f2c58b8127229e059a00ec03509760c843748431003a3a6c04380a1016e0ec4102828520320edc0dc818f0e2d028621880350976007474d84f5002617dc8a781672ab620ec3fc80a102562deca9583b701c50286aad88450f0202ac0098035162e0a040978af3123e02f40dc81851785021e29c84f50156004c21880350c4a02841e1401d8a7213d401a84bb0156004c218801d1f3e021c31283c307a602862fb914f02ce556c406954910760edc3fc81b9030a0b6458b8bc2810f39f400ec0350642153412f826b040a02842fb914f03fe00740b3406f810e01bc0818ac902ce13ec01a81350256551441e92011f4e07dc422878102020f740e481b900e64834075836c8207021c0e9806f05a200d40b0801f02ca06940b3812b03ee14dc1838d30810f021c01a406f806a01bc043c01f020501be03780b7006a0584043811d803e059a043c2f1216220f490088450f0204b40808087241a03ac0a68285014e247a043c035216220f49008fa703ee0c9c25d8537025a074c08081b9031e021c08e80eb1652053414280a7085e1b9438a82eb0d820c0421283a5023d047601a81b904a21514858883d240213ec17a811b10b20ed408e4087a16220f49008fa703ee00d40c781b909760944193883b09f604040eb8087013e046c42c811d80d61aac8af833a813f1fe4a9584a916f5021e01a84bb04a215141da8e9b05ea2de446e406f80ba059c08184fb1762072202ec01f006b0494037803500ba049401a810300de021c95d848b0ede0bbc26a8bae806b00d4092808700de5a54567406f806a01bc04f80131699027e09280870206027c56480b7051a047204fc06f006a227c10d8a1280df0494043831100de027c08186e11592122c3b782ef140e2824b10807314164ddc355882c813f01bc01a89ef1592059c09295f5010d01be04381250622140401a80b700de27bc0a18111013d050e0928035010e0c44075923f01f62d12037c0b7010e0494081828d023a01bc05b8087024a040c146953d05fa04740a18a0b1c3a011c8f384b91016223418e8a0682871404359898b0dfd047618882a502e6044405380eb023a1e44900877d0fc6037428d8394810f00d40928b4b02060c0c0438a111592044455e80b701d62f2457884f521a5021e092803516960174092803516960c0c081876f17824f54177405d828602da01ac19715e2065c0438167006a02dc02e801317ad00d601a8197142204941b48153176e1dbc17789bf1781021e01a8197142204940a98087176d065e092801303f2059c100900d032d088e18083a323e5080600980351426049418881f902ce1404aa288450fd2088c4ed41f983f202dc0a98035024a080450381250026284c3b78a0913b60bbc18892af103a1fa41114201a576093a0a9c15302ce122c00980b700ba2f5c0a98167091602dc0fcc013006a0494188805d1686284a0a9c12509f600d40fc95451072033c100815314210806afa812483f300d4092801314262f5c0cbd69515e504de78588450f02029c5c54035824a0e1c97f824d006a02cc0b381370026065c024828103f208043be883f21723c2c1848bca84030494ab482af0362037c548806b072e02d20fcc7610249) (ReplayFast.packedGroup 6 0x720a0c32d2c2d04fe866801c827722f400e41398cba02da09bd6e1003904cead8801c81df03bc00e4131ac520072095c8ab003904a6a66801c824f48f400e4125a4d6007208fc351003904768f4801c822f493c00e410f8bfe0072084c72f003903f6396801c81ef1cac00e40f58c6e02da076c68f016d038e34480b681b31a1c05b40c78cfe02da060c139003902b62f080b6814b1a6405b40998bda02da045c68d016d020e099801c80cb0a9c00e405b855a0072027c3810039011602b930725c100be00d90ea801318ac04140018012081434780010096006c5c240018012081402482af0d221a3c000838f000a0e64113823d005e011402783f503a2398a027c1d11aad01160e88e6a805f3f841d58daa801300bc00480050376025c879819d07c9002600484511f460362017c009000a1d9c226845107c20884017868b05aa0aba017c76708a2022a008d46b0afa06dc4fe813913720262004c00908a21d9c00480ad0022565c22885c101c5004611783a08013013c0048133029a00e401783a1014a08bc0db801100ba4b8409f8178805f00240999597008a122c09f847d005e038c06380c0808b013c004886502f10026032801d009e016c008800911824b8409f839f02f2116c02281631311016e1068f72809f05a40a594cd029e0f9c4a8813b025a04c4a7e803900b6013c0f582b904260bca060c8fd28d6030422d825b01d9019ead78daf00cd018600282c504320182076d3c3075d016602c92e081cf30ec00240e586c602da04ec59d093e0f4c04e40dd82b20a3c46c826681873ccc10193c2815f3cdc7748d7f10623c02051c829067a2cc204ec49f095e25aa04cc34124d102561d180b681270e1400e406180c202d2040c155016d01866d18fe280bb011400e867b00ba061c03081090216039427182e922162762022c05d00c204244e0805d065a3fdc196804500c2139c271812d00ba4384706405d808a018408480811162030c4ec4045805a01747cf812d012605ac02e802d00c213a427384e309ba060c022854f0a5648da049c05d00c213a40af88970ea5017601681451162062402e402d80c2024c09684e3014614c430f84e30059024e040812d1162024c04a81bb005e008204ac2050127018404084d302be22c4084804913b20024a1193630d1e0abc97080d8811f0de41d180f480c303dc85b814523a604b40028061013a3a3c09183931321018609691d3216e051403080759fce0072030c32d00c2346403a8e3d1fae0ae42054061865a018472f808f044a3f72047cd1f00eb02747064061865a023c04e806100ea3832030c09d01ce24f415a8061035e3832047c32f06623f0415c8f9e810306240c396e1003a38f40408331065e3f02040c189030e5b8400e8da71c7901d667a832f1a3d01a63b780b6805710fc39a402582ae014410b401b802a007c00a81730282051407e801b004a00ac73e83d1077900ae054848b059e39f40f881f318ea0c94347821e804b02a40538001004a122c177876f0056167c89083ca805702a400281e503d2004c135807524be072c06e87770f86490c145876118a500960f381e5000206441878170803700540a0814501fa02a4012800103ca010415d85a30036004c24582ef016200ac04a96470d422c7a012c013004a39f43248c7500d1009e01b95b925c10096245903107be39f200ac141028a03f40548013004a009c05680af0102024c15b8e7d08a2114c225859b079a03b4350808f0dba103c3468047043e4b840f080150131024e07e81450282009401380ad010202a40098183000207640f485a301261144530844b011e45341e686a1081e026671d8924812703f40a28141004a009c05680810152079c00282bb03ca07a40008013078a043cb42911f0d422c7c1cd8046810302a404081e703d207941658093078a0264087c44f2d090266002801308c606f476781171bd5024e04080a903d2079c2288a6101130ac405a4081856e39f422884531d5e0204346808c810339f40548013043e07c4ae940278282051407e80a90026009c15b8e7d0c9230fc3478069059e50640f883d3043d01a60098180804f056c0548001008202c4013819104b9009e02080a903ce00140f281e9004a051407e81b5002615842d383c1078a01a403a968d1ba606f4767908f1bd6428c01390aa80d302a42b6856103d2076400986dd00d2020425c83451c761a2420140818ac200ac19986ef015207a40ec834d0b8501a61e09684804b05040a280fd015202040348089000207640f481e500824e5405881790132024c012810f07821b9c70585c309ba05bc17b9684821f0c7c2d180810f4902260408013056e39f461f83c1064e44840bd40818312060c1634069815203f408e80690f4a043a034c0af015a051407e80a90bca1b9c0bc88f100d239f422883bf08a6087c34181e11c760202034c6e70bca02bc05681e703b2079418f8089272a0aec71d80e9079a01a40949684823b04742d1831e823b17c473e845108a65afc0f8821e821f05040a280fd0152043c00081e5063e00942138738820719ac10240fd812e43cca35833f2b5e0a62071c37f0d2a02da06ac6891e59021e26e84e7075101f61cb80b680df0bf42a940678ce21a5c05b405daada0d1c00e403586f202da00ec07d00e2007401a806f010a)))) (q (q (ReplayFast.packedGroup 6 0x1cc838801300c20d5462e403b800201a42a2805100920a4201cc047007602040d9806900e6015c009801f148a290c01c81170de2265c1aa8a3f1a323744281888b00b100e601d8069008e015c0d9801f1486004c522808100e627dc5478039147d015e00f803b008e151402b8051010201cc034801318ba0f24030c11715be4e7c4138b2480af0004023803b036601a4519801f187a0126b4a8b12808f000401d80810366011c02480730026007c51e8a3b00ae026c4cb805b951e045c4fa4057807600e40404049803e011c01d8081036601a40398049062200e41c14049810200ec01c8049010201cc02381b300d2015c02d8013149a1464232405b809200ec1aa811680af02048268dd1063234aa024c0810076007c02381b3002601244ff8a01007212d44fc40398a06591c07d888929f600e2024c08100e600ec023819f060604043c587950f860ed41db92af2c8e06cc4f24047810200ec1c480010076007c009808127aa15041818c5316ea045cb358b1a8077000404081b300d200ec14782910a82007c145403b836601a42a2803b04ce014400f8272807702040d9803b08464abc0ac403b810220743d08781008e01cc9f3803a808f205c400808107ae06cc27f807313c25b64265816c8077266ca1f80eb014e03ba01cc39101dd009e0008026806f00041b98f72804b00041ab802503e100ce0288156805f0004009823505a630b44e1402d8c6241e41ab81168047002c0c5401980020a3c0e38291017e21ba005c001001609ea008c1b9040d002e028813c8007525c0ab40018002002c08181f70152000c0f383bc8007002c081804900060004044400b8002408c00581830041002e00c804900060004005832b00c208c40008003016a0ca46f188fb03a1002e1408019047e002c13881c080170064024800300020044043828104e24d8c00582d700f601e401184a509f63cb41a48199028a011c07482ed038a016c1ab833702b90046000801900924d8c008845d02460662008c281002209c413680330002000c00c804926c60a04008802d1a56019c26081eb0476076c035800b1e7a20f4400927b09ee0f5c1fc8587014e21143c08839005e14fc1388f2d01b6051403182ed02b2044c01b835703c500de6858f9b10561be40e1403380320a04138823f038100be01d8037045100b602b80c9025a4b8401c9260802300640248001084a08040b284a326c60d241c6400b805a006411f800b002200bc000804900060b14035900701c21df441f809321620752017c00119be006405381f907ca0662005c00b000200640249363000604b402e92612de6029c00882c519be338466e901d202e3afc0358f5f006603843bb877d107e00bc1f4817703061302017c587047e004c218910700ae06d497083bb0fe6215c2ad85d5270216ac3a58b888017004c016812d00ba042c93091d30016006402480012de64d8c00182c500ae1bc4b718029055203a2016c019047e00040bc8f2c8023004c005c27105020732001c00100060044016800b000600b4008900b04bd00b60f980a8802300442c9819d078e0044016852f011900b62c98011000646349fe913f03e60062008c593018e03d400280f3002206f2001c02d0206000a016c00300330a1400090228007000c008c01100320044000804926c606dc1c6401181160d2c0ec40038022000c0b7823f004200640168179025100b607a85990306020c0564019800206ec3b385c1014900460b78098800705bc000802d0006036491284e709be0d2c04580111cf9000e0b7802d0002000c06380190719000e060802d005e060c0b7800104021664087800324cd00be4ca8375005a000491284e5023900b6060816f000203f401681831572304409984012a4a00bc4ca402d805a01fc060816f00020264052802101ea565c1c680a3015b112cad380ad0275028e0008fa3134d0266024802f8116000422e81f7005d00b60b785630b3216542c9809905920b3c0548829014600b203fc16f01b201fc2cc802081fb05bc0bd816f03f600d4072801302ce03f40878ab9268230420b3c16f03f6039406081330182047427086eb02cd05ee0fd807f81b2031c116807e805f02a40f4802e82df0004142810319be074c2608785030616640b7817b03c9074e081800103a6084c00541d38b26074a109c097050a00040818cdf0691058e0b1805c82eb19aca8940b782ea02da050c0a1016d08363358402806319ac018420585de02da047c08f016d080e33584948403165c05b41ff844602da0fdc35b016d07e61b080b683ef0a8405b40d581aa02da0f8c32d06f5075619681d4803b0c5400e41ef9dfe00720f2c2490039077e33581de8087010c05b4049809202da02fc05f003901fe03f801c83c70f8c00e41d9865a0cd20ebc32d0471074e33583388397446c00e41c98cc202da0dec9b5003906de19693e883672b2405b41b1865a568a0d7c4c5003906a633583c2834b07ec00e41a1816e157c00e419d8cd60f3a0cbcf57003906260d280b6830f423400e4185a79e02da0bdc66b077d05c6449801c82df19ac1d9416b8cd60aca0b4d0db016d059e494801c82cb249405b4161816e490400e415f8cd646f20adc32d28990556439801c82a7247400e414b865a40420a3c66b22450236335808c826b04d405b414390ca) (q (ReplayFast.packedGroup 6 0x1acc02990b52d0621da017c037005e01cc107403780020bfc971402f81f6000400680130072006411b827b097e479c1da83451d42202c5bd40198026016c00c802f1a56009c01b81e700960772017c00100e60034002802f04d6024410b828906ae555c02a828a805f01cc6dc800100e600141198219004237ac6168daa8033016c0398039003201a40bc809104d600bc013806280d3004c02d801900e6003427d803b0a9621143c080ab0122036c13880b3039a5c240924063a8b6016a00cc001001a071c02d84fb002600ec2a588450f0220e4067801925fe02cc13895688033000400681c700320a3cb1c816080b7004c0348063249a045c97f929f02c60504394805b2ad5018e034814300020034031828900260a5427d803b01a2152a034c03900d101de006815727ce0902031c0350072018c034c1791e5a02540668e7b001a0af201ac6e5037200d4387406380020034009803b00c603ac02e920306ba024c00b821d02420a2a031c06902860004b408e9b002601dc000801309f6003401d854b107a20249008fa700c6040441d82cb053601e4035936102360874145809f048501e6000810105a220e43e187c9107a003405a8005012a07c41ab82410dc206ac4858217039a02f4a88826105c101de0008e9b09f6003401d854b107a20249008fa700c60404168883b0ff20bfc1bb8259016a001404a81f106ae090485a82170456107c83b406989f60034009803b0a9620f440492011f4e018c096810105a220e43e482cf059a0bfc0cd829b25da01ac03481fd000a050c0eb81f11f3e0ef47c090b50036038c2c280ae80d30b440ca82e105b61b841ae80171dc60dac07b4063801a171403e92a7042101660dc80352389015e838815b187500a60fd80e50afd0036009800c803b069401c81790186024c00e400d805200e4140805702f204b400680c280af0e44098400d801a015a014c00100d213ec6f0854b107a480402c87610052018c4918b8f00ee28040c480ff243e021203bc001005201643b08063171e01a427d8de10a9621143f481531f7a2b82031c00100d213ec3b0802900c60284629807725fe02cc0974077800201a43b0802900c6028427d8de10a9620e40678a5901fe467c08b4063800201a46f087610052018c566830d00e2037c2a38a5880c700e4021806280d301643b0802900722e2463780430142018e0698179102501663b0805900c600e459a827906ca041449f8ac700cf06e40df40638002016408083030ec213ec6f0854b07b220f442292010fd2487c3e981b9037e29b202cc0010ec200a401c8c6f29e637842a588450fd21f4c59d40558072054c0aa817901a900a63b0800100c201a4014809b16ee0e4402a4029800214040348de10a9620f4404883b0ff220e43e180cf00c200a4188803900ce05e4031814f014e016421d80771706280425493a9099e4dc203bc31100c2018c41e88091072033c85a84a9232e293202cc059007205e4796809500c2291403b825516f9016600085011bc2152c41e880900c20c4402c934307b101de00085011bc2152c41e9201101220ec2ec88390a7e018462b8b7d09360ee4aab8f250e9612dc9b0406980021bd401c8d7700cf0e440a140618722045a014c761000203ac1888501007200a40bc8dc91bc23d742a5885d00e620e451e87c311b63cb42688095148a1464993402980ee03ac188850100720184031805d06ba00a45c494e92402050c3f18998805300041888063005214046f08f5d0a96480c0398839107621140348b7717061f0c2ec87e900fa236c256839509a20ed406b9327016a02545be4063800200e46e48de1240621745004061800203ac18886f5007248fc03081790aea082443889f880c303ac188923f0a0200e402e835d02860d547a882e316fd00a6188803900d600a4075811900c248043f1806700f2018c91f8b7f1656050a03cc06700d60c4401480eb023248043f1806100722e243e98b3480cf00040358311005203ac03086f50072019c6bb8077870e0172033c31101d6046490087e300c601741ae9251009d00a6000802900ce01ac18881430e3a265c27e809a8053019c37a807700d601e40a1807b005201fe69592ff018a441c96a81ff0ff901ee188850100722e24080835f050221fa014c319020e4bfc9b58029028207840ed83ee80f3000418885011bc2152c42287e900ce26640a1406981be0212033c00100d60c4437a803902f2053c05380671aee37842a38a3d05020432033c3110346000401c8179041201ac37a8575132e2a3c08b89fa80c7000437a803900c248fc2ba4061800237847ae40578036016c67591210ecd003600080970162010402b800c80b7000400d80210f461d9a02bc04100ad016603992011d42067c3c1811880af006c010404b871e03b402540498dca1c3c0bf86c10da255ac0b493fc808f000424f86f1070e06b497f915900ba55ac3ec9537126d01160008b1c807b004c0ab403b800214dc29a8216807300ec01e80bb007206cc034820500e6378c0228ea6807b000401c9353036600f41478a3b0026081451e8073271241c404d835500b500f6000803b007206cc034820500e64e246f18045007a3a9ca7f8a9c8077000401c81b300d200ec519820500e64e246f18a3f007a53fa01dc03926a601a401d8273040a) (ReplayFast.packedGroup 6 0x166c031849f00f9001600283530049008616083270152008201bc38b007d003e049801300120e440ab801d011a01cc1c58240801b00340078045002600e401b8096808b003c006804f25ce03e401bc3650089003e0078013006d003e040809d0026003a04ec01f001a03c408881ef007203ac0e786d4810300341b3804f003e004c01c87f71ff65b1c3e04061813e3cb2025c71f021604b4a5692ff070e02040a580a519a10036009806100950026004800c8003000404e40ad801a000406e40a5800205d400640a3a9560032050c001041a0032018c00d000200c204fc00d0002080a026c04d0019026e081800c813300040ef800c812f4a0c0064095800207b2049c00103520032048c1150019023e47a800c811b144c006408b978a0032044c76d0019021e00082bf00190216006800102d502060008ea880ff0034000815e80fb0034000814680f7595c006407980023a6a03bc675001901d61ed800c80e3209400640698ee20032033c3fd0019019645b800c80c70004481405fa33a003202ec73d0019016e76a800c80b354f4006405598b60032029c2850019013e141800c809700045bb40498c5a0032021c629001900ee00082928073000462940378002313201ac001013500be000828e805b0004145402b80020a22014c00104f5009e0008274803b000410b401984fa0032008c001038d003e0008a3c801b0064355801d09f600440ae800d0072003c0bc8130801b0004007800d0052009c1474029803a13ec00880190d560574000801d09f60044aa28839019e0034014835d26a202e401381c6805303dc000801d09f600a404d800d039607149948065049500a60008137003a13ec0089545107a48044048039001e05e400c86ab001a216407595410396019401382891f4e4c6414981a10515009e00e80190d5613ec56080118072003c0bc801d00321aac0068027215e004441c8f2d019e004c115885912fe03ac04a8077024d009e000800d0026085a008c011003a003c0068035022e000e00181cc80230074857883d1012006425d86d90055003e0008011001e04d400e80190d56003425d8027042e08ac4bf8066804f009c00e84fb00321aac0ae402782a6003a008c001003a13ec006800f026a00ec2a5883b0022009c00c86ab2a560a4a008c01d09f6003400781350076152c41e920100323e9c01480110da6092a008c001003a13ec006800f026a00ec2a5883d24023e9c014828900321aac03888450f0223744bf83b50022095c38381a68053010c0074027803a003400781350076082c44a80430529003e00c86ab001e00740138013217220f4404883b005254ac015c0190d56003410e90b5052900a600e80190d56003c013801310b242e441d800d013e07341388abb2abd009e0008013003a003c85c883d10120064355800d0516085c85a8289003a13ec00c86ab02ba047a007c001003a003400790b110761fe4013826f0136004c4d2822a804f00e40968019093e030c36d86d92c4e009c000812d0032006c0c0959f04bd009e000812d2c4e006436c80390186127c00e800d216220f4404883b0d56009ca95801b0302097c10e82bb0efe42d49df8294804f000400c86d90d5600341458217216a0a24000812d2c4e006436c80390186127c00e84fb0d56006c0ae818104be013c095400f800204b400e84fb00321aac006800f04ea0a2c04d86db0d8e1b6401d82170a9620f44049201216a0c4c1448293039215fc21588f302ba0422007c01d00321aac0068039215e20ec00780c3002654ac115400f80020064006802700d601cc0388095060204e4015963d09661b1c007802900fa0a72015c00d016a0e9c03e83450429009e00e80a7215e21143c080e110760064355800d002654ac13881cc8047004c11b401d8002003401c827b00321aac00980ab046e14f4318802d027a008c00e802f04a654ac20f883510ee00ac85a871b00be014a00ec001001a00e413d8013046e18c4055801d00321aac0138f5301860912017c001001a00e4016802304f6004c11b802f0faa01d4a3581fe805f000401c800d038209c40168023027a09ec00982370c6202ac00c86ab111a223c40487b7216a014c08f81d52d5500b6000800d007209ec00982370c62006435580ab097609147a981b9003a01ac05b8297037e2d64024401d8002003401c827b00321aac00e8135046e14f431880ab000a075425d82451ea6023c129952b083e1e64015852129ce054c0c5401d800200643558039001a04f40168053216a21dc8d0827b006e08dc0178245004604b43ea801d2c4d00b6000800d007200dc11b802f048a127c011812d04f600640c0802c806f003401c802f048a00d636c8018805f00040068039027a09ec0098237006e00e408b81d50009006600680390026006411b802f048a012c1558071006a01541c392ff022e010c02e813d00fe1acc6ea8dcf066205046d44055800200d400c800d0072012c1558071005e091413d81790046016469584a6806b00e400c800d00a6012c1558071005e09140098237006a2a3c09e4035806a0064006803900960aac13f80a900e234ac6dc404b801a00e400c829700960624011404b801a00e400c802f048a004c11b8185027a1acc025811f03aa41f2025c001001a00e400c827b002608dc0178245006f))) (q (ReplayFast.packedGroup 5 0x5400084f90006045c14a8bb10399002e006800500a20002003c5450039000e009800d000a000495d800d0002054400a800300150006000800580260082000c00d000a000400a803c8003050c006800f0026005400081cd000e0a541b58237003214d4ab188390f92221c131955e801f00340098015046e14d4ab1883f10ce01da003c117295a0e1c97f866508da015a002c00f000e001408b817c800b000400b838b05fa003c003818d0026055c041830b000a009403f8011019634cc1234005801e06341858001002e0e2c17e8013010e055c6979057048e0014b0f816c802f003c003818d022e01640be4007801a003c0c680070a060bf4008807b00e251940ab400f8002044415280f102e65bbc07580a7001e03ec0068017043a090c021843c802f0034039805f04960c2c3708088800f004c006818d0a020a7c0008157010e14f438e80070022032c03d873504ca0e2c180888f076a0ea443385c500e9001e006853d2c162224b0f86c7076a1aac44c873511222234407805b004e10e2000c007004602b40068023008600042a2805104e601a400b4023801a001c00980010a8a00cc10e400780025bf40b982fd0062155a000c00d002a008c04f8f2d001a00a485788390f86013441e9201101200ac0968535013e001c00a81a7039a005c02c871f216a4a9c90193610d561714075806b0e8e053405a800103e900ae006802900c242bc41c87c3009a0564b9e80168053003400a8028800f003400a80070053004c1204007801a0054011800d083e018400a90af10721f0c0148007070e4bfca568171013e052c073402980c2045c0258178804f107401b4021801a005410e401d81423cb2008c00d04864aec0b6400f871601ba006c00d001e004c00e400d801a003e3b08021003e00b40138029002200bc0078117005642d443a80cf007d004600f802d02222af4b7780eb006a540c015400f804200b4013815101fe2afc02a802b00760c640078011003202e41b7806d2001003e010802d004e019c00740298042007c016830b00565bbc08b802f0ebe0042007c38b001d009e35586b32c3e00d2007c02f004200b42808095001e3812010c029004212ec01a84ef0072009a01fd473002100e6014932f1072033c008803928e600ba01cc02900424cbc372883f10ce024c004805d0c9e0472010c0290a6e00b4ab1883d1072033c27c8021006a521c013c02b011e045a010c02d004e02441a28e1d0056011c08b802f2c72004200ac0430126014c51b902b00363cd2002c00505820262002c2c3000a0b04049825f002a2e12002c1110a8a0084160809304be006c0028126804b) (q (ReplayFast.packedGroup 3 0x1940d8808a8007026c00680030002007c0e08019000a024c0038237008612ec12286e504be339403c804120320edc0dc800b03260c9c0c7915d0576065a005c00d012640641db81b904be1b440c885c91665001600680930009001e97380008007024c00381290106001c0a4800d01ee029c00380030a6a061c857883b108a1fe43c0800f2d6e0734021800a801f00340538157010e002e0518cb9083a340a003c00d010a014c055902b003639ba002c09b0115000e0d78001801a00040028003001613e43ad955b107621142ec87810126003c0948127027e029c07580070d565adc95b83230389003e00680050016) (ReplayFast.packedGroup 0 0x34000809b009e024c024902a8003026c00092e7001a000c0498009039a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40916 : (runProg 6 (evenMask 217) (s40916,get4 s40916 0) p40916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6667 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h40 h64 h78 h87 h90 h94 h110 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s40916 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3654,(R (R Z7651 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z1040,Z5256,Z1040,Z1040⟩,⟨Z1869,Z5776,Z1869,Z1869⟩,⟨Z2677,(R (R Z6916 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R Z190 u72 72),Z3864,(R (R (R Z7807 u40 40) u64 64) u128 128),(R Z190 u72 72)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5361,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2080,Z6022,Z2080,Z2080⟩,⟨Z2869,Z7078,Z2869,Z2869⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z4408 u87 87),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1418,(R Z5548 u87 87),Z1418,Z1418⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6558,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R Z3075 u64 64),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4601,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1610,Z5694,Z1610,Z1610⟩,⟨Z2522,Z6779,Z2522,Z2522⟩,⟨Z3399,(R (R Z7482 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R Z7675 u40 40),(R u65 Z32 65)⟩,⟨(R u22 Z1101 22),Z5274,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u45 Z1898 45),Z5799,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2726 113),Z6942,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4212,Z7844,(R u65 Z237 65)⟩,⟨(R Z1276 u26 26),Z5380,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6134 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2924 113),(R Z7158 u40 40),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4504,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1448,(R Z5567 u87 87),Z1448,Z1448⟩,⟨(R u45 Z2311 45),(R Z6630 u40 40),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3137 109),(R Z7373 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z962,Z4644,Z962,Z962⟩,⟨(R Z1672 u94 94),Z5717,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2556 113),Z6810,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3467,(R Z7554 u40 40),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R Z7733 u94 94),(R u65 Z67 65)⟩,⟨Z1149,Z5293,Z1149,Z1149⟩,⟨(R Z1969 u40 40),Z5823,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2777,Z6975,Z2777,Z2777⟩⟩,⟨⟨Z326,Z4248,Z326,Z326⟩,⟨(R u90 Z1348 90),Z5404,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2211 43),Z6334,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u90 Z2976 90),Z7234,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u78 Z699 78),Z4534,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1507,Z5655,Z1507,Z1507⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6702,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7406,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z995,Z4714,Z995,Z995⟩,⟨Z1768,Z5735,Z1768,Z1768⟩,⟨(R u113 Z2617 113),Z6843,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3555,(R (R Z7587 u64 64) u128 128),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R (R Z7768 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1166,(R Z5331 u87 87),Z1166,Z1166⟩,⟨Z2015,Z5854,Z2015,Z2015⟩,⟨Z2819,(R Z7016 u40 40),Z2819,Z2819⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4304,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1384,(R Z5530 u87 87),Z1384,Z1384⟩,⟨(R u107 Z2233 107),(R Z6471 u40 40),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3009 43),(R Z7307 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z756,Z4569,Z756,Z756⟩,⟨Z1574,Z5673,Z1574,Z1574⟩,⟨(R u113 Z2506 113),Z6736,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3323,(R Z7435 u94 94),Z3323,Z3323⟩⟩,⟨⟨Z1021,(R Z5227 u87 87),Z1021,Z1021⟩,⟨(R u107 Z1818 107),Z5757,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2661,(R Z6870 u40 40),Z2661,Z2661⟩,⟨Z3615,(R (R Z7617 u64 64) u128 128),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R Z7655 u94 94),(R u65 Z20 65)⟩,⟨(R u22 Z1051 22),Z5261,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1879,Z5781,Z1879,Z1879⟩,⟨Z2681,(R (R Z6923 u16 16) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z194,Z3874,(R Z7819 u40 40),Z194⟩,⟨Z1219,Z5367,Z1219,Z1219⟩,⟨Z2087,Z6046,Z2087,Z2087⟩,⟨Z2876,Z7103,Z2876,Z2876⟩⟩,⟨⟨(R u107 Z556 107),Z4470,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1422,(R Z5553 u87 87),Z1422,Z1422⟩,⟨(R u107 Z2273 107),(R Z6574 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3087,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4608,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1619 u87 87),Z5700,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2526 49),Z6789,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3418,Z7493,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,Z7683,(R u1 Z38 1)⟩,⟨(R u22 Z1105 22),Z5279,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u109 Z1925 109),Z5804,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2748,Z6960,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z251 8),Z4220,(R (R Z7850 u64 64) u128 128),(R u8 Z251 8)⟩,⟨(R u90 Z1283 90),Z5385,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2175,Z6218,Z2175,Z2175⟩,⟨Z2942,(R (R Z7166 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u45 Z633 45),Z4516,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1457,(R Z5572 u87 87),Z1457,Z1457⟩,⟨(R u109 Z2324 109),(R (R Z6650 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R (R Z7383 u16 16) u40 40),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨Z982,Z4666,Z982,Z982⟩,⟨(R (R Z1677 u94 94) u128 128),Z5721,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u49 Z2576 49),Z6816,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3498,Z7568,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R Z7738 u94 94),(R u65 Z71 65)⟩,⟨Z1154,Z5299,Z1154,Z1154⟩,⟨Z1976,Z5828,Z1976,Z1976⟩,⟨(R Z2784 u86 86),(R (R Z6981 u64 64) u128 128),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R Z348 u72 72),Z4268,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5412,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2216 43),Z6374,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2983,(R (R Z7271 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4540,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R Z1514 u94 94),Z5659,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6718,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R (R (R Z3210 u94 94) u110 110) u128 128),Z7413,(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z999,Z5196,Z999,Z999⟩,⟨Z1774,Z5740,Z1774,Z1774⟩,⟨Z2645,(R (R Z6850 u40 40) u94 94),Z2645,Z2645⟩,⟨Z3572,(R (R Z7596 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3830,(R (R Z7776 u40 40) u94 94),Z139⟩,⟨Z1173,(R Z5335 u87 87),Z1173,Z1173⟩,⟨(R Z2021 u40 40),Z5860,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R Z2836 u87 87),(R (R (R Z7026 u40 40) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z455,(R Z4378 u87 87),Z455,Z455⟩,⟨Z1394,(R Z5535 u87 87),Z1394,Z1394⟩,⟨(R u107 Z2240 107),Z6486,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3035 107),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z773 u111 111),Z4573,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1580,Z5677,Z1580,Z1580⟩,⟨(R u113 Z2510 113),(R Z6742 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3327,Z7449,Z3327,Z3327⟩⟩,⟨⟨Z1028,(R Z5231 u87 87),Z1028,Z1028⟩,⟨(R u107 Z1830 107),Z5762,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2665,(R (R Z6877 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3619,(R Z7621 u40 40),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3679,Z7662,(R u65 Z24 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5265,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1884,Z5790,Z1884,Z1884⟩,⟨(R u113 Z2708 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z218,Z3878,(R (R Z7832 u64 64) u128 128),Z218⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),Z5371,(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R Z2097 u72 72),(R Z6066 u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2885,(R Z7131 u40 40),Z2885,Z2885⟩⟩,⟨⟨(R u12 Z567 12),Z4480,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1432 12),(R Z5557 u87 87),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2297 45),(R Z6586 u94 94),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3100 u128 128),(R (R Z7353 u16 16) u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u90 Z924 90),Z4624,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5708,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),(R Z6797 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3436,Z7507,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,Z7693,(R u1 Z43 1)⟩,⟨(R u22 Z1109 22),Z5283,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1943,Z5809,Z1943,Z1943⟩,⟨(R u22 Z2754 22),Z6964,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4232,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1306,Z5391,Z1306,Z1306⟩,⟨Z2179,(R Z6254 u16 16),Z2179,Z2179⟩,⟨Z2957,(R Z7175 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4522,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1468,(R Z5577 u87 87),Z1468,Z1468⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z6662 u40 40),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3158,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z986,Z4684,Z986,Z986⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5726,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6823 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3506,(R Z7572 u40 40),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,(R (R Z7747 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1158,Z5304,Z1158,Z1158⟩,⟨Z1985,Z5833,Z1985,Z1985⟩,⟨Z2790,(R (R Z7000 u64 64) u128 128),Z2790,Z2790⟩⟩,⟨⟨(R Z352 u87 87),Z4276,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1360,(R Z5522 u87 87),Z1360,Z1360⟩,⟨(R u43 Z2223 43),(R Z6426 u40 40),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u90 Z2987 90),(R Z7294 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z724,Z4548,Z724,Z724⟩,⟨Z1518,Z5664,Z1518,Z1518⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),Z6723,(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩,⟨(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R Z7422 u64 64) u128 128),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩,⟨⟨Z1005,Z5203,Z1005,Z1005⟩,⟨Z1781,Z5745,Z1781,Z1781⟩,⟨Z2649,(R (R (R Z6855 u64 64) u94 94) u128 128),Z2649,Z2649⟩,⟨Z3589,(R Z7600 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3847,(R (R (R (R Z7786 u40 40) u64 64) u94 94) u128 128),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u22 (R u8 Z1204 8) 22),Z5353,(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨(R Z2043 u111 111),Z5869,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2847,(R (R Z7036 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4388 u87 87),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1399,(R Z5539 u87 87),Z1399,Z1399⟩,⟨(R u43 Z2244 43),Z6514,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R Z7323 u16 16) u94 94),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u78 Z806 78),Z4580,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1589,Z5682,Z1589,Z1589⟩,⟨(R u113 Z2514 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3339,(R (R (R Z7460 u64 64) u94 94) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z1032,Z5248,Z1032,Z1032⟩,⟨Z1841,Z5766,Z1841,Z1841⟩,⟨Z2669,Z6886,Z2669,Z2669⟩,⟨Z3637,Z7628,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,Z7669,(R u65 Z28 65)⟩,⟨(R u22 Z1097 22),Z5270,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1888,Z5794,Z1888,Z1888⟩,⟨(R u113 Z2718 113),Z6935,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4200 u87 87),(R Z7837 u40 40),(R u65 Z227 65)⟩,⟨(R (R Z1253 u72 72) u86 86),Z5376,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R Z2101 u72 72),Z6086,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2890 u128 128),(R (R (R Z7144 u64 64) u94 94) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4494,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u90 Z1441 90),(R Z5562 u87 87),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u45 Z2306 45),(R (R (R Z6598 u64 64) u94 94) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3104 u128 128),(R (R Z7362 u16 16) u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z954,Z4632,Z954,Z954⟩,⟨Z1656,Z5712,Z1656,Z1656⟩,⟨(R u113 Z2552 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3462,(R Z7531 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,Z7708,(R u65 Z63 65)⟩,⟨(R u22 Z1113 22),Z5288,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R Z1964 u40 40),Z5817,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2768,(R (R Z6970 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u8 Z308 8),Z4236,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u90 Z1341 90),Z5395,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2203 u110 110),(R Z6278 u16 16),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z2971 u26 26),Z7215,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u109 Z660 109),Z4529,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1477,(R Z5582 u87 87),Z1477,Z1477⟩,⟨(R u45 Z2334 45),Z6682,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3181 u64 64),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z991,Z4700,Z991,Z991⟩,⟨Z1748,Z5730,Z1748,Z1748⟩,⟨(R u113 Z2605 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3533,(R (R Z7577 u64 64) u128 128),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R Z7757 u40 40),(R u65 Z116 65)⟩,⟨Z1162,Z5310,Z1162,Z1162⟩,⟨(R Z1993 u110 110),Z5845,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2810,(R Z7005 u94 94),Z2810,Z2810⟩⟩,⟨⟨(R u8 Z365 8),Z4292,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1371,(R Z5526 u87 87),Z1371,Z1371⟩,⟨(R u107 Z2228 107),(R Z6458 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2991 90),(R Z7299 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z749 u16 16),Z4560,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u22 Z1534 22),Z5668,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z6732 u16 16),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7428 u40 40),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z1016,(R Z5223 u87 87),Z1016,Z1016⟩,⟨(R u43 Z1801 43),Z5753,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2653,(R Z6863 u40 40),Z2653,Z2653⟩,⟨Z3599,Z7607,Z3599,Z3599⟩⟩⟩,⟨⟨⟨Z177,Z3860,(R (R (R Z7793 u64 64) u94 94) u128 128),Z177⟩,⟨(R u8 Z1209 8),Z5357,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2048 u111 111),Z5990,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7064 u16 16),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4398 u87 87),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1410,(R Z5544 u87 87),Z1410,Z1410⟩,⟨(R u43 Z2248 43),Z6542,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3061,(R Z7327 u16 16),Z3061,Z3061⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z4594,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨(R u127 Z1602 127),Z5688,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2518 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3393,(R Z7468 u40 40),Z3393,Z3393⟩⟩,⟨⟨Z1036,Z5252,Z1036,Z1036⟩,⟨(R Z1859 u40 40),Z5771,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2673,Z6897,Z2673,Z2673⟩,⟨Z3649,(R Z7643 u94 94),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3656,(R Z7652 u94 94),(R u1 Z9 1)⟩,⟨Z1041,Z5258,Z1041,Z1041⟩,⟨Z1873,Z5777,Z1873,Z1873⟩,⟨Z2678,(R Z6917 u16 16),Z2678,Z2678⟩⟩,⟨⟨(R Z191 u76 76),Z3866,(R (R Z7811 u64 64) u128 128),(R Z191 u76 76)⟩,⟨(R u22 Z1216 22),Z5363,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2081,(R (R Z6026 u64 64) u128 128),Z2081,Z2081⟩,⟨Z2870,Z7095,Z2870,Z2870⟩⟩,⟨⟨(R u43 Z531 43),(R Z4412 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u12 Z1419 12),(R Z5549 u87 87),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u107 Z2269 107),(R (R Z6565 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3076,(R (R Z7334 u16 16) u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4602,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 Z1611 127),Z5696,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2523 49),Z6781,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3412,(R (R Z7485 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R (R (R Z7677 u40 40) u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u22 Z1102 22),Z5275,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u45 Z1899 45),Z5800,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2731,(R (R Z6945 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z239 65),Z4214,(R (R Z7845 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R Z1278 u26 26),Z5382,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6154,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),(R Z7159 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4506,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u90 Z1450 90),(R Z5568 u87 87),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u45 Z2312 45),Z6634,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3139 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z970,Z4652,Z970,Z970⟩,⟨(R (R Z1673 u94 94) u128 128),Z5718,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2557 113),(R Z6812 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3488,(R (R Z7560 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R Z7734 u94 94),(R u65 Z68 65)⟩,⟨Z1150,Z5295,Z1150,Z1150⟩,⟨Z1972,Z5824,Z1972,Z1972⟩,⟨Z2781,(R Z6976 u40 40),Z2781,Z2781⟩⟩,⟨⟨Z341,(R Z4258 u87 87),Z341,Z341⟩,⟨(R u90 Z1349 90),Z5406,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2212 43),(R (R Z6346 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2978,(R (R Z7256 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u78 Z702 78),Z4535,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1509,Z5656,Z1509,Z1509⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6714,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),Z7407,(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z996,Z4716,Z996,Z996⟩,⟨Z1769,Z5736,Z1769,Z1769⟩,⟨Z2626,Z6844,Z2626,Z2626⟩,⟨Z3559,(R Z7588 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R Z7771 u94 94),(R u65 Z127 65)⟩,⟨Z1167,(R Z5332 u87 87),Z1167,Z1167⟩,⟨(R Z2017 u40 40),Z5855,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u127 Z2821 127),(R (R Z7021 u64 64) u128 128),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4308,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1385,(R Z5532 u87 87),Z1385,Z1385⟩,⟨(R u107 Z2234 107),Z6474,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3028 107),(R Z7309 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z758,Z4570,Z758,Z758⟩,⟨Z1575,Z5674,Z1575,Z1575⟩,⟨(R u113 Z2507 113),Z6737,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3324,Z7436,Z3324,Z3324⟩⟩,⟨⟨Z1022,(R Z5228 u87 87),Z1022,Z1022⟩,⟨(R u107 Z1819 107),Z5758,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2662,(R (R (R Z6873 u40 40) u64 64) u128 128),Z2662,Z2662⟩,⟨Z3616,(R Z7618 u40 40),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R Z7656 u94 94),(R u65 Z21 65)⟩,⟨Z1068,Z5262,Z1068,Z1068⟩,⟨Z1880,Z5783,Z1880,Z1880⟩,⟨(R u49 Z2682 49),(R Z6924 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R (R (R Z7822 u40 40) u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R u8 Z1220 8),Z5368,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2089,Z6054,Z2089,Z2089⟩,⟨Z2878,(R Z7112 u40 40),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z557 107),Z4472,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u12 Z1423 12),(R Z5554 u87 87),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u107 Z2274 107),(R (R Z6577 u40 40) u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3093,(R Z7348 u16 16),Z3093,Z3093⟩⟩,⟨⟨Z883,Z4612,Z883,Z883⟩,⟨Z1625,Z5702,Z1625,Z1625⟩,⟨(R u49 Z2527 49),Z6793,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3432,(R Z7495 u40 40),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R (R Z7684 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u22 Z1106 22),Z5280,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u109 Z1930 109),Z5805,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u22 Z2749 22),Z6961,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z4224,(R (R Z7851 u64 64) u128 128),(R u22 (R u8 Z263 8) 22)⟩,⟨(R u90 Z1284 90),Z5386,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2176,(R (R Z6230 u64 64) u128 128),Z2176,Z2176⟩,⟨Z2946,(R (R Z7169 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u45 Z634 45),Z4517,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1464 u76 76),(R Z5573 u87 87),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2325 109),(R Z6654 u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R (R Z7384 u16 16) u40 40),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R Z983 u87 87),Z4668,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5722,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z6817 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3500,(R Z7569 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3769,(R Z7739 u94 94),Z88⟩,⟨Z1155,Z5300,Z1155,Z1155⟩,⟨Z1979,Z5829,Z1979,Z1979⟩,⟨(R Z2785 u86 86),(R Z6983 u94 94),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4270,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5413,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2217 43),Z6382,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2984,(R (R Z7277 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),Z4542,(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R Z1515 u94 94),Z5660,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6719,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u127 Z3250 127),(R Z7414 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z1001,Z5197,Z1001,Z1001⟩,⟨Z1778,Z5741,Z1778,Z1778⟩,⟨Z2646,(R Z6851 u94 94),Z2646,Z2646⟩,⟨Z3575,(R Z7597 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3831,(R (R (R Z7781 u64 64) u94 94) u128 128),Z141⟩,⟨Z1201,(R Z5336 u87 87),Z1201,Z1201⟩,⟨Z2025,Z5863,Z2025,Z2025⟩,⟨Z2840,(R (R Z7030 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z459,(R Z4380 u87 87),Z459,Z459⟩,⟨Z1395,(R Z5536 u87 87),Z1395,Z1395⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z6490 u64 64) u128 128),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7320 u16 16),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R Z774 u111 111),Z4574,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1583,Z5678,Z1583,Z1583⟩,⟨(R u113 Z2511 113),Z6743,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3328,(R Z7453 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z1029,(R Z5232 u87 87),Z1029,Z1029⟩,⟨Z1833,Z5763,Z1833,Z1833⟩,⟨Z2666,(R (R Z6880 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3620,(R (R (R Z7622 u40 40) u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,Z7663,(R u65 Z25 65)⟩,⟨(R Z1093 u86 86),Z5266,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1885,Z5791,Z1885,Z1885⟩,⟨(R u113 Z2712 113),Z6932,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3879,(R Z7833 u40 40),(R u65 Z221 65)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),Z5373,(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R Z2098 u72 72),Z6074,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2887 u128 128),(R (R Z7136 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u12 Z568 12),Z4484,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1433 12),(R Z5559 u87 87),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 Z2299 45),(R Z6590 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3101 u128 128),(R (R Z7356 u16 16) u40 40),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z932 u86 86),Z4626,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5709,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),Z6801,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3437,Z7517,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R (R Z7696 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u22 Z1110 22),Z5285,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1949,Z5811,Z1949,Z1949⟩,⟨Z2755,(R Z6965 u40 40),Z2755,Z2755⟩⟩,⟨⟨Z300,Z4233,Z300,Z300⟩,⟨(R u90 Z1335 90),Z5392,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2195,(R (R Z6258 u16 16) u94 94),Z2195,Z2195⟩,⟨Z2958,(R Z7184 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4524,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1471,(R Z5578 u87 87),Z1471,Z1471⟩,⟨(R u45 Z2330 45),(R Z6667 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3176,(R Z7393 u16 16),Z3176,Z3176⟩⟩,⟨⟨(R Z988 u87 87),Z4688,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5727,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2602 113),Z6824,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3517,Z7573,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,Z7750,(R u1 Z100 1)⟩,⟨Z1159,Z5305,Z1159,Z1159⟩,⟨Z1988,Z5835,Z1988,Z1988⟩,⟨Z2797,(R Z7001 u94 94),Z2797,Z2797⟩⟩,⟨⟨(R u8 Z354 8),Z4280,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1361,(R Z5523 u87 87),Z1361,Z1361⟩,⟨(R u43 Z2224 43),(R (R Z6446 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2988 90),(R Z7295 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z746 u16 16),Z4554,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u22 Z1521 22),Z5665,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R (R Z2483 u110 110) u111 111),(R Z6725 u40 40),(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,⟨(R (R u127 (R Z3260 u111 111) 127) u128 128),Z7423,(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩,⟨⟨Z1006,Z5204,Z1006,Z1006⟩,⟨Z1782,Z5747,Z1782,Z1782⟩,⟨Z2650,Z6860,Z2650,Z2650⟩,⟨Z3591,(R Z7601 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3848,(R Z7787 u94 94),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u22 Z1205 22),Z5354,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R Z2044 u111 111),Z5974,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2853,(R Z7056 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4392 u87 87),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1407,(R Z5540 u87 87),Z1407,Z1407⟩,⟨(R u43 Z2245 43),Z6518,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3045 107),(R Z7324 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z807 78),Z4582,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1594 u63 63),Z5683,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u113 Z2515 113),(R Z6766 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3366,Z7463,Z3366,Z3366⟩⟩,⟨⟨Z1033,Z5249,Z1033,Z1033⟩,⟨Z1847,Z5768,Z1847,Z1847⟩,⟨Z2670,Z6888,Z2670,Z2670⟩,⟨Z3639,(R (R Z7629 u64 64) u128 128),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3686,(R (R Z7672 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u22 Z1098 22),Z5271,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1889,Z5796,Z1889,Z1889⟩,⟨(R u113 Z2719 113),Z6936,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4206,(R Z7838 u40 40),(R u65 Z231 65)⟩,⟨Z1254,Z5377,Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6094,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2891 u128 128),Z7148,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4496,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u90 Z1443 90),(R Z5563 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2308 45),(R (R (R Z6599 u64 64) u94 94) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3105,(R (R (R Z7364 u16 16) u40 40) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z958,Z4636,Z958,Z958⟩,⟨Z1657,Z5713,Z1657,Z1657⟩,⟨(R u113 Z2553 113),Z6806,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3463,(R (R Z7533 u40 40) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R (R Z7711 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u22 Z1114 22),Z5289,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R Z1965 u40 40),Z5819,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2771,Z6972,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z309 8),Z4240,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1342 90),Z5398,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2204 u110 110),(R (R (R Z6290 u16 16) u64 64) u128 128),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z2972 u26 26),(R Z7221 u40 40),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u109 Z663 109),Z4530,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1490,(R Z5584 u87 87),Z1490,Z1490⟩,⟨(R u45 Z2335 45),Z6690,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3182 u64 64),Z7399,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z992,Z4702,Z992,Z992⟩,⟨Z1754,Z5732,Z1754,Z1754⟩,⟨(R u113 Z2612 113),Z6834,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3536,(R Z7579 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,(R (R (R Z7758 u40 40) u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1163,(R Z5328 u87 87),Z1163,Z1163⟩,⟨(R Z1994 u110 110),Z5848,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u127 Z2815 127),(R (R (R Z7008 u64 64) u94 94) u128 128),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4296,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1381,(R Z5527 u87 87),Z1381,Z1381⟩,⟨(R u107 Z2229 107),Z6466,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2992 90),(R (R Z7301 u16 16) u40 40),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z750,Z4562,Z750,Z750⟩,⟨(R (R Z1542 u14 14) u26 26),Z5669,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u49 Z2490 49),Z6733,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3317,Z7429,Z3317,Z3317⟩⟩,⟨⟨Z1018,(R Z5224 u87 87),Z1018,Z1018⟩,⟨(R u43 Z1802 43),Z5754,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2654,Z6864,Z2654,Z2654⟩,⟨Z3609,Z7608,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z183,Z3861,(R (R (R Z7795 u64 64) u94 94) u128 128),Z183⟩,⟨Z1210,Z5358,Z1210,Z1210⟩,⟨Z2076,(R Z5994 u94 94),Z2076,Z2076⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R (R Z7067 u16 16) u64 64) u128 128),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4400 u87 87),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1411,(R Z5545 u87 87),Z1411,Z1411⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6550,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3067,(R Z7328 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4596,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,Z5689,Z1604,Z1604⟩,⟨(R u113 Z2519 113),(R Z6772 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3394,(R Z7474 u40 40),Z3394,Z3394⟩⟩,⟨⟨Z1037,Z5253,Z1037,Z1037⟩,⟨Z1861,Z5772,Z1861,Z1861⟩,⟨Z2674,(R (R Z6900 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3651,Z7645,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3658,(R Z7653 u94 94),(R u1 Z18 1)⟩,⟨Z1042,Z5259,Z1042,Z1042⟩,⟨Z1875,Z5779,Z1875,Z1875⟩,⟨Z2679,(R Z6919 u16 16),Z2679,Z2679⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3868,(R (R Z7814 u64 64) u128 128),(R (R Z192 u72 72) u76 76)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5364,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨Z2872,(R Z7098 u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z551 107),(R Z4414 u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1420,(R Z5551 u87 87),Z1420,Z1420⟩,⟨(R u107 Z2270 107),(R (R Z6566 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3077 u64 64),(R (R Z7337 u16 16) u40 40),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4603,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 Z1614 127),Z5698,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2524 49),(R Z6784 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3413,Z7489,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,Z7678,(R u1 Z36 1)⟩,⟨(R u22 Z1103 22),Z5277,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u109 Z1918 109),Z5802,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2734,(R (R Z6958 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z244,Z4216,(R (R Z7847 u64 64) u128 128),Z244⟩,⟨(R Z1279 u26 26),Z5383,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6186,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2930 113),(R Z7160 u40 40),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z618,Z4508,Z618,Z618⟩,⟨(R u90 Z1452 90),(R Z5569 u87 87),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2322 109),Z6638,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3141 109),(R (R Z7377 u16 16) u40 40),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z971,Z4656,Z971,Z971⟩,⟨(R (R Z1674 u94 94) u128 128),Z5719,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2558 113),Z6813,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3489,(R (R Z7563 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R (R Z7735 u40 40) u94 94),(R u65 Z69 65)⟩,⟨Z1151,Z5296,Z1151,Z1151⟩,⟨Z1973,Z5825,Z1973,Z1973⟩,⟨(R Z2782 u86 86),Z6977,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z344,(R Z4260 u87 87),Z344,Z344⟩,⟨(R u90 Z1353 90),Z5408,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2213 43),Z6354,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2979 90),(R (R Z7259 u40 40) u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u78 Z708 78),Z4536,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1510,Z5657,Z1510,Z1510⟩,⟨Z2435,(R Z6715 u16 16),Z2435,Z2435⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),Z7411,(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z997,Z4722,Z997,Z997⟩,⟨Z1771,Z5738,Z1771,Z1771⟩,⟨Z2628,(R (R Z6847 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3560,(R Z7591 u40 40),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3828,(R Z7772 u94 94),(R u65 Z128 65)⟩,⟨Z1168,(R Z5333 u87 87),Z1168,Z1168⟩,⟨(R Z2018 u40 40),Z5857,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u127 Z2827 127),(R Z7022 u40 40),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4374 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R Z5533 u87 87),Z1392,Z1392⟩,⟨(R u107 Z2238 107),Z6478,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z7316 u16 16),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨Z767,Z4571,Z767,Z767⟩,⟨Z1577,Z5675,Z1577,Z1577⟩,⟨(R u113 Z2508 113),Z6738,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3325,Z7440,Z3325,Z3325⟩⟩,⟨⟨Z1026,(R Z5229 u87 87),Z1026,Z1026⟩,⟨(R u107 Z1827 107),Z5759,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2663,Z6874,Z2663,Z2663⟩,⟨Z3617,(R Z7619 u40 40),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R Z7658 u94 94),(R u65 Z22 65)⟩,⟨(R (R Z1089 u86 86) u87 87),Z5263,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1881,Z5784,Z1881,Z1881⟩,⟨(R u49 Z2688 49),(R (R Z6926 u16 16) u40 40),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3876,(R (R Z7826 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R u8 Z1221 8),Z5369,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2092,Z6058,Z2092,Z2092⟩,⟨Z2879,Z7116,Z2879,Z2879⟩⟩,⟨⟨(R u107 Z558 107),Z4476,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u12 Z1430 12),(R Z5555 u87 87),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2276 107),(R (R Z6578 u40 40) u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3098,(R Z7349 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R Z907 u26 26),Z4614,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1630,Z5703,Z1630,Z1630⟩,⟨(R u49 Z2528 49),Z6794,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3433,(R (R Z7500 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R (R Z7686 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u22 Z1107 22),Z5281,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u109 Z1931 109),Z5807,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u22 Z2750 22),(R Z6962 u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u78 Z282 78),Z4226,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1286 90),Z5387,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2177,(R Z6234 u16 16),Z2177,Z2177⟩,⟨Z2947,(R (R Z7171 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4518,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1466,(R Z5574 u87 87),Z1466,Z1466⟩,⟨(R u109 Z2326 109),(R Z6658 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3150 109),(R (R (R (R Z7387 u16 16) u40 40) u64 64) u128 128),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z984 u87 87),Z4676,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5723,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6820 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3503,Z7570,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u1 Z89 1)⟩,⟨Z1156,Z5301,Z1156,Z1156⟩,⟨Z1981,Z5830,Z1981,Z1981⟩,⟨(R Z2786 u86 86),(R Z6992 u94 94),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4272,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5415,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2218 43),Z6386,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u90 Z2985 90),(R (R Z7286 u64 64) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z4544,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R Z1516 u94 94),Z5661,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6720,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u127 Z3252 127),(R Z7417 u40 40),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z1002,Z5199,Z1002,Z1002⟩,⟨Z1779,Z5743,Z1779,Z1779⟩,⟨Z2647,(R Z6852 u94 94),Z2647,Z2647⟩,⟨Z3578,(R Z7598 u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3842,(R (R Z7782 u40 40) u94 94),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u22 Z1202 22),(R Z5338 u87 87),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2032,Z5864,Z2032,Z2032⟩,⟨Z2841,Z7032,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z463 12),(R Z4384 u87 87),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1397,(R Z5537 u87 87),Z1397,Z1397⟩,⟨Z2242,(R Z6498 u94 94),Z2242,Z2242⟩,⟨(R u107 Z3041 107),(R Z7321 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z775 u111 111),Z4575,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1584,Z5680,Z1584,Z1584⟩,⟨(R u113 Z2512 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3335,(R (R Z7455 u40 40) u94 94),Z3335,Z3335⟩⟩,⟨⟨Z1030,(R Z5233 u87 87),Z1030,Z1030⟩,⟨Z1837,Z5764,Z1837,Z1837⟩,⟨Z2667,(R (R Z6883 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3632,Z7623,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3682,(R (R Z7666 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z1094 u87 87),Z5268,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1886,Z5792,Z1886,Z1886⟩,⟨(R u113 Z2713 113),Z6933,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3881,(R Z7834 u40 40),(R u65 Z225 65)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),Z5374,(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R Z2099 u72 72),(R Z6078 u40 40),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2888 u128 128),(R (R Z7139 u40 40) u94 94),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u12 Z573 12),Z4488,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R Z1435 u26 26),(R Z5560 u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2300 45),(R Z6594 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3102,(R Z7358 u16 16),Z3102,Z3102⟩⟩,⟨⟨Z936,Z4628,Z936,Z936⟩,⟨(R (R Z1650 u16 16) u64 64),Z5710,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),Z6802,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3439,(R Z7522 u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R Z7701 u94 94),(R u1 Z45 1)⟩,⟨(R u22 Z1111 22),Z5286,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1950,Z5812,Z1950,Z1950⟩,⟨Z2762,Z6966,Z2762,Z2762⟩⟩,⟨⟨(R u8 Z302 8),Z4234,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1336 90),Z5393,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2201,(R Z6262 u16 16),Z2201,Z2201⟩,⟨Z2960,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u109 Z657 109),Z4526,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1472,(R Z5579 u87 87),Z1472,Z1472⟩,⟨(R u45 Z2331 45),(R (R (R Z6670 u40 40) u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3179 u64 64),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z989,Z4694,Z989,Z989⟩,⟨Z1731,Z5728,Z1731,Z1731⟩,⟨(R u113 Z2603 113),Z6825,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3527,Z7574,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,(R (R Z7753 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1160,Z5307,Z1160,Z1160⟩,⟨(R Z1990 u110 110),Z5839,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2808 u63 63),(R (R Z7003 u40 40) u94 94),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u8 Z356 8),Z4284,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1362,(R Z5524 u87 87),Z1362,Z1362⟩,⟨(R u43 Z2225 43),Z6450,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2989,(R Z7296 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R Z747 u16 16),Z4556,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1523,Z5666,Z1523,Z1523⟩,⟨(R (R (R Z2484 u110 110) u111 111) u128 128),Z6727,(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R (R Z2484 u110 110) u111 111) u128 128)⟩,⟨(R (R u127 (R Z3261 u111 111) 127) u128 128),(R Z7425 u94 94),(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩,⟨⟨Z1008,Z5205,Z1008,Z1008⟩,⟨Z1784,Z5748,Z1784,Z1784⟩,⟨Z2651,Z6861,Z2651,Z2651⟩,⟨Z3596,(R Z7603 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3858,(R (R (R Z7790 u64 64) u94 94) u128 128),(R u8 Z160 8)⟩,⟨Z1206,Z5355,Z1206,Z1206⟩,⟨(R Z2046 u111 111),Z5982,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7058 u16 16),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4394 u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1408,(R Z5542 u87 87),Z1408,Z1408⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z6530 u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3052,(R Z7325 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z813,Z4584,Z813,Z813⟩,⟨Z1599,Z5684,Z1599,Z1599⟩,⟨(R u113 Z2516 113),(R Z6767 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3388,Z7464,Z3388,Z3388⟩⟩,⟨⟨Z1034,Z5250,Z1034,Z1034⟩,⟨Z1853,Z5769,Z1853,Z1853⟩,⟨Z2671,(R Z6892 u94 94),Z2671,Z2671⟩,⟨Z3641,(R (R Z7632 u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3688,(R Z7673 u40 40),(R u65 Z30 65)⟩,⟨(R u22 Z1099 22),Z5272,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1890,Z5797,Z1890,Z1890⟩,⟨(R u113 Z2720 113),(R Z6937 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4208,(R (R (R Z7839 u40 40) u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1267,Z5378,Z1267,Z1267⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6098 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2892 u128 128),(R Z7152 u40 40),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4498,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1444,(R Z5564 u87 87),Z1444,Z1444⟩,⟨(R u45 Z2309 45),(R Z6606 u40 40),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3115 45),(R (R Z7366 u16 16) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z959,Z4640,Z959,Z959⟩,⟨Z1659,Z5714,Z1659,Z1659⟩,⟨(R u113 Z2554 113),Z6807,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3464,(R (R (R Z7538 u64 64) u94 94) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R (R (R Z7722 u40 40) u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R u22 Z1115 22),Z5290,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R Z1966 u40 40),Z5820,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2772,(R Z6973 u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z310 8),Z4244,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u90 Z1343 90),Z5401,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2205,Z6302,Z2205,Z2205⟩,⟨Z2973,(R (R Z7226 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u109 Z664 109),Z4532,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1503,Z5653,Z1503,Z1503⟩,⟨(R u45 Z2337 45),Z6694,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3184 u64 64),Z7400,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z993,Z4704,Z993,Z993⟩,⟨Z1755,Z5733,Z1755,Z1755⟩,⟨(R u113 Z2614 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3540,Z7580,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3818,Z7759,(R u65 Z118 65)⟩,⟨Z1164,(R Z5329 u87 87),Z1164,Z1164⟩,⟨(R Z1995 u110 110),Z5850,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2816,Z7012,Z2816,Z2816⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4298,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1382,(R Z5528 u87 87),Z1382,Z1382⟩,⟨(R u107 Z2230 107),(R Z6469 u40 40),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2993,(R Z7303 u16 16),Z2993,Z2993⟩⟩,⟨⟨Z752,Z4564,Z752,Z752⟩,⟨Z1572,Z5670,Z1572,Z1572⟩,⟨(R u49 Z2495 49),Z6734,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3319,Z7430,Z3319,Z3319⟩⟩,⟨⟨Z1019,(R Z5225 u87 87),Z1019,Z1019⟩,⟨Z1807,Z5755,Z1807,Z1807⟩,⟨Z2659,Z6867,Z2659,Z2659⟩,⟨Z3613,(R (R Z7611 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3862,(R (R (R Z7796 u64 64) u94 94) u128 128),(R (R Z188 u72 72) u76 76)⟩,⟨(R u8 Z1211 8),Z5359,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2077,Z6010,Z2077,Z2077⟩,⟨(R (R Z2866 u40 40) u64 64),Z7069,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z512,(R Z4404 u87 87),Z512,Z512⟩,⟨Z1412,(R Z5546 u87 87),Z1412,Z1412⟩,⟨(R u43 Z2250 43),Z6553,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3073 u64 64),(R Z7329 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4598,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u127 Z1605 127),Z5691,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2520 113),(R Z6775 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3395,(R Z7475 u40 40),Z3395,Z3395⟩⟩,⟨⟨Z1038,Z5254,Z1038,Z1038⟩,⟨(R Z1862 u40 40),Z5774,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2675,Z6904,Z2675,Z2675⟩,⟨Z3652,(R Z7646 u40 40),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3660,(R (R Z7654 u40 40) u94 94),(R u65 Z19 65)⟩,⟨(R u22 Z1044 22),Z5260,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1876,Z5780,Z1876,Z1876⟩,⟨Z2680,(R Z6920 u16 16),Z2680,Z2680⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3873,(R Z7818 u40 40),(R (R Z193 u72 72) u76 76)⟩,⟨(R u8 Z1218 8),Z5365,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2086,Z6042,Z2086,Z2086⟩,⟨Z2873,(R Z7101 u40 40),Z2873,Z2873⟩⟩,⟨⟨(R u107 Z554 107),(R Z4416 u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u12 Z1421 12),(R Z5552 u87 87),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u107 Z2271 107),(R (R Z6567 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3078 u64 64),(R Z7339 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4604,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 Z1617 127),Z5699,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2525 49),Z6788,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3417,(R Z7492 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,(R (R Z7681 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R u22 Z1104 22),Z5278,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u109 Z1924 109),Z5803,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u22 Z2743 22),Z6959,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨Z247,Z4218,(R (R Z7848 u64 64) u128 128),Z247⟩,⟨(R u90 Z1281 90),Z5384,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2155,(R Z6198 u94 94),Z2155,Z2155⟩,⟨(R u113 Z2937 113),(R (R (R Z7162 u40 40) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z631 45),Z4514,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u90 Z1454 90),(R Z5570 u87 87),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2323 109),Z6646,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨Z972,Z4664,Z972,Z972⟩,⟨(R (R Z1675 u94 94) u128 128),Z5720,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2575,Z6815,Z2575,Z2575⟩,⟨Z3496,Z7567,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R Z7737 u94 94),(R u65 Z70 65)⟩,⟨Z1152,Z5298,Z1152,Z1152⟩,⟨Z1975,Z5826,Z1975,Z1975⟩,⟨(R Z2783 u86 86),Z6978,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4266,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5410,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2214 43),(R Z6366 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u90 Z2982 90),(R (R (R Z7264 u64 64) u94 94) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z4538,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R Z1513 u94 94),Z5658,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6716,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7412,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z998,Z4724,Z998,Z998⟩,⟨Z1772,Z5739,Z1772,Z1772⟩,⟨Z2633,(R Z6848 u94 94),Z2633,Z2633⟩,⟨Z3561,Z7593,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R (R (R Z7775 u64 64) u94 94) u128 128),(R u65 Z130 65)⟩,⟨Z1172,(R Z5334 u87 87),Z1172,Z1172⟩,⟨(R Z2020 u40 40),Z5858,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u127 Z2830 127),(R Z7023 u40 40),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4376 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R Z5534 u87 87),Z1393,Z1393⟩,⟨(R u107 Z2239 107),Z6482,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3033 107),(R Z7317 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z772 u111 111),Z4572,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1578,Z5676,Z1578,Z1578⟩,⟨(R u113 Z2509 113),Z6740,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3326,(R Z7444 u94 94),Z3326,Z3326⟩⟩,⟨⟨Z1027,(R Z5230 u87 87),Z1027,Z1027⟩,⟨(R u107 Z1828 107),Z5761,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2664,Z6876,Z2664,Z2664⟩,⟨Z3618,(R Z7620 u40 40),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R (R (R Z7659 u64 64) u94 94) u128 128),(R u65 Z23 65)⟩,⟨(R (R Z1090 u86 86) u87 87),Z5264,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1882,Z5786,Z1882,Z1882⟩,⟨(R u49 Z2694 49),(R Z6928 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3877,(R (R Z7829 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1245,Z5370,Z1245,Z1245⟩,⟨Z2096,Z6062,Z2096,Z2096⟩,⟨Z2882,(R (R Z7117 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R Z559 u76 76),Z4478,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1431,(R Z5556 u87 87),Z1431,Z1431⟩,⟨(R Z2294 u76 76),(R Z6582 u94 94),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3099 u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u90 Z923 90),Z4616,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R Z1647 u64 64),Z5705,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2530 49),Z6795,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3434,(R Z7503 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R (R Z7687 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R u22 Z1108 22),Z5282,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1939,Z5808,Z1939,Z1939⟩,⟨Z2751,Z6963,Z2751,Z2751⟩⟩,⟨⟨(R u78 Z291 78),Z4228,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1287 90),Z5388,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2178,(R Z6246 u16 16),Z2178,Z2178⟩,⟨Z2949,(R (R Z7172 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4520,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1467,(R Z5575 u87 87),Z1467,Z1467⟩,⟨(R u109 Z2327 109),(R Z6659 u40 40),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3151 109),(R Z7388 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z985 u87 87),Z4680,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5725,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2588 49),Z6821,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3505,Z7571,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R Z7742 u40 40),(R u1 Z91 1)⟩,⟨Z1157,Z5303,Z1157,Z1157⟩,⟨Z1982,Z5832,Z1982,Z1982⟩,⟨Z2787,Z6997,Z2787,Z2787⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4274,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5521 u87 87),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2222 43),Z6394,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2986,(R (R Z7289 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4546,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R Z1517 u94 94),Z5663,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2479,Z6721,Z2479,Z2479⟩,⟨(R u127 Z3255 127),Z7419,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z1003,Z5202,Z1003,Z1003⟩,⟨Z1780,Z5744,Z1780,Z1780⟩,⟨Z2648,(R Z6854 u94 94),Z2648,Z2648⟩,⟨Z3585,(R (R Z7599 u40 40) u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3843,(R (R Z7783 u40 40) u94 94),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u22 Z1203 22),Z5352,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2038,Z5866,Z2038,Z2038⟩,⟨Z2844,(R (R Z7033 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u12 Z474 12),(R Z4386 u87 87),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1398,(R Z5538 u87 87),Z1398,Z1398⟩,⟨(R u43 Z2243 43),Z6506,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7322 u16 16),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R Z776 u111 111),Z4576,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1586,Z5681,Z1586,Z1586⟩,⟨(R u113 Z2513 113),Z6751,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3337,(R Z7457 u94 94),Z3337,Z3337⟩⟩,⟨⟨Z1031,Z5247,Z1031,Z1031⟩,⟨Z1840,Z5765,Z1840,Z1840⟩,⟨Z2668,(R Z6885 u16 16),Z2668,Z2668⟩,⟨Z3633,(R (R Z7626 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3683,(R Z7667 u40 40),(R u65 Z27 65)⟩,⟨(R u22 Z1096 22),Z5269,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1887,Z5793,Z1887,Z1887⟩,⟨(R u113 Z2714 113),Z6934,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4192,(R (R (R Z7836 u40 40) u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5375,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R Z2100 u72 72),Z6082,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2889,(R Z7141 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u12 Z579 12),Z4492,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u90 Z1440 90),(R Z5561 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2301 45),(R (R (R Z6597 u64 64) u94 94) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3103 u128 128),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z941,Z4630,Z941,Z941⟩,⟨(R (R Z1651 u16 16) u64 64),Z5711,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z6804,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3460,Z7527,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R (R (R Z7704 u64 64) u94 94) u128 128),(R u65 Z62 65)⟩,⟨(R u22 Z1112 22),Z5287,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1962,Z5814,Z1962,Z1962⟩,⟨Z2763,Z6967,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z304 8),Z4235,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u90 Z1337 90),Z5394,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2202 u110 110),(R (R Z6270 u16 16) u40 40),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z2968 u26 26),(R (R Z7214 u64 64) u128 128),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u109 Z659 109),Z4528,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1473,(R Z5581 u87 87),Z1473,Z1473⟩,⟨(R u45 Z2332 45),Z6674,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3180 u64 64),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z990,Z4696,Z990,Z990⟩,⟨Z1742,Z5729,Z1742,Z1742⟩,⟨(R u113 Z2604 113),Z6826,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3531,Z7576,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R Z7755 u40 40),(R u65 Z115 65)⟩,⟨Z1161,Z5308,Z1161,Z1161⟩,⟨(R Z1991 u110 110),Z5841,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R Z2809 u63 63),(R Z7004 u94 94),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u8 Z359 8),Z4288,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1365,(R Z5525 u87 87),Z1365,Z1365⟩,⟨(R u107 Z2226 107),Z6454,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u90 Z2990 90),(R (R Z7298 u16 16) u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z748 u16 16),Z4558,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u22 Z1528 22),Z5667,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R Z6730 u64 64) u128 128),(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R (R Z2485 u110 110) u111 111) u128 128)⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),Z7426,(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨Z1009,Z5206,Z1009,Z1009⟩,⟨(R u43 Z1789 43),Z5750,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2652,(R (R Z6862 u64 64) u128 128),Z2652,Z2652⟩,⟨Z3598,(R (R (R Z7604 u64 64) u94 94) u128 128),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3859,(R Z7792 u94 94),(R u12 Z161 12)⟩,⟨(R u8 Z1207 8),Z5356,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2047 u111 111),Z5986,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2863 u40 40),(R Z7060 u16 16),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4396 u87 87),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1409,(R Z5543 u87 87),Z1409,Z1409⟩,⟨(R u43 Z2247 43),(R Z6534 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3054,(R (R Z7326 u16 16) u40 40),Z3054,Z3054⟩⟩,⟨⟨(R u78 Z819 78),Z4592,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1601,Z5685,Z1601,Z1601⟩,⟨(R u113 Z2517 113),(R Z6769 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3392,(R (R Z7467 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨Z1035,Z5251,Z1035,Z1035⟩,⟨(R Z1858 u40 40),Z5770,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2672,(R Z6895 u40 40),Z2672,Z2672⟩,⟨Z3644,Z7639,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3707,(R Z7674 u40 40),(R u65 Z31 65)⟩,⟨(R u22 Z1100 22),Z5273,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u45 Z1892 45),Z5798,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),(R Z6940 u40 40),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4210,(R (R (R Z7842 u40 40) u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R Z1275 u26 26),Z5379,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6122,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2902 49),(R (R Z7157 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u12 Z589 12),Z4500,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1446,(R Z5566 u87 87),Z1446,Z1446⟩,⟨(R u45 Z2310 45),(R (R Z6626 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨Z960,Z4642,Z960,Z960⟩,⟨Z1668,Z5715,Z1668,Z1668⟩,⟨(R u113 Z2555 113),Z6808,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3465,(R (R Z7545 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R (R Z7729 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u22 Z1119 22),Z5292,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨(R Z1967 u40 40),Z5821,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2774,Z6974,Z2774,Z2774⟩⟩,⟨⟨Z320,Z4246,Z320,Z320⟩,⟨(R u90 Z1347 90),Z5403,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2206 u110 110),(R Z6314 u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2975,(R Z7232 u40 40),Z2975,Z2975⟩⟩,⟨⟨(R u78 Z698 78),Z4533,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1506,Z5654,Z1506,Z1506⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6698 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3189,(R Z7402 u94 94),Z3189,Z3189⟩⟩,⟨⟨Z994,Z4712,Z994,Z994⟩,⟨Z1756,Z5734,Z1756,Z1756⟩,⟨(R u113 Z2616 113),(R Z6839 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3553,Z7584,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R (R Z7765 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1165,(R Z5330 u87 87),Z1165,Z1165⟩,⟨Z1996,Z5853,Z1996,Z1996⟩,⟨(R u127 Z2818 127),(R (R Z7015 u64 64) u128 128),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4300,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1383,(R Z5529 u87 87),Z1383,Z1383⟩,⟨(R u107 Z2232 107),(R Z6470 u40 40),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2999,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z755,Z4568,Z755,Z755⟩,⟨Z1573,Z5672,Z1573,Z1573⟩,⟨(R u49 Z2505 49),Z6735,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3322,(R (R Z7433 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z1020,(R Z5226 u87 87),Z1020,Z1020⟩,⟨(R u107 Z1815 107),Z5756,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2660,(R (R Z6868 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3614,(R Z7612 u40 40),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3863,(R Z7805 u40 40),(R (R Z189 u72 72) u76 76)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5360,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2078,Z6014,Z2078,Z2078⟩,⟨Z2867,(R Z7073 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4406 u87 87),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1413,(R Z5547 u87 87),Z1413,Z1413⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6554,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R Z3074 u64 64),(R Z7330 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4600,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 Z1608 127),Z5693,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2521 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3397,(R (R (R Z7478 u40 40) u64 64) u128 128),Z3397,Z3397⟩⟩,⟨⟨Z1039,Z5255,Z1039,Z1039⟩,⟨(R Z1863 u40 40),Z5775,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2676,Z6905,Z2676,Z2676⟩,⟨Z3653,Z7648,Z3653,Z3653⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40916 ok40916)
