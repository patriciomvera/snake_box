import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s33777 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 792726996664057898) (lf 57349)) (node (lf 128104447385737) (lf 7379508360984463310872) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843434573) (lf 123158724870216) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946281) (lf 6494001588452941152268) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 900803497552822404) (lf 1008895936929988632) (lf 1062952878098710578) (lf 900803497552822404)) (node (lf 103915996995733) (lf 131948911886364) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120901657) (lf 8855365002464456196160) (lf 8120901657) (lf 8120901657)) (node (lf 991351) (lf 1062952875682791438) (lf 991351) (lf 991351))) (node (node (lf 10182836931262867980292) (lf 139651063988268) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12886466718) (lf 918821190502809630) (lf 12886466718) (lf 12886466718)) (node (lf 1892547) (lf 122604942196748) (lf 1892547) (lf 1892547)) (node (lf 1148555359906676926) (lf 765703206855852070) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8191210140077751713934) (lf 1135030262339436640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595131529) (lf 9150395800859894513704) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803241) (lf 846766899026231304) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506477) (lf 747687701855387684) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335443) (lf 3375473) (lf 855787294702420010) (lf 1335443)) (node (lf 59926672416811) (lf 9298059816646293913624) (lf 59926672416811) (lf 59926672416811)) (node (lf 7584096337) (lf 138554572243056) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107185) (lf 8560081960708442816524) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1155085) (lf 109964249595932) (lf 15570108472) (lf 1155085)) (node (lf 4228325415) (lf 927840484519739420) (lf 4228325415) (lf 4228325415)) (node (lf 2056415) (lf 8855365006862502707272) (lf 2056415) (lf 2056415)) (node (lf 13872496543862660726840) (lf 6493992585651732906004) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10671562903) (lf 16913031292) (lf 10671562903) (lf 10671562903)) (node (lf 106115691323553) (lf 7527082316872943042590) (lf 106115691323553) (lf 106115691323553)) (node (lf 7852564549) (lf 1004407181917274154) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 1044928582776586282) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 10200776728) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 9298275998224501112872) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 855758700152291336) (lf 16846282987) (lf 16846282987)) (node (lf 3350935) (lf 7674638258362913259556) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 855780690384846896) (lf 13221568645)) (node (lf 62126769446953) (lf 9372026936926361485336) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898653896) (lf 9371846808334429126708) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16846348531) (lf 936852085981970444) (lf 16846348531) (lf 16846348531))) (node (node (lf 5301854223) (lf 900827138461597726) (lf 15839232108) (lf 5301854223)) (node (lf 66524816023605) (lf 1135017065582231580) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810637) (lf 8855446073854818779212) (lf 1810637) (lf 1810637)) (node (lf 16980599019) (lf 8707655917696434176020) (lf 16980599019) (lf 16980599019))) (node (node (lf 88520954912905) (lf 918839888039215168) (lf 88520954912905) (lf 88520954912905)) (node (lf 11953940561512599404548) (lf 9371846796239801221150) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927719) (lf 1540191) (lf 7449927719) (lf 7449927719)) (node (lf 3375385) (lf 1044932980823097394) (lf 3375385) (lf 3375385))) (node (node (lf 126455112851618) (lf 7600770210677578252312) (lf 126455112851618) (lf 126455112851618)) (node (lf 130306960662733) (lf 1008916274136809516) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057873101) (lf 7674485122781442850828) (lf 132507057873101) (lf 132507057873101)) (node (lf 3457353) (lf 1098968476816965668) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 8560172052492199690288) (lf 11208351879)) (node (lf 133052920774802) (lf 1144001175226662940) (lf 133052920774802) (lf 133052920774802)) (node (lf 974919) (lf 9372026952319524274228) (lf 974919) (lf 974919)) (node (lf 139104664576181) (lf 765699907113009166) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1225023080049508360) (lf 360483) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 138551351550132) (lf 1135039055815114780) (lf 138551351550132) (lf 138551351550132)) (node (lf 1585320401457315920) (lf 9150666047623862812768) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1139548161054703836) (lf 104463537258516) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1279072873654419468) (lf 1135017068199903304) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1646665) (lf 9372026940224896368670) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820872) (lf 846754804398145544) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490079) (lf 1540256) (lf 3490079) (lf 3490079))) (node (node (lf 57727649128485) (lf 900803493190008856) (lf 57727649128485) (lf 57727649128485)) (node (lf 100948774286038799349235726) (lf 109963242962996) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438291535) (lf 855771899526365196) (lf 69826438291535) (lf 69826438291535)) (node (lf 3424599) (lf 846773498109362214) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 9002803834970951778346) (lf 1106053)) (node (lf 1044928033423917192) (lf 8855247886883911794712) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436465225) (lf 123158993305676) (lf 5436465225) (lf 5436465225)) (node (lf 62129856913457) (lf 6567806579146423091212) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1138699) (lf 1135014318682636312) (lf 9003074055346641010738) (lf 1138699)) (node (lf 134702322573461) (lf 12885426204) (lf 134702322573461) (lf 134702322573461)) (node (lf 761883) (lf 8855446067257749012544) (lf 761883) (lf 761883)) (node (lf 17114800375) (lf 130851414065166) (lf 17114800375) (lf 17114800375))) (node (node (lf 10268876933) (lf 13087801408) (lf 10268876933) (lf 10268876933)) (node (lf 139650863194270) (lf 1116979577059901470) (lf 139650863194270) (lf 139650863194270)) (node (lf 1925283) (lf 9395920908) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 103365234393126) (lf 3187075) (lf 3187075))) (node (node (lf 123708011454617) (lf 1117024662070427760) (lf 123708011454617) (lf 123708011454617)) (node (lf 1044945627757707400) (lf 9150485872852442087464) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9150666052579048063144) (lf 765686707202113544) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326257) (lf 6494019616045590200356) (lf 3326257) (lf 3326257)))) (node (node (node (lf 872488965) (lf 3482023) (lf 1062952877561839658) (lf 872488965)) (node (lf 26941055082509) (lf 9150503878454858579992) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 139654889193596) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057856721) (lf 801717703244398604) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5167620109) (lf 131954482479132) (lf 16375513144) (lf 5167620109)) (node (lf 11437512784544570589206) (lf 1144013269854748700) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 2056347) (lf 9298167929425630068808) (lf 2056347) (lf 2056347)) (node (lf 136905708437736) (lf 7010501419716539875348) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 711652314142883974) (lf 878307492533633076) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115624206496) (lf 9297969747952281223198) (lf 106115624206496) (lf 106115624206496)) (node (lf 16443580645) (lf 122607358115888) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 801737501433020464) (lf 3293453) (lf 3293453))) (node (node (lf 88255274378863047984037892) (lf 918817891967795224) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928820162573) (lf 13422362668) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 1044938476770623496) (lf 15772246187) (lf 15772246187)) (node (lf 3473729) (lf 96768029491236) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 1098975073886732336) (lf 11074183301)) (node (lf 132504104607913) (lf 756691601501437980) (lf 132504104607913) (lf 132504104607913)) (node (lf 16443285653) (lf 9298077846437966217268) (lf 16443285653) (lf 16443285653)) (node (lf 2007157) (lf 8707718963693170966540) (lf 2007157) (lf 2007157))) (node (node (lf 113260302033034) (lf 1080953531370700830) (lf 129755123646526) (lf 113260302033034)) (node (lf 35737953443865) (lf 1080976068271767580) (lf 35737953443865) (lf 35737953443865)) (node (lf 778319) (lf 9298239989218691383372) (lf 778319) (lf 778319)) (node (lf 2072701) (lf 7010564470111323176980) (lf 2072701) (lf 2072701))) (node (node (lf 87971199090824) (lf 1080969471201927232) (lf 87971199090824) (lf 87971199090824)) (node (lf 13758931077) (lf 9298077834343338311710) (lf 13758931077) (lf 13758931077)) (node (lf 15638257831) (lf 13959323728) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 104464342564920) (lf 3490073) (lf 3490073))) (node (node (lf 26940786663461) (lf 9297870665461944008728) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793800333) (lf 1008918473160097836) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091597) (lf 6493920523659648335884) (lf 139104396091597) (lf 139104396091597)) (node (lf 3342667) (lf 1044938478649671716) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 107212584484888) (lf 127555160834096) (lf 1122313)) (node (lf 64325255864371) (lf 900812289282998300) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827015) (lf 8265042170506912530496) (lf 1827015) (lf 1827015)) (node (lf 139104933028021) (lf 1062937482520002574) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1204243) (lf 112155286667299) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 1144052852273938460) (lf 1564735) (lf 1564735)) (node (lf 123709958095008) (lf 9298276037806919712880) (lf 123709958095008) (lf 123709958095008)) (node (lf 1139544861982818492) (lf 747687708834709540) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10551960982613777399822) (lf 1008918479804039244) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57730333745221) (lf 11274649640) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751488355205487591464) (lf 747685508200841224) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3227941) (lf 1062957274937262148) (lf 3227941) (lf 3227941))) (node (node (lf 31339370061833) (lf 1080947480969183256) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405666967755) (lf 131953475846196) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192090831) (lf 1098966279404814348) (lf 132507192090831) (lf 132507192090831)) (node (lf 3391835) (lf 96768163708966) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 7010564482205951082538) (lf 1597573)) (node (lf 10994736873683535806474) (lf 7527136356769936703512) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750395977) (lf 131955220676686) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722499121) (lf 8707628891700623392780) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9597722763) (lf 107212987154460) (lf 127555966140472) (lf 9597722763)) (node (lf 134702322458773) (lf 15033171996) (lf 134702322458773) (lf 134702322458773)) (node (lf 614427) (lf 9298276011418640646208) (lf 614427) (lf 614427)) (node (lf 1144050661371822310) (lf 792721505279934484) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 1237015) (lf 15033172003) (lf 1237015) (lf 1237015)) (node (lf 1441187619047669808) (lf 109961766567966) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8929278100447367282850) (lf 122607358967856) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 1098969579281874982) (lf 3285391) (lf 3285391))) (node (node (lf 123158188531864) (lf 1144046259834699888) (lf 123158188531864) (lf 123158188531864)) (node (lf 5302231115) (lf 9298077839840896450600) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 846773496096096264) (lf 7449976939) (lf 7449976939)) (node (lf 3408183) (lf 7010528450110397169700) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3228021) (lf 9003074050948594499626) (lf 1409392645)) (node (lf 11068532859376786292748) (lf 9298086838244058185752) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 132505178579145) (lf 8855301945472603127860) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919587536) (lf 97865930522636) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9463480452) (lf 107212987269150) (lf 1044942878306795588) (lf 9463480452)) (node (lf 8120639541) (lf 1080969471201902620) (lf 8120639541) (lf 8120639541)) (node (lf 8389402717) (lf 9298276015816687157320) (lf 8389402717) (lf 8389402717)) (node (lf 8523849851) (lf 6494019607249497178132) (lf 8523849851) (lf 8523849851))) (node (node (lf 10330428896601853558792) (lf 1080962877555081268) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 614467) (lf 8855301933377975222302) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 103366039068722) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 936845490254381104) (lf 3457297) (lf 3457297))) (node (node (lf 810740302977712260) (lf 1134990677302804504) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 100344827939109294114947084) (lf 16107044908) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930637) (lf 127552476479496) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178821) (lf 8707664933691781955620) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 3473789) (lf 1044938479454978096) (lf 1006706695)) (node (lf 131954281685160) (lf 864777994168942620) (lf 131954281685160) (lf 131954281685160)) (node (lf 16376168596) (lf 9298086853637220974644) (lf 16376168596) (lf 16376168596)) (node (lf 112434676557187077582389300) (lf 8707908114877520871436) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5435940877) (lf 1135014319085289502) (lf 130855843250256) (lf 5435940877)) (node (lf 4228276267) (lf 1008919572671741980) (lf 4228276267) (lf 4228276267)) (node (lf 1827023) (lf 9372081008709192351820) (lf 1827023) (lf 1827023)) (node (lf 1711436586065690716) (lf 103364025581588) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 253979) (lf 1135014321366990912) (lf 253979) (lf 253979)) (node (lf 6912811079) (lf 9298086841542593069086) (lf 6912811079) (lf 6912811079)) (node (lf 15503777959) (lf 6051162634893771505672) (lf 15503777959) (lf 15503777959)) (node (lf 3440925) (lf 134151156957240) (lf 3440925) (lf 3440925))) (node (node (lf 31339370061863) (lf 7379454317788934766616) (lf 31339370061863) (lf 31339370061863)) (node (lf 8117504253868195217548) (lf 1117005965339246636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080994218402152652) (lf 81373255860236) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3457357) (lf 8707718976887310499876) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4899151881) (lf 10939990040) (lf 134152230699056) (lf 4899151881)) (node (lf 31339638464533) (lf 1116985074618007580) (lf 31339638464533) (lf 31339638464533)) (node (lf 1630359) (lf 9371846814931498893376) (lf 1630359) (lf 1630359)) (node (lf 16980549861) (lf 846770197963816974) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 123156241842220) (lf 12013707411) (lf 12013707411)) (node (lf 4362592287) (lf 8264898036627138740254) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 630578720192692232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544365527102) (lf 90170691354660) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 105014166282395) (lf 1135019267223158860) (lf 105014166282395) (lf 105014166282395)) (node (lf 99135164195684672269221896) (lf 123156577386536) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835915977) (lf 87970057486344) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211559) (lf 13959954512) (lf 3211559) (lf 3211559))) (node (node (lf 97318121824421) (lf 105563317338136) (lf 97318121824421) (lf 97318121824421)) (node (lf 8781650092566125297862) (lf 109964048269376) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485263) (lf 6567779557548658819084) (lf 140203773485263) (lf 140203773485263)) (node (lf 3408225) (lf 11140530214) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 855777391849963562) (lf 1597575)) (node (lf 128654337392778) (lf 9298023787849274884120) (lf 128654337392778) (lf 128654337392778)) (node (lf 7583965261) (lf 136354475212896) (lf 7583965261) (lf 7583965261)) (node (lf 13577312605488242360368) (lf 792710503989641228) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10403045515) (lf 1597468) (lf 1062953972912341048) (lf 10403045515)) (node (lf 1098977826827436180) (lf 17046683676) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810635) (lf 8855355999663247949896) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466164312) (lf 1062937482922655764) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 204823) (lf 16107462768) (lf 204823) (lf 204823)) (node (lf 1441187619047669808) (lf 136350046027806) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258149) (lf 1004407181514620964) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 93469226237994) (lf 3350935) (lf 3350935))) (node (node (lf 1351843) (lf 1144052856904466556) (lf 1351843) (lf 1351843)) (node (lf 15772262603) (lf 9298167911833444024360) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 8560081958509419560968) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 6567833613938326896676) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 8707664940288851722288) (lf 4630814725)) (node (lf 4362477613) (lf 9298167903037351002136) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322191048) (lf 7527172400960118521908) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1085497268139327664) (lf 1062926485121597452) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 112159649513604) (lf 878300893987373086) (lf 1062963873886077008) (lf 112159649513604)) (node (lf 3825541145) (lf 918844280247222300) (lf 3825541145) (lf 3825541145)) (node (lf 8389369885) (lf 8855365009061525962828) (lf 8389369885) (lf 8389369885)) (node (lf 8523833459) (lf 9002776801278559600660) (lf 8523833459) (lf 8523833459))) (node (node (lf 10330573028832560988168) (lf 1135006073083625524) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1613893) (lf 7600959365160463040542) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 679992) (lf 15369543845) (lf 15369543845)) (node (lf 3227925) (lf 11812470832) (lf 3227925) (lf 3227925))) (node (node (lf 1026919682161262724) (lf 86871619387416) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886871693) (lf 1008905279020367916) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824881924623630630988) (lf 6493893502061884063756) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3293509) (lf 855774093315080228) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 8560145030894435418160) (lf 9597689991)) (node (lf 98968060313746) (lf 1008893184392282140) (lf 98968060313746) (lf 98968060313746)) (node (lf 974937) (lf 9298167918430513791028) (lf 974937) (lf 974937)) (node (lf 139104933028083) (lf 134149814779916) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3288440841) (lf 1008913530189774888) (lf 134156257230956) (lf 3288440841)) (node (lf 1414197357364723738) (lf 1144027563506122780) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 12986944728738600517712) (lf 9372026966613175435342) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139105067180221) (lf 9932570644) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1279038238836817932) (lf 927851487487967304) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15503794375) (lf 9298167906335885885470) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642313) (lf 8707493781512778776584) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 114361827065936) (lf 3359007) (lf 3359007))) (node (node (lf 57728185999399) (lf 9150341748868272947224) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898083468) (lf 1117024657037197356) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 792721504743063564) (lf 1957999) (lf 1957999)) (node (lf 3440975) (lf 129753378816036) (lf 3440975) (lf 3440975)))) (node (node (node (lf 92919001325703) (lf 878307490654584856) (lf 1098976173398360114) (lf 92919001325703)) (node (lf 11363716797751741530148) (lf 109955994976284) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8120967257) (lf 9150503900445091135552) (lf 8120967257) (lf 8120967257)) (node (lf 2023543) (lf 96766553096206) (lf 2023543) (lf 2023543))) (node (node (lf 15944596496403) (lf 136350381572140) (lf 15944596496403) (lf 15944596496403)) (node (lf 1040447) (lf 9371702681051725103134) (lf 1040447) (lf 1040447)) (node (lf 1876163) (lf 1004384090159480844) (lf 1876163) (lf 1876163)) (node (lf 140204578889919) (lf 1044925284241702948) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8191075032088930599054) (lf 1008919579315667022) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485861384) (lf 7527082322370501181480) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388457) (lf 1062937482117349384) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162411) (lf 1099008062188847212) (lf 3162411) (lf 3162411))) (node (node (lf 128104984289447) (lf 131951596797976) (lf 128104984289447) (lf 128104984289447)) (node (lf 8781650092016033906830) (lf 131954281152576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080995317913796814) (lf 7674584201973245181964) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3514795) (lf 104464745218086) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 846773498377797674) (lf 90117)) (node (lf 128104984289417) (lf 7527082313574408159256) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465229) (lf 136352864600136) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946257) (lf 846767998806310924) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 900812293645844612) (lf 1008913529116033048) (lf 12617924658) (lf 900812293645844612)) (node (lf 134702859460787) (lf 136347495268380) (lf 134702859460787) (lf 134702859460787)) (node (lf 761939) (lf 9150512907644345892928) (lf 761939) (lf 761939)) (node (lf 974963) (lf 12617629710) (lf 974963) (lf 974963))) (node (node (lf 10268876947) (lf 12080930868) (lf 10268876947) (lf 10268876947)) (node (lf 17047224511) (lf 927828389891768350) (lf 17047224511) (lf 17047224511)) (node (lf 1892515) (lf 1004407179904008204) (lf 1892515) (lf 1892515)) (node (lf 1148553160883421374) (lf 792724804620124198) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 106113677910169) (lf 1135030264486920288) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107132035209) (lf 9297969753449839362088) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789159081) (lf 8707601867903835865096) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178801) (lf 7674593222366639472676) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3408241) (lf 882808892466692138) (lf 1597587)) (node (lf 24741897609229) (lf 9371846792941266337816) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858317001) (lf 139654083887216) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192074449) (lf 8707655913298387664908) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1946263563) (lf 112161125400604) (lf 1071986461069115448) (lf 1946263563)) (node (lf 11437260579666500304918) (lf 1008905279020367900) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 1826971) (lf 9298086864632337252424) (lf 1826971) (lf 1826971)) (node (lf 13872496542763149099064) (lf 6567779561946705330196) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10268893319) (lf 17046986878) (lf 10268893319) (lf 10268893319)) (node (lf 106115557105825) (lf 8264952079822667284510) (lf 106115557105825) (lf 106115557105825)) (node (lf 7852564517) (lf 1099000916034355242) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 1062942981286101034) (lf 3326217) (lf 3326217))) (node (node (lf 29140078370853) (lf 810731499300290584) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 9372062974519473537064) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 9127264264) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 8560081973902582349860) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 936845484885475376) (lf 10000375941)) (node (lf 7583703081) (lf 9298275989428408090648) (lf 7583703081) (lf 7583703081)) (node (lf 680003) (lf 7600977391653600460852) (lf 680003) (lf 680003)) (node (lf 16577880243) (lf 1044938477039058956) (lf 16577880243) (lf 16577880243))) (node (node (lf 86871016292486) (lf 918841536971112478) (lf 15973449838) (lf 86871016292486)) (node (lf 31339638497305) (lf 1144024264971190300) (lf 31339638497305) (lf 31339638497305)) (node (lf 2072797) (lf 9298167931624653324364) (lf 2072797) (lf 2072797)) (node (lf 17114816755) (lf 9002803822876323872788) (lf 17114816755) (lf 17114816755))) (node (node (lf 87971199107220) (lf 918841539252813888) (lf 87971199107220) (lf 87971199107220)) (node (lf 13758963909) (lf 8265060166213724373022) (lf 13758963909) (lf 13758963909)) (node (lf 16040927463) (lf 1827004) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 1062947379332612146) (lf 3408153) (lf 3408153))) (node (node (lf 1035920284480454790) (lf 8264852997332330070040) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301325) (lf 1080973869248479276) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127639757) (lf 78074720927756) (lf 139104127639757) (lf 139104127639757)) (node (lf 3490121) (lf 11006312484) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 8560226095687728234544) (lf 13355835527)) (node (lf 1482805) (lf 11274616860) (lf 1482805) (lf 1482805)) (node (lf 581655) (lf 9372062981116543303732) (lf 581655) (lf 581655)) (node (lf 16443662517) (lf 792721504877281294) (lf 16443662517) (lf 16443662517))) (node (node (lf 1225023082331226124) (lf 1335340) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 16913006781) (lf 1144046255204073500) (lf 16913006781) (lf 16913006781)) (node (lf 123709890896033) (lf 9298240000213807661152) (lf 123709890896033) (lf 123709890896033)) (node (lf 1139548161054703804) (lf 9003074038853966594068) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1302559) (lf 1135017070347386952) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 9298275992726942973982) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820840) (lf 720657313366704136) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522847) (lf 1062953976402378814) (lf 3522847) (lf 3522847))) (node (node (lf 31338833158153) (lf 918817891967926296) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929465358) (lf 112162266251316) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584177088541573222) (lf 882793497290637324) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3473751) (lf 7010555472807673069606) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 96768432144426) (lf 1138821)) (node (lf 1044931881915957384) (lf 9150395792063801491480) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62128917192783) (lf 136353133035596) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 765688906225369100) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1006739467) (lf 1144003925751349272) (lf 129754318340146) (lf 1006739467)) (node (lf 103915996881045) (lf 13422362652) (lf 103915996881045) (lf 103915996881045)) (node (lf 680011) (lf 9150666030031676768320) (lf 680011) (lf 680011)) (node (lf 16712130791) (lf 738678309751390228) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147957909) (lf 13423370312) (lf 12147957909) (lf 12147957909)) (node (lf 17047216286) (lf 1144001175226777630) (lf 17047216286) (lf 17047216286)) (node (lf 1990851) (lf 14966439950) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 936839992696242214) (lf 3195139) (lf 3195139))) (node (node (lf 105563922088088) (lf 1135039058432458864) (lf 105563922088088) (lf 105563922088088)) (node (lf 1044949476249747592) (lf 9371846801737359360040) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8855486620552901755048) (lf 846770197561163784) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391797) (lf 6567806592340562624548) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3506545) (lf 12617859114) (lf 1409359877)) (node (lf 59926672416805) (lf 9298077831044803428376) (lf 59926672416805) (lf 59926672416805)) (node (lf 132505178595529) (lf 7379562419573154644020) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057856689) (lf 846774595876175884) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5167751181) (lf 136352529055772) (lf 1062953978281427006) (lf 5167751181)) (node (lf 4362543157) (lf 900825483422728220) (lf 4362543157) (lf 4362543157)) (node (lf 1126021967398912154) (lf 9150666034429723279432) (lf 1126021967398912154) (lf 1126021967398912154)) (node (lf 16712122600) (lf 8707601874500905631764) (lf 16712122600) (lf 16712122600))) (node (node (lf 1253401) (lf 900827139937992756) (lf 1253401) (lf 1253401)) (node (lf 106115489988768) (lf 9371756724247253647390) (lf 106115489988768) (lf 106115489988768)) (node (lf 15638241477) (lf 1004407182319927344) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 96767761121328) (lf 3375377) (lf 3375377))) (node (node (lf 88255274414891845003001860) (lf 927825091356753944) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928551661581) (lf 13690830892) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 12617580552) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 801730897383931940) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 11811618864) (lf 13221666949)) (node (lf 12886352040) (lf 86864371630108) (lf 12886352040) (lf 12886352040)) (node (lf 16376365252) (lf 9371864822732938641460) (lf 16376365252) (lf 16376365252)) (node (lf 68727597867123) (lf 104463000387596) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 113260302033030) (lf 1080971123556745246) (lf 130854635290686) (lf 113260302033030)) (node (lf 66524816023593) (lf 1117004865827602460) (lf 66524816023593) (lf 66524816023593)) (node (lf 1040479) (lf 9372026965513663807564) (lf 1040479) (lf 1040479)) (node (lf 14020088513050675347548) (lf 8707664924895688933396) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269787) (lf 1080971125838446656) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 9371864810638310735902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 16376389748) (lf 16040911047) (lf 16040911047)) (node (lf 3522841) (lf 114359947362360) (lf 3522841) (lf 3522841))) (node (node (lf 31338833174565) (lf 9371657641756916432920) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886822541) (lf 1080976068271767596) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 666609714423037964) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375437) (lf 1062952877159186468) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1677795335) (lf 878288798956634136) (lf 9003074054247129382960) (lf 1677795335)) (node (lf 29140480991253) (lf 918826688060915740) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023647) (lf 8855337980866691924032) (lf 2023647) (lf 2023647)) (node (lf 16712114405) (lf 1098966279539032078) (lf 16712114405) (lf 16712114405))) (node (node (lf 3422724115) (lf 112161125400620) (lf 3422724115) (lf 3422724115)) (node (lf 532543) (lf 92369580261406) (lf 532543) (lf 532543)) (node (lf 843877) (lf 9372063014101892137072) (lf 843877) (lf 843877)) (node (lf 2089087) (lf 765702107344224292) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777367054) (lf 1080976073842098252) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729259970569) (lf 98967321215016) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205353373736) (lf 765699906710355976) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309861) (lf 13154648132) (lf 3309861) (lf 3309861))) (node (node (lf 57728186064937) (lf 1116976278525018136) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405666967695) (lf 136351522422836) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735783) (lf 10738565132) (lf 140203907735783) (lf 140203907735783)) (node (lf 3490139) (lf 103365233541158) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 8707664936990316838954) (lf 1138823)) (node (lf 11476942986) (lf 7600923333064909127704) (lf 11476942986) (lf 11476942986)) (node (lf 5436448841) (lf 136353267253326) (lf 5436448841) (lf 5436448841)) (node (lf 62129454063665) (lf 9002776796880513089548) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403029131) (lf 107213658325020) (lf 129754989428792) (lf 10403029131)) (node (lf 846776247694688404) (lf 16107044892) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1007643) (lf 9372062987713613070400) (lf 1007643) (lf 1007643)) (node (lf 2039929) (lf 87970862792724) (lf 2039929) (lf 2039929))) (node (node (lf 1677910035) (lf 15033720928) (lf 1677910035) (lf 1677910035)) (node (lf 1441187619047669808) (lf 112160789856286) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876069) (lf 1310803) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 11141382182) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 1135043456478969976) (lf 303139) (lf 303139)) (node (lf 5302214667) (lf 9371864816135868874792) (lf 5302214667) (lf 5302214667)) (node (lf 7315742795) (lf 7010555456314998652936) (lf 7315742795) (lf 7315742795)) (node (lf 3424567) (lf 8707628904894762926116) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3277173) (lf 129753781469226) (lf 2483134469)) (node (lf 1450033) (lf 9371873814539030609944) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 9150449850652492824628) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587504) (lf 103363488710668) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 112159649513604) (lf 10940039198) (lf 1062957276816310340) (lf 112159649513604)) (node (lf 4362543145) (lf 1116998268757737500) (lf 4362543145) (lf 4362543145)) (node (lf 6510321693) (lf 9372062992111659581512) (lf 6510321693) (lf 6510321693)) (node (lf 8389615731) (lf 765693304271880212) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330573011789929414664) (lf 1080971125033140276) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1614019) (lf 9150449838557864919070) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 1062972119552196658) (lf 15906676901) (lf 15906676901)) (node (lf 3490065) (lf 1044931881311469616) (lf 3490065) (lf 3490065))) (node (node (lf 1026919682362613922) (lf 1143997876691763224) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 100344827939107644646129676) (lf 16643981356) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930605) (lf 129751499767816) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195205) (lf 9002812838871671652388) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 1062952877964492848) (lf 2617319431)) (node (lf 1466419) (lf 900806791724777500) (lf 1466419) (lf 1466419)) (node (lf 134155184144532) (lf 9371873829932193398836) (lf 134155184144532) (lf 134155184144532)) (node (lf 13724918087124272316468) (lf 127552744914956) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3288457225) (lf 1144021518340046878) (lf 129757942218856) (lf 3288457225)) (node (lf 4228276251) (lf 1080977167783411740) (lf 4228276251) (lf 4228276251)) (node (lf 2089183) (lf 8855446074954330406990) (lf 2089183) (lf 2089183)) (node (lf 1711436585663037532) (lf 855765297222058004) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10671579283) (lf 1144019869408149568) (lf 10671579283) (lf 10671579283)) (node (lf 4899528711) (lf 9371873817837565493278) (lf 4899528711) (lf 4899528711)) (node (lf 1908841) (lf 6493884492663606050824) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 1310776) (lf 3473693) (lf 3473693))) (node (node (lf 26940786663433) (lf 7527028270378879615000) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707800064226900869260) (lf 1144027563506122796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135039063399416012) (lf 738678309214519308) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3490125) (lf 104464611000356) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4899282953) (lf 13087473688) (lf 103366038847538) (lf 4899282953)) (node (lf 64325255864357) (lf 1144006672784883740) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023575) (lf 7600977398250670227520) (lf 2023575) (lf 2023575)) (node (lf 16980549813) (lf 846773496498749454) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403111059) (lf 123158389325868) (lf 10403111059) (lf 10403111059)) (node (lf 8523358271) (lf 8855193846986918133790) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 1004392885984198664) (lf 1892581) (lf 1892581)) (node (lf 14093884494345342271550) (lf 103365100175396) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88521357582479) (lf 1135019269370642508) (lf 88521357582479) (lf 88521357582479)) (node (lf 99135754491495030974873608) (lf 138549740404776) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 136904835915945) (lf 103364831543304) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227943) (lf 1062977066146562152) (lf 3227943) (lf 3227943))) (node (node (lf 92919941079177) (lf 109961363914776) (lf 92919941079177) (lf 92919941079177)) (node (lf 8191291231262545068174) (lf 112163071557696) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452495) (lf 738667308461096972) (lf 140203773452495) (lf 140203773452495)) (node (lf 3440993) (lf 855787294433984550) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204363) (lf 3162479) (lf 1062942977796014122) (lf 1204363)) (node (lf 128654337392778) (lf 9371810764144247308312) (lf 128654337392778) (lf 128654337392778)) (node (lf 62128917192777) (lf 138553498501216) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312604388730732592) (lf 846773496364531724) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11476787339) (lf 107214463729692) (lf 1098982770468175928) (lf 11476787339)) (node (lf 1098981675319459988) (lf 864790088797028380) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056413) (lf 9150503904843137646664) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466164280) (lf 1098966279941685268) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 253975) (lf 16107724912) (lf 253975) (lf 253975)) (node (lf 175926222979120) (lf 138549069316126) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852630117) (lf 1062972118612672548) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 103365502828586) (lf 3547567) (lf 3547567))) (node (node (lf 1368227) (lf 711652306021744664) (lf 1368227) (lf 1368227)) (node (lf 13758980235) (lf 9371954888128416448552) (lf 13758980235) (lf 13758980235)) (node (lf 16846266603) (lf 96766150443016) (lf 16846266603) (lf 16846266603)) (node (lf 3391803) (lf 792723698129174564) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9002812845468741419056) (lf 9463472261)) (node (lf 62126769446957) (lf 9371954879332323426328) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080978823360118984) (lf 8265042163909842763828) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7852679219) (lf 9395699724) (lf 7852679219) (lf 7852679219))) (node (node (lf 13691363460) (lf 864780749256523806) (lf 13960183888) (lf 13691363460)) (node (lf 8120639529) (lf 927851479636181020) (lf 8120639529) (lf 8120639529)) (node (lf 1843421) (lf 9150512914241415659596) (lf 1843421) (lf 1843421)) (node (lf 1040507) (lf 6567833605142233874452) (lf 1040507) (lf 1040507))) (node (node (lf 10330573028832560971784) (lf 1135014320561684532) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11953940561512800755778) (lf 8855337962174994251806) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892455) (lf 1826872) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 97867272749106) (lf 3277077) (lf 3277077))) (node (node (lf 1368103) (lf 6641539518842936737816) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 1116991671687872556) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016824881924623630630956) (lf 6567680478356856487948) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3342661) (lf 936838887815708708) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 8707718983484380266544) (lf 10134560903)) (node (lf 133052988022946) (lf 1080950779503951900) (lf 133052988022946) (lf 133052988022946)) (node (lf 729111) (lf 9371954894725486215220) (lf 729111) (lf 729111)) (node (lf 16712114419) (lf 720657313769357326) (lf 16712114419) (lf 16712114419))) (node (node (lf 5435924489) (lf 1080956277062393896) (lf 5435924489) (lf 5435924489)) (node (lf 1414197356559417370) (lf 1080987063388209180) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 12986944728738600517712) (lf 9298276019115222040654) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139104664527037) (lf 1062952876085444628) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10478164980977407000588) (lf 1008916280780783688) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490512007) (lf 9371954882630858309662) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642281) (lf 76974940848136) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408159) (lf 127555966599272) (lf 3408159) (lf 3408159))) (node (node (lf 57727112241161) (lf 9371702677753190219800) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 1144046255204073516) (lf 1695823) (lf 1695823)) (node (lf 62129856929871) (lf 801728703997820940) (lf 62129856929871) (lf 62129856929871)) (node (lf 3457359) (lf 134151425392676) (lf 3457359) (lf 3457359)))) (node (node (node (lf 110511187370119) (lf 900827138058944536) (lf 11945836594) (lf 110511187370119)) (node (lf 11363716797751741530132) (lf 112155286667292) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6510288921) (lf 9298077853035035983936) (lf 6510288921) (lf 6510288921)) (node (lf 8121147507) (lf 1062927584633225230) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944596496389) (lf 136347495456812) (lf 15944596496389) (lf 15944596496389)) (node (lf 8523341855) (lf 10603560990) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 87970326142988) (lf 1876131) (lf 1876131)) (node (lf 140204578824383) (lf 1062939682751217700) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8191210140627843104918) (lf 1135020366734786638) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912455614661) (lf 7600869298665473605672) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899593) (lf 1098966279136378888) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195179) (lf 15839002732) (lf 3195179) (lf 3195179))) (node (node (lf 128104447402121) (lf 136349643374616) (lf 128104447402121) (lf 128104447402121)) (node (lf 1712209) (lf 136352327729216) (lf 1712209) (lf 1712209)) (node (lf 1144046262788374734) (lf 8707601870102859120652) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3539297) (lf 8707800042780114944038) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90119) (lf 3342691) (lf 7010555475006696325162) (lf 90119)) (node (lf 792726454291169416) (lf 7600869289869380583448) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 53331750412361) (lf 138551887888456) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946225) (lf 7010510422517748121612) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 900812294652502150) (lf 1080971123154092056) (lf 8707718984583891894322) (lf 900812294652502150)) (node (lf 99517816152213) (lf 139646432804892) (lf 99517816152213) (lf 99517816152213)) (node (lf 761931) (lf 9298086860234290741312) (lf 761931) (lf 761931)) (node (lf 1040503) (lf 104463134605326) (lf 1040503) (lf 1040503))) (node (node (lf 12147925139) (lf 13087703092) (lf 12147925139) (lf 12147925139)) (node (lf 139650863194270) (lf 1008893184392396830) (lf 139650863194270) (lf 139650863194270)) (node (lf 1990891) (lf 882782498349154316) (lf 1990891) (lf 1990891)) (node (lf 9408965512754617893054) (lf 801732003874881574) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123705863954585) (lf 1144037463741677664) (lf 123705863954585) (lf 123705863954585)) (node (lf 1044949476249747652) (lf 9371756729744811786280) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835670185) (lf 90169080578056) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211569) (lf 8560036937906308562980) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 936852087995236394) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 8265060162915189489688) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085573325) (lf 138555109113976) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192074417) (lf 9002803818478277361676) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1946263557) (lf 112163272884252) (lf 1099008059235991608) (lf 1946263557)) (node (lf 11437512784544570687526) (lf 1080962874132037660) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 2056395) (lf 9371873840927309676616) (lf 2056395) (lf 2056395)) (node (lf 136905708437736) (lf 738671706507608084) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10671546515) (lf 17047249022) (lf 10671546515) (lf 10671546515)) (node (lf 106115624304816) (lf 8855247890182446678046) (lf 106115624304816) (lf 106115624304816)) (node (lf 6778560549) (lf 14966669354) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 1098971778305130538) (lf 3178765) (lf 3178765))) (node (node (lf 24741763391493) (lf 864774695634042904) (lf 24741763391493) (lf 24741763391493)) (node (lf 59928551710733) (lf 12080021548) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 882808890184990728) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 8707655926492527198244) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 1044931877552980016) (lf 11074117765)) (node (lf 7583834161) (lf 9372062965723380514840) (lf 7583834161) (lf 7583834161)) (node (lf 942163) (lf 8855355988668131672116) (lf 942163) (lf 942163)) (node (lf 16846315699) (lf 1062952875548573708) (lf 16846315699) (lf 16846315699))) (node (node (lf 927828394254614662) (lf 1008895937332641822) (lf 16376103028) (lf 927828394254614662)) (node (lf 66524279119913) (lf 927853678659469340) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353229) (lf 9371954907919625748556) (lf 16980353229) (lf 16980353229)) (node (lf 17114816747) (lf 96766955749396) (lf 17114816747) (lf 17114816747))) (node (node (lf 84122707067016) (lf 1008913531800387648) (lf 84122707067016) (lf 84122707067016)) (node (lf 15369576645) (lf 8855355976573503766558) (lf 15369576645) (lf 15369576645)) (node (lf 16577798375) (lf 1062972120357503038) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 11946688562) (lf 3424537) (lf 3424537))) (node (node (lf 126455045701766) (lf 8855148807692109463576) (lf 126455045701766) (lf 126455045701766)) (node (lf 130306155323533) (lf 1117002666804314156) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091621) (lf 720657313635139596) (lf 139104396091621) (lf 139104396091621)) (node (lf 3539273) (lf 882808892064038948) (lf 3539273) (lf 3539273)))) (node (node (node (lf 11208417415) (lf 112163272884259) (lf 114361021104176) (lf 11208417415)) (node (lf 31339638579237) (lf 810740295393411100) (lf 31339638579237) (lf 31339638579237)) (node (lf 974871) (lf 9372080995515052818484) (lf 974871) (lf 974871)) (node (lf 139104933028069) (lf 87970460139534) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1225023082331226120) (lf 1597484) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 16912982196) (lf 1135043453861691420) (lf 16912982196) (lf 16912982196)) (node (lf 123709958095056) (lf 9298276029010826690656) (lf 123709958095056) (lf 123709958095056)) (node (lf 1139548161054572732) (lf 129752305074196) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10551960965571011592206) (lf 1144024269602144328) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729796874309) (lf 9372062969021915398174) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 6493920521460625080328) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178789) (lf 1071961175657136190) (lf 3178789) (lf 3178789))) (node (node (lf 57728185999397) (lf 927825091356885016) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929432590) (lf 113261777895476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503521126143666995278) (lf 1044923083876270092) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3490135) (lf 7674638259462424887334) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 801734195918815274) (lf 1204357)) (node (lf 1044931881915941000) (lf 9371756720948718764056) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6510223439) (lf 138552156323916) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695761) (lf 846770197829599244) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2885787659) (lf 1144021517937393688) (lf 134152364916786) (lf 2885787659)) (node (lf 134702859460773) (lf 13690830876) (lf 134702859460773) (lf 134702859460773)) (node (lf 679963) (lf 9298239982621621616704) (lf 679963) (lf 679963)) (node (lf 17114783987) (lf 747685509006147604) (lf 17114783987) (lf 17114783987))) (node (node (lf 12147925125) (lf 13691805772) (lf 12147925125) (lf 12147925125)) (node (lf 1581121) (lf 98966650126366) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 122606553661476) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 1044926383753330726) (lf 3227907) (lf 3227907))) (node (node (lf 123156108132504) (lf 1135039060579942512) (lf 123156108132504) (lf 123156108132504)) (node (lf 1044949476249731208) (lf 8855355982071061905448) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9150666052579047833768) (lf 6567833598545164107784) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424565) (lf 765702100364902436) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3178869) (lf 8707718980185845383210) (lf 2483101701)) (node (lf 59926672416781) (lf 9371864807339775852568) (lf 59926672416781) (lf 59926672416781)) (node (lf 132506252353743) (lf 7527136372163099492404) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057660081) (lf 7010564465713276665868) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 42334217805837) (lf 138551552344092) (lf 12752224318) (lf 42334217805837)) (node (lf 3825639465) (lf 918839882200645660) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 9298239987019668127816) (lf 1810525) (lf 1810525)) (node (lf 16712106216) (lf 9002749779680795328532) (lf 16712106216) (lf 16712106216))) (node (node (lf 31337759301641) (lf 1008905283517022260) (lf 31337759301641) (lf 31337759301641)) (node (lf 1597507) (lf 7527136360068471586846) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 1099000916437008432) (lf 15638241445) (lf 15638241445)) (node (lf 3408145) (lf 103365905481776) (lf 3408145) (lf 3408145))) (node (node (lf 99517145063557) (lf 1080947480969052184) (lf 99517145063557) (lf 99517145063557)) (node (lf 100344827939109294114947140) (lf 13825065004) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930667) (lf 104462731952136) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522881) (lf 846774597486788644) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 882808892869345328) (lf 13221798021)) (node (lf 16107577512) (lf 10603446300) (lf 16107577512) (lf 16107577512)) (node (lf 14765555860) (lf 8855364995867386429492) (lf 14765555860) (lf 14765555860)) (node (lf 68727597867109) (lf 8707800028486463782924) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1006739465) (lf 1116999920575774750) (lf 134153170223166) (lf 1006739465)) (node (lf 66524816023577) (lf 1135019264605519900) (lf 66524816023577) (lf 66524816023577)) (node (lf 778271) (lf 9298276018015710412876) (lf 778271) (lf 778271)) (node (lf 1711436586065756268) (lf 9002812830075578630164) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2080612379) (lf 1116998271643877440) (lf 2080612379) (lf 2080612379)) (node (lf 1630279) (lf 8855364983772758523934) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 5239505895649074839560) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 127554087092280) (lf 3375389) (lf 3375389))) (node (node (lf 22542605918217) (lf 92369177608216) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629901) (lf 1117004865827602476) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368016167116) (lf 8707529812508821061644) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3391821) (lf 1098981674178215972) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1677795333) (lf 878294296514854936) (lf 129754184122416) (lf 1677795333)) (node (lf 64324987412517) (lf 927833887449874460) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826967) (lf 9150485886046581620800) (lf 1826967) (lf 1826967)) (node (lf 136905641205941) (lf 10738581518) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10134659219) (lf 112155286855724) (lf 10134659219) (lf 10134659219)) (node (lf 4362592287) (lf 6641584558137745408030) (lf 4362592287) (lf 4362592287)) (node (lf 876647) (lf 9372081028500401651824) (lf 876647) (lf 876647)) (node (lf 14093884496544902529118) (lf 792723705108496420) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 86441664369572064459407374) (lf 1117004868713644108) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729796874249) (lf 105564391079976) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803303) (lf 792721504474628104) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326245) (lf 1044949473497514064) (lf 3326245) (lf 3326245))) (node (node (lf 57727649128457) (lf 1143997876691894296) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405532717255) (lf 138550545711156) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192058063) (lf 6272631652368769122316) (lf 132507192058063) (lf 132507192058063)) (node (lf 3318163) (lf 936839987327336486) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 97867943788586) (lf 1204359)) (node (lf 15704875170) (lf 8855301930079440338968) (lf 15704875170) (lf 15704875170)) (node (lf 62128917192781) (lf 138552290541646) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 93467883945996) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476770955) (lf 13086588956) (lf 134153036005432) (lf 11476770955)) (node (lf 1098981675319574692) (lf 16643981340) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 104576584825608356753915930) (lf 9372081002112122585152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440295481) (lf 103364831641620) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2080579607) (lf 15033172035) (lf 2080579607) (lf 2080579607)) (node (lf 175926223028280) (lf 123155906297886) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315726437) (lf 1004399484933111844) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 792727003643379754) (lf 3318163) (lf 3318163))) (node (node (lf 319523) (lf 1135043458626453624) (lf 319523) (lf 319523)) (node (lf 99740291179273090748661770) (lf 8855446054063609479208) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 7231916385199915925512) (lf 7315742763) (lf 7315742763)) (node (lf 3506487) (lf 9002776810074652622884) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630618117) (lf 3309941) (lf 801737494453698608) (lf 4630618117)) (node (lf 35737416605737) (lf 8855446045267516456984) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353737) (lf 9298023803242437673012) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919390896) (lf 855760899175546892) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 112159649513604) (lf 13087522846) (lf 13154877508) (lf 112159649513604)) (node (lf 4362543129) (lf 1135012667535654940) (lf 4362543129) (lf 4362543129)) (node (lf 8389369933) (lf 9372081006510169096264) (lf 8389369933) (lf 8389369933)) (node (lf 8389615723) (lf 846770198366470164) (lf 8389615723) (lf 8389615723))) (node (node (lf 10330573028832560988180) (lf 1116991674574110772) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1630403) (lf 9298023791147809767454) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 14966734898) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 1062946279820984368) (lf 3522833) (lf 3522833))) (node (node (lf 1026913085091496068) (lf 6198817661073102192664) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912724082829) (lf 16912449580) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722466349) (lf 720654015100207116) (lf 62129722466349) (lf 62129722466349)) (node (lf 3227973) (lf 97867541135396) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 12617908272) (lf 2617368583)) (node (lf 434227) (lf 918821190502694940) (lf 434227) (lf 434227)) (node (lf 729171) (lf 8855446060660679245876) (lf 729171) (lf 729171)) (node (lf 13724936101522781798452) (lf 129751768203276) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5435940873) (lf 13087604776) (lf 130857453863016) (lf 5435940873)) (node (lf 8254906419) (lf 1117005965339246620) (lf 8254906419) (lf 8254906419)) (node (lf 1826975) (lf 9150666037728258162766) (lf 1826975) (lf 1826975)) (node (lf 139105067245805) (lf 1062930883168108564) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10671579275) (lf 1144021520621748288) (lf 10671579275) (lf 10671579275)) (node (lf 6912794631) (lf 8855446048566051340318) (lf 6912794631) (lf 6912794631)) (node (lf 62129454227529) (lf 630578718380752904) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490077) (lf 104466222415934) (lf 3490077) (lf 3490077))) (node (node (lf 57727649128487) (lf 8264898033328603856920) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854109071898132620) (lf 1080987063388209196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930598604) (lf 747685508469276684) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3359055) (lf 114360215797796) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40134926082057) (lf 878300893584719896) (lf 855781789896474674) (lf 40134926082057)) (node (lf 64325255864341) (lf 360476) (lf 64325255864341) (lf 64325255864341)) (node (lf 135254830006422) (lf 8265060184905422045248) (lf 135254830006422) (lf 135254830006422)) (node (lf 16443547829) (lf 7010555459613533536270) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013756563) (lf 131954482479148) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956063) (lf 9150341752166807830558) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 1004399483054063624) (lf 1925349) (lf 1925349)) (node (lf 115457101795695841518534718) (lf 855774099891798052) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 105014166282391) (lf 1144026466477916236) (lf 105014166282391) (lf 105014166282391)) (node (lf 99135754527523827993837576) (lf 139649252048936) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136905372803301) (lf 936836692550746120) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309863) (lf 1099005863165591656) (lf 3309863) (lf 3309863))) (node (node (lf 128104447402149) (lf 112160387203096) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125297806) (lf 113262583201856) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762366017742) (lf 846766899294666764) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3473761) (lf 1044938478783889446) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 1098971775351849002) (lf 1335435)) (node (lf 26941055131685) (lf 8855337958876459368472) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223433) (lf 139653010145376) (lf 6510223433) (lf 6510223433)) (node (lf 132507192107241) (lf 7010555458514021908492) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476885643) (lf 105564055535644) (lf 12751192120) (lf 11476885643)) (node (lf 4228325427) (lf 900818886352863260) (lf 4228325427) (lf 4228325427)) (node (lf 1810587) (lf 9298077857433082495048) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466033208) (lf 10738630676) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 188423) (lf 16644595832) (lf 188423) (lf 188423)) (node (lf 106115691421873) (lf 139648580960286) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315693637) (lf 14966620196) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 855777398426681386) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 756688302966538264) (lf 1400995) (lf 1400995)) (node (lf 15772278987) (lf 9298239969427482083368) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 7010564463514253410312) (lf 15906726091) (lf 15906726091)) (node (lf 3506491) (lf 846773497975144484) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 97868346441776) (lf 10000343173)) (node (lf 7583703085) (lf 9150666008041444212760) (lf 7583703085) (lf 7583703085)) (node (lf 1080987069898670284) (lf 8855337974269622157364) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16846332147) (lf 855787292689154060) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 878307491057238046) (lf 1099005865044639848) (lf 1171471)) (node (lf 8120639513) (lf 1080973869248479260) (lf 8120639513) (lf 8120639513)) (node (lf 15101305037) (lf 9298086866831360507980) (lf 15101305037) (lf 15101305037)) (node (lf 17114833147) (lf 792714902036152340) (lf 17114833147) (lf 17114833147))) (node (node (lf 88520954929301) (lf 1144021519816441908) (lf 88520954929301) (lf 88520954929301)) (node (lf 97926681079912863791333380) (lf 9150485867354883948574) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 127555966140499) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 103366039699506) (lf 3293461) (lf 3293461))) (node (node (lf 10847144904496058220550) (lf 7379409281792660979736) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306155323589) (lf 1144013269854748716) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016382146554406048989228) (lf 846754804666581004) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3408201) (lf 1044925280483213348) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 104465416306736) (lf 11208302727)) (node (lf 1089970077883973778) (lf 1116979577059786780) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 680007) (lf 9150666023434607001652) (lf 680007) (lf 680007)) (node (lf 136905641320629) (lf 738678309348737038) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5436219405) (lf 1144006675268616232) (lf 5436219405) (lf 5436219405)) (node (lf 139101174472885) (lf 1117015860944044060) (lf 139101174472885) (lf 139101174472885)) (node (lf 1585320401457348696) (lf 9372062995410194464846) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139104664395965) (lf 1098981673104474132) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1279072873654468628) (lf 1080973874818842696) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 13893165191) (lf 9150666011339979096094) (lf 13893165191) (lf 13893165191)) (node (lf 62129453998121) (lf 720654014831771656) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440927) (lf 129754989854828) (lf 3440927) (lf 3440927))) (node (node (lf 31339370061861) (lf 10200907800) (lf 31339370061861) (lf 31339370061861)) (node (lf 61028331806735) (lf 1144050653250650156) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574799) (lf 87970325921804) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539279) (lf 6567806593440074252326) (lf 3539279) (lf 3539279)))) (node (node (node (lf 110512261243017) (lf 918841536568459288) (lf 855787295239290930) (lf 110512261243017)) (node (lf 11363716797751741415444) (lf 113254932512796) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 8120901705) (lf 9371864829330008408128) (lf 8120901705) (lf 8120901705)) (node (lf 8523817079) (lf 9529917454) (lf 8523817079) (lf 8523817079))) (node (node (lf 29139004497941) (lf 136352529055788) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341855) (lf 810734797835304990) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 122606285062156) (lf 1925351) (lf 1925351)) (node (lf 1148555360443678942) (lf 1098968479770247204) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8191210140627843104910) (lf 1080987068958376032) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107132035269) (lf 8264952085320225423400) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899561) (lf 10738532360) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244331) (lf 16375873652) (lf 3244331) (lf 3244331))) (node (node (lf 97318121808009) (lf 138548666662936) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535523156041) (lf 138551351017536) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144046262788341966) (lf 9002749775282748817420) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3162467) (lf 8781713119864653971494) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 8707655929791062081578) (lf 77978150488493595035746308)) (node (lf 1044931881915957412) (lf 8264952076524132401176) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 62127843434569) (lf 139651399532616) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 6494019602851450667020) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 900812294652502148) (lf 1116999920173121560) (lf 104465550524466) (lf 900812294652502148)) (node (lf 134702322573477) (lf 12080021532) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007709) (lf 9371873836529263165504) (lf 1007709) (lf 1007709)) (node (lf 16712130803) (lf 114358739402766) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516071190661) (lf 12886237248) (lf 99516071190661) (lf 99516071190661)) (node (lf 139650863194270) (lf 1080950779504066590) (lf 139650863194270) (lf 139650863194270)) (node (lf 1925315) (lf 1062926485121818636) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 91270202982438) (lf 3162371) (lf 3162371))) (node (node (lf 123708011454623) (lf 1117024659922944112) (lf 123708011454623) (lf 123708011454623)) (node (lf 936859236700815496) (lf 7527172394363048755240) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9150666052579048063176) (lf 91268592222216) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244337) (lf 91270471270436) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3457393) (lf 1044938479052324906) (lf 1089541)) (node (lf 59926403964941) (lf 8855355973274968883224) (lf 59926403964941) (lf 59926403964941)) (node (lf 132505178595533) (lf 139654620758136) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507191877809) (lf 96766418878476) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3020136461) (lf 123158389325852) (lf 15838576696) (lf 3020136461)) (node (lf 11437512784544570687510) (lf 1116991671687872540) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1663131) (lf 8855446071655795523656) (lf 1663131) (lf 1663131)) (node (lf 16712122612) (lf 846766899831537684) (lf 16712122612) (lf 16712122612))) (node (node (lf 10671546503) (lf 864790095440904244) (lf 10671546503) (lf 10671546503)) (node (lf 106115624304800) (lf 9150395795362336374814) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906709733) (lf 1004400585250062384) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 11409817642) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414894044227608610) (lf 900803493189877784) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 59928820162629) (lf 12885426220) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 936852085713534984) (lf 16846250155) (lf 16846250155)) (node (lf 3440961) (lf 9002803831672416895012) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 1062946276330897456) (lf 13221601413)) (node (lf 11216124835161333661736) (lf 9372080980121890029592) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 679955) (lf 9150503893848021368884) (lf 679955) (lf 679955)) (node (lf 1126035163149394098) (lf 12617613324) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 113259295359110) (lf 1008913529518686238) (lf 114361960628286) (lf 113259295359110)) (node (lf 66524279119897) (lf 1008918473160097820) (lf 66524279119897) (lf 66524279119897)) (node (lf 794719) (lf 9150666036628746534988) (lf 794719) (lf 794719)) (node (lf 1144052860663513322) (lf 801722101290909716) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 87971199107208) (lf 1080969471201902627) (lf 87971199107208) (lf 87971199107208)) (node (lf 15369609413) (lf 9150503881753393463326) (lf 15369609413) (lf 15369609413)) (node (lf 15638257863) (lf 14966833214) (lf 15638257863) (lf 15638257863)) (node (lf 3473689) (lf 12617777208) (lf 3473689) (lf 3473689))) (node (node (lf 1384489) (lf 9150296712871999160344) (lf 1384489) (lf 1384489)) (node (lf 130306960629957) (lf 1144024264971190316) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 6272559594774731063308) (lf 132507057823949) (lf 132507057823949)) (node (lf 3244363) (lf 936852087592583204) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13356032135) (lf 136352529055779) (lf 8707908134668730171440) (lf 13356032135)) (node (lf 31339638579221) (lf 864783491727163420) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038938879508502) (lf 7600959383852160712768) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980582645) (lf 855771899660582926) (lf 16980582645) (lf 16980582645))) (node (node (lf 1225023082331209736) (lf 109964249595948) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 138551351550132) (lf 1144050653250650140) (lf 138551351550132) (lf 138551351550132)) (node (lf 1013431976714698912) (lf 9372081019704308629600) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1139548160517701820) (lf 134150351650836) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10551960982613777399830) (lf 927853686511222860) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535120437257) (lf 9372080983420424912926) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751456828358694338600) (lf 738678308946083848) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195173) (lf 12751994942) (lf 3195173) (lf 3195173))) (node (node (lf 57727112224777) (lf 1008889885857513496) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644899552838074382) (lf 123157382692916) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735787) (lf 1062937482385784844) (lf 140203907735787) (lf 140203907735787)) (node (lf 3359067) (lf 8560081975002093977638) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 846774597889441834) (lf 1335429)) (node (lf 1400875) (lf 7379562404179991855128) (lf 1400875) (lf 1400875)) (node (lf 7583965263) (lf 139651667968076) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695729) (lf 7010528436916257636364) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2885804043) (lf 89620801110044) (lf 104466221613112) (lf 2885804043)) (node (lf 134702859460757) (lf 13825064988) (lf 134702859460757) (lf 134702859460757)) (node (lf 1007691) (lf 9372026958916594040896) (lf 1007691) (lf 1007691)) (node (lf 17114783975) (lf 765699907515662356) (lf 17114783975) (lf 17114783975))) (node (node (lf 810731505810817156) (lf 13826023502) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35738356228145) (lf 105563719991326) (lf 35738356228145) (lf 35738356228145)) (node (lf 1597603) (lf 122606956314666) (lf 1597603) (lf 1597603)) (node (lf 3252619) (lf 1062940782262845478) (lf 3252619) (lf 3252619))) (node (node (lf 123158188531870) (lf 1144046257687216240) (lf 123158188531870) (lf 123158188531870)) (node (lf 1663051) (lf 9150503887250951602216) (lf 1663051) (lf 1663051)) (node (lf 9150666052578913616040) (lf 792708304966385672) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359031) (lf 846770199440212004) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3195253) (lf 104465013653546) (lf 4630585349)) (node (lf 59926403915789) (lf 9150512885654113337368) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085556937) (lf 7600923348458071916596) (lf 123709085556937) (lf 123709085556937)) (node (lf 132506789224625) (lf 8707664920497642422284) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 81000834017453136196747268) (lf 139651063988252) (lf 936856487249707076) (lf 81000834017453136196747268)) (node (lf 3825639449) (lf 927847081589604380) (lf 3825639449) (lf 3825639449)) (node (lf 6510321741) (lf 9372026963314640552008) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 90169885884436) (lf 2056315) (lf 2056315))) (node (node (lf 31337759285257) (lf 1008913530995081268) (lf 31337759285257) (lf 31337759285257)) (node (lf 565315) (lf 7600923336363444011038) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 14966718512) (lf 16443613413) (lf 16443613413)) (node (lf 3440913) (lf 855780696961564720) (lf 3440913) (lf 3440913))) (node (node (lf 125906229469349) (lf 1116976278524887064) (lf 125906229469349) (lf 125906229469349)) (node (lf 100344237589254090412032012) (lf 15033172012) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930661) (lf 114358336749576) (lf 68727060930661) (lf 68727060930661)) (node (lf 3547567) (lf 7010564478907416199204) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3441021) (lf 936852088397889584) (lf 1105927)) (node (lf 16107700401) (lf 810734797835190300) (lf 16107700401) (lf 16107700401)) (node (lf 16376365204) (lf 9150512901047276126260) (lf 16376365204) (lf 16376365204)) (node (lf 68727597867061) (lf 114358605185036) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3288457229) (lf 1134996726899245086) (lf 127557308317776) (lf 3288457229)) (node (lf 66524279021593) (lf 1144026463994478620) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843423) (lf 9372062994310682837068) (lf 1843423) (lf 1843423)) (node (lf 1711436586065756252) (lf 97866467393556) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 237595) (lf 1135012670153392192) (lf 237595) (lf 237595)) (node (lf 5302198343) (lf 9150512888952648220702) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 720652915320127496) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 129753110380600) (lf 3391773) (lf 3391773))) (node (node (lf 57727112241189) (lf 6641584554839210524696) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132676) (lf 1144026463994478636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135039063399416036) (lf 9002677717688710758412) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440973) (lf 12617809956) (lf 3440973) (lf 3440973)))) (node (node (node (lf 2751668233) (lf 83565836787736) (lf 130853695766576) (lf 2751668233)) (node (lf 64324987412501) (lf 1008898681950502940) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023623) (lf 9298059838636526469184) (lf 2023623) (lf 2023623)) (node (lf 16712114357) (lf 8707610878401625505806) (lf 16712114357) (lf 16712114357))) (node (node (lf 10403094675) (lf 112163272884268) (lf 10403094675) (lf 10403094675)) (node (lf 8523358271) (lf 7084306415907579953182) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 9372081032898448162936) (lf 942183) (lf 942183)) (node (lf 14093884496544902398014) (lf 801730904363253796) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88521357615247) (lf 1117004870861127756) (lf 88521357615247) (lf 88521357615247)) (node (lf 99135754527527676485877828) (lf 109962437656616) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404841) (lf 801728703729385480) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162407) (lf 1062963872007028816) (lf 3162407) (lf 3162407))) (node (node (lf 57728185999369) (lf 98966247473176) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532684431) (lf 139650057355316) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735759) (lf 6493992581253686394892) (lf 140203907735759) (lf 140203907735759)) (node (lf 3375457) (lf 1044926379994841126) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 103365501976618) (lf 1335431)) (node (lf 128654337392778) (lf 9150449835259330035736) (lf 128654337392778) (lf 128654337392778)) (node (lf 6510223437) (lf 131956428636256) (lf 6510223437) (lf 6510223437)) (node (lf 13577312605488510795824) (lf 6567833600744187363340) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13624254603) (lf 1335324) (lf 1540152) (lf 13624254603)) (node (lf 1098981675319574676) (lf 16912449564) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1827037) (lf 7600977402648716738632) (lf 1827037) (lf 1827037)) (node (lf 66528306077753) (lf 1044923084413141012) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677910023) (lf 15033983072) (lf 1677910023) (lf 1677910023)) (node (lf 175926223028272) (lf 131951999451166) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258181) (lf 122606552809508) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 801734202898137130) (lf 3326211) (lf 3326211))) (node (node (lf 352291) (lf 1144050657881211000) (lf 352291) (lf 352291)) (node (lf 13893214411) (lf 9150593959243499175976) (lf 13893214411) (lf 13893214411)) (node (lf 7449960491) (lf 7674638242969750470664) (lf 7449960491) (lf 7449960491)) (node (lf 3522871) (lf 93469494558756) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3342709) (lf 7010564485504485965872) (lf 4630683653)) (node (lf 3288703017) (lf 9150593950447406153752) (lf 3288703017) (lf 3288703017)) (node (lf 8855446076609906966728) (lf 9371810779537410097204) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367650955440) (lf 1044912086343680012) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 13691363466) (lf 810737553727979550) (lf 1044949475376562256) (lf 13691363466)) (node (lf 8120705081) (lf 1144019866924613660) (lf 8120705081) (lf 8120705081)) (node (lf 6241755165) (lf 8265069198701746569292) (lf 6241755165) (lf 6241755165)) (node (lf 1024123) (lf 8707628896098669903892) (lf 1024123) (lf 1024123))) (node (node (lf 84628054252196339615170568) (lf 1116999922052169780) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1663171) (lf 9371810767442782191646) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 129757338239032) (lf 16443547813) (lf 16443547813)) (node (lf 3195157) (lf 1098975076840013872) (lf 3195157) (lf 3195157))) (node (node (lf 8412526037914533249156) (lf 711652306961285144) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130305886871749) (lf 17046683692) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 6272532573176966791180) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260741) (lf 103365099323428) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617434119) (lf 3359103) (lf 7231979457584931782704) (lf 2617434119)) (node (lf 942131) (lf 927828389891653660) (lf 942131) (lf 942131)) (node (lf 729159) (lf 9150593965840568942644) (lf 729159) (lf 729159)) (node (lf 13724936103172250566708) (lf 130851279847436) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5436219407) (lf 918841537642201128) (lf 130857722298476) (lf 5436219407)) (node (lf 1414197357364789274) (lf 1135020364117164060) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1843297) (lf 9298239990318203011150) (lf 1843297) (lf 1843297)) (node (lf 139105067245757) (lf 1098959680723943444) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86871821664394) (lf 918844288233209928) (lf 86871821664394) (lf 86871821664394)) (node (lf 13893181639) (lf 9150593953745941037086) (lf 13893181639) (lf 13893181639)) (node (lf 66527500738633) (lf 846753704886501384) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522845) (lf 107764757299268) (lf 3522845) (lf 3522845))) (node (node (lf 31338833174537) (lf 8855193843688383250456) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854107422429315212) (lf 1117015860944044076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135039063399366860) (lf 765699906978791436) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3408207) (lf 9003074047650059616292) (lf 3408207) (lf 3408207)))) (node (node (node (lf 79791760605869319544422404) (lf 864780748853870616) (lf 1062947375842525234) (lf 79791760605869319544422404)) (node (lf 64324987297813) (lf 98959536521244) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288969) (lf 8855355995265201438784) (lf 6510288969) (lf 6510288969)) (node (lf 9298276040563618513076) (lf 7674638246268285353998) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1220629) (lf 136347495268387) (lf 1220629) (lf 1220629)) (node (lf 516127) (lf 9297915704756752678942) (lf 516127) (lf 516127)) (node (lf 1990885) (lf 122604673761288) (lf 1990885) (lf 1990885)) (node (lf 140204578889967) (lf 936838893184614436) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 105014166282383) (lf 1144026468625399884) (lf 105014166282383) (lf 105014166282383)) (node (lf 99135754527527676485877768) (lf 7084360464600666636328) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388489) (lf 1044923083607834632) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326247) (lf 15570567272) (lf 3326247) (lf 3326247))) (node (node (lf 97318121824393) (lf 123155503644696) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125265038) (lf 123158187999296) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144046262788374758) (lf 7010501415318493364236) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3490145) (lf 12617826342) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597579) (lf 3342703) (lf 11408965674) (lf 1597579)) (node (lf 26941055131661) (lf 9150485864056349065240) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583965257) (lf 136355548954736) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107217) (lf 7674638245168773726220) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13624500363) (lf 107215269134364) (lf 1062963868517138488) (lf 13624500363)) (node (lf 3825623079) (lf 918833285130780700) (lf 3825623079) (lf 3825623079)) (node (lf 1827019) (lf 9371864833728054919240) (lf 1827019) (lf 1827019)) (node (lf 113643491687329514818043960) (lf 6272631656766815633428) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10268893331) (lf 16912769148) (lf 10268893331) (lf 10268893331)) (node (lf 106115691421857) (lf 7379508364282998194206) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315693605) (lf 122606955462698) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 882798996190953514) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 83565836730392) (lf 1466531) (lf 1466531)) (node (lf 13893197963) (lf 9372026945722454507560) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 103363220275208) (lf 15906726059) (lf 15906726059)) (node (lf 3522875) (lf 7010555471708161441828) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 103365904629808) (lf 11074084997)) (node (lf 4362477609) (lf 9298239960631389061144) (lf 4362477609) (lf 4362477609)) (node (lf 1080987069898670280) (lf 9150485879449511854132) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16443662515) (lf 882808890453426188) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723147) (lf 900809546275553310) (lf 15570796648) (lf 5301723147)) (node (lf 35737953542169) (lf 1117002666804314140) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980386013) (lf 9371873843126332932172) (lf 16980386013) (lf 16980386013)) (node (lf 16980599027) (lf 7010555462912068419604) (lf 16980599027) (lf 16980599027))) (node (node (lf 88520954929289) (lf 900825489529700416) (lf 88520954929289) (lf 88520954929289)) (node (lf 11953940559313576148996) (lf 9298059819944828796958) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274535) (lf 1540179) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 936846589766008882) (lf 3326229) (lf 3326229))) (node (node (lf 92370185240710) (lf 7526983234382605828120) (lf 92370185240710) (lf 92370185240710)) (node (lf 114912724033677) (lf 918844280247222316) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091627) (lf 7010402336126691033100) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424585) (lf 1062939679261130788) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10134610055) (lf 3473791) (lf 7674728336952530599984) (lf 10134610055)) (node (lf 1089970077883973778) (lf 1134993975837704220) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 679959) (lf 9298239976024551850036) (lf 679959) (lf 679959)) (node (lf 16980549875) (lf 747685508603494414) (lf 16980549875) (lf 16980549875))) (node (node (lf 5436219401) (lf 1144021519011135528) (lf 5436219401) (lf 5436219401)) (node (lf 12886450356) (lf 1117024657037197340) (lf 12886450356) (lf 12886450356)) (node (lf 1585320401457348688) (lf 9372081009808703979598) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139104127525053) (lf 12617678868) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1279072873654468620) (lf 1117002671837872200) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8486430125394151096454) (lf 9298239963929923944478) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 6493893499862860808200) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473695) (lf 134153036365940) (lf 3473695) (lf 3473695))) (node (node (lf 26940786647049) (lf 810731499300421656) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929465414) (lf 105565196386356) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438324303) (lf 103364831576076) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359063) (lf 792724797640802342) (lf 3359063) (lf 3359063)))) (node (node (node (lf 756688309476966532) (lf 927848735823216664) (lf 1044938479589195826) (lf 756688309476966532)) (node (lf 103915996995749) (lf 123151745122332) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973286937) (lf 8265069192104676802624) (lf 5973286937) (lf 5973286937)) (node (lf 8121147495) (lf 936852086116188174) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836929063844724740) (lf 138551552344108) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 140200686117023) (lf 900806791724892190) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990887) (lf 1004392886252634124) (lf 1990887) (lf 1990887)) (node (lf 1148555360443547838) (lf 11007164452) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8191210140627843072142) (lf 1117015865977405536) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912455598217) (lf 8855247895680004816936) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803273) (lf 6493992579054663139336) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326251) (lf 6494001601647080685604) (lf 3326251) (lf 3326251))) (node (node (lf 128104984289445) (lf 139648178307096) (lf 128104984289445) (lf 128104984289445)) (node (lf 53331750412365) (lf 139650862661696) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 90169349013516) (lf 1974385) (lf 1974385)) (node (lf 3195235) (lf 6567833617236861780010) (lf 3195235) (lf 3195235)))))))
set_option maxRecDepth 524288 in
private def p33777 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b42923c6b123ed49163d187ab10b21fe43ac87f702ce122426e51f785e647dc90051bba376215a189c7a30625490e2f783f0a483134c17f817b09521bfa90ad2150eb148fe1f585f8a4171b1436185108c8f1b0c32347618ec2482c18b523d8982113a91dc343089548e625884c70f461fbc424831709be184436852378a4e173a91ac7f90fed48ce2cc861d234948c60788258a45f053c0ae522d82ba48ae3a78742a453053408a91b502cd44368868134810f04548f44085810a00240435227897e1b928eac57523a920de2a18527106d489605b80a91c8d488e22d84dca443420c7e78265212d487e12a9082a43b19743368510a4371adc36752198bce17ac2885217855e0a9a8efc4cb23bd485642c87eea42719e435551df89ba1fbc42c875910ae477a8fac4cb23e9478625c91e0a3f7133c8fd521190a61fe43aa815c8f2f1ebc3cb520f862a48363fb920b8ff21eaa904c57f0d55481e3f7920590b2215a901c4c50b921b9a900c4cb0d0a0bcc37751ff89961a1417e86eea3c30bd48f051fd88f613728fdc4bb09d147e637791f790ae21643d18314a3eb12c48dc91e51096116442687f109b947ce0a886b7099a046c12a82f705ae1e6c426875b02cd47c634282f323c947be26791c4a3db448436751eb909a212a8f4c4cd05da05440b351e7909a1ef28f2c4cb0d6246e437791e39096213442d51e189961ac48dc884b109a1d6c42d91df82ce119437751dd8306476e0908142a3b3150c37e51d78d9e1374890d1211095475634484d30ada144436285e70df9474e06080e4a3a319ac2b58510a39f124c36751cd8c921b3a8e5c6590cca14428e4c7f90ec1471e891815c8e9f21343a751c5897e13a28e1c7f70ff2210a8e0c2f121ea46fe18a91bd8eb246ee42c87a2a3731ac436751b7829a43d48dac15d23671d6442c874c8baf133c2eb51b18d1246be33786a6835300e40d451ad89820d0c22651ab812a086a2a7c5510a9e11d28d4c5a50bed469e42187498ff21d228d2c5270ba108660ce8218a347167c10cc095043145f62a4917ca3431b6c29785d4a33f027425540bb8a5e1b9205bc0b7001602ea8cec59f04290a260cf8288a33714d433b51998b2e464a8cbc54903f2458a8cac5430bed0a2607882892291464e0478210a32312ec227518f8b0a1aa28c6c09b042d462e26186e4a2bf0cbc8af51898ef21d923dcc7ed0f71461e1dc83cd09550b9e36d82e6a30b010c087518386b600928c0c08d015d0cfe197833e906f18742c547198e3220da405c839101545fe2cc85cea2fb01840e2517b898a1b928bcc77d0e1e4502383c707000d1c2e3858006a2ef14cc2e74831906245d641c8814905f20bc4238808a2e70cbc2908340a2e30664024828b03710ede1e383b7095545be09c871b8e361d2a8b6c4a507a91ba638a88348dc71b8c24d86e880c7018c23a516b80ce11d28b4c5430b15459e19783410caa45363db8833903a20ca2ddc5bb048e4534409471181d618ec3db87110e7620cc32982bd01fd45960cc804503611c262ca81970e11458e03081c2a29b211c3c24709811a0eac38451438332450a384c5bd10221c248a648198e3220623b7c8450edd45860cc804d0a7206da8afc3ab06811dce40885bc8e1f1c3c3b9480589e21c6440243ef866a018c1f7854b06bd45762cd859d0955456e123876f108a1e0a8a3c199228d456631f86768ef71dc4423877a87b307c40cc9159036a13cc27a83d8a2b3002400581c309fa085a8abc59f042d45565d3824916d11c963bc87248e7b0ccc026853906951c5638a873c8ef321143bc51538b3e17421ecc1c30026085a1e9c3d909320f4a394c7ed0e514546393914f90721ed28a6c7790421452e0cc804d0a7206d23b4c8150b5320e43b4409f8b52027c10c51498c7e097a8a3c5370c7e097c00681b890031c3c40084f0a28b1de44228810a287096412d800d09ee06e22ebc4bb09cd174e2e984f50bad45060cb8055037944fe395913d90b21d6289dc52b0b0d032e29886e08193032400980ca992f44ec64b8c990806328264bc419081e325a89dc41f0826102465c47c180a614fc0de458f90521f022c6c58f09e6163289cc24513f144de2678474a26b133c2745133899e10941cb83f2a2630254058512f8b4a17e2681cd0308e944b62d38216a25715ac2fa464188ea12ac32085110d8a1a4287fd0ff030244a60aa80248ad7168c2d084aa8ad315ac2758568a24f21043a851258966056c26d91238e9e448642687f0a23f0e441d7511d8d161a1c3608510a237134c23a86f9095529460c48a50a233133c21491130932139288bc10b028944562688357072e108c1f9511386ae133c21483f2a223133c21784bd09c917f61cb83ce8437169410d45fb8bfa13f42fd510f827244363ac88590e81442e26681510d7605a4884c6ef220f1d843fc8860a20b053c16b5103813a0862880c53d0b2e179287fc12502a6060287ec5290b0d43ee2e190f98b96144287bc0a901c543d6266814d21d543ce15582eb21e3095415350ef80fa0e2213dc25504f524d649b89350a2143b624082bd0d3943ae17890e6a1d343a415a82af186543a650b82ab1415439e08d8166a1cb12bc20b83aea1c7131c210847b09c1438623d84d8a1bf024c04b84aa84bb03c412e50dd832606a286dc0430165) (ReplayFast.packedGroup 6 0x1c863f687208e77207439d44f1908a13c2383c8450e0d1fa6422881a89e31ff427847e7900613c23f2c7ff09e112563f584948fc71f9c24a47e18fd21252233c7e308cd1f263f084668f8f1f9423343958f8e0e5238bc7c90729001e38b80068e1b1c3400353678cfa4abe35d8151255d136626384d8a6cb046c0b3c4cd02cd4d8e23d84db898e136a91dc4c124754d86090817a8de7132c37950ed8d0243b2875c4cd21d54b0626192c0a3b3134c8ec5231833e48c28e2c4d3238945ce01b9172a2fb066c8be5199832e46628c6c19d2319458e0cd9162a35706748d55149833e45228a3c287228d44b60ce912c837306640dc41b7833206da881c19d220506ce0cc81b2836b06640da41b1833206c20e2c19b0389084e0ce821289cf133c27344e5899e13920e1c19b038507060cd81c0837f066c0df43a1866e0e821a5c33306950fce26883f286bf0cd41af4215833a085210bc19d042d0fd626883f487e313441f843f789a20fda1fcc4d107f11c1626987048dfb134c37e470189a61c0212fc19f04bd09860cf826084b3067c12c425b833e096a12ec19f04b905fe26a817e82f313540bc417b89aa05ea0bec4d502f91bfe26986fe8e07134c381535f8d7a4afa323c68d0c8d468e0ce91a2a32f066c8cb409f833a027a9aec5530d59498e35386ad258e1a1c931418189aa06029adc35908e94d660b2849107c14d5e08c90e188f6131c09c924f21c14d561cb83d4a6a715fc3525351807601fa9a7c4ff0b114b0633892c0a3b31a3c8ec465f8ce2197c90c45bf8b7e4a329a6c27504ee3eda8bac79b0eb51ed62de91750f694d2e25c922ea693053488352fd90a61f4e3fc87d2a4cb133c93251e7869e447c1b891e70f9947f6296858a8fef1a2435386ab0cba47523a2c4c723fa1fdc3f987f91082210c3a292fca447131c91153478672192422552fd89020b3c03a855f25f94d1604c815689bb131c26e53438d6e475a9a0d22d02614ade08a92b6a67f0ce407b844ca67b20f434c53278d124c9a99dc4cd022a059a99cc40525f1496e0cc925aa66f192409a933581ee113a999c7a3062d4cc636086bf0a211efe42087bea65f0b7c84b532d8a22472c34386a4a6570c449688138a6531d1442087a706294c9e33386a6a64b1fec91787578f5e1d5a991c4bf09d14bf697e8138a64312fc943531f847e0c6a98ec0f7245d4a7626586bb253920ee350883b10af216426588570ddd4c6e3a8924d02614c660548d5aa62f19a435353158d76132c17c86850ddd4c4e25986bb2623053c17d91dfa3be4c3e22d845922114c3635d82f924e14c2e33486aca59b01cc966530988f21aec17d91dea60f1a0435053058152057a981c0a9082e393a980c44b24760d142e852ffa5a60c6a274c4cf031613a28dec4cd23794bf623286a0a5f71d3c3d252cda59a03943df88410e5d4be61a7837684830acc1208318a5ef066414a52f58d56151c23a52f38d121a9a975c29525d60a5a389c0070fda1c4a978c4b3029a49562669254a57719cc95d421b833a086a977c0a9179d4bb607b815ca1cf133417e90e6a5d701240da524386ae490a974c74f0e594b9e2c78746a5cb02dc0548e268e6b1ebc39a47d590b21f52971c06f00e62782970d0df25bf00ec05852dd897e4b6e267818509d1455e96d8618827706748ab41318276116c098474b8e9613241f187af0fb94b6e9028820a5b31a9432391d4a5af124c243815ca5ab03dc95e52d3826a4b4692687a6a59f02a420180e2a59b157c23e8073069e10241bb48279052209a965c4730d4d4b2626285c90dc14b1e345856d0d494b1623a86a50afe0d7a961c4c50dc14b061a2844aa57f134c34486fea57b199c92b52bb898649ba95cc7f70ff21eac18d52b78d6e19f495751bf899a46fa951c69d10974a8c42552b5a3d61e92959d22b02694ac635d92af85f644262659108a54b12049525127826612dc0548745224e056a8fcc4cb23f14ab632791d6a55715641bb52a9829e4982953c3970955129e25383d6a4eb131c25886b124e94a9609a91a70d394a8e426883ca5431d543fc8852a53f1adc32786cea4cf499c34c5109a212059a940c4d325014a7633e82ef23f146f60b391bd06314a6e1f580c8a533132c33e82ef0d76091437791bba3760c5a94bc67d23c94a560a89292a3af131c23c84b123ad4a4e153929185ae1e463c8879b909a1e6a3c7c8590f1d4a3e902883a8fbf21643ef8466a51b1a343478510a517124c8ff52898c921a72943c4cf086a13923d6c7af0f594a1642f87db90521f6a941d0e50922057a940c6bd0dfd49fe0388138a31719cc8c5527d815237aa883c4cd05fa441a93dc67324ad43c634082b121e149e623c84b309b949de26386810d760be493ac6ef240e1372939c2eb062949c612a9104a4df042c227526d88fa156435044d988ee106c26c526ba1be0092934c6bf0dc9499e2308376a4cb12f421984e4a4c715d492e8510a4c303f40ae525f80e204ca92ec5bf0d821b8292dc52d0365441e358910721cd496623b841d09b5495e261844ea44712cc8fe47598f461eac42c87f90eb21fdc9118166a4ab47f408a87fb02ce1d8e3d78762a4a712a4372479390821e4a928c4b308f647f409a924f8fe649364208744a4971a2c3438510a20f441c8ff51bfa37e059a924c84d1096)) (q (ReplayFast.packedGroup 6 0x1992a51d1eb0d9d528632492f2a8e751cc3a6549f808a02c2a4ec8010729201629386ac80d720140358006a93713c43d854998b3e45daa4bc7f10e9e4d2aa4ac74f02b9524e9a59491a246488aa47d3ff227a1fbc911548da78e0f92a45c49909c9522616e8669064a51fc3715487855e04d2a42c6490fc643b2a41d28b0fdd52061578255026a0a9c3c78740a6a301749a8547f8c561ab2a3ec417083a2efaa3dc337095551e603980e4a8ef167c2ea54658bde0fc2332c6bd0d124d7c37e831f25e61aac37386650cb2150ca32547582a24ceaa39d13d27fd51c62a1920aa34f01c42ac91a6a8df1bfc38192f30d561b1436185430a521442a36d20b0df94d9617b81510fde44f49b2546b82a20bec35d91dea8d301140dc546789ea085aa32c5990a214fe606093f907c5518e2c286aaa8c303040b253e782a24f9aa2fc1b50012070aa2ec1df2095516e3dd876ca4c301bc25892608be717cc2f88510a8b3113c22586e10212515e298834aa89b1bf437f85d905d251341f250e7829a439aa2ac14d02cd0d7e1af8474a8a7046c957545181824e3aa27c7d310c151363ee876302d1512e02c80c6a8931f2442e54478e9a44f43ea9401a8020592a22d0df01614b3e96786050761510e29490fd288313fc33b543f85ae1e7c42a543d87360f5aa1dd12309b950e691a84dca86f048c0415435812202c2a19c2b10d3950c6237838aa85f0d5c1f8542da1f650ae99886e0a7031d3c8f59380a6d7130491e844d0c920ce49b55429891e0ec2a13c7e30f7e4daaa12c14d02b901e603c81230289508e2f786fc8b7f17142df542187221e82a0fc473028550762c0930aa83703040b45419869e4c22a0bc5810d5550562c086aca82701840e254118d2e3d3a8b3c34f22cd17f621385fc8ee713c43b945938b261e82a07c6890d55503690a84daa81716ac1eb54098d7a501e34486fca80b1a149c147178e2e001a2bec57d0a21500e2398146a803118c1f053ff85ee05449b253fd8bba4fee1f283e308c64fe62488164a7ef0d5c21e53f58b3217429f9c05d040d4fc69f68742a7df1d3c0ad53b58986172421891ad06864ed29f6c0a927711d2e08a80c10e9604d29f5c5430bf14fa60608828a6e301c49b853e785f64cea9f2c04706951f1e26581190d0a1f1c43086eca7c70f7c94286eca7c30454060813327bf49349c653dd88e605ea9edc34f01824e343df8376a7b31efc1b853a388fe1924229833906f24e8c1b853d7894a0f5a9eac0a107ad4a26944844ea7a70ec49e8c7d10ea54f3e2c2857d06954f3602c8080a7971ac49dec67d2779459e0609166a793020400a810ea78f1f6c3af53c5a66212aa9e1c6b10dd94f06232869ca77f4eec1c453bd8bba1bb29ddc46f0d554ee625b874f0f9a056c9dbc491075d4ed61e783d307364ece02180b087330e6428853b1891e1bb2945d13d240a4a2c873446788ce163c1bb45e98a220e742f483f0a75f164428a85650b7a1ff440453ad8fb60f8a9d5c6b1275319f437651a7a726469c98353a78036043a9d2c09b04354e363ae87d922cd47fe17e938d23fd4e8e231869702714e8694686fca6e315649b8539f88c60dc29b8c37906ee0ce4231846102661a6407b9370a73b16ac30b539b8d764e6633e86eea72f192499a5307857a4c1a9cad2c726621b929c9c119057a04e29c8c67d24e94e3e1a783e0a4cf1564933538d90c247240b5538b822a05340b25389a40e13729c3c7f109b54aae1a792aaa70b19f49c1c6b10ddd4e0696b86cea6ff16c430b537d8a6a0d2a9bdc39707e14de624883e0a6ef15340e247e78d7a1c02389c7130fcd4dd6295834aa6e712e490d536d812a02e29b5d36d0d314d663f1935926d60ce49b8c64908a54dbe026853903714db6230836ea6d715643515369a27a1fbc27053598f7e1f8c2ac836f08c21a829abc6bd0df9197e32f86fca6130e441ef52cd89664d8a95bc44b089e04341a5527980960d2a93bc0f72479498615c9356a4b300f4020844ca4a30d1c22552458c92490e07b8450a45312ec27251d18c9246762d586caa327196c8e8516789924d628afc409259944962639250a217131c92250ff899a48a23acc4c70eb1294629091668e2309a4388485989aa43fa426c4c72249211e0a892b6908b0544984484188f249da41fc4b924c11c26113870890730aac13d482985f6442a40fc42b248520762639258835314940d4481b897246e2409c4c724f1203e0cd919c900706748ce47ff832a464a3fcc51d22bd1f060ed87c08f5f06145284169899a05a2270c4c709c106f60ca81bc8423065c108433d865e0cf219dc32f06750d061978340834f064c0d343e189920f8226fc4c709bd1bbe26586ee82db13340b64165899a05920b5c4cd02d51bc626586f08ddb132c37646f589961bd21f3c4c907cd0f9626483e487bf13241ef43e389920f8a0d5c19303551e7e3d7879e892b1fe424a47c78ff21f1a399c7f90e651d563fc87548f871fe43e1470d90721c3239cc8390e711f9642387e48e17211c38547b3908e1eca39bc8470e6d1d9e42387668ffb211c40947d190521f42398c8290e611f2642087c88fc7210441f478d90821e323f0c84d0fc11f3642687cc8f1721343c547a190b21f8a3ccc8590f311c5e3d087168fdb1e8440f47eb8f42203a3ddc7a10f75) (ReplayFast.packedGroup 6 0x2c9a714d00d2a9e0b74a9286bd0e024d7c7d58e29064655b27d5cbbb04aa41d417b8b09030e060c83c4e2985ba549494086bd0e02134c71490192ab20b447d580b7098a3b327d5ce0b045208b47c694131f554066ab9901923564262806d54f06460b74a92928108e61af438084d3201a060c0c4957b207a412cabf957ca13338d4114822d213155feabf95591c1608741108df3282638e2abfc21f045208b47d594131f8542667dc9413213155f671d957d20ea095453b8afd1772053c08d847909665032abec2f715fa55de12a907aa81b033c06e940d02c940f6a92903d056255dc53b8afd1772053c9ff847909661d6c89e874f0fde057c06e84daaa9b088410f954d282638baabdc0b7098a437c058803b00860512abcc22d205955de15886bd0e025564aad92b385ee2c32806c2dd1d8e4aca7d5d559203538a67d5900d0b4a0864ab08e290dbe55daa09c5990a66504c0dc5577845a41da959d2b3213955d67dc821d203155ce10e8221043e3ee484c951b1c694aceab8954f05ba549417b957325660b4480f52b3a01a3eac57d8ba514ea27740c3848102324acc5d74fab843a088410f8fab20ee546c71455738d7a55643805571aa9e0c8c16e95250d7a1c04ab8956daab255b2ab8c2dd2a9e0c8ca92903da0ba0a7481e556fa1be4eca338d03d209609a4133826520e23b14a728fa88197130c33880cb089555b681a904105a24002ab5d12302bd4e1e3a793869faf06640ce8f969f2b3e547eb82211f4d37f66fe8fd7045a3e9aab3cfa91bfe08b47ec554faa9e1af438095592acd55a67bd82271e4d5596ab182d12ac9559e7b382d11e4d559684e82651fa5558e80f82651f2d558604f955f8b4a557688184aaaab740bc82e821d0442087c7e990c92a36392aaacc5a50429555e1588f52aaab0954553555383fa06c2aa8d03d1f6a08ac845507993d62a0ca858bd69f673ecc83c9039043a3ec283cc221044a3e627d9d0131ffe08ac7c54ecda1be197c0584ec7857a0ac44f74ea39d8e3b347d982751d453b3613982711d993b1e83c8ec704ee3eaaaa6d54d1be2087470b554f85ba54947a2554d8446087c7cc554b8a6606caa09c00f00224a320b0c54d282505660ac848902c1552620b8421144d551e23c84dc8b8b130c2e286710dc1551638087030d1e482aaa1c4af09b55506023953f812202ca941c7f10f9a1d3c2599282a49f11ec20e807109c2493c9c9553d8c720fac319553b81a6370a628c5f318a154e6024804d089954de28085070bf1143627d800f0a1a043c33b844e8adf109c2b754c782361a0423c82fd298e54d6a4184dc8b7f1b9c2df86e4a66f1f8c9269336a98748ec8d6864901ee530aa99c48b07bd54c625884daaa5f1d7c3ed875d099a54ba1bcd2e706f154be060834f0f92122c1f053ef8eb602a425b93eeaa5b120409a51a78902469a99bc481266e43b2a94c4b52a5154ae24783deaa531ac42d884bb0bae0fec1c893cb10b61f348f583ad268e1b2aa27c3910bba0ec4a2786ecaa4712eca90863f04ba548a118c23d0b6608c2a61c6812985549e2978676aa3f112ca8f844eaa4b096c32286430dfd548e33b853508995486227844b01e2547e025810ea5131a0424093ff02a21d7488687e301ee4a22947c69d251e1bb2070c0a9082603821cfc39f004944a6a2d81aa8cbf010c023844c8b7f1af42df865e824f04940bf817d024e44a2a8ed28d0e05546e02294d6a8db0244063456f8bde0e5c31b83f10ade15e4237946ca1c310748705519885617bc31b55178d765362238c471071154561158f90aa271a1493a4153a2ea0b5a092c153024a05eaa88d45b06794a460a886b72521543e00d8216a1f3166487c550d8fe2488aa85c11929714ace07e84b325664aa2a84c3eb087943c608c91248f2b43c43ca93feaa0f4c343cd885b26294a4612a82f7252243c29eed135093a126c17f93dd2a0b0bfc37f5503890249349c954c1897a5302233c4c9069e119aa80c5b129ff1adc36854fd890201c49c954fb80d20e1a878c11b21e153e628285d08f2b47243ca54f7a91a05b2a7ac64f268543c617b90f0a9e712c49514495892a214a9f0c34f27c153c67098e2504464022a73c21329cd53be2d48726a9db16dc36852a38c9e4a8aa73d4e729de53b480154ef843a08a470654ed8446386aa73cf9d29ce3e3aa75c21d045640a2a74c22520a5539e10f8df49c2708741148e12a9cb012499dc5370371443608a910d2675438603890e0a7c301c49f054e390ba4c52a70c48709b9537e90384da8a8f151c2a28474a9bb065c10e81a8a9b74314841826d1f9d5366a5884daa9af14cc0dc54d589aa134c18554d3823204d2a68d23509b5533e34e91c309b5533624087e3249a1a842328134a997002c10b54c9885a139aa33c09528cd531e2448487221153160608e828f2f1e5c43154c382324a92a60c43309cd4a8e951929e8f23046412a82f90d0a4c343c882a6a97f053c25c815e9b6b36d46ae80d91cc552f621084dea97711e4426542589665092885c2f10236442c18a54b981fa4492a5bc8190b7945162ca851b0b7a451410854b58ef20842a43c0fd290d52ce3a7815ea45b48b409954b190ae1fbaa57c7550f3952b626285c9079d52ae2bf8384a9534dcca53d1eb0eb5529634b8e52a5631a149584665897e))) (q (q (ReplayFast.packedGroup 6 0x1a7e117958a85770aec34f5501896a5402982c4b72609521e08c9486a3ff046c8ff5583843e560a83cc03d20f1363e0f28d8e854b09d415254e9843a53a2983c481260d4e4e2409392872b0cc41ca51e1829a4782b0ac4d32c2923fe16e88feac471ac4900535183ee4d42806c4bd201905ee090817aaaa700fcaa956218136084a40fc4d3103d06a60c981a88ff300d43fc53dd830e4f72a72c29129c9587e25f84e4ac3b1aec1779398ac370adc8e046658cca47bab0cc5dd2a561bc21fbc76102d10e7e1fb83f506ba0e7ab0bc18923f544de347868d2416486438043eda26e152c1f685f8ac2b0cd43448474ac270bac48448ff8cd21b8a47ac8f511fe25cc2da898ca9a3534442948f5ac2616c42db88f4ac2725ac2d988eea89f1004a2756118976112ab07c4bd22695836199850b09f21134225810b0ced545e36384aa9daf19f4a8b4ead9d463b5c1328eacac1717dc1fc560983fa06d2b03c8870ab221ea4adc95b12f911c62388146a6bf4d7c81256058492160410556038022007c0585601abfe406c1159000abff08741129046a1df0ccc19a858321dd506e17d941a92cf0feca5594ad12b3259c1ff841112b1259e4b3840512ad52b61998337295957f61998337098a17241eb55fb9c3238e41108e0aa8cb0cdc19a9464a9570ccc19a94aaabf307fc68155f7a59a448c95455f5824211d2af9c66925e554b6166952cabe355cc2e6859b0df94dfe20c937eabdf12ec22655ed814e02a4580457d8ae615f2a37c5430b421442369c68928dd185e11e86168d9b1b3424386d28c2f16cc30b55eb89a2135457d95e981822eb2944c2f7057a4a22af3d2232bcb481c98a55e389be48540b455df890e124c92a491f923e2484288545f8a9207c4296945eab83084c10a800b2bbd1f060ca87c0860f0c3426984d5060e5702af0c19d042e141c01255c1ab82351a4bcc04512f1577e27a81b49a1f343c6864d11812a084a687cd11043a343a681c52d19eb01140da446988d211ac2368cf51a055776694822d1a6d576e2a481c0abb30a3c35355d78e721df2aeac52d0402574e01f81b49a2f07ecada4cf789fa174267ac22f1a8933ce67b8cf31a2a078c67a4cf383d207746794cf79a52345c0ef8cf6aba30e0c04147098a3a1c22ae7c5950421573658d9313152d572e2ee8c14ab9315340e055c78bba2a3aae2cb0f01822fd2ae1c5910b79570626984d505da0bbc58e55bf89a6135417c82f7163956f61ee9100ab7700f404155ad8a9256b2adcc05d038556de02e81beab6b0174ad9c5490385514e3429452ab6312c4a3555af896611dca9a55ad8386006428851df85da1aec25891dea62312e435b9310ab57014cacc55a983ee569e02e95a58a9a070aad1c08f042156862cb8210ab3f14f42b2559d80aa5662acdc055037956662a081bcab2f015429f81bca96352c426f55958aca564e3f58776a31315348b14fcda3120842152c2711f990a8e15284650545363e0f081e71b1d564614a84490525563e01690dc80cf019c03083f2ab1b167c8c6558b8a3e56243b4c7690b7948fe2cc854d0c3e48faac4c03321b9561e1bf873c89d713ac27685bcab0b1eec3915583811a08423c8c2af0f214da6060840d26d205a2ac0c47908ee32aaabfc03b2a7d55f613882671f3155eeabd827104ce3ec2abdcfbf04d641daab9c5990b9955c62618667089555b62608397084e171c1a383cea78b13149e255618a4e14bc352554f88ee101426d409981de0264012553188ee54c2aa6c47709c15496507923b14211a7e340855f0d3d52ce259920f09b94a3e23b841b29b1457e70d8f9d045e414a810c6a91f5b0514020c0410a560e041a548e391521564450487f8cfa4a3a156d2810d1a0ab44718fad00464084130908290db21b4435887f10f603048af48e3833a0ab40cf81992042503471588e2a8270d842c3540d801e007405845358a6214d43715075a0aa3f3c1148e46a01f17bc21c86389f5b41d435e80ca9c573eb480782231c553f767ee8fcea6bf3f1c1118e40a1f30a6c84cc0f104c141d615692810d7a1c04946859909861b9a714d0751c5238341128df49c53089c71450759c8a3f2c1119028a0431af43809075055a556481e416f82de02640614e3da15640841138e3c92b725fc2ac895aa0f3050403f49798a6606d24aec97920f2257420a8956a0f3106c208896a92f325f44ad840712f141d615690aca07b0b4481550198e6a1fea0bdc18302f5404605480e6a01b10942724fdd9c8e088c8154fab831247ba7c5c537036538a61178f8e855b4d7c16e900d055a2faa6ced4b30eb50ab612a8e29201a0b749af82ad1b3a2eec15789ea9b3b0ab4ab88e29201a553c19182dd2a4a4a04347868d0d7a1c049af84d31b3a0a847d595591f16553405b84c521be404400780b09f171a3c34684731fba066c0b0818102aa40447048229045a3e2ca099012a02302dc0588011008a43e47d94d9d8d7a134c80c8d9d2356404280cc21d04423ebca0990849f5740f47d542adaae238a4806954f06460b74a92928108e61af4380935f09a6060c0c4957b055a55346ce90192ab238226cece2d202208b4ab086df21090ab65dd8a8316122f5c156814f02360bdc2598b691c5a0364a068d9d08ee01f45e2503d855e0bdc4e3501985ee029c52e4fab85ee) (ReplayFast.packedGroup 6 0x4e2bb0c019003e0cd406183f2aebf1f5489e80c126f305ac0b4846326f15d76180972ca41b4834270575b88421382bacc41d084231aababc54b0bf118562ac8614aeab0f5c1e98397087d5d4e25891b8aea3172421883ce8527067c149574f872e0fd2ba6d1210da11cee39d87b6ae971adcba4c5b30da15d1e2d990c0ae8b0e5c21383d4a99b160c1c252a789a24a9a1a4c34908990a9e15387f2a7fb03049fe441b88f21564b8b841b0fe653349ac573fa22a161a9fcd73f27f15d0e3d98808a7f310349fc574181824fea933c07124cd4e762ec939cae7f118c1f2573d8b6608f430d573b872e108ca175739881a12bc26d87ef227a1f54b9bc39128030304a00554f872e207a9ecc40527b2553a935c12324d55cd63239218ae671aec41d57318bba2aba901c6bd24055cbe0078021021d5cb635e85c5226f44dc37f572ba3f25ca6b888314ae4f0c5c3d19725a40a5872b91c0f72e195c868ec968721fa1b82b8fc48507bd5c7611d8316ae37106c23e84c326b15c661178f34ae2f106c27047ed8fda1dda9bec44d26fa113aa1cd4390f5520ee33e883aae2b01240d854e188f25382b89d2ed089d53863d187ab240a48d4a7057118f4a1d3c96b570fa42a204ab86c67323215c2e3249190ae13074cad557078d7a4b22b82c0f7269550ce3f19432ae0714c4297844aae03193ca1956ff8fba1d8c0b256fd897216dcb7196fba5421b42b7cc64908a15bde17b9254adeb5244a5f56f389fa173ab78c5090b9d5bbe2d595fb044e08b4800510f822a443c0b256ed90a648d426c5255896249528bad17505b15bae2ac89a6add30c5cb73d2fb02bd5b9601681aaa9c353849cc46a183c21a828dec11b23795b8e25b80ad02bd5b8612982d6adbf030460a56dd868e114aa66c0f729995b6e7be8f770d2e3d4ab6cc7ad062d5b5e1228316ace3067cb38541b82a2506ab6ac239062d5b4e9b980a110a61d54a5f56d1a5a20c6ab5bc0a702bd5a8e06090aa99335a8c324919101ee32643a787a52d6d5a8e25c96a2ad9f08ec18d56cd8b661b32b46c06101851b2e32f80b2875b0eb4b4686ca8ec31d840b35691ad2217bc216849909360fc423786fcac6316c425c80a90832057c3a987570fa22154b18541987fa50629e8c39127a20ebab64c4792d8d32660a696c88abf5b3464c855f17195b362ad8559170d58de35b96370d9d0fde12280c107ed5b2e1a39610a7b34f643f956c989720572b63c4b109b9533e23c94cea783116c9e056a18d460914b50519b889a466c22756c5861a0b847b056c38b6e02aca1494ecad8312d4368848f07595afe950815ea88f03041c8944702bd5af611f8a628d47156423e87e30d46118493656bb904e1d4ab5cc0a927a64c12b5bc2ed06295ad61228c16ad6708fc5b856b18d7a5abe18086fead5b01f40a254ed896a53b2b55c67d27d15aa62169228acdb19f40a882fb0d7659b49cc885b10ba1e6c3f1869904d20b5ab53c2c125395a9621484e4ad470bb490d92b50629447e122831a899b100c88f445f81820e4425a84cd02a20bb435b81692c6a1d6c22f87e0a94f529c9ff43b3ad1a0ecaa28c41307225142b50c7a706355a7e1ab8429070d460e19a9182ad3b08e45db569b867257bab4cc0f72bdd5a5e32f965ea68f10b464346a38fc61efc351934706dd5a561228c20ad271e9c18c5691885a1392b1ac4cd2c695a3e90c86fcac6b0e4406084032c6a059422e87e10eb55a3619c86492c215a2e10e8fcead131a0415b869cad0f149c2c35645896a5912b42c23506355a0e1c887d50f421174984544189e65102b40cfb720e609ac768543fa87e486ab3fc4f90a1619dab3ec4f90a021622348c5010a161a4483555178a16141c19b9516acf713e42808586acf3151c2c3560b8a020cd428383372c1559de0489672aceb07f4b2a567380b2030ab38c1992b2159be0428d7cacdb19f435d82fb107559ae02481b6a2a714bc8a9566987061632153c0f7054d599e02494d6a1f343e414a56658122030ab31c4fb0a121742b30c73d2c2106fe0df81c100ca153ab2fd19126fa57bab2ec5b5047a02ac71154f989ee53e2b2dc09f0955596610682050a9243f29bac37d26e918f631e86c6acaf13d42828676ac9b03041f05527ac9a549ab29d6531e9d595629b8cf4aca73a640978d78ac77081cb1d820caca30454a304ecb84ca3b2ab27c63f2c81593627b85050b99592e1ff9542ac9314dc0db479385f63072153c2bd0d021f8c3c990ed054e192412982968aef17bc2bb55198d7a1b9a9d0c67d2c7115de40f9519094a0e742bb93a0a7e74fcc1065647a242486ab22c6b729d94fce9f98080a01f403c31956438b6e02ac1d853f787124fdc1c654338d0250cab20c5370ced58fe1fa83f906ae1102b1ec071274558ee02e81c485270664149484b90961a6ab1cc115255d58de95a8316ac6b0e440608165278e0f82b19c239063558c6a1486d09047208441192050f9a1bbca14c487285158be2d886cca157054417683f6a10342ac81482d1210158b610b84f5037141ae19a84749f2b3e54804d009045608748185009a0d608948045579843e55e2b15c0590076020ab14c85b0f360b5a34dc69b08b21a8ab13c29b052618fc13048cf919e2344012562580fa0522ad6c17d093a44d2583c5b10b6e2c1aac5c19b2b59)) (q (ReplayFast.packedGroup 6 0x2ec2a75c119290e03f43a087430fbe1d3c246848302b953a65d382cd023249cc3d384bb266d4b9653a8bab17622e9c127824525c93f2e05491e69f3b169caac86fc9f1f3e3ca7594e920053e3e7ce8fcb04423e3abf9c4c32fe560ae84b8fcf03963fdac14c6252ff5609e0589825816e131486f5823a18a1a5c85f534d863a0c847b05095878a02da768ced1269a4252c10c1ff24b5607e1908f46b03b02146cf54f7869e102406094f6b0371aac29492f2b0330aac8e05817896646daac4c6232ff54c2628f822f2b1120862ee840f0d624dfc41084618faa481498484610dd949d623d9274ae9312e4ba451c781ee471a8f1d1e32a0160568f594bf05b2089c368581385fe60460c18121013205eac07d1212a85026604c817ea92703f4a49580da39251d2b14c2552c524c527fcc1bf1ff1441635b9104b017427418e904ab0130aac18a539188f24e42c03d439062d6016324881ab0074dcc07b82530c920a62c00c6b12fe15ffe34282f32e555ff635d97f0aff747543619406aff312c423d94392f9150fe35b943eafef1adc12a943eafeb11e49c4961cafe71b9435686a70a8a4cc2091c12300f6051a09ac119057a04d2bf8c2b523ed5fbe33e82cd23f1520e8608fcf044a40aa987d483261d5fb69469356afd70b3494e51bd855646f22e3c5c70a214f6623b834f27b15fa625d92592cbd5f9e3368804afcb0ffcaa194210fdd45e68bc87feafc71a24381514d8a92458a290c5212299568e2ca95a2874f0e9c1b3833ca29b0cfc8a68656afc30cfc8a68652afbf09ac1378efc9eab3d541688f1aafbb371432a8ddaafb702c40498178afb3004c00580829cdb3ce473680cf1bd55f5e009800b00fd5f5630295c2afa7180cae157d181d603fa0d5c51903555f3e3bb877f2f9b06f40028210aaff5504abf8386af973d847b3831d1e715f2615a9272a9a70ad4a69527f88fe49fa8c1d183004a01ec1c3566f80e259babe3c2ff05595cde0c49134a86f1f5489e814d2e6d4f4625b91912c2203dc19c93d102b11ba60a1943702911956075863b01fe1ba432a473b81fe1cec1a04a518c762942767cecf04e209ac83d4ecf9db2099476757c59d3a09ac7a253f7a7ee1102be1cdab06d642d21cec39d07f1435e304860f21ad5f060778156af7f12dc25c8cc2af2f1d3c3f884dea9e71a0458a8b1b161a0ac4a7955e3829a578a80cd01901c547368e691909df35e5c77c4f499e923c641688f3aa38711e42ac84d923861a62bdec18302421a249204937ac2a24da04cc1470286016401e8098af7700fc0dbc52d036d5ee6834869720e14196bdc90690c0e4192bdcc60b0c12433abdbc63f04b505960a8811b02c95ed625a80a9270e52fab35c2912cd55ece28a853f06da18342b257b18a2e1f04bd7c33d2f5b1ecc3b8515f881a5e0a6fac0590102002c0634463a2be37d2096c47f08c604b41bb57ab830e47eabc4cbaf17665e2457d57a9adfe5e9a42bc6b105ea05343b0831708ca215abd3c47909c11a7624082cd0d395e9625c874f23d64d2cb85921aaf471d34424934b26e65c2e07b970aaf430fc41fa835d01855e7e13f979304be006cb16579d83c25622bcdcf9b1f7a07547c04ef99dda3bc40f58ef8af333a941378fc0a2bf5e648af82291c895e66117822b1c3537d67e58df522bd5e5ebcb81e103ba3d32bcbcf3303ca3caa2d3c5a704295e5607e90feaedf04840c18146a8031f5489e9400905712bc20b84de88af208441587d5246a137c270848508ae0f7aa10c4c9095e5082b92c4c30d7a1b82773cee7215209c47ed53b181de043a1f1c3e507c611849d856ffae4a1fba1f3c40d2e821fbcb7f976e82d705ac0b4846308ca124424983e7250a1bd2967c3910806030425b80a9029a05949fc875b0ebe1f3439892ceaf27003400582170a0a097abc8c0290a2a0eacbacc36b067931a6bac8c69083e3222bc7c2f32376588abc6c2f1023605343b0578b8d12505a95cc245257252f2a79c47929e55e263ca94c7176e2e9490a8bb505ba1af48c55215a7fe4854b64578789662102bc2c4b309b915ee15583108ae315ec2b8920aa61f054435d930f09c15d063ea913d2e8151e611f9478aedf137c27084852edd5e0e25884dea7f7030489e87d52ebe0ba438185d927f54f1ebaf87ef278d5e063f891eb2ef95dfe00b801d01855df6258974aaef719ac92842bb88fa0aea962d2c725894dae23e936aa66f0af499b535988fa4d62286c0210a19516626194588ce3098c33854c3857a530aa97c4092a5d509e23e9426a2cf10248b351e787fa479abbcd77102c95dde23086f4aeeb12c4b2396c6aee7199c91d57718182304abb1c11b2ec54f1e060840d2ed21384244848508ae05a49e3964cad1b026cb46576f88b64fe2b7fc48909bd4fe606096ff07c51c16060840d2ed2137c17487ef0e0a44f43ea85d927f15db640e8c3cadb35b643fd56dda5165b72bb5c5750d51553620e954caed3103426f975f0fdd5d9e2bf86aca947528c3d2485790ae1e8abb2c6b1055647da6fac22d1be95b763f784deac334cecb6e81b8abbf0cdc19983d69cef1ac43684dc19b82036473b4b8980e22e228dcc649237154d615983188de71bcc2309618a21711ec15a910a827301bc09c510988f6045417e86852a6a577c2449108aec71a1488441398572) (q (ReplayFast.packedGroup 6 0x1cfc14f87191e02194c0fa98689bc700ac0e388351dd616acc2e985b008a3c6cc2f8f250a36378c3dd87231e3204bc3888e611e2e0dac13f8f210a5a51a26f1c02b106a3bac2d5985d30b6011478d985f1e4a146c19f917306d616dc790852d03723c64131827f025e195478b47f9906a3bac2d5803f2baa3c8428a87f930ba3c54c2d860f1e36617c7929837038e07cc7808f190a7e1a5c2b188070ede566c6f15837807e617c792914b03623c7c13f828b1e2e3a3c78c80372caf1c448b983a330c11fe641a8eeb2baa3c8428a803f0b56554cb0481fd0a6e14e47928f1f234a3d746eb827f05161fe2b29c0812823004c05851a5afb202c27b9c3a306793da636b86dd28893c3e02a98369d330e8c05b4e6180ee01446f1d4351cc120d61128f268e3f3bc41128f188e3b3e2ca728537267651a40e38027009a00fc38f985d106a60840f88de31e463a647b48f732ca63c3c0cb808d065e014c03b871d0e0e03ac8a38f429bc7089c7478f1f1e423c64780836b2f2204bc02987bb0e4601da38fc1c71b8a616c6f38de31a9e60840f8851d1bca37546ee836b0a7e014c09780770e3e1c8c7bcc7b30fd60cf42da85649ebb3d746ef4f558c56469238ac53f306d0406b2b8f5530ca1c547ae8835007e57540fe95532c12617c8a58263051609fc2898101044e3c9478f87f99d1e3c5c78c80350e221fe2080cf691ef23a647a18f4f282200d408048359af2089c6b547159eaa619429996091af9040631d80eb0e22194c1a08835015a1c540805609807e58227aacf552caf3c9c1118efeaad3564c2b34f5f8156029c4d44f559ebe3d54ab485371ec20a349e74f558a6e61943378667036660841728f5d0ba60924a07914706063d5479e53cf8db6595c2ea4f5fb0ca3d7cc358f5d279e61be05380ab15954f3ec378451229601349e786acb0df14cc02481b503fe1ab2c35d86b30c93dce7b9836b1ed161ae06d986b0986113c8b8853908953d7ec328f5f089e130c06d986baad2174c3168f709ebf0124c35986f1eba14cc0da81ff1e8e3d6c34b8f5eb0df45c42968533282161ae113986b1e4a45c42968f2130db1a5c78c54119ef250447b94f5d9eba61ae1138f1ab0d31a5c7905867b0ce375c10e8dd2b0cf08a410f8eeab0cb02dcc31cdeb1e72087c7935861b0ba02dcc2d585f851a4ceac2ed85d045a089c78a585d9e46087c79a585b9bb2379c1108dd6aa6b08fca9a5859814e38ea65fccbf019e4e3ac2bd14b08a1615608c9336a9175e943d2542f8966053c053956b09bd0f8e3b188630ebe1f6c06085dd07c54de6214948b285d1f5e3eb875b26f1516e292833f00db516c0d4406b80da01aa999c2f525164ccac29c1510ec161461a7840907c9590e1c89642a5b31a2496c584f847e2daac26c2b724e5612e17a92f0b0935244917583b897619bcb08983b256d611e97e86d087671d4c3ab87d110aa1b44366848f076554b607b93a2a7830b349e0952cb0834b44098531b81fa4c6c0ac4133815212ec9828751249a04cc07b97e92d2e355a9d1c66f2479477e00980b2a31f1a248c751b58f760d02266c4b701521332096d3a301ee04c409986970259449e0a691de90af12e417a814d10ae449c8f09841019e09d48da8168a85712fc27286672ae24af408486a70d5a1a2c9ba852b077a50aac22d13d28a9610e3a6874f240a1fc4377845909b961060a682f502be1d3489e920528aa11949c1583f8eaa057aa23c66f24dd406680c84de8b4705340548403288d0e862d183a0ad274934b49583d8e661eaac1dc52b0d4960e61f585faacd714dcb3557cd850a48c2bacc5172eb11ffe2a085972f9913b63b78779228213b43ff5837837a564c2b1583589820d0c1e7583380fa051ac18d61512a9557604f859f2ab90d2e16e867309865c3491496110dc61b940868531077a1b041a592870ba160be9079222b05b10f491d843eaeaf0adc8fb508984ca4222b79c12102f105b6340811b05ee11f406081512a5e05b2b72c255164957a66ec80cd1ad945468a880aea59f4b3c77654e9844e3e22972c4f32de54b3e78a82231bb1148e29196e4a4d70bdc587521388ea15acbab510f82420c026e1c3c50ba52ebe08f926a8aab2ebc2aa89dd23f629d40c4910f23f606240c28a7515f6484c06495e9259e49945d580b71b854b3e5d38bb1049e091473c5213885a1094972512785ea053435891f908ca46fa6e1c0a91b8515565d78a7502321552887d61f09ca12f45d580b701520b8c7234555a45247ec88783fb09c6449c5d4847f00e21554219842d17562eb425b80a9069e479c90983390ea257bc397c0f702b1155688791fb224e2ea4038847f09c60fec5d38bb1049e091497283a3084a2eb41a792130e5e039c05285550f8a1c6c15a927e8aab0d3c97c83710aaa157419c83412c2257bc3dc94e50ed606a47d4521388fe1efc9268371267e04ca893d1fb09c64a1c21792e4a21f47ec0c38afb14ea48a425d8115259e443c5d994e923f648a41fd8a75030e2bec0a6811508fe01c49098425224e2eaaa74ca7501ee03f48c8866f1749484e038847f022a2eb4a3093db2a5e154c909510fa3f653a40c38afb14ea48a425d8115221e4b3e5d49287085210bc5d88bad259e2eaa887d4e9245247ec0388a75030e2bec0a68481057a443caf4842d234e) (ReplayFast.packedGroup 6 0x376cbee80eb011d02d62969171005e14740228d0328d2617c0ff826304fe3cac7488f371e5204bc0758655011f16dc39d4051804e3d840f68227044235a40288d6d1a9e57e46bb4051abaa00fc7998de51e9a617caa98f75051609fc74b808f1e81009e7b0833903da089c1108835004e0dac1b28051016a34346e98ef7008602dc1e1844b051e3da417240b5a9ca0cec6ec80b51e610cee14594e52aa6353c6ba80b5816e0f0c2254051804e0dac1b081ed044220d40288e8b1ac63a440fe803f0169049e14f8d5c80a320d477f802706d6147419c81ed044e08842d580510e3a049c19d8dd91ada3cac8b2869704ea071c0f998611e060e8c29f91730f6e1ee4419880d0cae16cc2b1433baaa6353c22984c1016d049e79b95531af50146013836b06c23d840f6822704420a340288f371af6049c6f44051804e0dac1b081ed044e08840288d711e563774093c1fd007e4692028cf6104fe098c01b802706d60d8428e81ed044e01440938d4f1bb607f43888085068204ac2db97dc824f01140478d6f03fa02d63748084811f00dc28e87111d320d02028c0370a3a07b411085ab2cae3ca2013cf6103da089c1108835004e01447768dd9008a4594c2f826305163cdc748808f1e5501460138f6103da35a411380b5024e06c4aa981b30012353c27981c300a23752093c26305160a346e28de9011e377205ac199008a4594b2a81b5051613e4131855304960c74b6d86ad286a02dc60180b5024e4454074d771163102d67358e5b1cca023e34b833e80a3076c23840279ec214740f68227106a071c0288027005e023c6ae853f016a374c05b9435074639748a087710f660cea05ac08f1aba14fc0e3851d044e07f4c2f8d710e3235ec8a086972ad1023e0e3851d044e08847768d6d30be07cc39f8f371e063cac34b853f2ad24502028cf6103da089c1108835016a13bc29f80511dda3764781804503e6617c7958d6d1e6e0f24131827504d251a4748808f1e51014605a853f09de3d840f68227106a357402881f11e0e3754022985f1e220f24131827504d251a47468f05011f13dc12e4051906a07b411082271ec202d42b3853f1aba014404784ef038e14740cb8dd30e3e03a474c833c81d30cbc3d887bb0e0e1c8c0748077025604bc7458043021e098c14783c91df9159e2b38eff0a7e07c46ea86511cbd159e29f84ef1dda3764731873f1e060664022809100c21c64c2f8f2b1e6e0f24131827504d251a47488f2909f203c401240b5838e3d8428e81ed044e088441a8777016a3bb46ec873f008a1c64c2f8f2b13a23cda05ac777105e071c7b0851d03da089c6b481f11ace375472f8567008a024440480b50f663dca6b4c8351dfd1dde0e387771ec214740f68227044220d48a08d6910121ecc19e83a31ad6375c0f880b71ba5375e05b8dd49ad707b41108f389ad3071c28e85671ad23bb46ec804530be3cac34b8f369ad33bfc6b3c1f11e0e375434b804530be3c426aecd5d1ad207c46b34d5d83ee07f477447778a3a1dc47bc8776905f071c23881ed044e088441a87190e7e07f46e98e5d0ff300eca1a473f9dda3764731803f28691c666b38d4f1aba194602294348ac320343918567057a01da238c53f06d600bc28e97b10f8216d4aca433f806e147419f85212fc21ee42d984ef101a15821e4c6970a3a00bc0f783c9067a16dc2da8651105e15a21e4c7b70f7220cc40686510b6615a20f6cf190e7e3c7c28e81ed06c220d477585ab0e321fe47928f1b079206c40d98049007e14b47478d6b08e23c8413a81ef025e273a3fcc71d0a6e0f240da80451eb91c6678d81c70e7e3c7c28e81ed06c220d477585ab07921fe438e98212aa607c47928f211ad63c0434b853f0e311fe641a8eeb03da16acc2e985b008a617c91d9860867f00dc19f43c987920a2c01b8e8e8e7f20d47758539009a452c0dc8f190ff235ac0f9873f1e011fe678c88351dd601343fc8f2530be3c6a3fcc8351dd6013429c914b038e07b41b085ab0ff23c040f881f530ba3c54790985b0c1e1a5c78d856922e220347478721005604bc73047f9906a3bac026853903721cfe14f8f1704fe3c6a0f6c8351dd607b439f81f11e023c643fc8f1f0a72375c8b88f1a9baf013429c81b91bae48f439e4dd7850e0a7c78b47f983da20d4775873f03fe3c840f88f010a7e1fe428a81c70b563c6c6b5836b005e3c641e4871d1e4a274634b87198ace20243d9871887930a2c74783c9067d1cfe0f687f91ad620d477585ab22963c7c28e802f0e7e3c8429698211a0606d47ae8dd700920a341d58e8f1e4a0f248b9473f906a3bac39f804903620a2c78d473f8ff235ac41a8eeb22963c7c1b5802f0a3a16ac747873f1eba375cbc883c91f163c947478d6b1e320524097827514010f2614683c91e491cfe8a58f1f0a3a0114b2a81b11e4a0cfc78d83c984fe3c5c3888f1883db1fe46b588351dd616acc2e8f1530b6011478d83c91a06452c0d88f211e3e0a2c1b581ed1d1e3c640a4812f13a10f2641a8eeb0b566174c2d80451e2a3c6cc2f8f250a361fe46b581c7079245c429685391e423c7c1b5860f0e321ee4406986d0ad11c66017836b067d0f2641a8eeb0b566174c2d80451e36617c792851b0ff235ac747802b1bc63c7c39e83c92c32098c13f8f171e3203ac31d812f01fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3d347d0c10b02853d367a68f3a9f070ac484b4f3b984e2fbc15882551e7648c40a14f4d9e9a2a54aab8a869e9b053c259884117d62ecc98680a7307e1e7277cc13705fe0ba47b08ef905ba3cf47a68f759eea27fa7a6cf4d1ed22a6279ecf3d18393be617f8ef91832051c4fb4ef985d23e0c174847b1ef23d34a8995e71df13e0e4ff89fd272227ea7bcc147184d3dd64d0978713f53d360a38f4d152a3d6607e8bea9e9b046423d8685028e52045f54147857a3d4a09bc137028e3d8238fc71f1ae30cccab84147828e35c444b8899106a2a5a77cc2dd152d051e6b882ff1df2476c08582ff1ae23be48ed82e9153204840a386b7262a216c8f597530c921ab4a0a857f2b7601640bc8a87029658a277cc9a105d23d2c54c4d7185fe0ba46b891db1df23d344ff931513ba216c0538f589ee71fc47acc74f297d3be618e82e91eb2053c25982dd176a30a405386850d76057c3a6874f0f3248143f882d90dea207410785d9180a61942bf84310c6d35c625982ff05d235c477c8f5905ba0a3c4fe8d6d8d5a505408c857f16e635b46024f59867e3d644fe4ef985d20bfc6b88ef91246249441a8c289df304840a3803d05d20bfc6b880f7029e12cc18e86bb1ee61fc40ae881d0e9a1e6416b8ef905ba0a3cbb38c049df309545f0807d0afe2dac0d88ef89ee7053c25994949ae31adc07b814f26961d343ab8799240a215416c820f1ae23802799d6c708b24e0a700d315176d35c625980270da104de17f82e9183a4d3435d86851e660cac2aa82dd1522306c25c80a7297e1d343a88757240a493442a86f50bb235c42c0857f2bb604dc5b889f7046e04840a18147020e0a2cbec80b11c0238640e58dee9e670bfc60e86bb122e244c1748be71e6627dc090814301ee2a44938879d0eaa3dcc41a8c1a9ee74d2c5484f3397ce0bfc7998c1c9ae31ab48e88632826f053c08c85810afe2dc460082b900ea11fc9498d71026e094c07b866f053135c6aea8d709ed304645f782af29713d665f6879118513d362588f4b15322edc35b814f24461fbc3f887990e9e60527a5c47b2a25156e54c8a930ab6298a153c119057a488c15391249e8f4bdc9754f418c92533a79fcf2517cd3cf64fb8be71e671e445484f31aaf63b52795c1dd1fd1156e2ad97329e4b053c35d96289e4348143a792d724013c7e2ee84608f2f0be4342879726293c6e9268e5a9e33199c37246f3848a0c4e17986f306253c5e1278e269e2b4bbc5424f118d7a5c82787c34f080e1774a9593a89e1b072c8224f0b8bf641ba783c6bb1cc53c1600581b88f2f1e5c7804f0386721332780c11904aa485a77bc5ab27a935d66ba882a9dd702a4415912302b13ba608584509d2f012c9ba4e9582164e8a747c4dd08b647a20b5c40f02d53a3633791908de748143ea85dd081e1bca0b5c2f502d539ae3e583b09ccb19249374495892a54021f1c2ef2e4d05ae2ee83e3018205aa731d1bb0de120869e583910bba513c410885f019e4eb2730c6f5240a1caa72fc34f0bba0304a4694609cbb54bc3e4848d28c1396e23f925e9bd30304204834f022a4f7c93f4de3897a5cda6eed5392675375e23f807127b5375626b85549b3b12dc054814d1b3a43aa2f4c46f0d0e17a26e2c00f2e5e597a6bdc0230022043cb2f4d77a4524644b08852b00964dd41be84330b15059e0a694252366059a6bad12326091cde87387370eb515b6345856d0d5535ce1468f8a9adf35bc8218fed03923eea6b7cd6f1f4207447c14d6f839607747f24d6d857243826b5d27f178135a63c790f2867f130cab88667257a1ab435383330a56012cb97846b0d161a1c9d8851126620cfa6b3c2af2a15358e35f917b29f1357601e93c893a301d46cf48358986199c93145798af22da2419c02f2eb120be33997248f6f0064011812920d51dde08c82b52d2649fa2b8c6890ae21aaa39fcfef03c23f7a39dc6892fc651c437f47378e9e4c12391d011307a0c4209cc11902711c7eab88667098614d49ca471da3924ffa38cc01f0046055ca3d4711896e168a383c68502360bc435d82552529195e91594d28cab05348864651831647ea2dfc47d2a5d15a626186bd0b7d159e22c929289df10d491444718cb648621e4c49b280d0f0e23f834f29d50cfe8ae86e083db149c30e85ce824f166431085d081ff5e84064408f877e4dd2026c4ab0d7a44aa013c835004e3bfa015c53f03b23c3a013c0271ed60cfc0f68221106a3ce40268539037209fc8a5822703e200ac047833b1bba376c14f8dd4811f3d2c79f829f1e1500ae8a581f103fe14e402681b904fe00ac7a08f4d053e3c32015d14b03e214e4b04804d037209fc13181c722e2089c306808f1aba359c7468f051e0e0db42b4812f005603ac404873701fd023e0e3808f1ae2049c6b7408f811e5eca19fc02703da08842d58f5d1eae3cb47a3853922965824a3481c703fe07c46b98f5b1e12014c19d8f5906da5ecc4068721053e3cf41428e9500ef04bc015807686770efc05b40518a7e014205ac53d0aca023e403876f0f8101462b295932281009e41a8eff004e3d840f68227044201447998de51e9a023c8b8828b09ee45940f88f0d04ba0a7c7a0408f808a617c19c845080a301440178f610a3a07b411382210b5614b48b880b530b637746e29821025e098c146827f1bd2) (ReplayFast.packedGroup 6 0x50c2fa924f119625f44c288a7029e24dc4b488cf1306588c43187ad2daa23ca49bd3050e9a4814b1191a4919f580cafe48cb830a47ea435c97312d612e48f891f70c920acca0a88d6906313241d18391096e4c1405480b30e9a33ec3d046538d761adc4cc41438c76021c0a185f5a1d6220a0a1c5ff0c76243c2838501249e17d40a18985262a218c3d696d6828706148f78121249e0c344188999115e1adc25c814301ee4d2c329874f0eae1e9442a83170c0a1b42418c185249e0c342ee865386063d92026c63b010e0c3448783370046007c28088c710d6133c1758653119620c425f81570e32013435e88cf11a520c631d8087106221aa467c3050bba432a418c019003e004401188cf118e0bac19995ef2c2222440858649029e12e4bfb88b88ca7008c00f84cf0d260ccc93288c302ae224425b80a9029e057c3a8878d2ae257bcb0891fb097603dc0858649027a545c41c89368c77243c92f863b06664494487925f0c76194c8dd9615022247a489e87ef24a9194e176890f24be18ec987840b12ce485a31dc6930ca6046c31d46538ca6457caf288d28ca71a24258915f0fe247ac90d86490d4d18ee25886b705da05448df91e930a61d6c89e879b23d61fbc91c82d705b21b4490d84df0c7609a42ca82210a360ffc32988310b79497e043925f249e21ca94ac3ff28421fbcbc1525f921e497c25886b722be1fbc3f892050e9e47ac36793150c920ccc228931d115d497e6b88999262a218491a9255a4aa45ee259917aa4ab243c20684dea49f0484b0a4967921e10141fd89672956258a90bc3332ae226328e8d305245649fa8e4c435295543ce26487e108ba5932043c08721e65ff48ddc3332ae226628d2c333234944ae19991258022008c00f80192ae2233a879d12b30025fe44c24087825643cc04388911ae2234489287f1244643ac463512586661d3c8f59124810f0ccc1768087225645ec97891a5aae2260a8bdc3332ae222b2895c12b21d5021e09590eb02a20bb492a80870eb647ac3a78333114e44969a5924526e544363688257011a089c2ca851b105b194ca5a882ca1e71a24269906b066655c4095830d0022008c8d8810f05c2113424d8f6102ea1bfa875c3330022008caf796110cde043a873c481309a4b44a6950e18cde114284cc4332959404617995129fdf19bc7744fed897658327f4d3dd1f831af438c4ead9d463ab4133826b1f813f7e267906a9f770804bdd4f79829a4fbca2a4f7588ee4ce2707ce0f0452088c8024e0f9c3a08747074e0b9be6382c1128e389ed32d94667871119b93d3625995f6858b0b1416389da836f54e40db4f3f8986497422583330a213cf6261844a9e7712f42724dd7822a375a792c049051606c2291c2730a4539ae13f962c9adb0c94195891982ee59ca2adc5952b0504de17f82e9026e156c0c38183063e0c840bb8919183a2a444fb8f3d262a35b442d874f1cd652fc82a8ef9819e3a0a735cc19122e244c60d88ff0cd25f9cbf949199cd61a1448c89a113f21aec259842129612466af38a932bca438a2adc55b23f604dc17f82e91df2307448c8c169df304dc17f8ef91cd739ac6114ef9826e156c77c8a93262a579c42d89f90e9e0484b8281429df3156c21084b11bb7579426f4923a40a4c5241dc55b23f60bfc174883b1246376c735ca99084250bc5db4ddb8d6e12c423c867d16df1084a6c492385d2307448cca91280a12e442d91eb2e96155241dd1fb05fe04dc41d455ba3f604dc17f89190ab620ee60b8c232f0e2a4a2add1fb1232248c261813705fe0ba45b781212576156c60e8f3f1521156e2ad84b308f21a4c21084db0fde48149cd8f3a8ab711e454c8a870d760ac441d855b0ab260cc5454b6f8d260ba45b78f750d260ba47bc8e6b27352dbe60e89f70d7604649cc933710b9248e09b82ff05d2306c6148c210d021aec23c842129b212cc54b4919a3f60bfc17489191246306c614931510c248d487189fd0242050c0858a971e4a2fb2491d1fb05fe0ba44918c19184e4c54430923521c627ec95d8b6e9247130c17f8667257a55c419989230dca14d435f90992fe60664a6d95911205248eab883330cce130c17482dd0d4e1ab419f94030d0e1a2c2958041285a248c4818f25112d246609b84d51232246c6108c1f09864af4ab886671df20b7435386ad15262ec45f492310d1614ac053825526623b346ed4ef98cce55c448d89190a6a5fca73ec421285d39ae90390e286a30d3c1a8949c9a9f16c45464b7189920e443d08e6a96df2a547928bea93e7033c6a74137af5604da4e6ce191be6087470542a7854e27340388b6e854f01bc03989f2826f0bfc174813703060c7c1908177054e30744fb8f3d1ada306433794150d5a3be45b84d6d857a4e6c8258e7d10ba034ca8142a7826e0c7c0c182ff05d235b47ba82a7152a2a64420924f095e2a2ca618a8c854f579c61382a71ed135b60bb8321063e060c17f82e91ada27fc43886851e9a1c7c4fe4f4da7064154741886101ae48d4bc14d6d88f60c7c17f82e91ada2a6444b95130e3e2a5a6b6c31f03060bfc1748d6d0e3e55c4b38833e9adb35b47b4866f282a1ab45ba8ef98afe01bc15c981c9adb12cc23d87912a262fb43378d6c826f3be4090813705fe0ba47a68c1d15221aec0a796291f422f9a7a6c12105fe)) (q (ReplayFast.packedGroup 6 0x98c16588e310d20b3484842cb8596233616690968597053c199960711123f2484890b11a7a12e401c852505961254894834090cf0ccc00880232bde5844418c673021d125635b84c907221252223c989088e168e0b28fec888f221416683330022008caf79611021e0a3c84b43fd80d6246c026891d1212243c1fe9299088b0f9446982ed07ed0ff6484806b009a59ec1fe929912ca156417190be87fb4a64026967b002200644b2855925ba22341f0c08100e236c205fc1210d2101ae484804d121e38b44738899029e1324008801f00324994059806b017e25bc1c884b707c202a498289950b461d3435b88cd10621e840c28081110e01c467840bf80d6004400f92650166132419983fd07220f84af78fed01ee12dc917874d029e02a405f8d0911110f86932816506660f821fed26512190f86b0886731af501ae9328e3500d60f844bb82ef2e4e08e447743e1896e053c19993050b461d34902961d11a657bc07b80bf111a4b747f640bf859a01c49a0406b8022007c059814f069e1324199832d0032219c4b7899707220ff425b80a9260a168c35d874d119a20c43ea87a12d0606141f08445088e341c68285e10bbe020444380bf0a3a01ac6784e35a4ca24342d5814f1baa0e441fe84b72dc602b49e948e79c5a2424026890f12be38d44b282ef2e4e08e44734e359142053c2648011003e49944ab80b30722100c25b93050152168c3a6875311821f441d885ab1a12258c96e8e349a131adc68487a09c6b20bc6bd4e2d9216243c48b84051132053c259847709c21fc43a7815f014e2392707d02b20aa08848604cfb898258324aac14f260924a6261844c80ff01fc1c346e9abde5394b0843c98d9e47ac99e416589a612fc35e92dd0e31021e1998335086a5332026c04d12121ba40b283c9010e35c4494895519f61a2400880190102243c20685070a020714b02843f0bf21c0c702d0bb063e3dc267dc90f081a248493088d492ab021c34484d3079241ac4aa802300321c0c17f812892ab021c34492092a6d115e22b861892771af426984c50e3122c60a784b3259a0f9e053956a810f0f9c1e48333010e243c0b283c912aa22c4206847b2bca13821f3c8b10962243c0b283c907ce2552458c165234a0f240b2890f12aa24ec45849458cde48ea49dc165114e0f24441893b009a251448789550022141c2858023003e0be4130813719f6085c05888f3014e378471a8e2d06460ae414f895111b2381414681f50d5933ee280801920fa423c14f81c51fe522c61e48165110622c4463414381821aec0a1493b921e05941e4895519f624ea0a1c40f028533ee008802311ae043c67d840d1c1e21d4a8388689c1f4d8c3f891eb06665be490d4cfb910624bc3c888a6927705948d2890f02ca0f242068d711276222446b95f7115925564468985081a2554457496b82a259424aac14f09664b34afb87f1127a1d3c0ae833301ee43824a1c0110046250c8d8810e92871a242698333089a126ca8287b691eb3ab4751826904da5e6245ec7ef2c9522c69f391f30eb624bc3a783330cde229cb8284508dd321cc1e4c8bd079204dc49b43c982ca235c48783c90dd20f244a1816511ae243c9ff876310c64c54bb489848dd3231c46983e7881a376a1e4c3332ae2004400f80b10a0e085ca07895502ca243c1e486e90bb223d471488f307ce22c247ac6890022141c28084f9036a505c2fc46e9917a503c008801f01620f24283821712aa006406280230a1609840b28501280e126c0e295df11ea004400f80b1280e126caef86890e060ba4b0a8111281e13e4bc5857f036a10e431a83210dd203dc71488951162259e7bc88ee87930ccc19b850709f2173c2ea862903da0f241e846e9af1615fc37448f5921e10f447a896712d60a7c845496b9cf6428c1ee909e92cf3ff47fd83dd1cdd25566b883331fde0b924a8ce0f1f3e3e4410f8df69297080c126494385ee0be446948bd809a243c0b28943117a0484c188945081a235c6ed4943928a103417b93c6926f007c00c81830242031c0bf492982ca245a46bc86b114e12e48d2486b896245ea1f2c151029e22420b2c04d121e43ac1f2816488bf24a4a83895482cb004400f8165117a04840c2889f3062053c35d845f1062250a22fc165117a0614b07416586660594ab8895082cb03040b2875f0fb61d6c0a886b708be250c1c88403096a43ca22fc6b7018205943ad91eb24ca252c2078143306211cc353845f113d0f96b0b90ea860b0454b1a41438ec6218c3af87db0bba0becbbb83e4810f55c4444404d860a050c043804d02a2243c08d88d7126e4ac443549378e2222b246bc11b11ae0544176897324ca1d84122898c91af046c267815105da12fc38c92b10d7a25dc84c83f7242d21ae26784bf0e321af48dd45f58d125aba22fc64926e50c160a18087009a243c22f811b0d6e1b240a882ed0046007c0ab830507ee17d231dc7252b9d17d608d86b70d92133c0a88333066e22a44b59461097212f43ad95170e9e47aca5f92f3014219248ce83d6860b17fc93291c9114a255c0609461081221ac3af89770e625e2ca3c88d6828718ec043804d028625f40a882ed02361d8411d88f28287021c026863b02a20bb4186890f003e00640c780c5018205a4733913d0f460c14bc5953511b1021e31d808705d6) (q (ReplayFast.packedGroup 6 0x54a434c88a5085e238a223c4470d22243c035804d0b46143c24083332c22219c32489990ca6177415e887e888f1a44487806b009a168c19980110046007c00c93dd088e2344af79611021e0a3c06294c48d230cccaf796110bbf03dc32484e08b473eac7f6450f866621a4af7961110ce053c07b864911124dcc25c9210888f12fc2678fe887c321a40088019222259ec45088e307c1021e25c8333066e1d3c8f5815f1dee1b4203fc07f010e245a165c0f7235902fe3f8874f0666143c4b940879132021c035890f059612cc23c840d09b61fc43a78333088e22c405f8bb50a1f4d0c922934a888f2234269832d1112130c222d7c71f810cb6259847909b61fc48f5874f06660cdc35b97b5297e21f436880a10982502a165c90f0cfa22642598479081a136c3f792050d761bb42f085df0bfe0b2c490942f096611e426d87f123d61d3c199832d26865ed49a5864d0c96192436880f70b7a114c40884c110ca13c2165c087017f130c19980110046111c226408780fe245c043806b009a243c05f88990b460ba416582ad05ee143a165c4b305961114467850e8b47103423c85a30966136c3f7975f1186143c49d8ed711a5168e1f2847926d22242287ccfb1185111625983ff908a2492165c977108a230a05fc0bf00d6060c41d40bf926e01aa043c07f121e021c0a880bf08f25ce205fc711114d021e03f806b009a021c46384d5017e1274165960c810f243c035804d08f2592c3f8874f12aa224426a80bf093a021cb0640bf817e0c4e17f817a810f01fc48783330986113407b82cb0806021a165c06b009a135409097c70d21021e1f28891118e02a4a5d407f80d6585c03f806b23f6061c45a407f80d6058c03f9265010e007c0118157099e0ccc19b8335003257bcb0884bb1af6219c1479517064a04a488d408780d647ec9328011003e02cc03f81630666141c27c823304920c8c4368217036a0454af7886701ee175471482f712ce2252035c2cb00d62424026890f0626021c1ff843790261fec3d6984c87ff11e4285850f0a0213e434082b705d610dc43497f9298622b44528f3f095e0ffc7a04437a1de224c206920d2a69021e21b88a7088a021a21bc43709de053c199833711060adc17590ef11b208fc18887a50e9e4c144b484c12ea233ea21bc333086d01fe1998011066a006403f40878666004419a8019114e01fe043843500fd11169908fec886f439cc2680f70f4e521422843d185d65ba2189c5a3059601ac484804d121e10dc45383d1114a0e8c19996112bde22a4283850b09f20c4c4568fed0b9a19dc2d88869051e0b348494313848a0cccb0888670ce6059444d88af05820c4a1e8c33300220cdc00f84bd085e02c41e844378b460b2c0358909009a243c008801f086e11144be8983081e1e2c324923b305a25a405980a91c9d1e2e0a7937309c2214c07b8755235a4c144b444458666142c27c95ef2c223fb407b86490cee0a3c27088cd111110de48485a30596243c008833309861134011844b0ce6043c32480f7086e1e2c4c8898525ba11123c5c8310f1620e63d2984c886f0bbc94e9727048a10da418c165107224ba2d1c2cb00d6242419985a3102612cc3f8874f245e03dc49484b310261fc43a7922f01ee47ac0a78333235a114432493730d374c144b945a388f222a4bad87f10fe647ac3f185a3115a5404258921b0c9248ec45245a388f20ccc261844b0c925a22165c06b12120134165890e87fb02cc93e42cb86660b2c4bf95ef2c2203dc32483fd132a22ac270c4b926961d5c42a921a87fb219c7f681652642265c4c482450d760bbc2ee8e6285970b2c455814f07fa265467d86b712de4a541ff84552f690ff619988ab0966141c285850109f2130c95d844d089624d407b8649245e1d443c688388597221c199801100460b2c07b83fd0986111e418844a87fb11ec4ca84b12d8e4c9445542cb8666113422888ab095a130c32492232c8e2652035c04d00d60b2c1fe84c30b46111c4bf895f08ee0ccc455844d096603dc9929716888f24241fe84c30666111c95d844d089603dc32484e108f25a2441e88430f1648d44098839113513861fe84c30666111c2258649089a03dc95d804d121201ac165895b125e0b0434d883d0f1620e2223c90900d60b2c1fe8917121e01342d1847908161384487804d0b46102c3f8874f088e03dc43d887510d121ee26182cd0836228443ac4b3245d111e3f984c30666114c324867310ea0b349ac87f3249a1f8c26193c1088e228243ac4c30666114c339887b10ea0b04b8d444781fa111a2d1c4c3131225f419988a9089a053c40984b3238d10de16682c1110a4aec49943fd859601ac484891b009a243c199833707fa25fc4af8995081654c435b84b10fe247aca8086d112de16ac260843f079d0ff6026967b06660ff421b84c119f6168c473895b11060b3485048e78972204c9a187f10c921d3c98e84528b47168c4444437829e0134b3d890f086e25746a490cf12b615644b189570d6e4a521fec04d2cf60ff426088a711c6256421b90ce87fb0ff4026960d10d10ff6026967b07f9168e16689830836258a223c2cd125e106c49543fd859a243c45388a111c61014867841b098210da165c04d00d659ec484890f0666004401183fd088e168c48e88672bde58440878291051e) (ReplayFast.packedGroup 6 0x10a4485801900220394439808100e20134212890d0022007c44c80b326310396071804d066a0cdc28385010bee0fc4212890d0032007c46c80c3002206141fe889881c7246c02683370a0e0cd4280824101c61864211890d08820fc407285f68847090430c891b122e038c48588a70fea209c3fd87350fe6108421180bd113223942d1c23d0b45108e485891b009a0cdc19a83f911b21764be3886b123a108c30a486ba49e250a211c921066a013419b83f3249a1efc3f1891b0d26108a30cc91b122e038c48588a70fde44f4435442392b633ec43940e5af8e24842d8895881c7246c071823d11c9038e48b891b08420134199833501c6247430c80bd1132235c4ab90190ff602a439a890d01ca108ca7d4619922e090448d804d11b24454486882b0fde1fd489e882711aa186449040e38482245c48d8421009a0cccbd387ef0ff61fd489e8735104e22644aa88d51242186405e80e3014202a448684232e764e741e94955809a141c28085f711b25cec05e90f712192356be3886ba7fe22d230cc04d066e0cd41fc91150bb24dfc4864241922e246c210895f123a2594120886b09bd09064aa890912360ccc19a87fb0f5a1cd430c80bd01ca01a4b0983890482161446a46198fea209c48d804d066e0cd41fc88d90bb218642a9940e92cb257c48e89171236242c45387f123d6245c1999571124212c4a80921b121a19244b1c4c10895257e48b8955123610840268333066e0cd4bd387fb0fea1cd4413895f07e60fc405e85d901ca186403485530ab20e34485495f9212245c1fd97a70ff61eb44aa9613062d257648d804d066a0cdc1f884f92ae6243444c8011003e02cc20c80a91c99256e1fd8481009a16c4486842309824dc44854959922e108425889570fe247ac48b84b129fd255e26f891692ab2424122891a8a43189ca844037806e148249ec2eb24d524ee01797b0926f09bc5284935882e5ed2441c039110504d62408134907712d441d491981362462329c47f0ca51c1e1558706925f00e4a2d43a78a3a0e9a495c6893035243e114979c868314941a049018442568a291c1e30a45239e13f8e6a83db16640f6427f84fe5e4a471c4b32f7d22a619b88a891b3582c02648d389825dea468d465009923368b184fd2319230e02692c4917b11f493348af881e4ff2456c4c92d0522ae262975091535d8402648a788ee5c5a376c4bb2d2d0d0601c834088af1bb49429850880b1a24a0788a9120a240c453961717ce115c5f485810ada4824ac497fb305217bc0e08b6b17c22f942028d6f1fca410c7dd81d71b5d115e48197bd161a241434484570dfa4d5c2b88bed17c212c49b284d888af503c4548689114e240c48292f30aa6606c22b865b0be5115e2ec8be50816115a454c6893036503c48289030e75229e11997bd281e2c34453832b03124ffc5f38a87227a12cc3f7881d17c215fc2c28be904862daa453c903120a4bcc324940f063e229c37e93572ff6126c2b88bed17d244d45f08be709625bb490d48a7af7a2c3408d815105d2176437d88a717d24824a118be129ee2f92453c23d17492296a5493fe80cb53540e2806522d522860fd95b8913712dc44d8491091e5bec982489b896e02a41d896b90fa2124c42886d0912b0534b5b489385ba2fba446c11b02cd22261178223200d221e01d9130910b35ccc2b48838a4a54440d4438b808e0f2c1c5945690ff147c86e40f5850603d48a4487d845608b46e9434989820d2243dc43b2c1e10fa43acfbf045a37ca39fc73f10ea5e6c0e881d91f451cfe43d873f03ba07947f3487b9f023dfc0f58f8490eb07240e78f0c90db131417248698b3e4682432d549146a106451241b3836606c427a94ca8f1758843c548459352541c51648438a3e563a41dc4032c8520c670f8df9045639323c5c17d02aa084a379cb7d14ca273caf38b848d373d8c7a182d11e451a6627b934e8d2312ccaf1456784aa0bdc0a8811b055e5e5432a84870acd194e20493e08b47029c071444780e2356a222c7d910ba3c3a20dc68102321f7a1f0c44b052211321c3d67f021e114a196c14d02d10b2e15a96d129a502fe15a86f2810f11dca0c87d5117901fe2ae92f880d71304226404d809a247444c890f00d60f8423c814f0966111c20584db0fde1fc4902874f0a1e01fc0438873255212cc199815d01ee130c22284530ce624f2043c90f07c2111c03f84b308f2102c26d87f123d6021c1659501017d0b2e04384b308f2102c26d87f10e9e053c34d4087896611e420584db0fe21d3c0a780871112057426084b308f2102c26d87f30f7e0b2c4b185591eea04bc20d40878982053c35b8087065901fe2d183e1121e01fc223840b09ae01341c38cfb08790e1e259847909b61fc43a783870966053c199815d01ee114432486812686470c4b145a3921e0f84223840b00d601fc26b85a3055a1114262843d1c09168e48783e1088e12cc23c840b09b61fbc902850f285e24021c3c333066a0e141c3807d2cf9111626984448a1f1aec9de444780fe246a043d223010e1fc21f0c91700d601342d1807f07c2111c433898c888f1a4445443e180fe01ac026890f0b46143c240844710ce22b435b865327ba0f9444883e1114a12d41824653915a0cccb0886490976133c011801f115e545c33e93cb02ae21740c387e309ce)))) (q (q (ReplayFast.packedGroup 6 0x242c0db8a5925e65f8c32482e9152212c490d8853246a1364bfb815107ca223c2b88a5294b32c1c56e929114b12c1ea7a8a94836f1bec4cc81b70d7a33ea533d74d09b506de54381b714a347cc48541b7895226644e6831313a2242c36186c50936293c52c888f112253d452e92f3281e15f429489651492562c18f81b7305527464cc849b2e6e27364d0806514a2273454386bd05c2227c44e868902561b0c36285710d562aac2be8a67010a0b0c4e848d7855e235a528ca8714a2242c54893dd160d33ee172832699e30abc13d4b07a3e62932528c90b08f62734a509774939b2a1c54a82c70d86126c35e919b04ba55da4ccc0651511265e0a896f692d35c0c4c2863292cb1b0cbf1940f125651ba485c6bd152e12a44b2890b062625a2485c6bd12162c6a4c2c52b0a52112a485c90b13071abc38ec2f70e3a49c24bfc4a909361a9c35585432325259635e896513f925f61388fae92ef0cccb0a813d089925964bb86bd12ca306a4bbc90b12d24f7435e80fd0ace2c6a4b4c0650d7a2ff24b3c3fb245125966b3890a92bf12cc40e495b88f60ad417594b292171af45f640658d7a242c5f6895f0d7a0c34170890b12ca126c4ad92db17ce12c4361825b210604842698be905d642b437c806525720a7c7fb495f9216259424d895b25b62f9c25886c304b62a1c05e890305d6257c5f592d92f1619245b5823f2c6d2596175830d06021af418682e12159257e15b84792965256e485895b056a27ba4adc90b12b6268c0a7927312421e924adc90b12b65fe45f3495d856a60ba4adc90b150e126c27283fb12161af418682e112b617fc4f7895d2222257c17590ac92bf0ba44ac877717c125765f185b11135256e48589ef0936242c5f49265250e2f8c5f0814f056a04648e8430f861e425a4acc24517d101962a7806492af60ac5b44955a69652bc882494381ee466a49dc02300220ccc087844c924b528c88f492189721abc24d874f23d605749cb86ce923b4584226479f8f3e1fea48dd03d2105245e3d28316921b521c22c8f0092171af415586c304b60c3417088d692131e643d1471d8e3a1e72472cb071601236615588d784aa41ca46ac177031d22d60da88a9801604ea453c1d52b2d2266103873f16d121ae435876490e707ccadc486b8ef2573a3fad7430ac91fb628c81cf0a7e15923bdc36101091bde29386290b151bc61b5893a8c3318842fcc5990bf118562a0959d0b9b1fb42f24587844238348b88dc68a17414c70d82272005141eb7795fb043e406a280d6ef208d13e627c8229045a087c7c944f989a237ec10e8e1089a308841158dec888f1cf4b35844a885709cc84440198032007c061442382ee0c84180424184821aaa1ffc09b01850a9676882a51d4e09cc76e43fd802a006c0614309897a12fcab9416f8b2e05ba120c689061105bead5877b042105961b2888281cb27340728f9b043e3e32072c22904464002071d867259d03862f99408817b039448b8241123a05941fd80bd124a0ffcbd48908817b0cd4026833701c617bc1fc80bd02ca10ac485816f1242109c4868241123a039448b847907f612c426d87fb0e6a0ff4070889887fb038c02681650856242c0b7892104822474072891708f20fec25884db0fe61f8c1fe806900e221cc09091172e0224120b7c3fd01c601340b28427121a004419b8335003e226405980a902de24942f787e707f205dc6f543ff81c601340b283fd084e2434215890b0022007c00c8899016602a46f5818310e6020422343fd848224740728917009a038c0b28427121a12bc19b8335003e006445a80c307f217bc1ff4241866655c4071804d01ca245c19b8335003e0064490816f124a17bc1fc97e301860bfc92789092ff221ca0b7c0e301ca245c02681650856242c23b83fb084e2434af2954282cb039448b80e302ca05bc48e94ab083a242a0b7c16501c6039448b85070a16140427c816f123e52b420b890c82cb038c468892501ca245c0b289090a0e142c28084f90482247ca56890d095e0ff448e84792dfe136a1fec50b09f2141c28082411ae2247a120c0e311a22494072891702ca24240268335066e0fc42ec86b104822474a55890b2a621fbc90282ef0de10906258847929be4eaa0b7c0e5122e038c4688925009a0cdc19a83f10bb211e49d58861246a5e1444c416581c62344492804d066a0cdc1f885d901ca245c0b7890b2956247423c8165082e243446789212d8e481c9d5416582ca3dc20b7c0e5122e059420e8f7082cb22a40c188731132039448b80e311a224940268335066e0fc42ec80110a0e142c00f850109f2488c3f7920502ca242ca55891d2756247ca56890d01664c0a0b2c0e5122e21cc008801906c2107403880811b5d039602696a901c701340718165121a109425e84e7009a038c0b2890d084a0cdc25e833507e244cc07284d1003222a40b7817309561bdc7ef416582ca0ff448d8165124216c427c85070746173412080e501c60ccc00880190d123f7c211890b2bde04f4439808100e236ca211c04d06660cdc00f91132d3e05ccb39416581c60394199801100465844af7867302ca043a1fec91d123624842d884f90a0e0e8c2e680e3009a004400f85011132257421480b31216161c05485591ca109068fd80e281cb01340718335066e141c28085f707e2) (ReplayFast.packedGroup 6 0x2bd49ff871d02ce1d6c37980f70f364414129866f05330a5c442829895eb27545cd86852c712bc635b871d23622daa524ca6f02a2292425882f702a24bcc32497f70cde2992524d10714e526d6122978c8beb00442fa46b58d2626d435a8af0936b26d45248a6495df441c5c24a4989762bb4b0d8b772e6e4a244e749b597024a4452492910562193c12a84bb029e12e434092a3287e120417589b52e6e2bba578caf116f91ad635a8af529ea2e063ca8af695eb2bb490a8b8295e32e649488af08d6b2bd45c091f31741190e12d97b70c861a9a13dc4190b6209ea2c9c6b50b261b426d9c145029204840c74db189f23e9480382231c451f4e05487550fa64edc9824d7b862e1e8c3d58d6fa40a48d47994d49adce0c4269ece311f6a088c80a4d0984ca09a47ed4d07863a0ab2682c31f055933ee881965a99ef6174c2d4cf199e233dc81d82651f4d33de13982691f3133c68248f9b04da40d262ec68926a5315e2be86ac989f12e49c04b57ac2249e48c84a59830a476a528c05907d6260a505c6012b85273628e80350679271e30093ae93830a8414f90369307026c063497f8a32079c86e490b89e633da47ac08d039a088c0b748d7804e379c79182231df52246260935490e314b40ff858a8b1314b40ff85888acf14cc8b843e589665e5c0ac427b8922124cc2383b0836f053cb1840658cea113a008c01112060f94008972f036e21c407e8199033e3b3c757401187ca019413d89b914a2004213dc0650022242c0db84b904f64aa4448864f01fa159c58c489181fa1d443c68cf084f706dc13d801080cb00441f28065036e242c24d84d305fe4f7447a88d7292612e4954889118312596a7a89fa91eb01949ee83e513ee242c03283e500220bfc26980bd29ea27ec344897f2fc5004647a806527ba2f9c47a8011036e2594485401180ca4f7400883e5036e242c0a78a0914b231524a1c41d2c7923d6586849b0d7a1b0c48581b707ca23d44a189ef121606dc17484b928ea1d6c8f594a12435250e25c8b0d13de0ba44a190fe91eb4acc1f288f517d63b1c84e497785a2558a49dd80b1fa60994843491b829e12e4b5f9372854b0a9412e94da91eb134c34487b70da5235e34497e3127625fa011c91b2159004646b83e511ea27ec47a801100ca008c46b93dd036e359c60c48f5802206dc485806507ca008c9ee86af255a27dc07e92ad26961d44926813513ed004647a80650046235c9ee83e5036e242c008897701ee4d2c3a8874f249a1fc44c196c9026a281a4c1cc57141611ec9668935081a311cab68c4e92ef1b0c35e849b2335004646b806500460bfc1f286bd09360044489c6c30d8a4864a8e48f58d86096c46b83e50d7a13ec0cc972f0cee23d448148d780ca008c9ee83e5036e25dc46b88711ace244a46bc49b0d12019401182ff2fc61b0c2f7804d11ad25de032802305fe5f8c2f7804d0d121b0c24d890311af1a9490c48c9a86a0024a3645718b0258ea011c3e5036e242c01189ef02322c340a782f728aa24843ad402387ca242c01191f31371008e01181b704f709ec485438788b66112011c3870d86096c1f281b712161af424d8023250e5a448cd9229086603dc4e889cd016e4d2c896874d0ea244f4926857111924ffc09a8b2691934ffc4dd4571a6961d4c3e8857123e627044df883b136d15c69a58751249a159c12a81351c562c22011c38707ca242c36185710046096c46b45718ae2232459382bd212d23265f5921517cd15c64dd8a0b242a281a1c3c6bd05c9008e8f989c329ea271a008c02300220ccc1c343e591920f942b884a900ca0c4c0db890b130653d458c84a906261b0c252940f111e22cc8ea48c9921606dc03284a906260f9420288c9164e053c4bb48c9880a48545f543e5919215c424d80652e6e12a418986c314a2231c46283e509365cdc254831316ae126cb9b84a906261af4a79484b90964dca583c0f702923b3c7dd8add9f86099c7da4965829e108467d4933882a603ca8048c9960e01922b8c90b036e01942b886bd05ca3d822b8c49b2e6e12a418984b911921bec18f832112ca2b7462a8931164a24cc9ff9215227a31743f785712ed92b7624d973709721abc86190550c0a182c3688853246a137c5f349658d86096c90f48c99a0e34142108d0515ba12a41898d0911922592684c6af255a47cc5ae4d0595ba126cb9b84a906261b0c35e8d0909365cdc25483131a0a259256ecd0709365cdc69e89651a92053c2108c5d12ef2b74b644965893625dc4b24d3d926210844964d0789365cdc2548313029e34f44bb89651a0e33ec4964d07829e341a69ecd3d1a93126cb9b84a906261b0c35e849b17ce3426684919a9a7b126c0a784b90d861af426f87f10e9e250c0ae4d09897203dc9a5875710aa4a7c8f98b569a0f33ec682d1f3118923268f988c899f712e456e84de960f126cb9b8be695bb24843f8491dacd6247213dc14f01fa0abc41f87510f1a09ec979406580ca1b0c12d86bd05c2487a13dc64904f52966490950c80cb01945ef49d180164e9a4e6d6412cc126660c88f6091231d5c42a929e911f0cd402680190bde0fe2352c9850cd61a921f2d1d5281d06de4e88999121612a454389cd062606dc4478a59112e0f92447d1f311210f96a0786c323aa2a4a0dbc4a9133227341898a8713a2)) (q (ReplayFast.packedGroup 6 0x34545cc86d72ade029c21549df96d23ea4338904b172e0a24716479d858a1e72161c1a31f360b14161833f14891e7619f8ba28d4302dc21580a71e2910ae6f78e1904ca09cc1388e171c4a0a246e441a581e20b746828bee81e30c8c0d28fa901e20b745b582dd01e208dc5d241a581e20c8c16e81a51baa29dc5b48bb926262bf40c189df067e11ec9118bbb0fe619f416787e30d42412a0d2c0f106460c7c16e81a50dbe1b6c3ce8b7914ca10ac57682fb16f608746958b7696f7468c36d86df063e34845bb4b79834a1e748d186d90dbe2de40ee821d03be347c9708d8896f306943ce83231a5e1b6c36f8b77889e25f636f8e6e8f3b069436c86df06461e744be80e503ba2a9e80582231c4d25f64be89cf9a5e55724bec1dd04523404aae479d81e21aec191831f05ba29942158aed05f625441078e4c8857060c0c389cf16fa22c420b842116f217245bf41a581e20c8c16e842b0f3a0bec55381a512fa29945768183030e273c5be88b107f6105c2068b7916f621b49aa497d83ba24de8368889845e389a0d2c32301e210ac55382dd1a8a2dac0f181a50f3a0c8c16e86c9016e0e8c96186bf0d82086480488890162006c12f8fb305a2402a444c00d008600ec023825f1b1a359449b8d948f3b0c8c18f879d2586222405b8d4a9113399c117905a8f3b0c8c18f86c1111208a43ce8b77012a44b2444d05b045e08946a58219200910ae191831f0dba1b5c444825312fa0be421580a71d9a352a6acd28b0e99352e5bb8e1c91130b746a586d70dba03c41919551111235160ee8b6a91130c8c8a4800d003635644448d45044a02c46d84d59813e34bc6ac4d458162381a69dd05b044a40123cec22b1c2110ae6a2822b1a5503c635d83231b9e03dc078842b0db60a244be8d3b1a9609947d9820f0f39352e1918aa68f3b053c16d879d0eaa0564114822f207134ee6e7842b0db61b5c36e80f10646559c68e956e88570c8c2158fa9098610ac6e780f11a760c8c16e8e9f0dc21afc360825d1a9609a47d88fb3045a08646f84d4b9f2a08646fe442b9b9e03c469d82731a9610aa754c09521b510ae21584c31d473a8c370442b86460b7435f842b04ba08ac6784ea386461b64aae8e6f29e13a7e68e86d901e2373c191955d1cde39ee6ff8fa9043e3e5a737c6d92add38ae36c8e2a88570b7435f86d904ba10aa735c6e11c5634048d18d1e9c570c8caae956f01c934ee1918fc3209634ec10e8e2b203e392636f8ded8db25572078cdcf06460b745b48ded1c9242a47e1904b04da077c83d8da301e200f2724cd091c5a3ea47da81e901e2361401ec141007a043a716c27303ba41c26f6cdcf0512541c4be4dcf863e0be484e8ee104e23f4a6c9d14919f7006c00680b0954f38ac8254aa384ee3af410e8eb2938309c47618229045608746e78ee323463ae24d1cee7134609cc13a8eae93473b6413b8fc2856325f416e9231257a0b744be8259001a006c6e9914324625edc5cc8323063e0ac453b8aa705f22a8caba90408563268c1588a8305f202c44a849a385f2426c76982771f7125f65cc82f91c921b6c36b86dd17321aec191831f05ba42747358cfb20b640dc695897d15462704aaa8fe31bda3e7c112822f200a393470e8a4f012a060cab789a301623afc097803b1b2537b67c5936f1bda07cc82b9059277e364c1b58a9c92fb25f4a728e2c9cd729dc12a908699f7392436d86d70dba0c8c18f82dd2ab6351c8648cfb045a08ac27a8e4b28d23f4a733c229045a3f42724cb99063e0be4724909c9c9b05448ba93fe9c930b7418f83231732392417c8e4d14ee399c55195551cd6514c5274e6b8306268c15c823d14ca50545524aa3857a268c7d581831546531c5274e67863e2e6417c90869c9b0c7c866909d04d2421a724c2f920b938d605b8e3a9c5b3afc13390369a330c8c7d4497d92fa38b47cf8d191fa208b4ab78b769c5b099481b822b210938ae853822b1f8538167028fd11c2308748164e05844254526fdc53728d137e68cf821292fb37e44be8ec89bf309941338ea89bef19c480f821d0442087c7e190a72a3638ea6f6c1f524b5374e12d82590a0a543a215c42b20ee09b48524dc78342406c138826517420a247d94d839b0609c475882251d81360eaff90009ab303d42554ba19d6e3ac41158e9e9733341454c4b979d8a19c413882751f52451c8384b83970608ac1168d509707360c1148d58970308cc06f80d31b812dde724822b1bed2dce1199567045608a472a40f3802a03cc1af45299ef60c8c836417b80b20324063815502f65f5a1c4c52907112bd621094d095d7053ca1f4a718d6a2dca537c2f916e9292634480110dfd1dce3b981e303d23e8a3b9d04503be3ef228dc51b0ee527568f193148e3b048404c93608d6b1ad457546f385d649c448498088d6b1b240b186f30e3a29bc5cb86b509720bdc53890ff13aa042c5244aef8f364412538c2f701ee2926452864927fe1d6c3cd8a488e2714fc3894a49a20a094c14c471d8de6485425882f702a2046c538816727fe03dc3ad913d0e9e47ac3f7815f2d9212c435b93732f061b4432483a9247a2e3a379ca490de62bd45bb86b7029a1c745774b77829a2ddc8838b9a96ef0bdc08d816701ee3fbc33793a30d5a4b2c7d64af5a5e62bc632488a48de72bc417b86b70236) (q (ReplayFast.packedGroup 6 0x280e11682211c19224e00d800d017121f613a8efc8e3b2e9453a89dd1ace15520b3cbb9177a29dc9898afc82ab402c115903281eb3e5c46e8fa881cb21f438e80e502ce055400f82dd1126053c05380f5116e22e459184b302be1d3c3f89547106a2c9a07ac0a7029e1aec17d80f517cd224e25f8fab299253044dd8a050e22280a43ec71d01ca059c0aa801f05ba21f47d589bb1126282243ec2dd02aa1c740b38aa310fa3152551c2dd02aa1c740b3887d05ba05540b3801f1646224e17d823d2f951c7616e8a8682cf0b7454381671125101620289ee82cf055416e8b0d01ca0b740b38fab13dd059e07282dd13de046c0a782ad05d2341c00f82dd27fe1d6c3a78be70966059c0af80f70142052438e880301c6299601f94d693bf0254af0471d8e3a33da43ed3131cfa2c920d2ce050349039616e812b067e039232ac02710fa195479a487d804e3c8a32ac21d1df5039609582dd01ca2fac763848105ba0554586801f041e009c7a786df0db64acc99a865481cb007c7938155003e0b744ef831d1a0e2c34072887c93bf200c46fc01f05ba1c7243ecf1d1006141c6888f631dea08bc6f0471d8a0e34440bec17d10fa3bec1148de682fb3bb4b8c8dd882ab04dc38e82dd13de0b7400f88df024a5f1c532817d02aa084c4ef4a6591be588416e801f024a5f1c4efcf6704b23d2417c82bd18c5237e38e88de920b04dc19444f980761fe4bed442b89f210aa38ec1370e3905e61099621013a05e238ec2dd120a240c00f871c939f04dcc0848df85ba0cfa00fc2dd003e4dbc46f94e51e792706261845292fb08b47ff49299252087c1138ec0925337241108dcc8a0f085410984f51e091406283850087cf4dbc1f348df85ba007c9b7892890d74dbc37443e78986377422542b187ce551a07ac4b33086057a00fc2dd003e2e9415880f510d62374688903304563e5a46ec21d04423f62435c0f505621b7c36d886b043a34745bb486b90061b6c36f8d2516ed03d61588b7301ea200c426c21d04523852418caa71f5114162cc861d23290ac628282b10db61b7c1918d2f1f52402c1118b771c4d141615886d90dbe0c8c4e742b1864641b419182b111123462215cdb1085608bca74442b9bde089470342b19a220c8c7d4900b044a14a20d2cd3b1f3d03c62e480b681cb0bec5f7401f803e0ac46829507176d007e2828323003e03c40d2842b01ca34a47cd897d154510ae0d280f1064609cc7d441a581e2007c36c86db0dbe0c8c8248fa71a5a3a8c4e040f1803e1b6c282832301e208740d2901d1a4627044be8e12834b03c4114821d003e1b6436d86df04ee09cc73581a481e3007c36d80f1134634744be40f18a0a0c8c73d401f85ba007c282832301e213e4215886b1062213413a8d931f2920c6144883090d73e341108fbe909b2e841108eaa90630974350c64509861b82215c21d2c0208ac1398dc7206103c600f8505064603c4b008d8304e60a247ca40f18a0a0c8c7d28f89044e03c4215401f803e1414191831f0ee655947d98d3512fa34f200fc505003e071c18f87732aca34d47da907b202a09cc84686db0d421b5c2a78e310086609a2a7c08d10d64c22282c09f042658842d3809d0986141425595eb1a15141619188030426025400d82dd042a141412f82c5013a169cb2d42c5858a153c67f479d845655ec7658f308ee73b3c56e8eae8d43429c132908a8d3308ac71782651c71153e2a7822b1a66099469b454f9a52099469342c5abba0b1468d822d1a290b16132822f1a65054e35d815105f6054c9f341a586461b7c36d86d90d3208a410e81a5234633e4aae41a59d6609cc75c40f5864639ec5b98d1d1c9103c61918d1505ba02dc43683231d9a1b5c35f8cf104ba113a00fcd0505ba03c407a801f177a08dc5c2413d8db6113a00fc0f501e22e6468282dd003e04f40d289db01fa2da40a0823d173e1e747528dcb045602dc2e48ed4834b053c7d5818317362be40a084b328e6057a09ec0f5046e03c46828bb6803f03d400f82c5002a33ec83c81a502790b1600f80f11a0a0b74081879d16d2007c07a80f11732130c67d81410a9d007e16e803d01ea03c45cc801f0282069606c8d8503ba368a0a0c0a716d1007e16e803d01ee03d40788b99029e34140ac874f0fe2007c09e8b69047a2e7c0a08b93034a03c468288dd16d2237c07a84c3106a04245d182c50a9f37cc6808e2b045638e20d2c8dd11be03dc08788351f562e8c5cd8479082e21320a0c0f11a0a03d407b8b9902b21d3c3f8801f05ba00f409e8b69047a2e7c19185c91706037c4188433034904f609e8df303be355209ec1dd03d2354200fc0f501e22e641918d0505ba02dc021886d0162043c00e801f1f56050409e81a519e6609436b844b068e4cc42a785470e7d06965b48b9b047a12cc40e8b9f276a2e2a07ac0f117320c8c68282dd034a1a8443689df01ea029c2158cfb0ee603dc0218159021e1d340c1913d27fe2be23b9c2c32292113a34ccebd04e63b0a161c2c30d323af413590348d3309c41328eba85873e6cabe8ea081eb0c8c4ef82dd10da068c68a8f9b05863a8413a957d1f4e03d48a486d70db612ac00d800d1f4a027c0588f89044e10aa161c32313be068c7cd82dd1a0a0b0c43681411afe07bc3b98a6519e2190c12e864525921a62532c3230346) (ReplayFast.packedGroup 6 0x1adc0a784b9048a0f4469686f3062e028c05287a30f4a1e643a791eb220a0b649a582a90da101feb5a807f1472053c17582b502320c443d187a50f4e1e3c3a7924d260a3b8493f8cc318b22514654407f897201fc51a82eb029e1adc15a8d49062202a43d187a519821e643a79271245e54b462a407f897209ec1759637062e19243d2874f245e03dc91e807f14493bf674a90209df7483c4154ef7815212dc4158eeb0fe203dc3a787cd23d64c14248849321ca0ce422886490cde1b3c63280fd148d2486248838f124212aa13dc0a904f658c277ac2ef09661aecc21922e9ddb1e8c79087a491034aecab883330cce130c44082f3262a218c93187ad146a5c744f34d2385e6348c51c4a079472281c9234ee7893a052cb894d23897219bc18691af0cf24e0c42d874f1a453b2eb948eca9dc71a1417982b530025cac07b80fd257a3162765d1f9062a119422c92d285930b24b424355a57a03dc33384b31d9648bc516874f029e0bac3f8835509be10545204ee185d624324bdccc512b628b24b0c7f11da92556979866b12a9021e4b0808712f501fe661807f1981260620a84df0fe21d3c3e691eb13fa58bc32485b10da25b0496b833924850d161a2845092ab0044a0392f30cb6486449688811302095407e89549dbb46b42ef923a977b2ef44ad8cf914192ef66738bbd18b53b6615a90f09daf0bac7024ed58966488c26e847714453b4e07b8ed18c9248f2765c4b3309101fe15a807e9d9345742e74ec7883e039a762cdd51a0e4becb6a4ec3814e2ed2760c49d24a53afea0b94150cf23af632491e49d771fbc89e90f496b360045ac4eb99a22009a5bac23f16e93aceb11885b0e9e0c3498a91f110b61924691c79b1a45009605e80248e1b0acc98f4355a82a27b44ed8eb3015a08d46a4411d8e1a200408e83550f91348e1718d229d670ad415989da9a47053c35d82ef1a4648ba1cec39d087535a66b48d249d5b36746254d2381ee348a755c5dd1e0d3a96212937a9a0f341c6ea4ea38556425a750c2b315ed162ea838c588a5714ac2c54e9f85565ffa747c9c3139640444e44e6f96ba399cbc64dfd8e9e1e6c6fe4ccd8b6a16cc6664e6baf1a2c62733c245183d0c3e18790ac9c5b12f4715c42526a938960a68d92802b005408f835e9c4722cc2884a078556281a447c337111d38768f696c69c27482ca034e118be603226fed1eb1bf92df615982ab16f9383695086cc9c0f0bac18b4e05856a4ca4a694dfda20a600c9a54df182320ad4179932a9bdf0bcc3bb482d859a5b44a7e4713897258cc97d8d2487a3053c1e845af829e057a154d5cf04af575cbe8407f8972053c35b82eb00fe49cc37987a30f4a1e643a791eb220a0b64a5f93730da2095c2ca808d0b5e20b207dc681023212e4166814f0d6e49cc17590e725261e8c3d287a701f603e412b878f0f321d3c8f587e3249a0aa416c94bf26e61b44983939300a6023432685950e25379e20f84450f7e37862408071255501fe25c974b256a5b3a03ac07f00ea45bc3e24dd983120c9a6e7c861246a20aa577caef10b535666ac94be904319f420c85b10d6212d44104dcd8852175a6e5c6892ac257c221ed63f0879372609b83249b8f053cb714db18286506a6c9c0c1069e1024a264d8d814e37aa6c4c78b004d244e489913683371b4c344892b002e140c0cd800f03321aac2c580810409360e2ac85dd22ae143a6bfc1591ad34ba40734d65a0aa0c848564d558bba115a6a8c5a7280d351635b8d3d89725d2495096b694cf12c435b8a669a774d94bad4d37a5161fbcbad845b08b24aba69ad6c91a67448c6924cf385d61aec6794d2f896652f2696c0a704725ba2679c14f096648046ed984310c6057c3d68cf299e333c4a5e4759829e12cc1768759062e34b40af80dd019e1a42696c74d0e9e44f43f88e8e9a57009c9244d29ae1e4ffa693c07127b134960a796b69a475b8414b4d218022501a68fc6b12ead171e2e085c69a3b08948364d1ba0ea468c1f84d19859e425a685ce472fae4b7a684d6b709265d22680c2b505e611ec18a8d012fe1341e05381589a0b10744584d01890e50e267fc23d014e388a67cc2ab05d652cc939845b08b235a43d14cf381ba0c5a678c2452db12ef635b86f2977720ec97e94ec974b053c35b96fc888f1f1c22347cb8f962e742da8b908f9716dc2d9855f198d1f1e39e83e0891712eca21898516ad11869f1848b0f8d0eb62ee86b1096a16c41c884610f9621241d6407f88fe01d403f4ba3ab9630a2223d539088e59242274ba1aa4e5c0c5ab406d80da0d025cfd5ef17370efc91441e79b563f3c0f390be9733391c8608b97844e40aa5c9caed0e7d2e2eb9a97ec96ff2dfc83d8fb504e642325c2cdf11f3208b47d84b8395da2da25bfcd091f8609b48544b7ba9ae4cec3714b798012477a5bbcdc91aa604bc70c4b6baf72412a593c21f204d2bf682a8a03940640aa576cafd15da345c593904b03923fc2593c1cb1e552bf67e18fa903d207446c28d171f0d2be65b48aed1f863ea40f48d8495db2bb46d181dd1b352bb60f1945c87e340acb459054866b0cd419b83f100992b7604a91a3154f44b43734aa387e24e9404f83f294ef532c0da4a099006169c3734a0588c634447c747938f262c52501c21f1c8d142e2858a03140a087c7224a05a052)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c3d287a70faa1d3c8f587bf1dce056496b892101421b442d5837386e638ac5a94373883e0d3c9c783df019a18041b943ed8976511c2fa43d180fe04cc1aac30d0ca10c26344956106110c46ab88333106904ce03f813306220d541e89327257a03dc77a8cf916550d5699392bd01ee0d54a298bbc86ab2c8c74f8b5a86230c448d8835507a34af407b981686ab4af407b92bb125a3b644e54311962a4aec188413380fe04cc1aa83d084ab1a24690825518b90d561f6875906a90fb61aa892f07da2ef442b894487db5e2c5be91c086ab2c5425983ed06aa2ca45b382ab05e63a7cc048efb01ee1eac5a491ad246a207459f435589660fb41aa976516390d5659582f306aa47d4a898b210c9211dc91d8b1e87db348452485e70bd60ba444789d687a301fc09983d10eb204cc03f83d12d6a5e321e8cb1509662c3415592b9162d09563358470826701fc186818f04aa0acc09943079b9e588a099c1330dd60c1c33783d10966449cc2596dd1116105c91d8a2a87a31bac1f6430782661bac4e1866f1696600437589c3143a48ec1aa89be82671d841e884b3060e04cc8db8d9d01ee4e8c66841338cde05345ac923b026635d451643078cde0c1c18686890f6e19ac9638981002e008409488c30bde501c24d844f01ee46da1e8d1b119ce28ec17884b91b3a0f4487f47618ec246c44e58ef713ea3b623b0c66f061a270c46288c70d1219ac963898084ab01fc186818f04aa0ace337810b1d2a3fbc0a4941f1a91095612a82b3029a046cb4a82f10ec10ace188888105660c4212ac07f04aa219c4ad82a913892ef6c0c8c5a8cd719acbb5427d8cde09f2445cb591116291cad78a2096b3449c75d8ed4969734044e44a1d937a11dc74749f581ee4e8c5a543ed87da05348e082b5220e28ea4e1c9c316b22d6a4ebcb0d05560c543d5923509ba11dc5888c5d0cb619ac7114981a4165aba4bdd765168125d65a59765164117d618685f4821304241a4495584b2191a4a2d34918b524bec0c8c58921b2c946b389c491170bc49784881a24e442c4da8a40856719bc885888121ea470489e82b30fde275cbc2918f08ee2872440d10b096626044fa952d236d219e4ad89c887db04cc51c4311826627da13ed2cb12f5095603f8b1482670ad48e0407f80fe04cc96e83ed067e4af407b8881121209f4ab88339257a03dc433961f07f60bac44582b504aa0c44486897484fb4af4ab8804b0cce219c25f827d2c3d0956ab8961f097e0efc1de82551baa06640ce80a7056a382a440c2391ba90f0e0538d7e84fb220412ad5710cce234c1de86e1223a46ba099c07f119601fc12a83ed097609f493284e5250e10b409983c30cde5844a0a833912a909f64fe97fd04f924369f687a4826712ec9439265061a291c6688cb5029e0464038847f0b160b84099427d948e33b40a78245056a046417583110f461e943d3878f0e9e4934486930524fe319466889451969095603f8bbd09764a1c932830d07da0c0c12a82ef215a24bc33782e084ab12ec272842d07f64994186827d04a92ef65de91392916381a1f6c3ed09764a1c93290eb0d1246c4352801125e6371432d968e87db12ec26a8689226a46c40088a490dfa05c40ba856b07da12aa625c64927a1095625c8a2d1466053c35b80a927a24c1426483910cde5edc3a687a105c2283412a8d3084fb162c13e4c41af4a216cb114bbdaf4a1e94be44bb9848a29661778e62940f042c52c43c397da27f434284cb182a0f0c602495593fa30146068c15054e11fc25b8fca925f12ec5ab870d930a1ab22c5c66f099b50549638d770d5912463a791eb239e4c1213ec4bb09ca10b49439265097209f407b80fd2bde31046258c530672162a13ec4bb09ca10b41fd928724ca0ad42488c9f18823294054889b27a205642db86490ea21d4c3a7878d0fa21e9413e84cd0e1a24ba248c119056a12e4038847f24fe4d0416587410e8612443ea874f02b202a465f4881a6ea1ab22c5c0a900e211fc8f3407f80fe162c440892da57a03dc77a488191021b248d292bd01ee541c484892d048a20d462a488185e64af444080f7056a3b2a2c5c07f19e601fc2c589551d2a238c7598c1a8b17162cbc7976504722ee24b0c4b923e125564aa8ee3140d2556bfe8d2292130bcc776831686ab20ac5de8eeb0fe20ce407b91eb300a114203fc07f264e0d5448492bb096655c419c92bd01ee2ef49178cf90e9e312c3f89773103a3102379c2eb0de65c44c044355921212cc99392bd01ee48bc1aa874f2ee62582484d327183901fe03f890912aa331467c8bee8d9f20ac7758d75177a1fc407b8493067247acb7c86ce998b12cc7f78e9506722ef40a782eb1a5a2f3a5dec0a9250620aa4bdc66f02163fbc74a814500821ab24aac07f121212cc5de866f1dee25ec9d1923b01ee4c9476a490980fe30721e8d52d198901fe03f868912120484770801112aa5e2ca038a49061a0b8425996c502ee3a0c751984f07a241540688efd8c4e42ea4aacee109660bac67c8cf117d12426186819123625b1203fc68900fe2424090978b1dc22df4b598a4905d20c443d1879918361adc9388be692130bac8d88955002201342f7940680ff01fc09096b518361a24770812b0d6e0bac1548c550af624249384ee18cde042c77e8fee9a93010435442a985d6) (ReplayFast.packedGroup 6 0x5fa21cfc5410bc90cd619a839e918f1454505454f844a153a268c22d09a122167928884918b181cade43e387c60902461c1db2f6522f62019436886f10dc1204895805a25fa445c3ab13990a1e143964e874f00bc1d348818a32243a047c047011d219e409824080ff1a4c03f45e78bd6179c2f7804d0a2104b623e812c86a30cc41a84863881e397a42bcd471ff120e633397f2906b0d84b37482f883e22f2416c09b1ad902d60ed80b48bd31a2c2f4446d88da2eba20dc48108351f4e6b186e28f8f14bc9e747238a7a271a389c4091bad1b2e25c889486ab36d4af480d313e50a0e8fd835528a60a0a1aac6cb06aa061458d46cb98820a0e1418c2905060d540c286cb097649bc324872316391b2e12082830e260d540c2828319322c721aac3550d960904bf589fc8e6f46b4147923a8d3b0904166831b0f4a1e9c3a787e31a0e5c2c34e46cb86aa0a0c614435585060d5436586edafd60902365c241059a522cb4e831a86ab0a0c1aa43ed81521cda1d9c5b707650aa61ee861485070aa427783ed05060614b4892650dd90a0e1f682a924ca090460684b713fa120436580f705051b2e154830d0d96499427784bb26fa00343e382e32c4d1b2e1f682a909de5a4493286cb030a1bb658d82410d02367487a811b197a16fc64e46cb87da0aa4277926509760904349830d05c2548c15b86ed13a235743658d9f1c6602a406c8a2b105a3272376d5ef0dda1cf47199681015231223c8d055091f034c6d542a9891e308424782a9030a12ec3c8926f0c922c5c391d7a305da1c8c48d913d019e0cb23c8c18504822c5c64c82c117d11c4e1608bee8caf090425d96a0891f0fb4122814f091e0bb418b83f70f4a1d3c9828c0d201a3052247c2a9030a2c6c1f6c2412f4a20e21efc9852cf10d5612097a3240a58744ff42a9855227e41548c2105520904166871317610aa61aa89fd05520d5612084bb06330b3488f98550f4d0c0ec2a87a730990bc630790be857f47ec155c4bb099e1af441780cb0ba24fd48ae81710e010a0e32b922e84830bc4155828304820d54178824109760afc96d83de85e3090414182eb0606471415582f1030a01fc186848e86075c3407b8ec4857f0aac141824105d60afc12283030ce65c34b0880f70672242418c43038556090425d807f061a43a43978ccf14521e4462342bf80fe0fb2155c24100fe0c3493282eb1cce1f4c18182ab07be06141278f2e85571f4c03f82410506499473382bf0ce65c3491d80f712120aaa3e9c07f04820a0c9328e6709760c343e9978d25b62c623e9c48f092748a4339882f077a5842247d0e9265d0fb667597fd14790d568f796a906aa06141f6431980fe333c6758a450152106415a93b90f4a0c621d7c0f72d360eba15fc07f04820a0c9328e67057e124c48443df80fe399c73542f1891e01fc6ce8b18850701fc61282f1048212ec96d807f05d60f7c4fd428185020a0c8c847b78cea5b2a383c0710812039a178c70700fe0bc46ce8c0a8e0f1edc03f87071cdd1ede03f82451cd50aae120807f148a32cc155847f18c65c8c76b4761a62a1d6690297a2891f01fc2478b46869304341a442bf8482499403f8ceb148a0afc631465f8cbe2e7c67d810e8e6f246c2018c4a8e5f02a420c84b7223e1e943d5874f0fa64cfc0ac43b3897202b41d996e28e470bb4bd289168e0f499412046f3a27a5e8a375c4b90e9e47ac39791cc857f0afc07e911f0f4e49340988071222232ca366c0711afd0fb6120807f07da124e07b970d1eb227ea1f6c241097e13941fd96a9264201fc4fd8c0b1806304c054807127a20564339875117d6493415f813086ab01fc7b482ef05e20534bb8832d0eb61d3c9828c0a8483090424983ed25760d52249c07f0d9a053c2598d75184a302c91e91ad0c92124c60146cd87da0c3408582e1246201fc46c8bea8beb172421881033069124e90d91211039040e1cd91ad068610c40819182891f01fcc0c8c4688e3105c45843ed84820bac03f895d13f50f7e35b814f09720ad418a82ab0f461e943cc874f23d60b5c16c85af221a486a1e8c24526650d5667c807f17d50bd623b8b3c85e301fc58c42ab81fa1bca120c07f183104ce344866b0cde196c1e8407f80fe04cc1558355099a199c324827d24ca0bc41ef82f523c2090417a814d0e6e2e44624823f237909062668667245210b4186858104820324b6f8e8487bf0bc437584cd0cce192491483fb09764a1c13e926507be0fb417989611d422cfc57b8073047e1c8a1f6d26504fa133433382f10dd60f7c25b82ef1d7e2c6a1efc97516910bc623883ed245209f40a683df16ea2fbc17891bc88e30fb4932978b1b3a303a1f6d22904fa2c741efc011280e188ca0743d18d120044b47437389722baa155c13300fe0f4415589b506e6485c1ef84bb288e0fb44988707131d0fb625d94472856317c3838cec87bf0bc40a684bb288e4c9c62f969523790dce4da90f50ec6218c25d94472c460fb4c0c8c6085572c5c25d9447055644ac58d86672856067c0cc8b7f116d0aae1f684bb288e0f7c324896116560aac25c84bb04f6447c49289750f461e943d38493091e1f543a791eb189e1efc0af86cd01ee02842d595ef235a0ce41b98b4087bf12e425d84cf2322584407b8339048a09ec484897516560d0c155897b223e)) (q (ReplayFast.packedGroup 6 0xea428e888b045a1ee406e8b1f019e205c85d808d1d062c748154b218a66582258fc03522a20cf258ec38314a242fc46390c296230d9419e4af39f9e06a40eec1dd212d2bbe01f80592a7a08040414aed83e6569a575c543040247f2538c08d011627348154a6981b642ea522c53127c928ee1ee8ad2945b02ac56443a987520eac85d837f86fe42d250ec1e5212d28364ce807114d1282e8618a511d0527d655e8071135918567fb85910c2927ce0fe81ff1301275e4538ff6939b563474149c787d644ba4e1c6bb080d26feb988ab685d70bac17c8ab693730bac54449b585de2a624c0d7c3217d25fe1228a8892f7571c54c497581822a3a4b0d6eb135d257652d8a5d0ab2294a4adc1a91f9d256656f85dd15a925161118e4692630304557449582a21252497c4b51ced24864908cd0925b24b45408ac90b6e2b82496cd4f1baa16d45664925a12e3f3cc1581e32b5236aa392c7252b41248617d8b488d37009c34d4917851a0a2c2274915814e3562488c07f096e12e463d48d9ac220d0c19c8c6f083e16fa397c72f2a0116fe038847f0f7e49342df47a5a62a0be457742c1a62a0be4160449384523bca0d0c8d9034222dc2aa812b0926029c72380b712221e948d64911825630ec0388dab121300ecb2944938926029c7238b9f016d23662aa81a1025622dc07e8edf092727449d98492917301c476348b78aaa22dc17280e50af522de0d082df05ca0abc00f8f528f4b27449d946ed85ca1afe00f91ee87ef0394172427984665f2a0d0c27917ce541c0d042798342155413c87a52c2e0fda248c491147e16dc51344918b6616d451543e784ca385a13cc1a10aaa0f9c376827923de058c0c5807f10d61e3c333819f16fe249a13cc279016e029c16f8e4684f3499403f8491186230cc11e807f222240346158279185d124637680a705be21ac2678e4719f6124435f825f24411e960a6928b0f4a1d3424396b68e5f4a2c42443e787ce03ea396c72d0b6616d463d472d991a16dc63b43e780fe232c58741a18aaa22dc0d08c1c856f199c1f3864316fd068615b96170341197e0a680c10b461cac39694010e9e1214b5b41a18cbe068419f8a468343283425d81a10c925844a90936f16fd197e15b872f097e47ec00f80a71c8e197c05b472f948a2834523864f03431cbc0d08a40916f307415b9617056e5eac4e548af819a391a456caed14e1219e9828bc88f4b0bf4bb1478f9ae250aa3c6c07f17e11cbe9149265085a28b43888a328ddb1004351d28b2f4511960a185dd28c222bc23287db10be4f0a34ecc830bba22b232bcbf90bba2fd21ccd6cb073116fe9cf8e5a880f101c230c47f0d0a1182200c07f17f90eb620083ac88c317741a78460888b156423e841f0cfa3554222834f1b061efc06983768b5f01fc5fc457b80fe2f7a21bc07f17f50fdebd589b887c712e494b42b780fe2ffa120c1871ec103ee4f8807f886e242403f8911122a0adc120848105d6381407d80f724f6306a18dd1b31a490ade15b8cf3056e155411c83e2858337f442d42b787ee0adc43382bb8fe21d3c2598d24856f0fdc15d82c106360adc120431b814e08e495d807f06361e943a794bf18350bb63fc8091293e0812160c2ed07ee0b0411c830d049e0b7c12082b7207d0b0611c830d05be0b0490180b70927029c72342c1848201fc05382b706361e943a782c1297e3162160c241056e0b02248c0b709823b321fbc4370aa90ec620f86a2858301fc60d82c124e50bb603f8c1c85831e9c3f187a500fe09043279701058211f460042c18972313c24880f7235a302215fc6b12e910aee21b807f13ed0a8e216961e85071c445f24279880e360a0d0c5b31c1a1b2a08dc5c7079d01fe120811b00fe0a0c15f92bb029e58741f1885b0e9e4c145f192bb24ca256208dc279023609140d0814d00fe0a0c15f92bb05da0c5c3d2874f260a2f8a13cc1a10236053403f8283057e4aec17683f7037740345f2411b857e12ec0d0807f05064aec08d93212d4a444462287111899046e1208283057e4aec03f81a103763ab408d8d9d1889046e0b1807f05060afc95d8241061a5aa4b5886791b3a43d408d8c390b7e310a0ddd265201a30f40b68c4c834301fc14182bf257612ec12081a1264206ec249911116420adc39741bba5ba2c920d0c283057e4aec03f82410342124c58f82b70cad068603f8283057e4aec18692dd165622dc45c975d164901fe12096a73032090416084bb00fe1cbc24981a122222c4a0d0c07f04820b0432b86ec80ff12ec03f96a505060afc03f911126424aec25d830d11962d345a28b61096e02a41c884030d7a16bc3a987d1076216ac16f86e680ff09041608283057e4aec25d807f0d3a5aa48068493168a2cec5b084b701521af478885af28b21d343a8874f2dca19243c7878d0fc61e9417582a304f20aec2bd81bb03422bcc11982068d3b0afc465804d05060afc25d830d11b20c0434e8b1c91b34b6c58b46ed89262c4234ec8b32e59124e46582bf8506242412082bf09261204166970d01ee375411d92ff08ca1a7215fc4930dda0a0c18693230506242446c82bf1845124e46c849322720f8a249c283061a4c8c14188d9121227fc15fc493057d243e2ac8b408caf107c32b490984820adc186932e91b3090415b9265016e61646ea45e59aba) (ReplayFast.packedGroup 6 0x145430081db0392077c187ce472c42205a179c0010d9257e40ff914b07a618bc12641e18392077e1df81df21760aa474141df808e50d20b2d0c114ea3f3c112902b045e05920e4cdab0bda42d20b2cd111c8d02260199180806b07dc02c946d2e7658aa001c63b015d000682a80352176072485f81650006077c364808920aa184c1d183cb12f242d40e381f30a2e0d947fb853f0aca201c404876f0f6606f4000833c83930c3c0b2c0031a363f3c82a81c9217e078401a90bb00061b241d1816483933f3c0018d1b20aa1b240ef800305e600d485d83632056022482a837f1fee072430e85430746350c1e5803b216a06a4441876506c213b4b438e8307de4f3428296770d1257d21b1c0352176000c1b1905486ff150c45042f3806a42ec00181df20aa430c30582f31a3600fc29981b5038e07cc7fb836320562bf42cb84f086c7468c04442f3806a430c179830f0c6e42ec82a860b15010c3eaea81de85e700d485d800320aa1b241d18fcf05e642fc0f0816581ba391c1e5816521690bce7e780352176415417980d71d050bce01a90bb20aa430c00181df0d920e8c1798ff70392037472383cb234642d4815888306c21df2179c2f303bd00d600186c9078a391c82a8ef9000600d436483c51406415201ac003061e077c01f86c9078a391c1de90b5006a0f0482a83a306c6430c30f887f217e145c1bf902b011a02bc58f872706c21c3c5768ff7114e3a0c1f593cd087e4b6c94d437f83be0d8c86180030d920f14723837f20a90d8e00186c9078a391c1de90b5006a41541d183632056588477c4363811a1c94057430f80061b241e283bd216a415483a8919061e430c00186c9078a41d472383bd216a00d40ef90550746033c0578e83011a2944815430f80061b241e290751f9e391c1de90b5006a077c82a83a306c642fc0f0860911021dac3b387290f0a033c0578e83011a0c3a1b1c0030d920f1483a8fcf1c8e0ef485a803503be41541d18af30eca1dac3b78729019e02bc741800505e63fdc0e4959885e707ec8a64003a0aa0bcc85d800301130374723400385e642ec86089cd217e145482a860f0006077c36483a301122bb47fb81d50a7e0d8c06b869f1d064e948154089939a0bcc31c90bb20aa430485f860f0006077c8618591073e383c0448ff703aa13c615483a98ff23a0a044d0c321761b240f988cd01110e7e86090c30b220bcc4e686392176415485f860f03be000c36483a30ab6231c40887e907523fdc0ea839f08121c8a1d4c059218600fc1d181f301060d8450542f3a182273485f851520aa183c00181df0d920e8c02b8e47045a0bcc8618aed1fee075429f869f20560dfe5288ef885e7430436481df0006273402b8e4705e6415411690bf0c1e0e8c2c8853d118e20443b787790fd20dfc7fb81d5114e1ffc1cf81bd1d0640ac1ed804f13050dfe01f805d03e6020a179c1df20aa0ea41bf4057a18242fc1d183bf00ae0bcc1b1d1ab1c1d0bce28a90550c1e0e8c5768ff703aa14fc34f91ab2055015e85a90c1217e415469f8d4121862cac7fb8a3b03aa065429e8591065e14543078723118e0da41b18811102a20643b787e909e2202c3c481bd0bc61a0c35c8563048e0bcc02b944927312cae01f90c120aa01740f9808306c2282c51dc8871c1d282e29d8722939b077c001820120aa56d47fb806d03be000c1008a6290ff0e0c4e6406d83a2425a001d055000601b431c90c121761844549469f8b2a52dcbe74003a182415403690bb0c221b247e7822b0a3e0e8c5958ff703921a7c86180d71d064e9481585950b7a204440a87790b52573c001887e8d3f0724115851f2fa6204440a876f0b525664000887e8ab7430c85d86c901133a0cba78a3a80db430482a8fcf04561b241d1806d1c8e00cc2ad8ff7165642fc30781e111021a7c3b585910b2a1ca4861902b015e022410d455b80664154115851f03be1b241d181c910fe1d943b687791032156c5054b2b9a2e077a505c0cf2faa282c815406da18241547e7822b03be1b241d183bf216a2cac85f81e100d92cae7e790c120aa08ac5958ff7039201b2595c05d03f62caa5bec3c515dd077e6d5905503be2bba2f6d7c310665d0c58e41df83be36ac82a804501a650d474141df9b5641543648b7d15de41547e781df07460f141e590bb216a0d9c2f6888296fb36ac82a8aef20aa36ac5be8b9181be42ea5becdab0d920e8c82a90c11f9e08ac01681df10fe1dac3dc83bf16eb0d0485a49198e4e16a4579430fa0563d8448c830f048d2d6e8c5936e8d9329d405b8e4701562a3201bc6c903fe21c4c108589036a452c1b082630d2619a402490b5218a00dc76f4b59816e2d2e06d8e46940756345014b23816e2bbe06c8e4695d73fdc4ebc1d9212d07be0f7909683af075c84b49cd8c462baa439d5a1000643723bed4dd0eca1dbc3bc87ff23323fdc74181fb2c5518568d590c28bdb034c4e683f08a7707ac84b4439a0aa00ec8609587216a14749b6902b08720d841c18b23217e3a0c307890100a21df47fb880b0aca14ec439443980764db481590552182110421c83db15de3a0c30a8901217e18cc3be85ed0e1e21cc4eb46158bfe0804595862300ba18548614b2b80765742592c4f303852c8e022953e8fd714fc2b287eb2f9d2c76300959e902f033474143a986c2))) (q (q (ReplayFast.packedGroup 6 0x408a1b1d025044a3f1a19ec0631ce50a7e2d293ea851303547394285936601c4561413f827e11d20d8c97f1525069e32d86a681135af4544405f8112017a0b2c4c11309022e68181b1036a19b4356408981be036472040298052369c06b8d6080c725d45264035818a00d4031406786fa48a202fcd5701ba36ba01bc591055100d602f80c48067456cb84402f8a4a00e419e97430fd900b628f8769108500a606f80d31cfd000e2a085cd2b5500060008035000618842cc8029164214cc6d585cf005e42fc01681c703b606d47fb80092b4900b6000800300522c846d586c9005a391c1b186c90746000401a800300522c846d586210a6616642e7802f217e022c0e78ff6805f150c01b402d964236ac1d183cb2bf225e485a90bf03e227cc28b802f10663fdc84b87b90f76014c29f8560805300d400089251f9e000c01a80010d920e8c0148dab005a40ac0338e470066088c04487270b5243740d48519216a42fc1018381106d019ead48ff71f9e1fe47418067217e14fc1ee97ad2281019e310894a80ab1b54a6d4029800200a47fb8055217603541cf8e8280ab3f3c00186c907460ef41e290b51c8e1494016902b04460224a77958e805b200c00140299f9e00b4034803500060004364854d0c320e5c0148067038607e485f9097101e40ac02a82231c8e0f743dc876b0356148c1388265218a3b7c14490828053000c01a86c9078a48fc72383831d05000e0b286c9000200d48608003217e013c0148dab03fa069c8a583d2834f07f4313824c815f165411391788053000c85f81a71fee1b2400080352182013c7238817000200d436490c1000642fc0278e4700520e8c9d2902b015e1c9c38787c0834f1b2400080352182000c85f804f1c8e05940f89189102d013e02781ef1b5656a4575404f809e3f3c8d5902b0a2a069c6d595a903fa3fdc8a590b5049a17fc31390bb06ca01441d441a7809e3f3c1d1808b1fee0a1485d81a7212d0a161d183bf039f1bc485a41a780a6230c1b68809101a1ecc390883300ee0a7c85a8edf21060a149b7408b83e2462474180d51dfa0932027d1ab205616541d18225009e36acad48ff7039e56a47fb853f235640ac11285950a2a45e4741805928da0fac85d860d0b7a20542d4880b034e3e0c2b1404f8a2a0e8c44a876b0eda1ee440c88330b7a42d430683bf2175000e860803500021b243128543009e3fdc1f78e4701160fe443884f1006a071c296843f2056089c04686c9074600a400143f981160004492803481171b240008035009e3fdc1f78e470a861894860808b1f9e14b40ff8871087e40ac1fc84f19b5621fc1c083d287f31b241d1802907f21c9c057443f8b4a29da057c08d044e02ba1fcc361229e222c06d90b506fa42ea045c6c9000200d40278ff707de391c2a1862521820e8c117803326121dac3948089015e40ac045912f1d060fac44843efa18257e449295f91f9e46ac81582250a8618941cf8e8309da1d9442181a91b5642d410183810a550e7e84b81959ec2108c075c2a12159013e01a800103f2572201ac0010d920e8c861804f006a2c846d580eb217e06547fb81db05e6391c37890b506c70ef453442f38a7a36ac1d183c5079642ec85a97c30c0e145c3fa8832832b00040278035164236ac0f889791c8e036c1cf90ba81d700040278035164236ac29990c30d920e8cafc81ff1c8e06d48a58a710052012485a8edf05e640ac0ca8ff700a603ac3b881d72b5503ae0cb832f0f661c2c8b980eb218a451c8414195806a013c00095f91c8e465c1b18e82806b013c86186c91f9e29d40ca90bf006a3fdc1f78e832b1a40ac1118e47078a0f2c1ee90bb216a1ee43038365101a1fb21f7cfcf032a42fc01a8ff7039e013c86186c9074656743b887b307ba391c06890bb077a2dd21eec51907460f141e590bb216a00e45884035a186065485f853d1f9e146453a804f00021b241d183dd2056088c72383c5079642ec85a860700720d9419e87b10f721fa440688c50aca3a0c01a81e687bb065485f8fcf009e430c000958d1d06468c04f8e47070607dcadc855107f20e7c85d83dd143a29b21cfc62d04990e0e0668daa832b29d47e7804f2186000436483a30c5606547fb82f32056088c72383c5079642ec85a837f129636aa1bfc5250072073402983672f5e5662179c001009e563474182f31c8e0d8e3158d43019a03446d590bb1ec2080c1c186f7010a59a409f854525e90bce8d1804e832b465c741880f2056088c72383c52176035468b8daa80ab1b241d188950ed61ca43dc8089106642d41e58e46809f430c00086c9218229d417983632056089c1128e471f9e0114afc967503fa554cb0490bf229613cc289804f2b722baa027d0b5065e430486190bf218a0e8c1bf8ff7032a013c02a80831d065ceca36437f9dd24d421b1d0c107460d8c0fe95d52c120f648a590bf09ea144c29b8ff7216a4634862832f1d0601544eb8195832a180429e85912b321c543b887fd0fca192c2dc4363a1823f3c11788871c8d077e02a8591074656643b88363216a077c1df860321750d8e3d9834085e729d486190c100021b241d18dab02ca0bcc81582271c8e57e485f85150c020d8c0f781c886c757e485f914b077e07c485d8ff706da02d2179cdab2182164400086c907460f647fb82f3217e) (ReplayFast.packedGroup 6 0x2da2047c02d218200140a081f903ee42fc6d586012186148472380cd02c23a0a036c00100fe2e9a020cfcf01d60012016c005011e010401681f103e6017682a8dab06560c941b18e8300da2bba016c041038e023c860902b0b2a000403f80051f9e089428f805120aa05dc861805d000240ac0e390c1044a16540fd832b064a36ac1b1802d1d0602a40368e4682ef091c3c387830b521de4439405d841a01749bb4051838e00040fb8dab005a0e8c9124041a056000403f90c1000a010482a8e0f00a24624741890102ee1de485f87830a76091a028c041218240ac82a8e0f00a216540cb800100fe34fc8618177217e145429e8195172a236c2dd82470f0e1e0c3c2880b10021fa43fe85650d6644040a797d508ee5f920cac53b20a905deaed800480a3010470781412056001482a90c10b2a452c85a851d00a2462474189010e121dfc72388191d3216f2028d14b216a43043198d030e12391a027c2271c8e013c5bc4041800a430481581410b2a452ca2f8051008242d485f8dab1c8e5e4428e822707561ed20a0d02b1f9e4304112800516d203ae84b81e303ca03aa047c00100fe00140a0808f03e20e0a0a0c00100fe092c1c140eba17e56d46d540b981aa42ea047d0c12056000403f848f1f9d01b603081772cc9015e0bb968c805300a41448d9080a307c4b0484f32b710106a4f8cf500262c9201bc1f92b6600ce0049410800b01b40e3800121823fdc03f803700a2415400280411c8e08b401990bf0c1e1584741882d07dd00ce86090551c8e08b4000807f038e033c741809b00ae08046d580330436430a02bd0c120aa391c116800100fe3f3c98493a50ece430c3c28605048d01067fb804109e2081a020d055218201043028614808341540e380411d0613c47e781a9105a36aa002c05120aa000403f90c100da071c8158e0f0b2a001472395830a9e1de47e780d90f0636ac123820105e100160288e0f20aa000403f8ff7218201b40e38005217e183c0e68561075236aa002c0511c1e40ac82a8ff7218201b400286112176023c85a805705da3a0a02bce0f2056071c1b184ed1b561d94100895a800b1654000807f038e091c02087870f061e1474185a90e1e1de43fe87f9012208446d58005108606f47e784eb008a0e8c05c4051806e43040368057217e014481580eb0c02556486140eb838e02bc7238249074e2ec2057c515235602dc89890c30746011c01d81c880a33fdc29f8249038e0144300860d218642ec84b85211c8e02bc741983925360bfc07540518a2a09240e38bb1044a089c7e78e4703fa011419d943500a23a0a02bc06d1fee43040e381ff04063f3c6d59097028240ac02b830e828305040ca8e8280af43048d580b7218658840ef8e82806f3fdc0f09055006e391c0678e83212e3d8446a80ea806f00dc85f90c103c241543078ff700da071c2d085b900ae18e485d854109e2430482a860f0a2a14fc8158e0f0b2a1a7c20887ea8b7300dc0f0820700d9168601b81e1041601b20e6d0c120aa183c000807f1c1e07320f0c1e11c8e000403f8563814e2e9a0f0c037000201fc860806d03c207f401d91311f9e40ac247c225174d078685f85151fee071c0f08045286a3a0c19d848f0c02430c290c04f016d123e29f80510aca40ac40391ab0ede5674861433b9b565f0c1b6833b217507866d590bf1fee071c7e781e10c02183486190bb2356013c290902b02823a0a0f0c515038e02dc1d1804f218616440f0436381a6415201bc00100fe430401b905506c6391c1168ba687df03646d54363806e0d8c278800100fe0e0e7078ba686c7430482a800100fe3f3c1158ba6835308ac000807f0066430c06f90bb0c460e0a020c1c700823f3c100848e8083000403f822b0a3e091c3c387850b521c3c3fe958f0352566c6d590b509d60e8c0204037800201fc860806d03fe3f3c01b8e47045e2e9a01bc0370bfe093a0a0c22506c500de0508ff700da080c6d580530466000403f80371d0605042a080b709660fbc80c8c69081a5cec64041418122080c6d581ff000201fc86081c70c5e2e9ca1a93b32c42011c0a0403780da3fdc86081c703ae18bc31290bb006e430a28bce81044239c2278c095293d0a26144904e874f029c54943838a86271a1b1c4ed0eca210a0ebc5af1525050627883630706145c1b383a72b0a01da036c1411fee01b485f905503aa075c2b181d516d1158e82a90c11c1e08b421cce4728ce33d2036c14100da3fda019c6050065015e02b84388ac3456c45341d7a18241547e7822b16d101b603690c120aa2da4116822b1c8e340c7e7406d80da41520e6d15b0f8105060e681d71c8e050400041d79fee075c6d5982b0ac214b4b04456193ae42fa23ac09f0bf646a49d284748ab7126c8b6454589364f5a2a0cc8900fe2b6a0e6c24d0a823fdc8d590c32182025405b949f01620e8c7e780470076147c85a8dab039a072485f862f06fe42ea2a0c5411fee452c85a95f9217e430405b949f0746013c37886311b5610c4bec4541a18240ac7e7822512ad14ae5fb852380fe2a4228cc5a10bed145e75a8ea7044a3b6a278d017212608947db44758a960fca21fcb8700e2274a1c1c38321650fe61fc90b106da36921fcc36506ce36a21b1c36321710f762d386fc873f169c3804397adbe2c6a1c1cfc5044a)) (q (ReplayFast.packedGroup 6 0x26c46f38ad687fb4c5463e43f990a61ccc07343ef8d760b62093c07f15c6049c54042b5adae0ad4c2041fb857a07ea1f5c0f71d190f7e03f818514c25a9c52743d9881e474a1d8c07f150d0eae0538d688103250403f88a280b74964042808127e6016c1ef43a9a7422cfa15fc6cb121e5cf20efc14f07520afc428882710a61d5436581df169d0ea6584846517a10d2604284cf0f6e0d24040805b2cf24fcc146828b23210e0e0a8830486ff0af450a4363ac220ce426b81a10e6e0d8c64a8c712696107c1a643638ec22364a71434d8b7e1d4219dd72302b1081e14084b904f621e443b8a11040e1adc34087b70ab211f420f83c90c9258448c88647067203dc9a587510f7e0dbc1a6834f142617cc752430f8d965aecb9e42f3a7422c5a0faca4103ea2712178c14f1a890bb65718a5b274226b2144caa9058e26ca123c9610ab20b1c54e421b95d24e8452f420d8cae2ffa102c2052c2107ee25c827b03f619249b9884b109e1564c2a820794221cdc50741fb897209ec8c880f726961d441d881fb2a490816106820506fa152489d41fbb0aa1d449a541f5922a27a20f9c0711679050e0a193e683df042c9b541ed8e6e2a2a0f1d5011595078603f97f11341077e2ee840f0c2d07762d8892e83a713f427f86c683a319f4b0e885d0fc649b454541cf80fe26d20e6c07f1519072694e8c0e82e701fc94e8ae282df2acc3b08c9082c3591497e883a824f08e499940eb80fe2a62063c0d701ba353205cc0db1b7101de03f8a9480e701fc54b406f80fe2682030c0271af101760378073143d015e5c489d880a701fc531404180fe2a2a002c057000200b41284001805a36ac000807f000a0104741805300ba42ec63480db071a391c1e5954080bb0014016800100fe42542b18e4680a736ac02b80411d0600b402990bb01b63d847238191031e05cc04893b30289014e0ff8fcf1b56010474191971fee0014ac6902b212a391c47a90c307d6014a016cdab000a00b402e80b90c4218b4124862b218642ec85f80c716d203acac6806120563f3c111807681d7035474140c780ba001405c862b217e07bc6d540b980ba093402e802d1b56000400281c703f207c485f8fcf0172563481581612186031c2cb8e4714e2029c7e6889480bb0174016cdab000a3fdc016816f0c4218b4124862b218642ec85f80d51d065634815812701d6391a0b7c02d1fee36ac002905503a605bc85f81c92186036403b41c99b5600b482a80050c3e2e420b7c0050c522e4203bc0771c8d049e0ed8001000a29c447a816f1f9e02b48a581ce805b015c016824c81d700144bc9435016e3f3c02383a306fe42d205ccdab1d06010602080b880a7150c30c4041800a4254457402d9fee36ac0008005038e00b402b958d2056014c85f80412186031c7238a71014e05ba063c00500ef0bcc05b40419b5600b402b8053217e00147fb8077217601041d180050de242d41e58b4a80ef60e494d83eb2f8e4b9430c4053800a563481581c71fee014c0ff90971f9e031c86195ab11ea1dd47238721012202dc9d983cb078a3b7c85a90bb06ce01da063c527024e07b42a18505098a5f1c35e8619254e0ff49a240579b56015c85d80df20a9015e6d59055000a2df4591402d9b563a0c01680b8808342ec5ac8daa805b00b40638ff71b56001402090bf01d6073402b85d281d736ac7fb80c7005a010485f8005039a049c299820880833a0c002852701d601041e288ae81d7149c09385432e7e1862016ce831b5602e4002802d1d063fdc6d581c9217e03ac02081cd87460ef40e740eb9b56001407588ae839300142c281c9115d031e3c88e8280c307c48b1855109fa14cc0da800b231201840e685cf0baa18b49bd80c6839b07c4aa58533036a012493d414187f205020dec4f3037907261e28440837b13f42ea40cf819e355a0d4d1cb0d59065e645807f15bd055e67d8156832b0a4c90e417789a61becaaf4141a16e369c1b590ae81d70f149fb853127e9033e6c582231b0102ee7018e431aae1bc471f408f8176023c06740bb817636f2067ce7301a2413a05dce1b01ae3902057c5270b0222d2047c0dd019e39fa041c5810afe020a036c1d103aa424202fc05f1b22386c06d904e80af10f40208499094a02ea028c6590fa501062e8859d087900dea0690fb016d00b62978804800b0014016803707b2415402081f31b5601448d58aee80a300dc0028041005a0f6482a81f31b56014419580570649014601b8005008207d485f90c1005a0f6431990550c1e16bc0004041806e00b400283d920aa233474180cf087100de0169559006e00140168fcf21824154115804100a2430c302806d0c662ec2036d05503f60cac1928dab00af034c02b8e8280a33f3c860803720aa08ac03640419f9e430401b905504562da47e781dd20a900de7e78037005a01048d58e47000a07dc6d593a5102d010600281f9217e071c01690c121861644300808f00a100de0168fcf2182010401b90bf16d2023e057804e806f0014860803716d2013e1178e46805b4304002802d011e013c82a860f217e07d4aed404f811e00b481590c1000a07c407590c30a9a56a46d595db038642fc02781ef16d103ae0f886012bb642fa047c02d205643040028fcf044a023c82a860f217e03ac0fd8dab06c645f474140eb83ba) (q (ReplayFast.packedGroup 6 0x2d4208bc117040e2c2c3588406822f2d9c6ea85dd0d0a1aec17c8e61022d04c6038847f023204c40a6866f24ee194c91684b919ad04c65af84b9029e54b49164117814e074207ec4bd226a007c191818709ca4034932911101fa0fec08b81150262077c65193491949077e0a680c128c244fc2d14131978e4d245da411795fe081c59f40fd967632b465780fd05fa12e493b90fe81fb2cec6568ca1029a03049c5875b0cde1d3c41f8c3c817f12f4003913500ea0c7c9329111201a0134191819b003e061c05f80fd022e04c45508ad914ae0abc17e909c8263270c5308ae923e62aa208bcad314b62a94089c2af1bd103f6888900d097a44d40c3801f017e03f456c945314ad03f623f811900e20d3c9d1866f2c2203dc35683391cb6154c9738374817f2b0455d8ac314a61ac406091fe80eb001c03a93270d1246bc170407585be12f427283fb201a49948888dd500ea02fc03f8a0f1426285450d85dd069e0be435d86850dea216c42f874f0fb65c7c69240bf934a26ac4d989ad05d609147554075817e001c6ea8669097a13941fd900d24ca444403a80fd00fe375425e84e507f6444411e80a7022631c41f586cc8227444425e84e507f63754053900d02261a1403f8c670bba1aec17c86f510b61d3ca968158822701c408940fd80fe12f427283fb201a49948888c8f18d6320423f8071022e0464342848326ba119a03ac2eb01fa04c4122807482630bac55b89bf155e2aac265834f08fe1aec08c86850dea217442f87c90fb654ca03ac0750eee2b0a03acdef00e903f65588abd15c627d411c847f1be102fe8069265017e03ec4d289ab136226cc4d682450bba1ac452c40bf800e02fc07e84b9022e01fc9d1866f01ee0d8a08bc07f097a13941fd900d24ca44446358c81274619bc23f807101ee46bc35686790aa60464233848d245903f603f84bd09ca0fec8069265222232346428c9518de17741a7847f00e24e8c33780f7235e1ab446c86790aa604643ec953308cd02fe0039265097a44448068a9701fa4e8c07b84e507f602fc55b828505d60ad207ecab130022b8a05fc6b100ea5fc42308aae80eb2aac05f8aba800f403403a8117000e47ec00f8323245210cc4fe89f909ae081c2aa407580ea001c098811727ba47ec00f8c25097248a421983fb2222053c07e81150de65de207ecb5d03e603f45844075800e045c03a81df23f6007c1919229086630441038bac83bf01d40038131022e12e48fd801f064648a421993dd2222077c1038afb029a04543799460840f029c11e85b31c4e370c29441df962e053408a817328c20c6c5e14075800e47ec00f8c15000e47ec18f801f064648a421983fb090204c49ee8117009a12f488884cf03be004428686ff0e021a3c34685d9057a466c07b89d11aba5f04255838f07321d2cb209659167e2d7c57b811900e9077e8fd801f064648a421991110692077c6ea80f7014e2e7c8c88b77051a596411b823d1739077e6ea80a702b21d343a88753227a1efc39881df081e37842d180c1167d077e4b58b5e8263001c35f8131022e001c0ef8cdd19b647ec0c386a3169d077e0988117000e4444914843323f6061c103814f03be2d945ee86cb236659420efc1df0d462d72103ccb116c633a4677814d022a218a0e8c23d0e0d04c608b800709ae04c416e88b68263045c098800709ae22dc8fd8323030e48a421983fb22220d240e88207194a33645a982bf17a5081e10380711b36211c5a6823d16050afe2ac830e840f211c59c41d199be4e845a84131800e4444932813102e610248fd818703a2379c6f08b670f7a1efc3a78825057e2c2a0e8d1fb030e0bcc5b04131a4ca44448fd8187026247ec0c381d109322d045e3814d1a8907461d48cb4826332b465788471675045e4d08a95000e1afc93280070262045c8888a8f27ba10240b98a5f14b625746f087bf104a5cf45254173869e10242648481022a03046f48713271a1a5472e4117800e4994098911108225eac08b82ed0ab2379c3898a6082634444545411794ae211c56c4007a01a074407d81d100fe001c5fd411380fe044a003c1d100fe49940b98117000e10e45fa400780fe32041bf84c908120d3c3408006822f074403f911117e1044eb868ba701ee08f41e140fd847a0eaa003c07f1292251c03884810746053c1038c3101fa4c6c0989341014602943a0874709061f7c2c78113022e0ddc1b880070aae46d2103c07f2e1a2e9c07b80a7026248ac19d41d1a4ca44440e88aaf155626945598439156107464d0926500ee444491481d107f612f416696a103ad074625e8abd06322afa0b9d00d05c249940e881731512106c50a8a17040e286220dc1d117f6074493282e11512111425291a719020dfc264834f2f4634e420d44a5897a44440fd8c6a888b44446468c8518de10e620f8de10f8a1c6ca7e41d180ee01fc4d084bd060505ce806817317fe49940b9911103a22fec35b91110872129450a8a0f088a284a252cbf9094a379c5fa44a598ce12663ac850e891f53f46354439955626945578de71561074650c8c91191a32146f38c6e82e74034932807f2222104491483fb08721ac42478173059a4a644d6417380fe07440b9448f80fe065c4ac8bb8887301fc56189b315ce2b645718de1059a1f143d6911e88232b845728ae91582) (ReplayFast.packedGroup 6 0x17740a893f8828712ecb52407582da13bc0038ac900ea37340a18ac480eb04442778007159205ac52a8323063e050c562911906ae10a4abf82fb00e9050e003816b028629520b7c6b7029e1e820b5d7ab02210566337815902d50446088816d89ae05a445b416b8cde05aa0b4c0c10cde05a40b5c00709761c3495b416981820566914961106fa1ab2093c4bf099e392c82e822d043e43246f6902e822304440938ab68223049c44e80c105c61e3c060810d05c6044409391ef03162ac444e889f2c3e0fec25f8007099e0bac05b8dd50d0a02ac11e85b51046392c72a861b02e2242c8ae85530351049e088810d000e02dc6ea80ab04723c5a088c0c105c6199c266410d800e2a32065d659040903160398ab48183135c06288b7021a031406091fb063e007c1918187245212ecb0b8007122e053c05b81110de6049c0658711097209ec1d98bd9085a2f42065c0cb1611049e6678a2927ce2d1a088c4bb16c633bc7618dd505f60442086c0c509ae22dc06280c123f6061cb0b8007016e043409380a90257001c0954127816e049c095ce3b02b2246a093c0a72bda278c9d08bce821b001c06091fb016e12ec48b80c5063e007c19181871baa029c08889211baa001c05b8e3b1bfe389c0ac821d16e604344348e14822325446a5970328ed031606091fb003e061c9149617000e031457289af15ce2b2c52e86b1096a04440a8875b060a47ac56a842d03c62b7a062c0c123f6007c0c39617000e03140958127096a12ec914816902d605b42168ba105da122c2d890d3048e429a0b6c16d13665aac4d5416d896a211c35b8151060a2b620b5ca4f1336298416384810cfa4a8a0b4c43508520bb40b4816b1042211c4d5416b896a0a2456c8d39092905a652b882114c104c64cf8a4b14fa05cc53c4127818247ec00f81872c2e001c093412ba3f6007c0c396170255031606091fb003e0c8c0c392292c2e001c05b8127025604c406e8435085a001c71d8e2702b23964147965f2fd200240058d5b018a54ea0acd2290c921a5cb0891911d2e394a098c0ab133e2a144238a4a8257086c4d8412793522b3c566884714a904460c393e714b9043605b8dd50156396206ec5d3125a3952060c0c117f601dc060c0c109ae03740868ab702224aec45b4111956e001c63e8c95245247ec0c28b370e22321c21681b7191d043606e80c105c64aec8f784bf0cfa135c0d08a9b0f5e4abc414845b126259b4b5282a31556156455840dd81d603048fd80dd25760f7c08682a307a2049a086c67d00fe5a9c09540dd818247ec0c2800701ba0b8408597e9028a347c0889367017d037633e91fb030a12ec9148007086a10a408680dd096a0b841778ebd24dd037603f80dd017d04ae9f48aa0824f4b7403f812714b5043603f8a55159205ac56240c18256030464986bb142e001c63c8ab3029e4c143a6813118da04340b78c9282632acc25b922907f610d4214869d032d030609580c113e1043691483fb05be2e9c053970d0ce603dcb08815906720d32060c007016e04ac5d382df0262030405592292e1a19cc08696111cb238ec9ba94a4826304ac0608131156e325425b827b191e48a41f69346826319f4060812b02622ff435b922909760fec0b4819b00e207240b68ab0839312d424085592a020f2442987490f8604b20cdc4b5155609ec635416987f612ec35b842d02d201c4544816d8152246c37587bd0e8604b20b4caab07da319a098cbfd245210d42148131036e2084557413195620fb464040c1818204ae03b806f000e0b340e48dd5015638d2065c5b712ce226a060c00717e501360658b56800f04c403f80071bc640345fa81df03a204c403f8007201a013425e84e507f6378c095816d0d12066c0a693fb0e9a07cc6c9801104c6503c483892b0d5e197c060814d099e1b4c90582e90a8e1f5c0b481110f361d7ca7b82d705b21f6c2ed938f090a0e4c0af815d0422029412b41f3826244440038de30f1905b6098807f02da001c6f18bfa83bf0744098807f02da001c80684bd24ca4b6c6f191111916077ca23801083bf01fc6458b3118d632043448e2483a304c403f84bd000e403496d8de303a22cbca298c8683a3001c6f184bd24ca13941fd813103ae01fc0e8865f174d07460038de3097a4b6c0b6813100fe49940eb81d111761e3ca2382e083a3324c6d88b3282db04c40cd807f097a001c27283fb201a49946f19111174e05b403f865f17e905b6635816d1901066e098807f000e12f496d8de3161d04c609880071bc62a22098c4bd000e403493292db1baa2934098824512ea42aa098cad304725a8a06ecad702d6037208bcae500fe324207ecad700fe321206ecc8d00fe2b8205fcb3500fe297a03ace4b218e037482e4007897a4444003926509ca403489a8075030e0c8c00f831f017e01340cd83fb01fa045c09883fb03a212e40ef8a3313da030469292e90b45077e0a6820708ca27920e8ca471b6228c2098c9c9040e26da08bc3fb009a066c07e81f5147d03f64cd89b31356269c4d689b10bba1ac4060974108ae11944248679091246e435340bf897a001c89a8075063e4994888900d009a0c8c0cd84d7017e068407e807108fe12f489a801f0646061c27283fb201a49940988117022a19bcb0892770d5a0ce472d855306f1045e08b8b03040e))))) (q (q (q (ReplayFast.packedGroup 6 0x47ac9a5939726e50436096882e81971cdc0038bd7234e2f0202dc00700b6043407780cb024f001c60d410d80b6001c51f8ce301fb029c0a784b32922057a077ce7d1471032e21088b080b7016c2d584b90d6e5bec6924065800e306202dc4b9000e016c0328a351a6a28f2032c03d00b60c7c1918065000e032c67088b1083a1cdc65540cb814212e406580dd9ee65b22065c737000e329c05fcd250ea24934a7e40759c76412c11690a680cb307c15e81130a01016e19180dc809b5e04911403d800e00f40268007007a02dc6c68bcd17922f2cb64842126861fc47b886490e9e11049a580f708a20df4b6d403d807a2ed2026c00711c601346608cc71a6a2f2a026cbab0646174c05b85b319fd00f66618e7d1991001e05f8075000e04340ac8007817e1afc05f961700ea02fc9ee804d000e133c91491fb09760c7c02d80110dfe1c04237868d2336274401e83e92f8212aa01ec9d108760e8425580ef2a3e00f422483890ced016e05f91fb024e48a41918429009a12ec0038917099e016c07e8065016e04c40269229017e47ec19184bb000e245c06585d305020c7c7188dd50b1a352c14e8e371c7237cc6c787ca824f03f40038065017e01348fd832300ea4f74093814f260a066c3a68b5d117a3352093c007016e03f4093804d017e01d49ee8065015204ac0c24127824e03f2098c0ad1ba9049e00380bf009a47ec191819a81fb001c05f80b7009a174c25d891723f60c8c914807527ba133c09380fd0852016c065858d0262331c5e68c9b171e61bc666855d1ca104c602680070abe04e45138131145504e60038065016e013409c8bcb171a029c1678e368273001c03280bf016e47ec1918dd5014e08f471041318976245c05f91fb064648a40268065040e2be2093c5d316922d1458080dd8b66037207ec04d000e02fc2e991fb064648a41fd8065024e03f451389e309220372093ccc71976197c5e640fd89764a2205fc2df00ea46c40328437017e058c25d80fd257613a207ec04d00ca03f420081b703ad03f603291fb017e058c0c584bb000e49bc324807f114a31ea05fc04d00ca01fc00380fd16622cb425b8651257602fa07ed1fb009a01d400382ab000e12ec503804d00ca01fc488812701fa09ec50a813101525a94a5f922b091d04c691483fb009a019403f8c8101524f44a5f828f0ea657bc3e88f0281fb12ec03f8a19029e4c143a88753249a1f44a7e813518de03dcb5295ef1e0603f2093c0070976281c026806500fe31dc50881fb18f502fe13d80be822346cc196404d9baa044435f804d05c9044616f804d809a0b740888074809b01d4003804d05c50446003922923f612ec48b80b706460c7c088410d94920c7c8fd406580ca1bb403282de81bb08f4836406580ca47ea060c23b03ad01960328dd505ba03040b18007016e03741278301127a049a06ec065000e02dc060816305ba587c6ea80752d220c0449e80c912ea1f9c6df95590c4e187cabc8e7480cb01d48d880dd000e01942e980b7063e0c8c0c4810d00ea133c91484bb122e016c065858d037e22642158113aab20e7a032c075236203040b1818b021a01d400381130976042c9378fed26fa0194331800f0be60c04aa2411381ba03040b1810d000e10ec64b80c912ea3a1a086c1130286043400380dd064604c425a892d0ba602dc18f8189018212ec48b8281211614a48648b7305aa0b4c53e8305133d04c60cd8ae08227050c06e80c112ea06c40b180c9049e39e206ec0752362030403a969102c613bc00380dd03120c8c18f80b72452138c48b811102622a0a088c1110e020e7c4b486c50baa10aa088c61f2ab210aa06ec0c100ea5a444ba816301920c0449e8e84818b2b9456b8ac102e626c2060d1fb01820b7406292bb0315031603a80070556013635e93210ce60132060c10d00ea001c06080c5022202dc52580ab01ba5a440b08a56822301d49ee8a88818b0c3417140c194be01d49ee80c480eb05b454c816d23f605ac0888007031206a4060899b1352077c08880c1031201d44d3816b1336001c4d481132d5226aa089d4510fba1d8ca0d40c18352044c06081dd10924a2c0b58a4c81830304088800702d6295418f801f0ba624b40e441138182044418f818900ea05ac0038abd14b627d408a8169154a17940a840c18352044418f818900ea001c0608113022a05a409c92290bca10b455d8aa100e2054617d947502a636843ae82671e3504e625a86b10705044e0b581690f2e293a060c07502d6001c55c8a5501822a7c914842d02262b12060c0070182044403a8ab908fe05ac52a831f064602dc53d82fb02a251d43ad875d0f3649341f7820f12a20a34a0a813914d506a6088801f152d01d60b691fb03a206a403a84ef02d604440c4899b03bf1cbc4d641d180ea04440039617135106a603a91fb0222062400f89b0833702dc2e9965d1ba901d60b68074830b335c3888b5e80eb066c2eb83fb1b9a47bc03a84ef02d6061435881a903ba212489e8f1f27ce295a0d4c16b09de01d40cd91ef1b9a175c1fd9135095a061435881a8830b297c5708ad7022a06120e4c2fb2191066e0a1819b0d6201d425a816b039207741d688492516295a0e4c4ef02d606a652d838315a5066e088801f00ea13bc0b58a5f15c204540cd814315ad066e20c81858722) (ReplayFast.packedGroup 6 0x3e820e8c4b103a2077498a885b0e9e21042588bd91a4a2b7a0eecbdb15c6037467541d18d6e12c40e882f90d0a4c5442d886123d648d4bbe81dd08f22dba0eecd2f1505074635b81d108f224cc0a389ed02722f3a0e8cae701322f720b1c4790d6e04740bd4073991e579c5584065807a019423d96c70fde1fc490291eb262a5df46114065807a11ecb6387ef240a380201ec06502c600f2032c06504fa01ca0b5c07f2ff226b2039c03d00fe2a5cbfc806e80cb00f403f8073152900f60b5806504fa00f20e4c28f051a052477f8f531a2e072c78941a9800e063c159419b88ee34ea01ec03d02d505ee2588e1c82e755646a8416ba36205aa0b6c0bd0af905ae0398bfa807b46c401e4169817a482a0b1c0070a4501ce0b1800700e6148a0b1c0070d2601945fb807382d2058c03941698d2601945fe8163ad921fec3d6984d0d260194544869300ca5b243f893430c9211e43a7934b01ee48f449a8bf282c30cc4221816e82b31adc9ff82f71c9a1d6c1078d2a82a708e4c0341518962009c052412dad921fc43e684b10b6e02ac20b94290149019601e8065176a04b453a4139823a475a096c12d027223f447c9813161104e6096800702a604e423c81510d6e24d48eb811d1601054e096800702721adc25c9343014a399424e84c10626239209cc8f111e6604c582412d976648540a68007114a4ffc324875b0e9e49bc2608866824f04745e44065807a01940938993132a04b4c098b62825b01940938ae5000e04e46724127824e019454b412780ca00f4093812d02a211e425981391a4a1d3c3f8881d09b62cfc20b840d1692553c5a8413989660c6c9ff412d824e019473e8c20824f049c032c12d152a0194096803d02a203e458c4099897204e2032c065025a00f40a980f91cfa261c4c48b5d05fe0c4c090809882a7060c07c8e7d16b90196032812d807a04b405f810b09621adc8eb80a50c9216dc91e8a8c828f12c457a977c825b04b401e815101ba051a0a8c2ff0626060c090817f24820ca4254940304921c042f7817a828f03e40038b14828704847d0412d81ba04b2098c4b9056104b607c803d000e04b47d08121162904b635b814f030634f45aa411d89823992086d4a72e9103e6a3986ca807b00f453a803d152e00f44d0803d152a00f408696c90fe649343df87f123d612c4b22921b151a03e426080cb80e2032a086c03d017d03e60f68a8c8197107409640bf800e2a42052d74d2d91016e0138f7a807b001c01e83a3016e016c5da80a513ce27ac23c8934814b02940038bd701520af471d40a588f624d202dc03d096e001c056805b017e28dc5218935029e1adc26384170b6e029422a84772dc62dc450f874d019628ba05fc05b007a12dc0038ba5147211e420b93871b8d029601e83a300b6001c43282f1285e28d202dc03d08e22e94093403d800e016c5da803d13ce27ac4f180f9102500f602d8bb5097200f400380a5017e2f5c91186b70fe21d3c8f594bf26964dcc36880a101ee19242d587370982114cba28bc50672349c5e840bf817e488c07cc7f10e9e4d0c769934a817f1cdc00388f111e62f0403880bf021a20d46be831d0ade24246fa8e6c817f001c47988f109820c7c05f40a580b62ed425c803d0bfe001c5e688ed11d22f2424096c9098e053c9a186b70fde1fc43f986490c9a192c3a791eb297e4d2c36880a3014a03dc07c85ab0262344c2c9851b0b7a19fc08e88148263001c5e488eb11de0c8c18f8913068a2efc80787450af1016e02d803d000e04c40a18a37029e12ccb5b874f0fe2257c39b8a1e8287050c259847901ba34943a787f109b6257c2068a212a9e28c20a1c00713ed04c64718a25145234d4515410d898202fe489867524a1016e02d80bf021a1cdc458841d1805043639b8d0501ba301205fc0b7017e3632065c16f071e207a05fc05b007a0c8c05f80dd12de25b4458840d083a32ec2bb8c9a817f25c44b988b1081a32f420e85771939016e003805b1832001c60d800709721cdc05f8c0080b7001c604403d800e00f402d8bb501962f644f48bd52d924d0c3f887f30e9e1efc926873709824d2c5e180f71285032e25c80070196279c4f5886f098e10844098479029e1adc9a18a670fde1fc43f9864d0c9616ac2d6874f0f7e1cdc26094bf13c2028405185592eaa0ce41b7845d06a21e82065c4b9000e032c263847b0842438c3f787f10fe61d3c3df810d11f623dc0a786b714ce52fc9a585ab0b5a028405180a501f21cdc2608bc52eaa01c419c93d906e211741a987170f41043606590e30fe61cdc2608ba9083e01c43f187bf249a0432077c91b297e04c43a8405b807a001c02d80ef146a28f4095c2bb102503be61080ef183e037605380dc81df12e40038ce11a4a1d4439b924d29fa329a02dc05b007a04ac00382f101dd04e669787f10e9e47ac684412b847a029c09584b308f6108426d87fb0e6a0f94073812f1ea504ae0958007014e04e4972873719ca32a4b438559083e37941e28f6c8273029c7bd8eb91bd504ae05385b3025610847bd8deb078a3dc2095c007028e306202dc03d000e016c5da8737098204ac5ec89e917862f54b649343083a01c43f981318f7e4934096412b89822ed4003812b13ce27ac23c975b26861fc4324874f266a4d2a095cbb50982032c91187f10e9e)) (q (ReplayFast.packedGroup 6 0x2a144d982c914e5016601882dd007a01fc4dc805901060c5c8d8807709861e9cc2a89a0810700c416e803d00b201fc0418a95257a03dc05f80c180fe26cc23d82ca817f1aec0f0408380fe26d418b94e11531016603f80c1048a2a0201ec031007a0b74544403d807a013695d8030807b12cc01882dd174e00f404184b301ba285a01ec03105ba12cc0a789f124461fc43a792d502b900c60268007183600f4018804d185100c60778031009a5732018c031009a016455a9787022d01660ee80be806302fc018805905c503be03f804d152d03ae9c4931481bb11e4a1d8d24817f01345da89fd01fa2a5a041cd33244501360268007007a307406e8083009a001c07580bf160a29fc5eb816b1ab20bec054812707c502fe075804d000e02fc5488007029e1ac4b7e80a71ab2246c08e8b42817f013404180bf01d700c4026808303ba15540038a91029e12e43588007183227dc09b96fd1a4a029c604874d0eae130439b920510aa30049d586d100e203bc2ec85ab1b120fec1918634817f00f40038793000e30649c2886113ee603458a4089829e12e417c86b1262a216c3a7879b23d64c14a5f83ef10361b440519144810709f4041804d017d020e0268083011200c206ec04d0219022600389e70cde4c5408c94150d5a21745b4857f249a0ae46b5408380620b8c358814f2dfa19bca0a86ad010615fc191831f010a0be4160909d20ba36b414581e9247a10fa041d4150d5a15fc04282a71af9019635386ad0aea17a202cc12103065dbc083805902b213e40bf831d03e90136026803d01d6020a026c4b1010601fc177946b009a01949c88a5c80cb0374026c04d010601fc2588064809b04b4090808305de01fc02686b71af6404422c84770dde218491a810b1d2a03e4b56808881f320ac55c40dd809a06a409640cb9aea31e2041c083174e0136041803d01ba032c07c8a85029e35d4026827d17b903e60c186b7096251ac525814f1aea2c0407c813903bd03e60c18a4b020e0b02065c0310106037419180f9007a047c54289ed17ba053c91193431aea1fcc5e787bf249a1cdc26080cb178d047e0188083023e29d425895470fde48149d587f10e9e1adc8eb864b014a131c0a7816102be02842c885ab0bfe23846ba851b1756178426097451759047e06e803101060c8c07c8bb281bb020c018803d025a050c06e810b283e07445ee81fb282e1a9c0e48b6881bb12c40bc81df08f2042c0a4931510b621848f592352ea6136c324811d28fa3e84774962502460e0408f914b16d20a6413084ff03861cfc18e80dc82f307ec10281070b020c745b480dd85f203720a1c1430259056609081fb00b2041c2c0817f063a2e0a096c083007a04b45db84b128d62bea096c083025a00f45db412d810612c4018812d108204c654195e713d504b626a866f282a1ab444281bf16d215fc97180851b0e36140e58da281f319bca0a86ad110a2e0a041c08305c5037684e885703963f4a041c1310d6e00f40f180830306056406e80f915ce475c096811d159d05660418323026200c42b681070ae215b40c18323000e1ad40e08b92820f0a3414586ad259657540a2408383c604c42588031007a020c0ac81f303f616042bf95d52fb24b7c083862b02a3084c46b410781c604ec0be408383c604c435b8031007a04840bc8905063a05fc02c8151184d0166bb791dd03f60164083808282b3056406eca6101ba2d92103d56716e622242944205800e07cc0fd85812baa345c5c986b483f71aac356828f283d07cea0195d90291078e0f186b7096200c40f98323063e07ec17c93913086065c82e97531cee19241169415297e2a520fdc31f0646001c17c86b5046e41720fac1ed10062dcc49b956683e7078c01e830b05f209e419441ed9062213473d41e383ba04c609884b1007a27fc23d96c70fe21d3c6928a98832f21246b78852826304c44d0847b2bca5b1a098c6b709620be4c218d24813304c44fd4031800e00c460d8099007a001c0188c1c82d7279c582884717ad058e24e84a6821b001c29540998062001c60b80310aaa00c40038a910d62053c69e4031806230840188a971cfa2ed2032d7f5152901360b18bce806300f401880eb009a0c340b5806504fa065a032c4b12fe90136018803d01d60bbc2588cf080630194018804d013209f417c810d1e9626b2086c4b1262a216c8f58e770f361d3c17c814f2bce0fbc4f48227297d026613e8685262a0be442d91eb2efa026493a899e81334c544308073a46a34ba026c03d00e601345b0899704fa2902026c27d009a29844cb89b2809b1adc02689cb021a27b2039c03d00e62b8c5ed898f132202644e78a408133053c35b847b2dfa5dd40468ed3199501ce039818305650236a4b96c680e700f40398a85136611ec0a34073807a013404c89ec809b053c258847b009a488c49997750fe22f3c324874f24ee0572018c03d00ca00c4039827d142900c60f186b7096200c417594050d0a216c94791eb1556540439b8aac8063098c258931510b647ac73b82f9029e1e6c1f785950e9e27543d295e70d6e131ca898ddb02be057422a840b011a00c4be887e10e720e520f1cab703c609f450d41e3829e323c258847b244624cc3f88c7d0e9e4bb49d141df96124c4c54141d1a42a2c2a032c065007a07420eec1210306) (q (ReplayFast.packedGroup 6 0x503ca0387190e0a190c09680a301f603dc06e91ad0ee60c7c8b48fbb0001028e49c8c50811b4c4c614407380ca4c4c02c8021017e31940518a4680b3016403280211dba023423c847701950166032802126223b74046805908b611dc3ad945505d229246034065802a2c6c260801509663b74046847908ee2cf446088bf00b21fc469784df16760fec206856d167204b42e3806526aa1924b6940598e9e47ac9a58ed326e5008602c80eb00e600846948c2480b303ac02c810b235a005459f841d285e2ed2075c059098249bc3248073114a042c26091ad24de19240108015011a4d0c17a40738966005403980f91d2a13049378649021646b4226833901d634a4674819b196103ae5b18b5f167e045c07540f980e603e42598c2510261fc43a78d25176903e60398015096602fc33793a32476258c07b8339021203e4989881d083a0414523410993922cfc08480ea80e7130402c8e9524de042c32491ad00e5045e2108559284e1fca039c08d26e65604039885280b3135c00a805882131074082c5bf0fe503f609992f28043234c33793a3282a0584096810504c1005e34491b1111e00446909423002e0424979940f2f16592431288ac802f34842f5868911a6134c26080fd002e0084b978129235a0d7a07ecd2102665484b9a40cba3e630fa05fd1b114920ba405f92f113fa223407b8af1247902fe8d88a4905d2005425980bf01961adc76e80fd137a26ec26c879f24e103f623d808d811a3b4cbba40fba8e648ba07cd313196903ae5af84d9167d01660c68058819700544e48d67165103061398e8a817f0054486403d89661b3a00ac01501fa12cc03f80ea802b00540a780fd007a01fc05f894d01f2249ca838d7512a625049938edd129d02fe01e801502de053c07e812109aa01fc06080bf01964b04261857f0cce03ec6b8925d2659030608f801502de053c07e803d0242135403f8d750246045c07d80c12c2a0952060c07f02720304a838c7c818310c426083432476030432d811a822f045c76e8c78824701fc61a8edd1859047e00a816f029e03f401e81212576042c8d6811f0cde06fc09182531aea01fc63e87a518f5047e0a7807f0195005607e807f002a05ec49f401580fe03f4259801501d7204c3f8874f1a4a2e9a00ac0fd00fe060c26a803d024203f40b7811f01d6348434496150cd617ac2f785e7026600544aa40eb8966065c23b895f0fde1fc4902874f245e03dc95e807f096603ac0a78d7507fa48f432497752a0e32520cbc07f032e30aa0c1cc6d02f710740c140f9821603e208fc03d021605ec3248ee9247a047a0bdc0fd007a4aec08581c102f64d0c200417b80fe31b408b84770d6e24d40bd8ed118f10706085866f1fde3a5408fc73d023d06feb0a87f6832f541c638416f81fa01fc5fc80fd00fe05ba0c1d42f174d05be73e8ba681d703ac61b411d833e066408e413980fe117a07ec137007a47740c180fd24623d4c7b3829d1e8903f60ee803c81f71a2c9ad403d81fa359c01e80fa81fb00f407e408987e22b7483a403d807a022491182bb0e3904c60e29604814733b42108f4c81130224be389fd0146022401e82ff14922592095c47910261924a1987f28113022425989fb10261fc43a781be811300f419f80a3029e00f46ba8845098204ac76e808908ee5dd49cb808c8257541c52340fd807a15ea051c03d13dd02265009507144501660188f60809b34fc1d2816e807b00c426b89990062013401e82491b9100f60268059007a00c403f808901fa34648aa4099b046425a044c12b13b900f609b803d009a02640448bb5055a52245ee4099809a00f40448bb5291204c2044c03109ae029c685802c807b013401e8137049204e201ec03109ae022417f9097005a42b4adb803c8113022402685ff08f612cc0a786b7126a5dd4911808d2dea19243f787f101ee029c05181230f3247ac12986d1228a0b6a044c04d0bfe065c0a789ff013202220cbc03109ae425c01680852b6e15fc7fb86ad217e19240ec937314de065c4ed41bf9a4a27720d4c0f7023d013626b804c82df12e40b740a5896202920d3c5ff0419055e04981568117011404540c1866e030205fc8cf017d03ce25180f2810708b4041417f806243e20bcc03105cd05ae018962682c300c47a3415f8976111a0aec03107ed056628a8b1c80cf019c39e4149800e37620a1c0310f8d04e60188324825b1a1c0d34127806221b2091c031052d047e018829a823b00c414a410d80620b92083c03105bd040e1e58a4481f300c414940ef8062350a06ec263160d03060848102817f04242fa40838b0e1342040c4bb233501be0039054809b0134119805980623722026c03120aa3d841268001212e35940fb803d85423fda018c007007a00c416e852a807b00c416e803d00fe013402c89b900de01dc23c86bd309a1e8c3d58799246a5e9c26e8673098617141fd8489090e12bcb83925d11a20b5c0408253171501be8d8805980624aec01e807f00b2020c03787ef0ff648143d6961d017e0c52037c479007a01fc26e848700de5fbc54c406f80de00f2041c08300ee00f205fc2cd1365020e018803d009a507495d807f010602fc11a899f1a022a1205fc07f133a3404539408381061e8c90292bd01ee4c540604059839e00f2026c04d00b1020e03f831705de) (ReplayFast.packedGroup 6 0x36ac84b902b1dbe089c097824d009a430205fc05d0a6e06d40058043018212fc05f40c18086017429b95d3005902fe09d8aa6810f010c02e8537036a002c67a8059010e04ec57e40878086017429b8cf5010d017605f8533036a452c02489c080af017402b40bf80861b8a043d5c1027101362e48f5e808700c400f8043010e010c026801f0062016406580bf1a1a3bbc060817d1c92038a060c01f1a1a016407280b702ae03040938e8b2fbe1b6c36b965b0ca9032e02c8dd304b233ec07140bf8086007c02c80e501963ca4136826b1e6e3a4436d80be819701640728043009a007c11497c5003e016405f86d90dbe03040718cfd2ab9030600f80bf0db2016405b81572346343c8c340bf81960162043c0592a9645940d98cf68087021c075804300b2039405f8b7e810f03ac00f805901ca00c4043863f24620302043c0eb0086007c02c80e50062097c12e801b01821b6c0a840438062459400f805901ca33ec04380430182452408d4087849a03c40188cfb0066277c18e801f00b2096434d404d803e021c018804d063a043c8b2805901f20392026c087016e049c00f8d1100624594be38059000e04dc087813d009a069207cc1250235021e00f8087063a1e2c043801f00620c74092805901d603940ee801f00b2235c075c031229635cc0754087806203e400f808700b2200c0be4087803e078a026c04d002a021a087ccfb00864ecca1a810f01265bca092c12504b102f62d281f2806f02f401b4195817a0652129c0bd1c2504ce05e8132848f02f462b40e1817a038211dc0bd0e7508de05e8568846b02f4236422f817a51ba112c0bd0cc9088e05e86d2843b02f49e2421b817a17ca108c0bd2661083605e921c840f02f49464205817a19020fdc0bd10b107ce05e8510817f1b6c05f40dd85d203720f4c4fb2de1079650280588357098c0d040c1818206ac138887c83573d4413b8ef08183030474d40398a4a00e40f283652a2206aa0f1c0e300b1078605e92e50b9e14242cc8e12829f25147e7400d829e00c428381d100b2009c006408383c2078c13380831d61078e4be8e0883c324a4110822704ce385a0efcd5b045a366a0e5c50103be099c0e541dfa07238bc10f9012801b07440068f7a83a3007c08641cb92523ada0a7c14f02bb057402c414f8396053c0068031021a224c12f91490d41072e00680be829f003402c81cb016e053c21541cb8b4e027c0ef81cb03c607840e88213013a043436e84aa83c73aa476741e1801a0164adf84688397027c00396212ab258fc21e81cb1fa9077e0e8800d00b20c7408686dd0dae07840f181e91a2201645c281df1d5d07a602c831d013e3aa41628df883c7027c68a8df883c3078475481e303d208bc1f38e1883d340e4132904683c708a434c41e18f3a0b0a0efc26710e90746006810d0986169c370400d8ba6016407286db29f200c40e8825f04ba0034a6b89a283a301642e980e50db61b7c0e88b7e83bb1b6c5bf41d18ace113a0e7c0a71459072e0e781cb0806103466041cf881e10642108cb68397334c20b8cb88393001c91341bf80b601620cfc0271edd066e7938eff044637aa011c023032f01fc44b40238046241a0c2c62d0245060e059812282f73e3c02c4023804605ec02c80e5033a06640cf8b7f0db6060c119831d127606147da9015044a422a0c2c19d033225da0c1c17b004601640728199033e2dfc36d819d1bee19c47d9826511ba3f5a0bdc10d0047008c4818059033a06640cf8fcf21060fc4132981e804706740cf802282df16cc84041678af62a1a0b0cafd00b102fe02c8161064602fa0b0c20700b1053e19188d68273142c02c4129878a3cea091ce2900b1047635e8f1882375f1477f4117866614d441c40598aaa29d403f8ba7022e019408d833300b2199c261812300624c5c47f85351d820474235915d2495048e53a807f174e045c0328059002a375415b816680cb4c9c032411b8aaa045cab88a7500fe00045d3411794ea045c53a8dd50235047e95d8000823701fcbc48ba6822f00542aa410b98ea01fc563410980fe2b12082c015150d03f6832906f21aa184c868405380a62db2060c0c11d2503ee11983212f9503e68a58f8b01d75c544e040dd9dfe5f2c10e8f26819705f432a80952765013e860804f1f9d02fe77f8f7b045e37aa052d7b724d2096a051d26902fd0066bbf80191c2102363069050810f0be460e4073802a0682026c2f9153100869f88134800300840a780011aea3032010c02100e6005404394f5161900860398001010e00c4b6487f10e9e52fc26387ef0d6e02940268020810f01cc00a8065163101ce0a68065000235d490a8c0a80cb00540328b1b00ca01648d88011280e17643448001002a01cc447942301fa4824043897080e7019402c91b114920ba4008940700020054a07892b025a47646068073131626342f9818480e7105434896df0be2247a032c0592362292400a806525e61924039888f116603f2039d37310a648d41748373002a34bcb724065a362292417494a126e65dd41c3884880b3000402c814f1aea4c4c60740598002053c6ba8021802a2c4a00bd50716c10006032802100b200045f687951849000602c8065002a135c9898001002e30a2000c8d300b2019401084c1002a12cc26b8073011a134c0088a490d12)))) (q (q (ReplayFast.packedGroup 6 0x394344956125e6032c061900d1b96196407040e581ca44d434495610116032c26986ab044604bc0b4854702ea04ce887818a825f1a2435580c3280e47642fc40e58186126c18494068117032c0618689044a022cab081e08117032c0b993dd25e61a2400384d303ca04e40878537011602dc0ab80970d5615cc25e80e4822f045c097412b897e546208bc5a50b3205ea080c4d302ea04bc2a3852d04a5032e01195f30186001c0118509033a066400e850309f64bcc0f0812b2766048a061c0c30d124822061d2650d1212ec352983b16ae008c09940bbad2a2ff200fc1ff0d5500260808009003e0c8c06180bb0ba6598c48580cb0a6608440a640cb80b2032c08b986e8177030c05d801e8187040400f8323100602dc04240bb8c5a48a2042c059005a2c847ee401f80b2002405d80070186040400f811f001a038c042813d026e53d4c374137aa9601aca0a40c3814e02ac5634085816e200c0188160801304040e880bb010a00240808323164218b4914802c801302140cc81370202174c006890b0ba24fd4026821102862d6c0a38233164207fc9df930b277606e4004800b0182061cb0f80c30739050e02c800d1006040405b814306422bf20a1c085033204dc2e9890b042200340a1814d96b61ba20a1c5d3055a04dc0428199121608449fa800d016e050c0a38b2116b6395c72980170c0e4fdc727414780b202dc401800d15f9050e48580850b12003419240859006040405b8059010a04f605b880303da016209bc533100602dc02c81ed00b214cc4018101016e02161918084823f02ac0538acc8203200c02c80b7020237aa056d4d7015904760ab9186822b10842078ad0818b031452f40cb816e032c02c800720e903c626784bb0171033e0278d112905032e02e869300b2001c06585d31216033c0c38321055a03c4b4392331eaa4de42cf80c9016e0214053812500c63a22078c0cb016e0174003810522a603c2082cfdd00b103c60038098819f032c02e91ef0ba5032e02c80070195017602e91fa80cf06140b0405d80ba019c00392650177016405b880315f9019e0039265016e04e403395590c65019e93280b7000e046c03386e880bb0174317922880bb092402e95c124ca016405b8007023e48a202ec24924ca01640c4800709de057c02e4085829e385202ec085016e079c067805d1c8d02e604f85a71bf101c607f842d019101961f88e0f2a362bf2000c05901c601940008b0d0482059a000c0b917d208f41d88bdf00ca00048888de317c227bc038811501e206ea000c0b7000102e6032800124ca02da032c06517cd0006543816700022f9c05c8be3096e02ac0718d251bbe1d340c3913d27fe2c3205cc3a301c601945f39265020a093405c955330424dbc0f880bb014e2a1a05cc06517ce49940b38be9047a02e40718123150e029c6f1911113de2f8420f80711c8235fc1de9698820b02e4071816081732a1c0b3800117ce04145f480b9026e061cb1095ac820b029c071810517c602dc2da88031c89041611e816700022f9c053820f020a2fb41188de322221e044f78be10e6622e2082c16700022f9c25e80e3141102e60b3800117ce2c34543926501720a0c5f1406582ce00060008105161900060718023023a000438f806517de56c45f64065823a0194000411d80b2038c5f4813d17d634dc5f7840508f6051c08e8bec80cb0194543413d9a522a1a000c0e3004604f45f78a87046e000209ed4c717d503ae36280ea822f045cab8413184c60a92097c21502f502f60ce80bc823b130c08e412b80620652092c97b002d047e316804e8237118c02c410f8272527c0bd40d1a1be527a05cc42d0171032e05b804e8173027c551835d07fe55641fa4083817236bc04180d11abd02e606580b8818f3cb42498dde8107031c5c08dae80d70434035985f001600c46fd80e329ca1b6c8a38213039501ae08785ab00d600c46fd80e329ca14dc8a38082821f617c00588e700d600c46fd94e501c6046c116810e823719c4071410f9c62099c6e840f99c2a088472a40759bd63dec1168f3880d700c46fd806b00e9031e5c080c680d75394018936f00d6617c01f80091ae6043c07c406b8db601ac2e9410f824e1b6c0a18179037a04c207cc0311bb902f62a180bc81e30f64395913d0faa459a075c4d30ad6501a06fc6450d8d034606b80d11aa5032e06a80ca8173370406f80b881cb05a425540e382ba00c40b340cb970237040668e1e81830014b049054817f184c85f40ada6de0f3a01ece311ba209bc72c40179526075c043803d002e02b4a478a40815b0bf48849349298e223451f92d51479005e00b8be903ae047c043403d83ae021c00a8b16802f075c0438015002e02b40eb808700b202fc9898ced0d9600f43a78ccb0fe246b4aa68cae817f075c043814d015a12cc02c80bf25161d34b5b40bf83ae021c95e8ceb0256495a056c1d7010e03dc05682f7111902b60eb8087002a005a025d2290976001c95e86672ae20724371804b0d820ef49809456810f2a4c60b81ab015a2fa402c80a7010e016405380071c8e02dc88889091b560d2c51f8071195902b6611805909723494491874c810f001c7238de3016d017650680ad087d013602e85372ba6010c016804300ba14dc67a8e4700860174a7285372ba6021c05f8fab00b2) (ReplayFast.packedGroup 6 0x2407ac80301450376006804d035e066426284d30d7a546417f86e50b86198410381f30dfa47642a6854b041604fc0c640a3801a01647ee800d004603d407784c519f605ac05186d52add0296006807300b2093c1f84073801a01642e4948280470034087802300b2520c2e4824e80ab00340b083c502f5008e000800d01ba03d42e480170b96001c01180591fba0f141dc80e500aa00b46a192df0ff20454049974f07e6152c10e4055801a01647ee80f501ba13140398d43014a015408e410d801a350a06ec10d055a043c02c832101b9043e0718058821b0164071800d2406093a083c00d1fb9041600690ac800b00340024101801a346a07dc00d218503e60069054809f013c68880f5801a520c02c404f801a013c02c40f3801a4302075c191017503a6006909681cb003485d40e3801a0fc2070c00d0a2e39ca065c00d2e8d03160068f5a818700347074071813e026c9d28070817b003437140bb801a3d82059c00d290502760068daa811b00340274079801a2e62018c025001b00340e88106801b003403c80e30062043402c805b03361b6cb338f531efa09d474e4079820e00c403c8dfb26de258c05b4079811a003402c80790646016a046c009079a0f2c22586db021901e600680f502aa003407a88dd1a3900360068058807b01e486a90d30c0a41a2006c803011a027c08382131a22169c04e800d049200f2006c323001a049ca1e83d5254e0d0c43d408d820e200c46f810c80f3435c83686010c1e41ba02bc01f03410066297805c800f47ec0c484bb00ae0064b0f808d00120ef422689d100f20164435800702763f7202bc05910d6001c93280790165006602c886b0032001c03c8057011b0164435808d00f3062467d8079016d015e02b85ce81670024027405d8b3e173a00cc86b003213d402c800700ba0164046c007009d0096012905480a3170c0288669048d022e04586110119022e85b860f209d01ae7218b2720a101265928cf480871724004403d8086043200acbf7002a2a22012c23316e6009407c8e470062038c0358e59007a06e427b979f01150096119822d043e430481980e300d64364059804904fe0092059c22d218200c4119806b21b2038c10f9033037213dcbcf908b04d2429a01ec0e3009209fc01e408b9c7609a471840838322016a03cd185173d0186396807f1259017610c948280af167c7ee4027833e009c03080d51cd10096845826f1dc9007640487b3015620ca007c007001e00240948f3b077a200c3748104801f0074007868f08de11cc9ee801f000e134c012940d016e00cc0ab8de324ca12f48888f3b038a242487e83b522360814192853704120932012c059003a03c400381390246451c8fd83211c8e2e5c840401d804a003c346801c804b003c01284bd226a001c26980b900ae0c8437c813921be043a02bc025001e4f7480680c924ca1a3c00f8007064a162404c80e91d05009605b8007004a03c409c4025804a01741264025800e016405b801f03fe0264c378e46803b001c0bf81310001003e003800f09ea08549ee8059003e007403c81490dfe004404185370a5a14e40d78057016e0264c3780252d2203240748dbc804b01e400784f5042a007437f80250022020c0d7824c80af001c8888545121236ac04c805681070164003948280f3003c0128321003a13d410a81be804b0074003800f09ea08540bd85370a72584200ec00f003314bcb658008801f001c00c801d001e06640ce8023004a499403c834b03d101e60038199033a503409140258012060a00cc05d00324a0417480fb003212fc00395190012016440186bd27ba134c0128079293e2bf203cc11d29cd0096c1281608033001c269807900320c940f280252ab21bec09c810f016e12f486f4025800e1bf41ee849b002204e404580b68033009400c84bd010651a4045d229077e0f82041c01f0032444402c80791c5a378c9ee80071c8e0e9c04180a70189020e0039746804b3e7403c8007004a048a03cc5cf22fe1b1437e40258032444425e8de31f3a016400380250642139c1e29482804b1bfc38186c302d208bc2a6824d1212082200cc00927ba016400f8007004a0c8405b86ff0e06044c091849b0d8608bc71e821b003201e41438e47039e05bc08f4079816e048c22780992f9a61bc0748dbb05a236da012d13509361bf405b800700b255640048f5c803f001c34480c30196009403c8225049a05cc00f892b0446078419081232c1e02da03cc0250186094406580790106501c495812d043501e606180cb004a094404192bf0d12022c18084bb00f1022e2eb946310f5020e34486c30d8a05b4355407981861a2426992bf280e05d40b89212804b12ec01240358106138c1aa402581c2001c012811701c2001c012817b02360254a0386c5042d009634486ab25e614dc89a84e501c2039404580cb01861a2400384d304760ba405e85730b0a094c0b480eb0272028402290df016610ec1da84ab029605c407980350316009403c80f7017601fc0d8833c8177571473c80bb03622c3c25c811102b502ce80680b281d70a7c1f48176817b02f448e92f2817b4bcc06585370cba001c04580e1226a139414880bd03e608ec2a1810109a604cc2a340bd847613f436280eb04a605c443f80bd027201140c5823502890396003812a81c3)) (q (ReplayFast.packedGroup 6 0x76022801d011a00dc0218028803b00dc014801d008a010e316862b0019007601480a5006e024400680290c4e03cc041809d0086036c0968049009a03ec00e8158812300a4044c1ff0239020e01481f1023900de0448029023a00dc022808d038e07c40414089805202dc00780a4810702d4074405f824a01fc0a34037806e01160528028806f00dc014862d023500de01483cb008a00dc316862b071500de2e9890b29f200da022c10306b60d5c1bd946d01a900ae04c807f15a100a6015805f008a00a4048949f020101c68888040808b00ac84a805e8057017c015804509e250d4079807101c2034c07c4079893e03bc0564071817e0884044405f80e2017c05f80d703be08e411e80a7015603cc0418079077a18a406f41058862010206fc43102860102021c049013a076c02140d5813a039406a8038816b02d404e804301ca035405d803908460a8408240b5800617fc31686270092027402180f301f6145408e8059041202d406dc3610286003c39e4003813a010c31280fb0c5e03942ff862b01e61644154803901b6013400183db119101b60368132818307ac0ec80de810b043c04281d50181037606e811306ca04aa006c38d001903ae2098ac900fe03aa030c1cd008d00360068040800f001c0304149800e1002085c0070215051e00381a68283001c488413d800e063a094c007120d0476003824a821b001c0c540f5800e31ca075c00718ed02660038c7e8107001c5564079800e2ac2023c00717e500c600389f08037001c587400b8b3e085cac6800b00360cd2013c0310b820f2c0078215027d003e013800f008e024c058400f801e009c251849d00f1003e0419265079614c42e0862b01ea4dbcb04800f000e01dc04c94e501d503d610a8106810706640ce80830332067405940838796041a013c0310106009c9b780ef076d009e041802701e9020e01880270106200c0834083a6de00c41e38531077a020c01392650686010408e81ff2c120434a3f926f000e01dc0c896da821b001ca728db30219047625080b9027d04360c88f771afa0db47b84031821a4dbc0188027077603bc03cc0b900f103ae6d980ea8063009c08685390062582408dc04d013a036c072410d804e0232041c007004e452c04183bd0496046a07ac10d0239020e041914b004e014c07a80ef023b0edc04640f58002068c08e4083a296009c08380271006156a013c3cb077e499407a936f0a7213c406195f92c12020c337936f008e1aa4a1881c1286a009a041c00700ee0264a728db30105009e0038191004d03fe0038bf481eb0f2c02391310165019e033813c81e30e3402040d9827e00c4a4c81f4819b3ddc7b883651ed501f603e804080ef01dc06640d18ce65842066c00717f50106020800717e10296003824e810f001c0c84053800e014a00ac007002901c607c80d90099019600380ea804b001c2954023800e2a2200cc007033206740524011800e075a004c1010055001e004800700b202cc688802300130024032801124ca01c401280192d960172038c009000e03d2032c01102520022015c0f900560472012c007020e0162011c059000e0232007c6ad0d561a2c10640078022001c8a586e8800f00440038023016d001e003934d001e00440128059007b200c09f4035814e0132007c00f0021009609c809f09ae133c05c802509c6061c032808708ea00f4aea8035013603fa032c1390c7201c4aea8034806712ac36a8ec880472e6c37440078022001c01981af035a07f412480f100460044032818700b20334064900d001201e2066c02300720274066804c804700440328187000e133ca1a8157016e12f4068834b002212f40078017099e3b2401181d30a3240341cb8ba31d1100360068140811700340454067801a019a028c00d00a101ae006806a818f00340634029801a00a20a2c00d15b9050e00689808133003404c406d801a01b202fc00d00bd023e006808e827f003457e4139801a04e208dc00d023504f6006935e827700340b04137801a390a099c00d1fe904c60068fc8825f003471f412d801a42d2095c00d2099049e0068f5682470034858411f801a1b9a08ec00d1f9d045e0068ef2822b003483f4113801a4142088c00d2179043e006909081bf00347f040dd801a413a06bc00d1aad033e0068f08818300347f540bf801a3642044c00d1b150216006903e80cb0034193404d801a391a024c00d217d010e0068ff6807300347414033801a0c92016c22d01e500ae11580f2804b0034195402381960162008c00d002201640118e0f1a220092011c011004600e4006805900f20114a1a95f901e600b474190bf2cea07f428a8033049a01242ff9097013200ac7fb4039801a008c28382332b8206bc12480c08047003400880cf00b10046401800d0072350c016826300120164032808525be2c841e680230126437c8ae80110c7a037ca6d403980860134401800d00120e8c0168d43010a4b7c59083cb078a0f340498fcf216a03948ae9097007242fc3159236809b200c006800900b22bf41f88045078a50d482a8e8301ae42ea021c00d0012131402c810f0112010c5bd88a900c9010e006810f0012131402c8089064a013419585cb0086200c57e83c5017e037400b40bf801a00b406090bb040202fa087c00d046600242e580430182) (q (ReplayFast.packedGroup 6 0x40028077002201140018061060e008a002c001000a018420b97a8800b008c001c0030002018420b882b0fe21f348f58059001e5b0c0224003804a000c465801f00ee006c25d83030055000e0368031000d000602c8005023a000400180bf004e002400681fd03ee01cc00080030746021c0678127022e033401780c48013001405f8073004e04740008003001a07f403e800907a6041c00b800b0041002600180270002001402480cc800b00040018009004e004c078800500fa01ec0298041038600da002c0090009004e00480270002000c01c80dc8013000c0008009047a022c83640098012468c0718009000608f400083cb003a00ec1e6803300f2166ca2240098006002409d93a5011d0026000800301f900160398064800300240008003000a039425e841f015d0026009820300120002009c00100a6090c01480f8800300040448013009d00060008015003100060008019806a014a000c073010a02d4039803d010e009403b8085003201142a994f52a6200043f987e30f7e07ba01ec08500e6000c01e4035806a03e2014c5ff129500460148010804f009c00840338bfe0272016c5ff013100162ff8004802f188400840158b020042009c62b0021002600a80f88007016400180a50c5a002404680490175002604180038006002401f819900720024aea801700d20fec019813d010e0484016813f014202c43fc801303f60ba4073801b0e621ea418b40398472006a016c0092baa005c09e802d0782011a016c0092baa005c04388870146109c01c8027013e04f40908163005a0f5c0c084ad05d20024aea8017012204141b4802502a6006a023c4d5017100ce0198055110e031a019c0330096109cc3180391cd900ce05880950099005e007804524ca00cc2128011047a16cc00b801f00ee156402383c520cd005e008823d002d01361e2805a809701d402e9862808f01ac02e8090802f005c78540398136512a003c007019200e201ec0b51ee100d611f801a800f001c031402b800e2682011c0071531008607284090055005600380148037001c0114015848a008a003c015000e135c00d805700ed006e00a801b0032011401080930bbe02f2010c019008a1adc25c80150036499400884bd0746156423e80210a265c0cb658165068e14dc0798649024604c42d683c9065e064c1a0867f0cf6526a010c00700321a4c00a801b24ca011425e84cf0042504c2a384ff2882020407b80ed2a3e00f427040218032005400d92650022156402280070d26000432781111096456408a826709c1001e00a8059001e029c001804500d2001c00d9265002208f42d9841f01e603040378d7f0c922c840d4401b80b202dc01a400780b20054010801b000d008602c80030042005493284bd015a0044086823d00fa0474037401bad52006c03f80470e22010a00dc021003500c6b548010800f005400380aa804301c403f8047004200c40db804480630054b918021012e106400a803106720342018c0a9002a4ee441e874300ce012c00a807f009a00c2038c015016601c474640c18006029c11e96cd00d20fe2038c019008a01c407b84e080e3008403880970c92016400a841f0006029c11e80690ef601bc6bf81fd035102ce05980708127024cb0840bd812657ba038c071002902ce03b8021012e01fc8d38030812f232c00a4021802a232c00a801124ca5aa403f809700ee02cc8c8961101ee0ce401880470086100c01040b3802a499400c81410c92005425d92652d5201fc01880470086046420180a907220af43409855254a1f3c1d740978022162c00ac07f002a01b609e80ba80571074015404980da02dc1e280bd023a0124059406d816e02f479d8087017e0044001811d00da4b7c3fc807d01ca02cc04b841d081218841fa802a817f17fc05240bd910e000a02ec53300ba016205ac41d004902160428010815f00cc27240ad8066139a055c09901e501ce9328010808301cc020400b833a002a051c00f01b101e624b8078800f003c003405d801e0172025c3110095027600791768133003c2e94041870a0102049c343008102162c1804080f701ec020407386b20102033c1970251006e03f801a80bf1ac4028c0190089013603b90ed2e1604d201ec4bb1cca193c0004033885e010200bc05f002d006602c800f801e00642618033028a030a019c04d003300f48d180030076003c26180b70032172405185cb078a0ee4aea8a6512f201e40588093304a014401986bd00ee005c11e8b6a809b003c261804d027100761c6804100ce01cc00e8d9680e70d941b68d9480cf0e3402090631b320d9c830403d807a003e08e8049014a003c26180670b4e047c31680e480cf01cc05b8066809b169c08f400f810a003c93280a4801f021402680410812107c20e84c3182e172400785fd005502160268041010a013402084090826107c07596a9021203d2026c04d07f6029408e85c9001e160c45583d3071a0e6c96f404d816e0184055804c805b04bc016812a8123044c0168136810b1074209810a8107000c036c1fd023901260fe8002808b052454b4037810a030403681128053199c05e85c9016e02f4a3f80bd00b2002409f80af0d59007682f836b20c5000e014801d006e000c00680a501be02da001c029023a07e40e380030149010e547807f01fd) (ReplayFast.packedGroup 1 0x59001e01140008003005a032a001c01b00a2000400280250006008c03080310086017c5dd8058800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33777 : (runProg 6 (evenMask 217) (s33777,get4 s33777 0) p33777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h27 h29 h30 h64 h72 h78 h86 h87 h92 h93 h106 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s33777 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,(R Z7568 u92 92),(R u1 Z3 1)⟩,⟨Z1031,Z4982,Z1031,Z1031⟩,⟨Z2052,(R (R Z5554 u23 23) u87 87),Z2052,Z2052⟩,⟨Z2841,Z6947,Z2841,Z2841⟩⟩,⟨⟨(R Z189 u72 72),Z4102,(R Z7701 u30 30),(R Z189 u72 72)⟩,⟨Z1339,(R (R Z5098 u78 78) u86 86),Z1339,Z1339⟩,⟨(R u43 Z2252 43),Z5770,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R Z7141 u30 30),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4368 u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R (R Z1619 u87 87) u91 91) u93 93),(R Z5214 u86 86),(R (R (R Z1619 u87 87) u91 91) u93 93),(R (R (R Z1619 u87 87) u91 91) u93 93)⟩,⟨(R u113 Z2513 113),(R Z6064 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3261 u128 128),(R Z7307 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z776,Z4702,Z776,Z776⟩,⟨Z1879,Z5349,Z1879,Z1879⟩,⟨Z2672,(R Z6784 u30 30),Z2672,Z2672⟩,⟨Z3533,(R Z7401 u92 92),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R Z7597 u30 30),(R u65 Z31 65)⟩,⟨Z1099,Z5027,Z1099,Z1099⟩,⟨(R u8 Z2069 8),(R (R Z5582 u23 23) u87 87),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2870,Z6977,Z2870,Z2870⟩⟩,⟨⟨Z247,(R Z4156 u78 78),(R (R (R Z7762 u64 64) u92 92) u128 128),Z247⟩,⟨(R u27 Z1365 27),(R Z5120 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2320 109),Z5798,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3077 u64 64),Z7190,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4416 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1659,Z5239,Z1659,Z1659⟩,⟨(R u49 Z2530 49),Z6420,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3357,(R Z7327 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z883,(R (R (R Z4907 u23 23) u78 78) u87 87),Z883,Z883⟩,⟨Z1939,Z5415,Z1939,Z1939⟩,⟨(R u113 Z2718 113),(R Z6840 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3613,Z7428,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R Z7644 u92 92),(R u65 Z65 65)⟩,⟨Z1219,Z5053,Z1219,Z1219⟩,⟨(R Z2101 u72 72),Z5624,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u113 Z2930 113),(R Z7003 u30 30),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u8 Z309 8),Z4220,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u8 Z309 8)⟩,⟨Z1426,(R Z5163 u78 78),Z1426,Z1426⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5828,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u109 Z3139 109),Z7234,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z602,Z4558,Z602,Z602⟩,⟨(R Z1756 u42 42),Z5284,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u49 Z2588 49),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3432,(R Z7348 u16 16),Z3432,Z3432⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z4930,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1983,(R Z5476 u86 86),Z1983,Z1983⟩,⟨Z2763,Z6895,Z2763,Z2763⟩,⟨Z3656,(R Z7451 u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,Z7668,(R u65 Z126 65)⟩,⟨(R (R Z1306 u91 91) u93 93),(R Z5072 u78 78),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u43 Z2222 43),Z5649,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2979,(R Z7055 u16 16),Z2979,Z2979⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R (R Z4313 u23 23) u86 86) u87 87),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5188 u78 78),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5863,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3205 u128 128),(R (R Z7271 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4614,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1837,Z5309,Z1837,Z1837⟩,⟨Z2649,(R Z6739 u30 30),Z2649,Z2649⟩,⟨Z3465,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z1002,(R Z4957 u86 86),Z1002,Z1002⟩,⟨Z2018,(R (R Z5512 u23 23) u87 87),Z2018,Z2018⟩,⟨Z2804,(R Z6924 u16 16),Z2804,Z2804⟩,⟨Z3719,(R Z7503 u30 30),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,Z7576,(R u65 Z19 65)⟩,⟨(R Z1039 u92 92),Z4987,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u8 Z2056 8),(R (R Z5561 u23 23) u87 87),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2847,Z6960,Z2847,Z2847⟩⟩,⟨⟨Z194,Z4116,Z7728,Z194⟩,⟨Z1343,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1343,Z1343⟩,⟨(R u45 Z2301 45),Z5779,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3031 107),(R (R Z7171 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4384 u23 23) u87 87),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1623 u87 87) u91 91),(R Z5219 u86 86),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2517 113),(R (R Z6097 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3318,(R (R Z7311 u16 16) u30 30),Z3318,Z3318⟩⟩,⟨⟨Z822,Z4712,Z822,Z822⟩,⟨(R Z1887 u108 108),Z5387,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2676,(R Z6808 u92 92),Z2676,Z2676⟩,⟨Z3551,Z7411,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R Z7601 u30 30),(R u1 Z36 1)⟩,⟨Z1107,Z5033,Z1107,Z1107⟩,⟨Z2080,(R (R Z5586 u23 23) u87 87),Z2080,Z2080⟩,⟨Z2878,(R Z6982 u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u8 Z262 8),(R Z4176 u78 78),(R (R (R Z7768 u64 64) u92 92) u128 128),(R u8 Z262 8)⟩,⟨(R u27 Z1385 27),(R Z5126 u78 78),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 Z2327 109),Z5809,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3102 u92 92) u108 108),Z7194,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R Z559 u91 91),Z4432,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5245,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2550 113),(R Z6456 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3378,(R Z7332 u16 16),Z3378,Z3378⟩⟩,⟨⟨Z906,(R Z4913 u78 78),Z906,Z906⟩,⟨Z1959,(R (R (R Z5422 u23 23) u86 86) u87 87),Z1959,Z1959⟩,⟨(R u113 Z2726 113),(R Z6851 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3617,(R (R Z7433 u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R Z7650 u92 92),(R u65 Z69 65)⟩,⟨Z1245,(R Z5057 u78 78),Z1245,Z1245⟩,⟨(R u106 Z2201 106),Z5630,(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨Z2946,Z7012,Z2946,Z2946⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4238,(R (R Z7814 u64 64) u128 128),(R (R Z350 u72 72) u87 87)⟩,⟨Z1430,(R Z5168 u78 78),Z1430,Z1430⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5833,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3158,Z7240,Z3158,Z3158⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4575,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u106 Z1775 106),Z5290,(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u113 Z2605 113),(R (R Z6669 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3437,(R (R Z7354 u16 16) u92 92),Z3437,Z3437⟩⟩,⟨⟨Z990,Z4935,Z990,Z990⟩,⟨Z1987,(R Z5483 u86 86),Z1987,Z1987⟩,⟨Z2774,Z6905,Z2774,Z2774⟩,⟨Z3670,(R Z7456 u30 30),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,(R Z4052 u78 78),(R (R Z7681 u64 64) u128 128),Z141⟩,⟨Z1311,(R Z5079 u78 78),Z1311,Z1311⟩,⟨(R u107 Z2235 107),Z5756,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2985,(R Z7064 u16 16),Z2985,Z2985⟩⟩,⟨⟨Z406,(R Z4337 u86 86),Z406,Z406⟩,⟨Z1572,(R Z5192 u78 78),Z1572,Z1572⟩,⟨(R (R Z2484 u108 108) u128 128),Z5869,(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,⟨(R Z3210 u128 128),(R Z7293 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4632,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1851,(R (R (R Z5313 u23 23) u86 86) u87 87),Z1851,Z1851⟩,⟨Z2653,(R Z6765 u16 16),Z2653,Z2653⟩,⟨Z3491,(R Z7379 u16 16),Z3491,Z3491⟩⟩,⟨⟨Z1006,(R Z4962 u86 86),Z1006,Z1006⟩,⟨Z2025,(R (R Z5517 u23 23) u87 87),Z2025,Z2025⟩,⟨Z2816,(R Z6930 u16 16),Z2816,Z2816⟩,⟨Z3735,(R (R Z7511 u64 64) u128 128),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,Z7580,(R u65 Z23 65)⟩,⟨(R Z1065 u23 23),Z5013,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2060,(R (R Z5568 u23 23) u87 87),Z2060,Z2060⟩,⟨Z2856,Z6967,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z221 65),(R Z4124 u78 78),(R (R Z7736 u30 30) u92 92),(R u65 Z221 65)⟩,⟨Z1353,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1353,Z1353⟩,⟨(R u45 Z2310 45),Z5786,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3047 u91 91),(R Z7176 u16 16),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z512,(R (R Z4401 u23 23) u87 87),Z512,Z512⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5226 u23 23) u87 87),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2521 113),(R Z6248 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3324,(R Z7318 u16 16),Z3324,Z3324⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4720,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u45 Z1892 45),Z5395,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),(R Z6820 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3574,Z7415,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3845,Z7628,(R u1 Z40 1)⟩,⟨(R Z1119 u30 30),Z5040,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2087,Z5613,Z2087,Z2087⟩,⟨(R Z2887 u128 128),(R (R Z6991 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z4196 u86 86),(R Z7777 u30 30),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u27 Z1417 27),(R Z5153 u78 78),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u45 Z2332 45),Z5814,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3108 45),Z7215,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z586 u16 16),Z4454,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5273,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6497 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3395,(R Z7337 u16 16),Z3395,Z3395⟩⟩,⟨⟨(R Z930 u86 86),(R Z4919 u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1967,(R (R (R Z5427 u23 23) u86 86) u87 87),Z1967,Z1967⟩,⟨Z2748,(R (R Z6877 u64 64) u128 128),Z2748,Z2748⟩,⟨Z3632,Z7440,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3877,(R Z7655 u30 30),(R u1 Z89 1)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5063 u78 78),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R (R u106 (R Z2205 u105 105) 106) u108 108),Z5636,(R (R u106 (R Z2205 u105 105) 106) u108 108),(R (R u106 (R Z2205 u105 105) 106) u108 108)⟩,⟨Z2968,Z7027,Z2968,Z2968⟩⟩,⟨⟨(R u8 Z357 8),Z4248,(R (R Z7841 u64 64) u128 128),(R u8 Z357 8)⟩,⟨(R u29 Z1477 29),(R Z5173 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5837,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7248 u30 30) u92 92),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4584,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u43 Z1792 43),Z5296,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2617 113),Z6716,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3454,(R (R Z7360 u16 16) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z994,Z4943,Z994,Z994⟩,⟨Z1991,(R Z5491 u86 86),Z1991,Z1991⟩,⟨(R Z2783 u86 86),(R (R Z6916 u64 64) u128 128),(R Z2783 u86 86),(R Z2783 u86 86)⟩,⟨Z3675,Z7464,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4066 u23 23) u87 87),(R (R Z7687 u64 64) u128 128),(R u8 Z159 8)⟩,⟨Z1321,(R Z5085 u78 78),Z1321,Z1321⟩,⟨(R u107 Z2239 107),Z5760,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u106 Z2989 106),(R Z7098 u30 30),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4350 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1578 27),Z5203,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u49 Z2505 49),Z5953,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3235 u64 64),(R (R Z7297 u16 16) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z753,Z4642,Z753,Z753⟩,⟨Z1859,(R (R Z5335 u23 23) u87 87),Z1859,Z1859⟩,⟨Z2662,(R (R Z6769 u16 16) u92 92),Z2662,Z2662⟩,⟨Z3500,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨Z1016,(R (R Z4969 u23 23) u87 87),Z1016,Z1016⟩,⟨Z2043,(R (R Z5542 u23 23) u87 87),Z2043,Z2043⟩,⟨Z2827,Z6935,Z2827,Z2827⟩,⟨Z3759,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R Z7589 u92 92),(R u65 Z27 65)⟩,⟨(R (R Z1093 u86 86) u93 93),Z5019,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u8 Z2065 8),(R (R Z5578 u23 23) u87 87),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2865 u64 64),(R Z6972 u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z7744 u92 92),(R u65 Z231 65)⟩,⟨(R Z1357 u92 92),(R (R (R Z5114 u23 23) u78 78) u87 87),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2315 109),Z5792,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3073 u64 64),(R Z7184 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4406 u23 23) u87 87),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5232 u23 23) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z6320,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3328,(R (R Z7322 u16 16) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4732,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1924 109),Z5410,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),Z6824,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3589,Z7423,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z7639,(R u1 Z45 1)⟩,⟨(R u8 Z1215 8),Z5049,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2097 u72 72),Z5617,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2892 u128 128),(R Z6997 u92 92),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4204,(R Z7783 u30 30),(R (R Z298 u78 78) u86 86)⟩,⟨(R u27 Z1421 27),(R Z5157 u78 78),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u45 Z2339 45),Z5819,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 Z3117 45),Z7225,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z590 u16 16),Z4462,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1731,Z5278,Z1731,Z1731⟩,⟨(R u113 Z2558 113),(R (R (R Z6565 u64 64) u92 92) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3415,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R Z934 u86 86),(R (R Z4923 u23 23) u87 87),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1979,(R Z5438 u86 86),Z1979,Z1979⟩,⟨Z2755,Z6889,Z2755,Z2755⟩,⟨Z3639,(R Z7445 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,Z7662,(R u65 Z115 65)⟩,⟨(R (R Z1301 u91 91) u93 93),(R Z5068 u78 78),(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u43 Z2213 43),Z5645,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2973,(R (R Z7036 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u8 Z365 8),Z4296,(R (R Z7851 u64 64) u128 128),(R u8 Z365 8)⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z5177 u78 78),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R Z2456 u64 64),Z5849,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3193,(R (R (R Z7256 u64 64) u92 92) u128 128),Z3193,Z3193⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4596,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u107 Z1818 107),Z5305,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2645,Z6727,Z2645,Z2645⟩,⟨Z3460,(R (R Z7364 u16 16) u30 30),Z3460,Z3460⟩⟩,⟨⟨Z998,Z4949,Z998,Z998⟩,⟨Z1995,(R Z5503 u86 86),Z1995,Z1995⟩,⟨Z2787,(R Z6920 u16 16),Z2787,Z2787⟩,⟨Z3683,(R (R Z7485 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z175,Z4084,(R Z7695 u92 92),Z175⟩,⟨(R Z1329 u30 30),(R (R Z5093 u78 78) u86 86),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u43 Z2248 43),Z5765,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2999,(R (R Z7117 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z460,(R Z4358 u86 86),Z460,Z460⟩,⟨(R u29 (R u27 Z1585 27) 29),Z5207,(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,⟨(R u113 Z2509 113),Z6036,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3250,(R Z7302 u16 16),Z3250,Z3250⟩⟩,⟨⟨Z772,Z4656,Z772,Z772⟩,⟨Z1863,Z5344,Z1863,Z1863⟩,⟨Z2667,(R Z6775 u16 16),Z2667,Z2667⟩,⟨Z3517,(R Z7393 u16 16),Z3517,Z3517⟩⟩,⟨⟨Z1022,(R (R Z4975 u23 23) u87 87),Z1022,Z1022⟩,⟨Z2048,(R (R Z5547 u23 23) u87 87),Z2048,Z2048⟩,⟨(R Z2836 u87 87),Z6940,(R Z2836 u87 87),(R Z2836 u87 87)⟩,⟨Z3763,(R (R Z7545 u64 64) u128 128),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R Z7569 u30 30),(R u1 Z4 1)⟩,⟨Z1034,Z4983,Z1034,Z1034⟩,⟨(R u8 Z2053 8),(R (R Z5556 u23 23) u87 87),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2843,(R Z6950 u30 30),Z2843,Z2843⟩⟩,⟨⟨(R Z190 u72 72),Z4104,(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z190 u72 72)⟩,⟨Z1340,(R (R Z5099 u78 78) u86 86),Z1340,Z1340⟩,⟨(R u45 Z2298 45),Z5771,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u43 (R u27 Z3015 27) 43),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4370 u23 23) u87 87),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R (R Z1620 u87 87) u91 91) u93 93),(R Z5215 u86 86),(R (R (R Z1620 u87 87) u91 91) u93 93),(R (R (R Z1620 u87 87) u91 91) u93 93)⟩,⟨(R u113 Z2514 113),Z6072,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3262 u128 128),(R Z7308 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z809,Z4704,Z809,Z809⟩,⟨Z1882,Z5350,Z1882,Z1882⟩,⟨Z2673,Z6789,Z2673,Z2673⟩,⟨Z3545,Z7405,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R Z7598 u30 30),(R u65 Z32 65)⟩,⟨Z1101,Z5028,Z1101,Z1101⟩,⟨Z2076,(R (R Z5583 u23 23) u87 87),Z2076,Z2076⟩,⟨Z2872,Z6978,Z2872,Z2872⟩⟩,⟨⟨(R u8 Z249 8),(R Z4158 u78 78),(R Z7763 u92 92),(R u8 Z249 8)⟩,⟨(R u27 Z1381 27),(R Z5122 u78 78),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u109 Z2321 109),Z5800,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3078 u64 64),Z7191,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4418 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1665,Z5242,Z1665,Z1665⟩,⟨(R u49 Z2531 49),Z6444,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3359,(R Z7328 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z894,(R Z4908 u78 78),Z894,Z894⟩,⟨Z1943,Z5416,Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3614,Z7429,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R Z7646 u92 92),(R u65 Z66 65)⟩,⟨(R u8 Z1220 8),Z5054,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5625,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u113 Z2934 113),(R Z7004 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4224,(R (R (R Z7795 u30 30) u64 64) u128 128),(R (R Z347 u72 72) u87 87)⟩,⟨Z1427,(R Z5164 u78 78),Z1427,Z1427⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5830,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u109 Z3143 109),Z7236,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4560,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u106 Z1768 106),Z5287,(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u113 Z2602 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3433,(R Z7349 u16 16),Z3433,Z3433⟩⟩,⟨⟨(R Z985 u87 87),Z4932,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1984,(R Z5477 u86 86),Z1984,Z1984⟩,⟨Z2768,(R (R Z6900 u64 64) u128 128),Z2768,Z2768⟩,⟨Z3658,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,Z7673,(R u65 Z127 65)⟩,⟨Z1307,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1307,Z1307⟩,⟨(R u43 Z2223 43),Z5651,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u106 Z2982 106),(R Z7056 u16 16),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R (R Z4314 u23 23) u86 86) u87 87),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R Z5189 u78 78),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨Z2476,Z5864,Z2476,Z2476⟩,⟨(R Z3206 u128 128),Z7288,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z724,Z4616,Z724,Z724⟩,⟨Z1840,Z5310,Z1840,Z1840⟩,⟨Z2650,(R Z6748 u16 16),Z2650,Z2650⟩,⟨Z3467,(R Z7373 u16 16),Z3467,Z3467⟩⟩,⟨⟨Z1003,(R Z4958 u86 86),Z1003,Z1003⟩,⟨Z2020,(R (R Z5513 u23 23) u87 87),Z2020,Z2020⟩,⟨(R Z2809 u23 23),(R Z6925 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩,⟨Z3721,Z7504,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R (R Z7577 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z1040 u92 92),Z4988,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2057,(R (R Z5563 u23 23) u87 87),Z2057,Z2057⟩,⟨Z2850,(R Z6961 u92 92),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z195 1),Z4118,(R (R Z7729 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1350,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1350,Z1350⟩,⟨(R u45 Z2306 45),Z5783,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3033 107),(R Z7173 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4388 u23 23) u87 87),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R (R Z1624 u87 87) u91 91) u93 93),(R Z5221 u86 86),(R (R (R Z1624 u87 87) u91 91) u93 93),(R (R (R Z1624 u87 87) u91 91) u93 93)⟩,⟨(R u113 Z2518 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3319,(R Z7314 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4714,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R Z1888 u108 108),Z5389,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2677,(R Z6809 u30 30),Z2677,Z2677⟩,⟨Z3564,Z7412,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1108,Z5034,Z1108,Z1108⟩,⟨Z2081,Z5608,Z2081,Z2081⟩,⟨Z2879,(R Z6983 u30 30),Z2879,Z2879⟩⟩,⟨⟨(R u8 Z263 8),(R Z4180 u78 78),(R Z7772 u30 30),(R u8 Z263 8)⟩,⟨(R u27 Z1414 27),(R Z5148 u78 78),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 (R Z2328 u105 105) 109),Z5811,(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),Z7198,(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z565,Z4436,Z565,Z565⟩,⟨(R (R Z1677 u92 92) u128 128),Z5246,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2551 113),Z6464,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3392,(R (R Z7333 u16 16) u92 92),Z3392,Z3392⟩⟩,⟨⟨Z907,(R Z4914 u78 78),Z907,Z907⟩,⟨Z1962,(R (R (R Z5423 u23 23) u86 86) u87 87),Z1962,Z1962⟩,⟨Z2734,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2734,Z2734⟩,⟨Z3618,(R Z7434 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R (R (R Z7651 u64 64) u92 92) u128 128),(R u65 Z70 65)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R Z5058 u78 78) u86 86),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R (R u106 (R Z2202 u105 105) 106) u108 108),Z5631,(R (R u106 (R Z2202 u105 105) 106) u108 108),(R (R u106 (R Z2202 u105 105) 106) u108 108)⟩,⟨Z2947,(R (R Z7015 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4240,(R (R Z7816 u64 64) u128 128),(R (R Z351 u72 72) u87 87)⟩,⟨Z1431,(R Z5169 u78 78),Z1431,Z1431⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5834,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3179 u64 64),Z7244,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z618,Z4576,Z618,Z618⟩,⟨Z1780,Z5291,Z1780,Z1780⟩,⟨(R u113 Z2613 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3439,(R (R Z7356 u16 16) u92 92),Z3439,Z3439⟩⟩,⟨⟨Z991,Z4936,Z991,Z991⟩,⟨Z1988,(R Z5484 u86 86),Z1988,Z1988⟩,⟨Z2777,(R Z6907 u92 92),Z2777,Z2777⟩,⟨Z3671,(R Z7457 u30 30),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4056,Z7683,(R u8 Z146 8)⟩,⟨Z1315,(R Z5080 u78 78),Z1315,Z1315⟩,⟨(R u107 Z2236 107),Z5757,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u106 Z2986 106),(R Z7066 u16 16),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4338 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 (R u27 Z1573 27) 29),(R (R Z5194 u23 23) u87 87),(R u29 (R u27 Z1573 27) 29),(R u29 (R u27 Z1573 27) 29)⟩,⟨(R u49 Z2490 49),Z5870,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3211,(R Z7294 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R Z749 u16 16),Z4636,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1853,(R (R Z5327 u23 23) u87 87),Z1853,Z1853⟩,⟨Z2654,(R Z6766 u16 16),Z2654,Z2654⟩,⟨Z3495,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z1007,(R Z4963 u86 86),Z1007,Z1007⟩,⟨Z2032,(R (R Z5518 u23 23) u87 87),Z2032,Z2032⟩,⟨Z2818,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2818,Z2818⟩,⟨Z3739,(R (R Z7522 u30 30) u92 92),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,Z7584,(R u65 Z24 65)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),Z5014,(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨(R u8 Z2062 8),(R (R Z5569 u23 23) u87 87),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2859,Z6969,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z225 65),(R Z4128 u78 78),(R (R Z7737 u30 30) u92 92),(R u65 Z225 65)⟩,⟨(R Z1354 u92 92),(R (R (R Z5111 u23 23) u78 78) u87 87),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2311 45),Z5787,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3052,(R (R Z7178 u16 16) u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4402 u23 23) u87 87),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5227 u23 23) u87 87),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2522,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2522,Z2522⟩,⟨Z3325,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4722,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1905 45),Z5396,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2687 49),Z6821,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3575,Z7419,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3847,(R (R Z7629 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1201,Z5041,Z1201,Z1201⟩,⟨Z2089,Z5614,Z2089,Z2089⟩,⟨(R Z2888 u128 128),(R (R Z6992 u30 30) u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4198 u23 23) u87 87),(R Z7778 u30 30),(R (R Z295 u72 72) u78 78)⟩,⟨(R u27 Z1418 27),(R Z5154 u78 78),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2333 45),Z5815,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 Z3111 45),(R Z7217 u92 92),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z587 u16 16),Z4456,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5274,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),Z6520,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3397,(R Z7338 u16 16),Z3397,Z3397⟩⟩,⟨⟨(R Z931 u86 86),(R Z4920 u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1968,(R (R (R Z5428 u23 23) u86 86) u87 87),Z1968,Z1968⟩,⟨Z2749,(R (R Z6880 u64 64) u128 128),Z2749,Z2749⟩,⟨Z3633,Z7442,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R Z7656 u30 30),(R u1 Z91 1)⟩,⟨Z1254,(R Z5064 u78 78),Z1254,Z1254⟩,⟨(R u106 (R Z2206 u105 105) 106),Z5637,(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,⟨(R Z2970 u42 42),(R (R Z7030 u64 64) u128 128),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u8 Z359 8),Z4252,(R (R Z7845 u64 64) u128 128),(R u8 Z359 8)⟩,⟨(R u29 Z1478 29),(R Z5174 u78 78),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5843,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7249 u92 92),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4586,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u43 Z1793 43),Z5297,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2628,Z6719,Z2628,Z2628⟩,⟨Z3455,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z995,Z4944,Z995,Z995⟩,⟨Z1992,(R Z5493 u86 86),Z1992,Z1992⟩,⟨(R Z2784 u86 86),(R Z6917 u16 16),(R Z2784 u86 86),(R Z2784 u86 86)⟩,⟨Z3677,(R (R Z7467 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4068 u23 23) u87 87),(R (R Z7688 u30 30) u92 92),(R u8 Z160 8)⟩,⟨Z1322,(R Z5087 u78 78),Z1322,Z1322⟩,⟨(R u107 Z2240 107),Z5761,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u106 Z2991 106),(R Z7109 u30 30),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4352 u86 86),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1579 27),Z5204,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2506 113),Z5972,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3236 u64 64),(R (R Z7298 u16 16) u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z755,Z4644,Z755,Z755⟩,⟨Z1860,(R (R Z5338 u23 23) u87 87),Z1860,Z1860⟩,⟨Z2663,(R (R Z6770 u16 16) u30 30),Z2663,Z2663⟩,⟨Z3501,(R Z7388 u16 16),Z3501,Z3501⟩⟩,⟨⟨Z1018,(R (R Z4970 u23 23) u87 87),Z1018,Z1018⟩,⟨Z2044,(R (R Z5543 u23 23) u87 87),Z2044,Z2044⟩,⟨Z2830,(R Z6936 u92 92),Z2830,Z2830⟩,⟨Z3760,(R Z7531 u30 30),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3818,(R Z7593 u92 92),(R u65 Z28 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5020,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2066,(R (R Z5579 u23 23) u87 87),Z2066,Z2066⟩,⟨(R Z2866 u64 64),(R Z6973 u30 30),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4140 u78 78),(R Z7746 u92 92),(R u65 Z232 65)⟩,⟨(R Z1359 u92 92),(R Z5117 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2316 109),Z5793,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3074 u64 64),(R Z7186 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4408 u23 23) u87 87),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5233 u23 23) u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2527 49),Z6336,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3339,(R (R Z7323 u16 16) u30 30),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4904 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1925 109),Z5411,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2712 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3591,(R Z7424 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,Z7641,(R u65 Z62 65)⟩,⟨Z1216,Z5050,Z1216,Z1216⟩,⟨(R Z2098 u72 72),Z5620,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u49 Z2902 49),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z4214,(R (R (R Z7786 u30 30) u64 64) u128 128),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R u27 Z1422 27),(R Z5158 u78 78),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5820,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7227,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z591 u16 16),Z4464,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1752 u42 42),Z5281,(R Z1752 u42 42),(R Z1752 u42 42)⟩,⟨Z2575,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2575,Z2575⟩,⟨Z3417,(R (R Z7343 u16 16) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z936,Z4924,Z936,Z936⟩,⟨Z1980,(R Z5440 u86 86),Z1980,Z1980⟩,⟨Z2756,Z6890,Z2756,Z2756⟩,⟨Z3641,(R Z7447 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,Z7663,(R u65 Z116 65)⟩,⟨(R (R Z1302 u91 91) u93 93),(R Z5069 u78 78),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u43 Z2214 43),Z5646,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u106 Z2975 106),(R Z7037 u16 16),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u8 Z366 8),Z4299,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R u29 Z1491 29) u30 30),(R Z5183 u78 78),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R Z2457 u16 16),Z5850,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3202,(R Z7261 u30 30),Z3202,Z3202⟩⟩,⟨⟨(R Z693 u16 16),Z4604,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1819 107),Z5306,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2646,(R (R Z6730 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3462,(R (R Z7365 u16 16) u30 30),Z3462,Z3462⟩⟩,⟨⟨Z999,Z4951,Z999,Z999⟩,⟨Z1996,(R Z5505 u86 86),Z1996,Z1996⟩,⟨Z2790,(R Z6921 u16 16),Z2790,Z2790⟩,⟨Z3684,(R (R Z7488 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z176,Z4088,(R (R (R Z7696 u64 64) u92 92) u128 128),Z176⟩,⟨(R Z1330 u30 30),(R (R Z5094 u78 78) u86 86),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2249 43),Z5766,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3002 43),(R Z7133 u92 92),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z470,(R Z4359 u86 86),Z470,Z470⟩,⟨(R u29 Z1588 29),(R (R (R Z5208 u23 23) u86 86) u87 87),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2510 113),(R Z6037 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3252,(R Z7303 u16 16),Z3252,Z3252⟩⟩,⟨⟨Z773,Z4666,Z773,Z773⟩,⟨Z1864,Z5345,Z1864,Z1864⟩,⟨Z2668,(R Z6777 u16 16),Z2668,Z2668⟩,⟨Z3519,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3519,Z3519⟩⟩,⟨⟨Z1025,(R (R Z4976 u23 23) u87 87),Z1025,Z1025⟩,⟨Z2049,(R (R Z5548 u23 23) u87 87),Z2049,Z2049⟩,⟨(R Z2837 u87 87),Z6942,(R Z2837 u87 87),(R Z2837 u87 87)⟩,⟨Z3764,Z7553,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,Z7570,(R u1 Z8 1)⟩,⟨(R Z1036 u92 92),Z4984,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2054,(R (R Z5557 u23 23) u87 87),Z2054,Z2054⟩,⟨Z2844,Z6951,Z2844,Z2844⟩⟩,⟨⟨(R Z192 u72 72),Z4108,Z7708,(R Z192 u72 72)⟩,⟨Z1341,(R (R Z5101 u78 78) u86 86),Z1341,Z1341⟩,⟨(R u45 Z2299 45),Z5772,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7151 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4372 u23 23) u87 87),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z5217 u86 86),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u113 Z2515 113),Z6073,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3263,(R Z7309 u16 16),Z3263,Z3263⟩⟩,⟨⟨Z810,Z4708,Z810,Z810⟩,⟨(R Z1884 u108 108),Z5351,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2674,(R (R Z6792 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3546,Z7406,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R Z7599 u30 30),(R u65 Z34 65)⟩,⟨Z1102,Z5031,Z1102,Z1102⟩,⟨Z2077,(R (R Z5584 u23 23) u87 87),Z2077,Z2077⟩,⟨Z2873,Z6980,Z2873,Z2873⟩⟩,⟨⟨(R u8 Z258 8),(R Z4160 u78 78),(R Z7764 u92 92),(R u8 Z258 8)⟩,⟨(R u27 Z1382 27),(R Z5123 u78 78),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u109 Z2325 109),Z5801,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7192 u92 92),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4420 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5243,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2532 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3372,(R Z7330 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z895,(R Z4911 u78 78),Z895,Z895⟩,⟨Z1953,(R (R (R Z5418 u23 23) u86 86) u87 87),Z1953,Z1953⟩,⟨(R u113 Z2720 113),(R Z6849 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3615,Z7430,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R Z7647 u92 92),(R u65 Z67 65)⟩,⟨(R u8 Z1221 8),Z5055,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5628,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2937 113),(R Z7005 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z348 u72 72),Z4234,(R (R (R Z7796 u30 30) u64 64) u128 128),(R Z348 u72 72)⟩,⟨Z1428,(R Z5165 u78 78),Z1428,Z1428⟩,⟨(R u109 Z2363 109),Z5831,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3145 109),(R (R Z7237 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4572,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u106 Z1771 106),Z5288,(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u113 Z2603 113),Z6616,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3434,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z4933,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1985,(R Z5478 u86 86),Z1985,Z1985⟩,⟨Z2771,(R Z6901 u16 16),Z2771,Z2771⟩,⟨Z3660,(R Z7454 u30 30),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3942,(R (R Z7677 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1309,(R Z5075 u78 78),Z1309,Z1309⟩,⟨(R u43 Z2224 43),Z5652,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2983,(R (R Z7058 u16 16) u92 92),Z2983,Z2983⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R (R Z4316 u23 23) u86 86) u87 87),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R Z5190 u78 78),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5866,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3207 u128 128),(R (R Z7289 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4620,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1849,Z5311,Z1849,Z1849⟩,⟨Z2651,Z6752,Z2651,Z2651⟩,⟨Z3488,(R Z7374 u16 16),Z3488,Z3488⟩⟩,⟨⟨Z1004,(R Z4959 u86 86),Z1004,Z1004⟩,⟨Z2021,(R (R Z5514 u23 23) u87 87),Z2021,Z2021⟩,⟨(R Z2810 u23 23),(R Z6927 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩,⟨Z3722,Z7506,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R Z7578 u92 92),(R u65 Z21 65)⟩,⟨(R Z1041 u92 92),Z4990,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u8 Z2058 8),(R (R Z5564 u23 23) u87 87),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2852,(R Z6962 u30 30),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z200 1),Z4120,(R (R Z7732 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1351,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1351,Z1351⟩,⟨(R u45 Z2308 45),Z5784,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3037 107),(R Z7174 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4392 u23 23) u87 87),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1625,(R (R Z5222 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u113 Z2519 113),(R Z6236 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3321,(R Z7315 u16 16),Z3321,Z3321⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4716,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R Z1889 u108 108),Z5393,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2679,Z6818,Z2679,Z2679⟩,⟨Z3566,(R Z7413 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3842,Z7608,(R u1 Z38 1)⟩,⟨Z1111,Z5035,Z1111,Z1111⟩,⟨Z2083,Z5609,Z2083,Z2083⟩,⟨Z2882,Z6984,Z2882,Z2882⟩⟩,⟨⟨Z267,(R Z4184 u78 78),(R (R (R Z7775 u30 30) u64 64) u128 128),Z267⟩,⟨(R u27 Z1415 27),(R Z5149 u78 78),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨Z2329,Z5812,Z2329,Z2329⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),Z7200,(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z573,Z4450,Z573,Z573⟩,⟨Z1678,Z5269,Z1678,Z1678⟩,⟨(R u113 Z2552 113),Z6488,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3393,(R (R Z7334 u16 16) u30 30),Z3393,Z3393⟩⟩,⟨⟨Z923,(R Z4917 u78 78),Z923,Z923⟩,⟨Z1964,(R (R (R Z5424 u23 23) u86 86) u87 87),Z1964,Z1964⟩,⟨Z2736,(R (R Z6862 u64 64) u128 128),Z2736,Z2736⟩,⟨Z3619,(R Z7435 u30 30),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R Z7653 u30 30),(R u65 Z71 65)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z5059 u23 23) u78 78) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R (R u106 (R Z2203 u105 105) 106) u108 108),Z5634,(R (R u106 (R Z2203 u105 105) 106) u108 108),(R (R u106 (R Z2203 u105 105) 106) u108 108)⟩,⟨Z2957,Z7023,Z2957,Z2957⟩⟩,⟨⟨(R u8 Z354 8),Z4244,(R (R Z7817 u64 64) u128 128),(R u8 Z354 8)⟩,⟨Z1432,(R Z5170 u78 78),Z1432,Z1432⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5835,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7246,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4578,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1784,Z5294,Z1784,Z1784⟩,⟨(R u113 Z2614 113),Z6713,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3451,(R (R Z7357 u16 16) u92 92),Z3451,Z3451⟩⟩,⟨⟨Z992,(R (R Z4938 u23 23) u87 87),Z992,Z992⟩,⟨Z1989,(R Z5485 u86 86),Z1989,Z1989⟩,⟨Z2781,Z6913,Z2781,Z2781⟩,⟨Z3672,(R Z7459 u30 30),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4060,(R (R Z7684 u64 64) u128 128),(R u8 Z152 8)⟩,⟨Z1316,(R Z5081 u78 78),Z1316,Z1316⟩,⟨(R u107 Z2237 107),Z5758,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2987,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z434 65),(R Z4339 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1575 29),Z5195,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u49 Z2495 49),Z5871,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3232 u64 64),(R Z7295 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z750,Z4638,Z750,Z750⟩,⟨Z1856,(R (R Z5330 u23 23) u87 87),Z1856,Z1856⟩,⟨Z2659,(R Z6767 u16 16),Z2659,Z2659⟩,⟨Z3496,(R Z7383 u16 16),Z3496,Z3496⟩⟩,⟨⟨Z1008,(R Z4965 u86 86),Z1008,Z1008⟩,⟨Z2034,(R (R Z5519 u23 23) u87 87),Z2034,Z2034⟩,⟨Z2819,Z6933,Z2819,Z2819⟩,⟨Z3756,(R Z7525 u92 92),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R (R Z7587 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z5017,(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z2063,(R (R Z5570 u23 23) u87 87),Z2063,Z2063⟩,⟨(R Z2861 u64 64),(R (R Z6970 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4132 u78 78) u86 86),(R (R Z7739 u30 30) u92 92),(R u65 Z226 65)⟩,⟨(R Z1355 u92 92),(R (R (R Z5112 u23 23) u78 78) u87 87),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2312 45),Z5788,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3061,(R (R Z7179 u16 16) u30 30),Z3061,Z3061⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4403 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5230 u23 23) u87 87),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2523 49),Z6304,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3326,(R Z7320 u16 16),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4724,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1913,Z5408,Z1913,Z1913⟩,⟨(R u49 Z2688 49),Z6822,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3578,Z7421,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3848,(R Z7633 u92 92),(R u1 Z42 1)⟩,⟨Z1212,Z5047,Z1212,Z1212⟩,⟨Z2092,Z5615,Z2092,Z2092⟩,⟨(R Z2890 u128 128),(R Z6993 u92 92),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z4200 u23 23) u87 87),(R (R (R Z7781 u30 30) u64 64) u128 128),(R (R Z296 u72 72) u86 86)⟩,⟨(R u27 Z1419 27),(R Z5155 u78 78),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2337 45),Z5816,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3113 45),(R Z7218 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z588 u16 16),Z4458,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5275,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3399,(R Z7339 u16 16),Z3399,Z3399⟩⟩,⟨⟨(R Z932 u86 86),Z4921,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1973,(R (R (R Z5429 u23 23) u86 86) u87 87),Z1973,Z1973⟩,⟨Z2750,(R Z6885 u16 16),Z2750,Z2750⟩,⟨Z3635,(R (R Z7443 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R Z5065 u78 78),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u43 Z2210 43),Z5643,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2971 u42 42),(R (R Z7033 u64 64) u128 128),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4260 u23 23) u87 87),(R (R Z7847 u64 64) u128 128),(R u8 Z360 8)⟩,⟨(R u29 Z1479 29),(R Z5175 u78 78),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5847,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3189,(R Z7253 u92 92),Z3189,Z3189⟩⟩,⟨⟨(R u109 Z659 109),Z4588,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1804 43),Z5303,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2640,(R Z6721 u92 92),Z2640,Z2640⟩,⟨Z3456,(R (R Z7362 u16 16) u30 30),Z3456,Z3456⟩⟩,⟨⟨Z996,Z4947,Z996,Z996⟩,⟨Z1993,(R Z5499 u86 86),Z1993,Z1993⟩,⟨(R Z2785 u86 86),(R Z6918 u16 16),(R Z2785 u86 86),(R Z2785 u86 86)⟩,⟨Z3680,(R (R Z7478 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z161,Z4072,(R Z7689 u92 92),Z161⟩,⟨Z1323,(R (R (R (R Z5088 u23 23) u78 78) u86 86) u87 87),Z1323,Z1323⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u108 108),Z5763,(R (R u107 (R Z2241 u105 105) 107) u108 108),(R (R u107 (R Z2241 u105 105) 107) u108 108)⟩,⟨(R u106 Z2992 106),Z7110,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4356 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1582,Z5205,Z1582,Z1582⟩,⟨(R u113 Z2507 113),Z5984,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3237,(R Z7299 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z756,Z4646,Z756,Z756⟩,⟨Z1861,(R (R Z5339 u23 23) u87 87),Z1861,Z1861⟩,⟨Z2665,(R Z6773 u16 16),Z2665,Z2665⟩,⟨Z3505,(R Z7390 u16 16),Z3505,Z3505⟩⟩,⟨⟨Z1019,(R (R Z4971 u23 23) u87 87),Z1019,Z1019⟩,⟨Z2046,(R (R Z5544 u23 23) u87 87),Z2046,Z2046⟩,⟨Z2834,(R Z6937 u30 30),Z2834,Z2834⟩,⟨Z3761,(R Z7534 u30 30),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7595 u92 92),(R u65 Z29 65)⟩,⟨Z1096,Z5025,Z1096,Z1096⟩,⟨(R u8 Z2067 8),(R (R Z5580 u23 23) u87 87),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2867,Z6974,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z237 65),(R Z4150 u78 78),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u65 Z237 65)⟩,⟨(R u27 Z1361 27),(R Z5118 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2317 109),Z5794,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3075 u64 64),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z4412 u23 23) u87 87),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1653,(R (R Z5234 u23 23) u87 87),Z1653,Z1653⟩,⟨(R u49 Z2528 49),(R (R Z6348 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3351,(R Z7324 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4905 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1930 109),Z5413,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),Z6831,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3595,(R Z7425 u30 30),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R (R Z7642 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u8 Z1217 8),Z5051,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2099 u72 72),Z5621,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u113 Z2924 113),(R Z7001 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z300,Z4216,(R Z7789 u30 30),Z300⟩,⟨(R u27 Z1423 27),(R Z5161 u78 78),(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨(R u109 Z2357 109),Z5821,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3134 109),(R Z7228 u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z592,Z4468,Z592,Z592⟩,⟨Z1754,Z5282,Z1754,Z1754⟩,⟨(R u49 Z2576 49),(R Z6581 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3418,(R (R Z7344 u16 16) u30 30),Z3418,Z3418⟩⟩,⟨⟨(R Z959 u23 23),Z4928,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1981,(R Z5442 u86 86),Z1981,Z1981⟩,⟨Z2757,(R Z6892 u30 30),Z2757,Z2757⟩,⟨Z3653,(R Z7448 u92 92),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R (R Z7666 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R Z1304 u91 91),(R Z5070 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2216 43),Z5647,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2976,(R Z7053 u16 16),Z2976,Z2976⟩⟩,⟨⟨(R u8 Z369 8),Z4310,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1558,(R Z5184 u78 78),Z1558,Z1558⟩,⟨(R (R Z2458 u16 16) u64 64),Z5851,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3203,(R Z7263 u30 30),Z3203,Z3203⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4608,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u107 Z1828 107),Z5307,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2647,(R Z6732 u16 16),Z2647,Z2647⟩,⟨Z3463,(R (R Z7366 u16 16) u30 30),Z3463,Z3463⟩⟩,⟨⟨Z1000,(R (R (R Z4952 u23 23) u86 86) u87 87),Z1000,Z1000⟩,⟨Z2006,(R Z5507 u86 86),Z2006,Z2006⟩,⟨Z2795,(R (R Z6922 u16 16) u92 92),Z2795,Z2795⟩,⟨Z3688,Z7490,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z187,Z4092,(R Z7697 u30 30),Z187⟩,⟨(R Z1333 u30 30),(R (R Z5095 u78 78) u86 86),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2250 43),Z5767,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3005 43),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z471,(R Z4360 u86 86),Z471,Z471⟩,⟨(R u27 Z1591 27),(R Z5209 u86 86),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2511 113),(R Z6040 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3258 u128 128),(R Z7305 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z774,Z4696,Z774,Z774⟩,⟨Z1875,Z5347,Z1875,Z1875⟩,⟨Z2669,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2669,Z2669⟩,⟨Z3521,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3521,Z3521⟩⟩,⟨⟨Z1027,(R (R Z4977 u23 23) u87 87),Z1027,Z1027⟩,⟨Z2050,(R (R Z5549 u23 23) u87 87),Z2050,Z2050⟩,⟨(R Z2838 u87 87),Z6944,(R Z2838 u87 87),(R Z2838 u87 87)⟩,⟨Z3765,Z7561,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3793,Z7574,(R u1 Z18 1)⟩,⟨(R Z1037 u92 92),Z4986,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2055,(R (R Z5558 u23 23) u87 87),Z2055,Z2055⟩,⟨Z2846,Z6959,Z2846,Z2846⟩⟩,⟨⟨(R Z193 u72 72),Z4112,(R (R Z7711 u64 64) u128 128),(R Z193 u72 72)⟩,⟨Z1342,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1342,Z1342⟩,⟨(R u45 Z2300 45),Z5773,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3028 107),(R (R Z7162 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z499,(R (R Z4382 u23 23) u87 87),Z499,Z499⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z5218 u86 86),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2516 113),Z6085,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3317,(R (R Z7310 u16 16) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z813,Z4710,Z813,Z813⟩,⟨(R Z1885 u108 108),Z5382,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2675,(R (R Z6805 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3547,(R (R Z7410 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3829,(R Z7600 u30 30),Z35⟩,⟨Z1105,Z5032,Z1105,Z1105⟩,⟨Z2078,(R (R Z5585 u23 23) u87 87),Z2078,Z2078⟩,⟨Z2876,(R (R Z6981 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u8 Z261 8),(R Z4172 u78 78),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u8 Z261 8)⟩,⟨(R u27 Z1383 27),(R Z5124 u78 78),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 Z2326 109),Z5807,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z7193 u30 30),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4430,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5244,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2549 113),Z6452,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3375,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z905,(R Z4912 u78 78),Z905,Z905⟩,⟨Z1955,(R (R (R Z5421 u23 23) u86 86) u87 87),Z1955,Z1955⟩,⟨(R u113 Z2725 113),(R Z6850 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3616,Z7432,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R Z7648 u92 92),(R u65 Z68 65)⟩,⟨(R Z1223 u23 23),Z5056,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5629,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2942 u105 105),(R (R (R Z7008 u30 30) u64 64) u128 128),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4236,(R (R Z7807 u64 64) u128 128),(R (R Z349 u72 72) u87 87)⟩,⟨Z1429,(R Z5167 u78 78),Z1429,Z1429⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5832,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3153 u93 93),(R Z7238 u92 92),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4573,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u106 Z1774 106),Z5289,(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u113 Z2604 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3436,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3436,Z3436⟩⟩,⟨⟨Z989,Z4934,Z989,Z989⟩,⟨Z1986,(R Z5480 u86 86),Z1986,Z1986⟩,⟨Z2772,Z6904,Z2772,Z2772⟩,⟨Z3665,(R Z7455 u30 30),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3962,Z7678,(R u65 Z130 65)⟩,⟨Z1310,(R Z5078 u78 78),Z1310,Z1310⟩,⟨(R u43 Z2225 43),Z5754,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u106 Z2984 106),(R Z7060 u16 16),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4336 u86 86),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R Z1571 u78 78) u86 86),(R Z5191 u78 78),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R Z2483 u108 108),Z5868,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R Z3208 u128 128),(R (R Z7292 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4624,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1850,Z5312,Z1850,Z1850⟩,⟨Z2652,(R Z6764 u16 16),Z2652,Z2652⟩,⟨Z3489,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z1005,(R Z4961 u86 86),Z1005,Z1005⟩,⟨Z2022,(R (R Z5516 u23 23) u87 87),Z2022,Z2022⟩,⟨Z2815,(R Z6928 u16 16),Z2815,Z2815⟩,⟨Z3733,Z7507,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R Z7579 u30 30),(R u65 Z22 65)⟩,⟨Z1042,Z5012,Z1042,Z1042⟩,⟨(R u8 Z2059 8),(R (R Z5565 u23 23) u87 87),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2853,Z6963,Z2853,Z2853⟩⟩,⟨⟨(R u1 Z206 1),(R Z4122 u78 78),(R (R Z7733 u30 30) u92 92),(R u1 Z206 1)⟩,⟨Z1352,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1352,Z1352⟩,⟨(R u45 Z2309 45),Z5785,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3042 107),(R Z7175 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4396 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1630,(R (R Z5225 u23 23) u87 87),Z1630,Z1630⟩,⟨(R u113 Z2520 113),(R Z6244 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3322,(R Z7316 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4718,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1890,Z5394,Z1890,Z1890⟩,⟨Z2680,(R Z6819 u92 92),Z2680,Z2680⟩,⟨Z3572,(R Z7414 u30 30),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3843,(R (R Z7611 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1114,Z5039,Z1114,Z1114⟩,⟨Z2086,Z5610,Z2086,Z2086⟩,⟨Z2885,Z6988,Z2885,Z2885⟩⟩,⟨⟨Z272,(R Z4188 u78 78),(R Z7776 u30 30),Z272⟩,⟨(R u27 Z1416 27),(R Z5150 u78 78),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2331 45),Z5813,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,(R (R Z7201 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z579,Z4452,Z579,Z579⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5270,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3394,(R Z7335 u16 16),Z3394,Z3394⟩⟩,⟨⟨Z924,(R Z4918 u78 78),Z924,Z924⟩,⟨Z1965,(R (R (R Z5426 u23 23) u86 86) u87 87),Z1965,Z1965⟩,⟨Z2745,(R (R Z6873 u64 64) u128 128),Z2745,Z2745⟩,⟨Z3620,Z7436,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3876,(R Z7654 u30 30),Z88⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R Z5060 u78 78),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R (R u106 (R Z2204 u105 105) 106) u108 108),Z5635,(R (R u106 (R Z2204 u105 105) 106) u108 108),(R (R u106 (R Z2204 u105 105) 106) u108 108)⟩,⟨Z2959,(R (R Z7026 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u8 Z356 8),Z4246,(R (R Z7836 u64 64) u128 128),(R u8 Z356 8)⟩,⟨Z1433,(R Z5171 u78 78),Z1433,Z1433⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5836,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7247 u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4582,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u43 Z1789 43),Z5295,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),(R Z6715 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3452,(R (R Z7358 u16 16) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z993,Z4939,Z993,Z993⟩,⟨Z1990,(R Z5487 u86 86),Z1990,Z1990⟩,⟨(R Z2782 u86 86),Z6915,(R Z2782 u86 86),(R Z2782 u86 86)⟩,⟨Z3674,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4061 u86 86),(R (R Z7686 u64 64) u128 128),(R u8 Z158 8)⟩,⟨Z1317,(R Z5083 u78 78),Z1317,Z1317⟩,⟨(R u107 Z2238 107),Z5759,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u106 Z2988 106),Z7091,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4340 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u29 Z1576 29),Z5198,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u49 Z2496 49),Z5872,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3234 u64 64),(R Z7296 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z752,Z4640,Z752,Z752⟩,⟨Z1858,(R (R Z5331 u23 23) u87 87),Z1858,Z1858⟩,⟨Z2661,(R Z6768 u16 16),Z2661,Z2661⟩,⟨Z3498,(R Z7384 u16 16),Z3498,Z3498⟩⟩,⟨⟨Z1009,(R (R Z4966 u23 23) u87 87),Z1009,Z1009⟩,⟨Z2041,(R (R Z5520 u23 23) u87 87),Z2041,Z2041⟩,⟨Z2821,Z6934,Z2821,Z2821⟩,⟨Z3758,(R Z7526 u92 92),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R (R Z7588 u30 30) u92 92),(R u65 Z26 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5018,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u8 Z2064 8),(R (R Z5577 u23 23) u87 87),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2864 u64 64),Z6971,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u65 Z227 65)⟩,⟨(R Z1356 u92 92),(R (R (R Z5113 u23 23) u78 78) u87 87),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2313 109),Z5789,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3067,(R Z7183 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4404 u23 23) u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5231 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2525 49),(R Z6312 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3327,(R Z7321 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4728,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1918 109),Z5409,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2694 49),Z6823,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3579,(R (R Z7422 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3849,Z7635,(R u1 Z44 1)⟩,⟨(R u8 Z1213 8),Z5048,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2096,Z5616,Z2096,Z2096⟩,⟨(R Z2891 u128 128),(R Z6996 u92 92),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z4202,(R Z7782 u30 30),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R u27 Z1420 27),(R Z5156 u78 78),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u45 Z2338 45),Z5818,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7223,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z589,Z4460,Z589,Z589⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5276,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6556 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3413,(R Z7341 u16 16),Z3413,Z3413⟩⟩,⟨⟨Z933,(R Z4922 u86 86),Z933,Z933⟩,⟨Z1975,(R (R (R Z5430 u23 23) u86 86) u87 87),Z1975,Z1975⟩,⟨Z2754,Z6888,Z2754,Z2754⟩,⟨Z3637,(R (R Z7444 u30 30) u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3880,Z7660,(R u1 Z102 1)⟩,⟨(R u29 (R u27 Z1267 27) 29),(R Z5066 u78 78),(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u43 Z2212 43),Z5644,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2972 u42 42),(R (R Z7035 u64 64) u128 128),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u8 Z363 8),Z4284,(R (R Z7850 u64 64) u128 128),(R u8 Z363 8)⟩,⟨(R (R u29 Z1489 29) u30 30),(R Z5176 u78 78),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨Z2435,Z5848,Z2435,Z2435⟩,⟨Z3191,(R Z7255 u92 92),Z3191,Z3191⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4592,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u107 Z1815 107),Z5304,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2642,(R Z6722 u30 30),Z2642,Z2642⟩,⟨Z3458,(R (R Z7363 u16 16) u30 30),Z3458,Z3458⟩⟩,⟨⟨Z997,Z4948,Z997,Z997⟩,⟨Z1994,(R Z5500 u86 86),Z1994,Z1994⟩,⟨(R Z2786 u86 86),(R Z6919 u16 16),(R Z2786 u86 86),(R Z2786 u86 86)⟩,⟨Z3682,Z7484,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z165,Z4082,(R Z7693 u92 92),Z165⟩,⟨Z1327,(R (R Z5089 u78 78) u86 86),Z1327,Z1327⟩,⟨(R u43 Z2247 43),Z5764,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2994,Z7112,Z2994,Z2994⟩⟩,⟨⟨Z459,(R Z4357 u86 86),Z459,Z459⟩,⟨(R u29 (R u27 Z1584 27) 29),Z5206,(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,⟨(R u113 Z2508 113),(R Z5992 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3248,(R Z7301 u16 16),Z3248,Z3248⟩⟩,⟨⟨Z758,Z4648,Z758,Z758⟩,⟨Z1862,Z5342,Z1862,Z1862⟩,⟨Z2666,(R Z6774 u16 16),Z2666,Z2666⟩,⟨Z3506,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3506,Z3506⟩⟩,⟨⟨Z1021,(R (R Z4974 u23 23) u87 87),Z1021,Z1021⟩,⟨Z2047,(R (R Z5546 u23 23) u87 87),Z2047,Z2047⟩,⟨(R Z2835 u87 87),Z6938,(R Z2835 u87 87),(R Z2835 u87 87)⟩,⟨Z3762,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3825,(R (R (R Z7596 u64 64) u92 92) u128 128),(R u65 Z30 65)⟩,⟨Z1098,Z5026,Z1098,Z1098⟩,⟨(R u8 Z2068 8),(R (R Z5581 u23 23) u87 87),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2869,Z6976,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z239 65),(R Z4152 u78 78),(R Z7755 u92 92),(R u65 Z239 65)⟩,⟨(R u27 Z1362 27),(R Z5119 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2319 109),Z5795,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3076,Z7189,Z3076,Z3076⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4414 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1654,Z5238,Z1654,Z1654⟩,⟨(R u49 Z2529 49),(R Z6412 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3352,(R Z7325 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4906 u78 78) u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1931 109),Z5414,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R (R Z6839 u30 30) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3596,Z7426,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R (R Z7643 u30 30) u92 92),(R u65 Z64 65)⟩,⟨(R u8 Z1218 8),Z5052,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2100 u72 72),Z5622,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u113 Z2928 113),(R Z7002 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z304 8),Z4218,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u8 Z304 8)⟩,⟨Z1425,(R Z5162 u78 78),Z1425,Z1425⟩,⟨(R u109 Z2358 109),Z5822,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3137 109),Z7230,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z596,Z4554,Z596,Z596⟩,⟨(R Z1755 u42 42),Z5283,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u49 Z2579 49),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3420,(R Z7347 u16 16),Z3420,Z3420⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z4929,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1982,(R Z5473 u86 86),Z1982,Z1982⟩,⟨Z2762,Z6893,Z2762,Z2762⟩,⟨Z3654,(R Z7449 u92 92),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,Z7667,(R u65 Z125 65)⟩,⟨(R Z1305 u93 93),(R Z5071 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2218 43),Z5648,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u106 Z2978 106),(R Z7054 u16 16),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u8 Z372 8),Z4312,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R Z5187 u78 78),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5852,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3204,(R (R (R Z7264 u30 30) u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4612,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1833,Z5308,Z1833,Z1833⟩,⟨Z2648,Z6736,Z2648,Z2648⟩,⟨Z3464,(R (R Z7368 u16 16) u30 30),Z3464,Z3464⟩⟩,⟨⟨Z1001,(R Z4953 u86 86),Z1001,Z1001⟩,⟨Z2017,(R (R Z5511 u23 23) u87 87),Z2017,Z2017⟩,⟨Z2801,(R (R Z6923 u16 16) u30 30),Z2801,Z2801⟩,⟨Z3716,(R Z7502 u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4096,(R Z7700 u30 30),(R Z188 u72 72)⟩,⟨Z1338,(R (R Z5097 u78 78) u86 86),Z1338,Z1338⟩,⟨(R u43 Z2251 43),Z5769,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3007 43),(R Z7139 u30 30),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4364 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1608,(R Z5213 u86 86),Z1608,Z1608⟩,⟨(R u113 Z2512 113),Z6044,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3260 u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z775,Z4700,Z775,Z775⟩,⟨Z1876,Z5348,Z1876,Z1876⟩,⟨Z2671,Z6781,Z2671,Z2671⟩,⟨Z3525,Z7399,Z3525,Z3525⟩⟩,⟨⟨Z1028,(R (R Z4978 u23 23) u87 87),Z1028,Z1028⟩,⟨Z2051,(R (R Z5550 u23 23) u87 87),Z2051,Z2051⟩,⟨Z2840,(R (R Z6945 u64 64) u128 128),Z2840,Z2840⟩,⟨Z3767,Z7567,Z3767,Z3767⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33777 ok33777)
