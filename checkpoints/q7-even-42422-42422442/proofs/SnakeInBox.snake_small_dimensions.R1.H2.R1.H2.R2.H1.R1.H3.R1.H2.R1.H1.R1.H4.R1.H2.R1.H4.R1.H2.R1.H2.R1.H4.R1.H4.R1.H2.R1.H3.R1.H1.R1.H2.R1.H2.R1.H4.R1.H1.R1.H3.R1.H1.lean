import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s28299 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 57349) (lf 57349)) (node (lf 97318121808009) (lf 864791193677463606) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893165191) (lf 7527136373262611120182) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 936838887815741476) (lf 1908841) (lf 1908841))) (node (node (lf 92918464454789) (lf 13086605347) (lf 92918464454789) (lf 92918464454789)) (node (lf 61027123585067) (lf 7084306412609045069848) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405666967751) (lf 8855365009061525962828) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773485263) (lf 8560172052492199690288) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46730922074131) (lf 107215269134382) (lf 46730922074131) (lf 46730922074131)) (node (lf 1499191) (lf 9150512885654113337368) (lf 1499191) (lf 1499191)) (node (lf 974937) (lf 738665112927502344) (lf 974937) (lf 974937)) (lf 16712130743)) (node (node (lf 1843353) (lf 1144050657881211000) (lf 1843353) (lf 1843353)) (node (lf 34638576148511) (lf 9371720700947792756776) (lf 34638576148511) (lf 34638576148511)) (node (lf 778319) (lf 114354578489356) (lf 778319) (lf 778319)) (lf 17248952513))) (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 102815948431499) (lf 954868683783176256) (lf 102815948431499) (lf 102815948431499)) (node (lf 110514274869385) (lf 9371810782835944980538) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915945) (lf 1153055656032239652) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2885787659) (lf 136350381768824) (lf 2885787659) (lf 2885787659)) (node (lf 91882494649641645491191848) (lf 837753097467314200) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62128917192783) (lf 116009482878988) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695729) (lf 1153055656971763762) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268893331) (lf 900822190994817082) (lf 10268893331) (lf 10268893331)) (node (lf 450601) (lf 9371702681051725103134) (lf 450601) (lf 450601)) (node (lf 2023647) (lf 74774038937608) (lf 2023647) (lf 2023647)) (lf 1121531563521933528)) (node (node (lf 88255274378863047984037892) (lf 756691608480841758) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 864796144299327646) (lf 7600977385056530694184) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1153045214564909264) (lf 17180753932) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3227913))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898317) (lf 1117004867438575692) (lf 33538124898317) (lf 33538124898317)) (node (lf 15772262603) (lf 9371846814931498893376) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 792726996932493354) (lf 7449976939) (lf 7449976939))) (node (node (lf 43432789794827) (lf 1080953530968047640) (lf 43432789794827) (lf 43432789794827)) (node (lf 1080961228892078224) (lf 7379535382582227583000) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 123709085556937) (lf 1044957720103157796) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419117745) (lf 130849266565180) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269787) (lf 1116998268757737507) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 9371765731446508404766) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 78069352218636) (lf 8120901657) (lf 8120901657)) (lf 2097402)) (node (node (lf 127005875298439) (lf 819747500822282280) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 837769590141796398) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1153035863346249742) (lf 1990851) (lf 1990851)) (lf 3359007))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 11812577450) (lf 1144050654458658936) (lf 11812577450) (lf 11812577450)) (node (lf 114362968260804) (lf 8855446067257749012544) (lf 114362968260804) (lf 114362968260804)) (node (lf 1957999) (lf 1153052357899960362) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059465) (lf 954870333990141982) (lf 114908697059465) (lf 114908697059465)) (node (lf 417813) (lf 7527172385566955733016) (lf 417813) (lf 417813)) (node (lf 1990867) (lf 140751649882174) (lf 1990867) (lf 1990867)) (node (lf 16443662549) (lf 1153035866970128452) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960982613777399822) (lf 1117004870861127756) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575931) (lf 8855337962174994251806) (lf 4362575931) (lf 4362575931)) (node (lf 1007643) (lf 792726996127137804) (lf 1007643) (lf 1007643)) (lf 9445881521099734106334)) (node (node (lf 3288670245) (lf 954857688666898476) (lf 3288670245) (lf 3288670245)) (node (lf 112713432342661) (lf 1117002666804314158) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 747687705345048612) (lf 16443547845) (lf 16443547845)) (lf 3162411)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 792726454291169416) (lf 1080963975791640630) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 40136939708425) (lf 9150449851752004452406) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 1098968476816998436) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 92919001391241) (lf 13087408174) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026049777679) (lf 9371702677753190219800) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 9371900865823608832078) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080995317913796814) (lf 8781587024572645507120) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 117108257235091) (lf 116561319460910) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642841255) (lf 9150539907251877609496) (lf 105015642841255) (lf 105015642841255)) (node (lf 581655) (lf 747672312182259720) (lf 581655) (lf 581655)) (lf 17114783927)) (node (node (lf 12953264273) (lf 83572547764248) (lf 12953264273) (lf 12953264273)) (node (lf 69823216705567) (lf 1116985074618056744) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827023) (lf 134148203708428) (lf 1827023) (lf 1827023)) (lf 141303419248833))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 1053944578930204834) (lf 1144019868133081152) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 119310502109321) (lf 9150485882748046737466) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835899593) (lf 882796790993616934) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624270987) (lf 878288798956634136) (lf 13624270987) (lf 13624270987)) (node (lf 106114751766697) (lf 927825091356901400) (lf 106114751766697) (lf 106114751766697)) (node (lf 62128917192777) (lf 14160461836) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 936856480001851452) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12282159251) (lf 1008913531397734458) (lf 12282159251) (lf 12282159251)) (node (lf 8120705079) (lf 819741997224280094) (lf 8120705079) (lf 8120705079)) (node (lf 2023575) (lf 7674701293364533772296) (lf 2023575) (lf 2023575)) (lf 8523833403)) (node (node (lf 1026915284316102818) (lf 837756401773658142) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1144019321196298398) (lf 9150404810258172526636) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 106994141370981130044981282) (lf 8781397854696597929998) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195149))) (node (node (node (lf 1006706695) (lf 3309929) (lf 1006706695) (lf 1006706695)) (node (lf 26941055082509) (lf 1080977169931173966) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246155) (lf 8855355995265201438784) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 936842186350624810) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961593097067773902854) (lf 756694358199435294) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3959873587) (lf 8264979098121896673304) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579089) (lf 116010288382000) (lf 132505178579089) (lf 132505178579089)) (node (lf 1153054011731607728) (lf 140753863868476) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1302683) (lf 1144021520621748288) (lf 1302683) (lf 1302683)) (node (lf 94905178124558541550665754) (lf 8855274911780210950174) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 81371108376588) (lf 14564368537) (lf 14564368537)) (lf 14093884496544902529118)) (node (node (lf 1035927981061849222) (lf 918826692624613416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 1008908577555300398) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 6567833605142233874452) (lf 7852597349) (lf 7852597349)) (lf 3490079))) (node (node (node (lf 9740061028098481635332) (lf 3506553) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 34637904994347) (lf 7084261376612771282968) (lf 34637904994347) (lf 34637904994347)) (node (lf 1695823) (lf 9372026958916594040896) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 882802288551755824) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11879456905) (lf 1144021518340046878) (lf 11879456905) (lf 11879456905)) (node (lf 7852236851) (lf 8855337958876459368472) (lf 7852236851) (lf 7852236851)) (node (lf 102762974726248130400632900) (lf 140752455336016) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 1044949470007853136) (lf 16443547861) (lf 16443547861))) (node (node (lf 12819095703) (lf 1080977173353726030) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 9150593953745941037086) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 93465736462348) (lf 1826971) (lf 1826971)) (lf 17249067257)) (node (node (lf 7046766629) (lf 100065222246446) (lf 7046766629) (lf 7046766629)) (node (lf 117111747289221) (lf 1080976068271767598) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 7010528450110397169700) (lf 7047274535) (lf 7047274535)) (lf 3326251)))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1597573) (lf 1597573)) (node (lf 1044931881915957384) (lf 954865385248292922) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 57729259970569) (lf 9371846809433940754486) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 7674728330355460833316) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 6198790635083801870468) (lf 107215269789760) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 35737416622125) (lf 7084324427007554584600) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125265038) (lf 9371954912317672259668) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 1071953475720282160) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235077) (lf 139651063988270) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505322663) (lf 9371954879332323426328) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827033) (lf 792708305234821128) (lf 1827033) (lf 1827033)) (lf 8121131113)) (node (node (lf 319523) (lf 900803498022076440) (lf 319523) (lf 319523)) (node (lf 69823216607263) (lf 7600923341861002149928) (lf 69823216607263) (lf 69823216607263)) (node (lf 12986944728738600517712) (lf 936856480001851404) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195139))) (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 1008916277358231624) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 9371954898024021098554) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803241) (lf 1071947978161750054) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1206988890263601156) (lf 864774695835664408) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 132504104607917) (lf 1116976278525034520) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178595533) (lf 14160855052) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192074449) (lf 140750642249788) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1677893641) (lf 918841539252813888) (lf 1677893641) (lf 1677893641)) (node (lf 532505) (lf 918821190502826014) (lf 532505) (lf 532505)) (node (lf 5973385289) (lf 8560226073697495678984) (lf 5973385289) (lf 5973385289)) (lf 2056427)) (node (node (lf 30239724216359) (lf 927828394321231902) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575921) (lf 7822284272944942678060) (lf 4362575921) (lf 4362575921)) (node (lf 1876163) (lf 8781451897892126474254) (lf 1876163) (lf 1876163)) (lf 3162383))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 1080980468466057300) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 8265069192104676802624) (lf 44535388872717) (lf 44535388872717)) (node (lf 1126030764498567338) (lf 855777394937020458) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 113810124972175) (lf 819744752982736926) (lf 113810124972175) (lf 113810124972175)) (node (lf 133603213598867) (lf 7379562404179991855128) (lf 133603213598867) (lf 133603213598867)) (node (lf 8855446076609906966728) (lf 116010288775216) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16577896691) (lf 936853183346114622) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550660251) (lf 1008916280780783688) (lf 12550660251) (lf 12550660251)) (node (lf 138001528610987) (lf 7600923336363444011038) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564270233) (lf 90163980304396) (lf 14564270233) (lf 14564270233)) (lf 115457101795695841518534718)) (node (node (lf 22542605918217) (lf 1080956279210246184) (lf 22542605918217) (lf 22542605918217)) (node (lf 55531042054213) (lf 918839882200645678) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693637) (lf 1153019371074240532) (lf 7315693637) (lf 7315693637)) (lf 3227941))) (node (node (node (lf 9740205152083657170948) (lf 3359103) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26941189316623) (lf 7822131139562495524888) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 8855355999663247949896) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438291535) (lf 1071953475719888944) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 936845489248256136) (lf 1008898686447255592) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 499733) (lf 7822338305145354944536) (lf 499733) (lf 499733)) (node (lf 102762974726246480931749908) (lf 882780298318807048) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147447) (lf 140751447883856) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302681) (lf 1080980471888609364) (lf 1302681) (lf 1302681)) (node (lf 69823350956091) (lf 6862963506918730334248) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056395) (lf 936845484885409804) (lf 2056395) (lf 2056395)) (lf 141304358969585)) (node (node (lf 57727649128457) (lf 112159850332206) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 1144027563506122798) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 8560081973902582349860) (lf 15638257863) (lf 15638257863)) (lf 3244337)))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 1204363) (lf 1204363)) (node (lf 58827831894059) (lf 1144016569598197818) (lf 58827831894059) (lf 58827831894059)) (node (lf 99135754527527676485877768) (lf 7822284280641524072506) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803303) (lf 1044925280752042020) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7379454317793767399558) (lf 116559172468820) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 62126769446959) (lf 7822194189957278826520) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412365) (lf 1004399483054063624) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 882803388063383602) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080579607) (lf 1008913531129298998) (lf 2080579607) (lf 2080579607)) (node (lf 1107986125593821334) (lf 6346436652957855711262) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728711) (lf 7674647250169005228040) (lf 1728711) (lf 1728711)) (lf 141303956283609)) (node (node (lf 1368227) (lf 1008889889079164952) (lf 1368227) (lf 1368227)) (node (lf 105015911309471) (lf 9150449844055423057960) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457315920) (lf 114356457701388) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 927853683088670796) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443753096) (lf 7822320312737077985344) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063144) (lf 8560226090190170095654) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9887797121270128132100) (lf 918841536568459288) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 132503030800529) (lf 7822239225953552613400) (lf 132503030800529) (lf 132503030800529)) (node (lf 114912858284177) (lf 1071979316391034894) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507191877809) (lf 140751447654460) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268876937) (lf 1008911880586788928) (lf 10268876937) (lf 10268876937)) (node (lf 991257) (lf 6863008537417445982238) (lf 991257) (lf 991257)) (node (lf 8120967257) (lf 1153035862943596552) (lf 8120967257) (lf 8120967257)) (lf 16846250171)) (node (node (lf 88859811120682653817520134) (lf 1116979578671136798) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17248559295) (lf 9371810775139363586092) (lf 17248559295) (lf 17248559295)) (node (lf 1892515) (lf 7674701296663068655630) (lf 1892515) (lf 1892515)) (lf 3326223))) (node (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723149) (lf 1117015862554853472) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827939109294114947140) (lf 8265096213702441074752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016382146554406048989228) (lf 936842188229836842) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 927828394321764486) (lf 878307491057238046) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1089973376418857106) (lf 8265006119719660945432) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8855446076609772716176) (lf 17181597756) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007157) (lf 8781695118660283990078) (lf 2007157) (lf 2007157))) (node (node (lf 1261716) (lf 927853686511222860) (lf 1261716) (lf 1261716)) (node (lf 1126004372998078634) (lf 9150449838557864919070) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007709) (lf 1044925280483049484) (lf 1007709) (lf 1007709)) (lf 141304358953151)) (node (node (lf 57727649128487) (lf 864785696119324716) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 1116998268757737518) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 6494001601647080685604) (lf 6778560549) (lf 6778560549)) (lf 3211559))) (node (node (node (lf 92919001325703) (lf 3473791) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026184060943) (lf 9371657641756916432920) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644899552838074382) (lf 8855446071655795523656) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090831) (lf 8560145030894435418160) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403111059) (lf 864785697394393132) (lf 10403111059) (lf 10403111059)) (node (lf 958485) (lf 9371864807339775852568) (lf 958485) (lf 958485)) (node (lf 1098997070630109380) (lf 7674512142180183867400) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 113039213253971786519593014)) (node (node (lf 12953313433) (lf 1117015865977405536) (lf 12953313433) (lf 12953313433)) (node (lf 35738356146207) (lf 7822194198753371848744) (lf 35738356146207) (lf 35738356146207)) (node (lf 6510321749) (lf 140749299908620) (lf 6510321749) (lf 6510321749)) (lf 17249018097)) (node (node (lf 128104447402149) (lf 131951059927086) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893181639) (lf 1144037459110920238) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 9002812838871671652388) (lf 16040911015) (lf 16040911015)) (lf 3391803))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 90117) (lf 90117)) (node (lf 128104984289445) (lf 900819990696493110) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503777927) (lf 7600923349557583544374) (lf 15503777927) (lf 15503777927)) (node (lf 66528037642343) (lf 1044925280483246116) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 110510650499205) (lf 89620399390744) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026049810447) (lf 8264898033328603856920) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858267791) (lf 8855446073854818779212) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773452495) (lf 882802291236175920) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5704458261) (lf 109964249595950) (lf 5704458261) (lf 5704458261)) (node (lf 3691405351) (lf 9371873814539030609944) (lf 3691405351) (lf 3691405351)) (node (lf 729111) (lf 8781388844198808289288) (lf 729111) (lf 729111)) (lf 17114783987)) (node (node (lf 1581201) (lf 711652313672171544) (lf 1581201) (lf 1581201)) (node (lf 69823216705591) (lf 918826688060964904) (lf 69823216705591) (lf 69823216705591)) (node (lf 1040479) (lf 127550328635404) (lf 1040479) (lf 1040479)) (lf 17248821441))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167038635) (lf 1008911879311720512) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035269) (lf 7822320309438543102010) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608430249) (lf 765703200144965670) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2885804043) (lf 136352529252472) (lf 2885804043) (lf 2885804043)) (node (lf 11216124826914795126824) (lf 864774695634190360) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 53331750395977) (lf 122606552645644) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722499121) (lf 882809985133166652) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671562903) (lf 900827140340645946) (lf 10671562903) (lf 10671562903)) (node (lf 450585) (lf 7084324430306089467934) (lf 450585) (lf 450585)) (node (lf 1826967) (lf 1071931485487333384) (lf 1826967) (lf 1826967)) (lf 1153058410315186392)) (node (node (lf 95119098552453) (lf 774706006990356510) (lf 95119098552453) (lf 95119098552453)) (node (lf 9371810785588751548574) (lf 9150593959243499175976) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 843877) (lf 140753461166092) (lf 843877) (lf 843877)) (lf 3293449))) (node (node (node (lf 13221798021) (lf 3178857) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723179) (lf 1144026465202847820) (lf 59927477723179) (lf 59927477723179)) (node (lf 13758980235) (lf 7600977398250670227520) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 792727000153718826) (lf 7315742763) (lf 7315742763))) (node (node (lf 25840603750407) (lf 1080971123154092056) (lf 25840603750407) (lf 25840603750407)) (node (lf 1080969475564863632) (lf 7527109335172172431384) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132505178579145) (lf 116009483468836) (lf 132505178579145) (lf 132505178579145)) (node (lf 1153054011731804368) (lf 134148204101692) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 2080595987) (lf 1116998271643877440) (lf 2080595987) (lf 2080595987)) (node (lf 33539064487979) (lf 7084387480700872769566) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272277) (lf 78072573444108) (lf 15101272277) (lf 15101272277)) (lf 2048244)) (node (node (lf 819747502366670982) (lf 837761899331797032) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1614019) (lf 864791188308672558) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 738671706776043540) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408159))) (node (node (node (lf 40133852209159) (lf 3277175) (lf 40133852209159) (lf 40133852209159)) (node (lf 11611226276) (lf 6346391613663047041048) (lf 11611226276) (lf 11611226276)) (node (lf 13960323274) (lf 9150593972437638709312) (lf 13960323274) (lf 13960323274)) (node (lf 62129856929871) (lf 801737494722134064) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879456911) (lf 1008913529518686238) (lf 11879456911) (lf 11879456911)) (node (lf 958515) (lf 7600959361861928157208) (lf 958515) (lf 958515)) (node (lf 1728659) (lf 950373883738456132) (lf 1728659) (lf 1728659)) (node (lf 16712114405) (lf 1153049061109858372) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960982613777367054) (lf 1144026468625399884) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738222026797) (lf 9150485867354883948574) (lf 35738222026797) (lf 35738222026797)) (node (lf 104576584825608356753915930) (lf 93462515236876) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445881521099733975230)) (node (node (lf 26940786647049) (lf 1008900884195442732) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377215173) (lf 1144024264971190318) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 8781397866791225835556) (lf 16443547813) (lf 16443547813)) (lf 3195179)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 1044931881915957412) (lf 1116992772810670134) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535120453641) (lf 9371810780636921724982) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129453998121) (lf 140748494700580) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110511187435657) (lf 107214598701110) (lf 110511187435657) (lf 110511187435657)) (node (lf 61027123585039) (lf 774702701878804504) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092566125297862) (lf 8855446074954330406990) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144046262788374734) (lf 1153035865627951152) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14295408787) (lf 123158389325870) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841239) (lf 9371900836136794882072) (lf 105015642841239) (lf 105015642841239)) (node (lf 974871) (lf 8781397851398063046664) (lf 974871) (lf 974871)) (lf 16577781943)) (node (node (lf 15101075609) (lf 819738704729260056) (lf 15101075609) (lf 15101075609)) (node (lf 34638307647519) (lf 7084369471799921393704) (lf 34638307647519) (lf 34638307647519)) (node (lf 2089183) (lf 17180360716) (lf 2089183) (lf 2089183)) (lf 9482770504547611443392))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 1053936882281627786) (lf 918844284810657864) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595131529) (lf 8265096210403906191418) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899561) (lf 936839987327369254) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476885643) (lf 107212584632344) (lf 11476885643) (lf 11476885643)) (node (lf 97318390276241) (lf 954846689523777560) (lf 97318390276241) (lf 97318390276241)) (node (lf 12396716465226540220488) (lf 14965768204) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13577312605488242360368) (lf 1044942872669356092) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12282224791) (lf 1116999922454822970) (lf 12282224791) (lf 12282224791)) (node (lf 3691323417) (lf 837756396002197534) (lf 3691323417) (lf 3691323417)) (node (lf 9076798002143725928598) (lf 8560145008904202862600) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8255332411)) (node (node (lf 8412490009117514285188) (lf 864777999537930270) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 7379562415175108132908) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 8781415869095107444750) (lf 1892581) (lf 1892581)) (lf 3244301))) (node (node (node (lf 2617319431) (lf 3342697) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416805) (lf 1117005966950203470) (lf 59926672416805) (lf 59926672416805)) (node (lf 8634004080183119200394) (lf 9150503900445091135552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 1044928579018129450) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961593105863866925062) (lf 878294296917508126) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 102816619585683) (lf 8855274908481676066840) (lf 102816619585683) (lf 102816619585683)) (node (lf 132506252353737) (lf 122607358148656) (lf 132506252353737) (lf 132506252353737)) (node (lf 1153054011328954544) (lf 7674728344649111994430) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1269907) (lf 918844288233209928) (lf 1269907) (lf 1269907)) (node (lf 94905178124558541550600218) (lf 9371783745845017919518) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272265) (lf 747687700647411724) (lf 15101272265) (lf 15101272265)) (lf 14093884496544902398014)) (node (node (lf 1384489) (lf 927833891879370792) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 1080966172666970158) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 792714902304587796) (lf 7047258181) (lf 7047258181)) (lf 3522847))) (node (node (node (lf 9740205152082650513412) (lf 3187075) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941189349391) (lf 7379409281792660979736) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028331806735) (lf 9372062987713613070400) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856700463) (lf 936845484885508144) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14026940553) (lf 878307491728326696) (lf 14026940553) (lf 14026940553)) (node (lf 3422855189) (lf 9150485864056349065240) (lf 3422855189) (lf 3422855189)) (node (lf 102762089264516544363790356) (lf 140753462091886) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1117027414004498644) (lf 8781695128555888640080) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12819095695) (lf 1117005970372755534) (lf 12819095695) (lf 12819095695)) (node (lf 35738356244535) (lf 9371954882630858309662) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728715) (lf 140748897206284) (lf 1728715) (lf 1728715)) (lf 17249067249)) (node (node (lf 57727112224777) (lf 102264245534766) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 1117004865827602478) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 765702103854563364) (lf 7449927719) (lf 7449927719)) (lf 3359023)))) (node (node (node (node (lf 1138823) (lf 3490121) (lf 1138823) (lf 1138823)) (node (lf 1044931881915941000) (lf 1008908580776837178) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729796874249) (lf 7379562422871689527354) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 8560226089090658467876) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7379382255801213173892) (lf 109964250185800) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 62125695688749) (lf 7379472332187444281368) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092016033906830) (lf 9372026969911710318676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 1098975073887158320) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295408773) (lf 878307492667850806) (lf 14295408773) (lf 14295408773)) (node (lf 855784546461073558) (lf 9150666008041444212760) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777863) (lf 7231916385199915925512) (lf 1777863) (lf 1777863)) (lf 13872496543863466164312)) (node (node (lf 352291) (lf 918817896531591192) (lf 352291) (lf 352291)) (node (lf 106115691405495) (lf 7822284270745919422504) (lf 106115691405495) (lf 106115691405495)) (node (lf 12986944728738600517712) (lf 107759387836428) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 3473761) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 1080973871396290632) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560226109437932765320) (lf 9372026955618059157562) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789159081) (lf 140748628918310) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1207006482449645572) (lf 878307490654584856) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 132503030833297) (lf 1143997876691910680) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912858316945) (lf 14966161420) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192074417) (lf 1044949469739221052) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10330573011789929414664) (lf 927848738507571264) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 991297) (lf 1008893184392413214) (lf 991297) (lf 991297)) (node (lf 8120901717) (lf 936823496532164616) (lf 8120901717) (lf 8120901717)) (lf 2056379)) (node (node (lf 88858040197222780681601030) (lf 954849992085504030) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1441187619047702576) (lf 8265006130714777223212) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 78072573820942) (lf 1925351) (lf 1925351)) (lf 3211535))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (node (lf 33538124849165) (lf 1117009265485086804) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162573) (lf 8855365002464456196160) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 8781505956480817807402) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 711647915559436422) (lf 878301993499017246) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 837769598262853778) (lf 7527136356769936703512) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8265082710607389065360) (lf 140752455073840) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16443662515) (lf 8781587032269226901566) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627475) (lf 1080973874818842696) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 7822284265248361283614) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711884953) (lf 855774093314916364) (lf 16711884953) (lf 16711884953)) (lf 141304358985967)) (node (node (lf 57727112241189) (lf 1116985076229275688) (lf 57727112241189) (lf 57727112241189)) (node (lf 55531042086981) (lf 954868679756480558) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693605) (lf 81371108704276) (lf 7315693605) (lf 7315693605)) (lf 3309861))) (node (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026184060967) (lf 8264852997332330070040) (lf 61026184060967) (lf 61026184060967)) (node (lf 100948774286038799349235726) (lf 9150503904843137646664) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438094895) (lf 1098975073886765104) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3422773267) (lf 1008913530189774888) (lf 3422773267) (lf 3422773267)) (node (lf 958525) (lf 8265060162915189489688) (lf 958525) (lf 958525)) (node (lf 134704738771141) (lf 936823494652559368) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800691) (lf 1153052360450097232) (lf 8523800691) (lf 8523800691))) (node (node (lf 1302673) (lf 1117009268907638868) (lf 1302673) (lf 1302673)) (node (lf 35738356211759) (lf 7084324435803647606824) (lf 35738356211759) (lf 35738356211759)) (node (lf 1663131) (lf 1044931877552914444) (lf 1663131) (lf 1663131)) (lf 141304358969569)) (node (node (lf 7046766601) (lf 113259361976366) (lf 7046766601) (lf 7046766601)) (node (lf 8412670172895966150788) (lf 1080980466318344238) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 792723701618835492) (lf 15638257831) (lf 15638257831)) (lf 3309873)))) (node (node (node (node (lf 1335435) (lf 3457359) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 900825488254632000) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99135754527527676485861384) (lf 8265006138411358617658) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404873) (lf 8781695104366632828964) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7379454317793767399556) (lf 116561319952468) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 62126769446957) (lf 8264916047727113371672) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434573) (lf 950373879711924232) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913457) (lf 97863783120946) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080563219) (lf 1116999922186387510) (lf 2080563219) (lf 2080563219)) (node (lf 1107989974220062870) (lf 756691601904173086) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023635) (lf 882780298319200264) (lf 2023635) (lf 2023635)) (lf 9445854497302812360920)) (node (node (lf 1400995) (lf 1080947483117223960) (lf 1400995) (lf 1400995)) (node (lf 140200551866551) (lf 9371810772940340330536) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101272273) (lf 140751447654412) (lf 15101272273) (lf 15101272273)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3162467) (lf 11074084997) (lf 11074084997)) (node (lf 33538124898341) (lf 954875280852942924) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663051) (lf 8265042170506912530496) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 8781587019075087368230) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1207006484530044932) (lf 927848735823216664) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 132504104607889) (lf 8855256894083166552088) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353743) (lf 1004393987374891044) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419314385) (lf 127550597431356) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14563877013) (lf 1008913531800387648) (lf 14563877013) (lf 14563877013)) (node (lf 4362412057) (lf 7084369466302363254814) (lf 4362412057) (lf 4362412057)) (node (lf 6510288921) (lf 1044909887589253128) (lf 6510288921) (lf 6510288921)) (lf 17249034485)) (node (node (lf 100616656707719) (lf 1144001176435408926) (lf 100616656707719) (lf 100616656707719)) (node (lf 17248559281) (lf 7527172396562072010796) (lf 17248559281) (lf 17248559281)) (node (lf 1990891) (lf 8781505941087655018510) (lf 1990891) (lf 1990891)) (lf 3375385))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (node (lf 97318390292645) (lf 1144037460319125600) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 8855392024062220468288) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148749316948012) (lf 8781587021274110623786) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 927828394254614662) (lf 900827138461597726) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8929061901273685835922) (lf 8855301930079440338968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 696403) (lf 17181696060) (lf 696403) (lf 696403)) (node (lf 8121131093) (lf 1071961172301676606) (lf 8121131093) (lf 8121131093))) (node (node (lf 1302559) (lf 954875284275494988) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 9371810767442782191646) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761883) (lf 90167201529868) (lf 761883) (lf 761883)) (lf 141304358887615)) (node (node (lf 2751782921) (lf 900814493138354220) (lf 2751782921) (lf 2751782921)) (node (lf 97926681115943859833552900) (lf 1144019866924613678) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 747687702123823140) (lf 16443580645) (lf 16443580645)) (lf 3227943))) (node (node (node (lf 110511187370119) (lf 3506559) (lf 110511187370119) (lf 110511187370119)) (node (lf 34637770743847) (lf 6346436649659320827928) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858300615) (lf 9371954905720602493000) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735783) (lf 855780693471903792) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013756563) (lf 864785690951942188) (lf 12013756563) (lf 12013756563)) (node (lf 4093943829) (lf 7822347312344609701912) (lf 4093943829) (lf 4093943829)) (node (lf 972894631594852500) (lf 738665109706276872) (lf 972894631594852500) (lf 972894631594852500)) (lf 16712130803)) (node (node (lf 12953313425) (lf 1144037463741677664) (lf 12953313425) (lf 12953313425)) (node (lf 69823350956079) (lf 8264916056523206393896) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510321741) (lf 97860561813516) (lf 6510321741) (lf 6510321741)) (lf 17249018081)) (node (node (lf 97318121824393) (lf 136349106503726) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503794375) (lf 1144050653250650158) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 1153019372147982372) (lf 16577781927) (lf 16577781927)) (lf 3506491))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 128104447385737) (lf 954863186225037366) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486430125394151096454) (lf 7822284278442500816950) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 90167201726500) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 92919001325701) (lf 107212585435160) (lf 92919001325701) (lf 92919001325701)) (node (lf 34637770711055) (lf 8855193843688383250456) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967695) (lf 9371954907919625748556) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762366017742) (lf 8560226095687728234544) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5704425477) (lf 112163272884270) (lf 5704425477) (lf 5704425477)) (node (lf 4228309031) (lf 8265096191712208519192) (lf 4228309031) (lf 4228309031)) (node (lf 778263) (lf 747672308961034248) (lf 778263) (lf 778263)) (lf 16577880247)) (node (node (lf 1843345) (lf 756688309945958424) (lf 1843345) (lf 1843345)) (node (lf 34638576082975) (lf 927833887449923624) (lf 34638576082975) (lf 34638576082975)) (node (lf 778271) (lf 7248248844) (lf 778271) (lf 778271)) (lf 141303956250849))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 129204227498123) (lf 1080969473349779520) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912455598217) (lf 8265042167208377647162) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803301) (lf 8560081975002093977638) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403045515) (lf 139648916652158) (lf 10403045515) (lf 10403045515)) (node (lf 11216124835161333678120) (lf 900803493190025240) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 62127843418185) (lf 116010288283660) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 104460852903996) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893319) (lf 918841538850160698) (lf 10268893319) (lf 10268893319)) (node (lf 991287) (lf 7379472335485979164702) (lf 991287) (lf 991287)) (node (lf 2023623) (lf 140746615652360) (lf 2023623) (lf 2023623)) (lf 1153058410180968664)) (node (node (lf 125905692598437) (lf 86871082647582) (lf 125905692598437) (lf 125905692598437)) (node (lf 1144019871287689374) (lf 864785690750468140) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 876645) (lf 738668408241160206) (lf 876645) (lf 876645)) (lf 3326217))) (node (node (node (lf 882795696851320965) (lf 3211625) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 59926403964941) (lf 954876380364570702) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772278987) (lf 7822338327135587500096) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 801734196187250730) (lf 7449960491) (lf 7449960491))) (node (node (lf 43432789794823) (lf 1116999920173121560) (lf 43432789794823) (lf 43432789794823)) (node (lf 1080969475564830864) (lf 7600896311467144855576) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 114912724066449) (lf 122606553235492) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153054011731804336) (lf 17180753980) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 2080595979) (lf 1116998268757762112) (lf 2080595979) (lf 2080595979)) (node (lf 94902964506261946789871642) (lf 7379535385880762466334) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564368585) (lf 792714901499052044) (lf 14564368585) (lf 14564368585)) (lf 2097396)) (node (node (lf 1035927981128999074) (lf 864783497096069160) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1630403) (lf 864793387331960878) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 9002749779680795328532) (lf 1876069) (lf 1876069)) (lf 3440927))) (node (node (node (lf 40133852209157) (lf 3424633) (lf 40133852209157) (lf 40133852209157)) (node (lf 11812577444) (lf 711652307095502872) (lf 11812577444) (lf 11812577444)) (node (lf 13758972100) (lf 9371954901322555981888) (lf 13758972100) (lf 13758972100)) (node (lf 62129856897103) (lf 8781451916583824146480) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14026940559) (lf 1080971123556745246) (lf 14026940559) (lf 14026940559)) (node (lf 4094058533) (lf 7822320290746845429784) (lf 4094058533) (lf 4094058533)) (node (lf 1744981) (lf 116011630952516) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 140750642577476) (lf 16712114389) (lf 16712114389))) (node (node (lf 86441664369572064459407374) (lf 954876383787122766) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094124077) (lf 9371846796239801221150) (lf 4094124077) (lf 4094124077)) (node (lf 1827019) (lf 936842186350477324) (lf 1827019) (lf 1827019)) (lf 9445881521099197104318)) (node (node (lf 57727649128485) (lf 1116987275252531244) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111478853765) (lf 927853678659469358) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 6494019616045590200356) (lf 15369543845) (lf 15369543845)) (lf 3244331)))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 1138821) (lf 1138821)) (node (lf 8560081976655523119240) (lf 864793392700719162) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874309) (lf 7527172402059630149686) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 7674701308757696561188) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110512261177481) (lf 107214867136570) (lf 110512261177481) (lf 110512261177481)) (node (lf 91277957943850287122169870) (lf 6715389545532692463640) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8191291231262545068174) (lf 9371954909019137376334) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144046262788341966) (lf 1044931877821808688) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10268876933) (lf 131954482479150) (lf 10268876933) (lf 10268876933)) (node (lf 135802505322675) (lf 8855446045267516456984) (lf 135802505322675) (lf 135802505322675)) (node (lf 103367511432038938879508502) (lf 7231889363602151653384) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9372063017957968363702)) (node (node (lf 1008911880251703440) (lf 837753103238774808) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 69823216672815) (lf 7084387486198430908456) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826975) (lf 936853181466918924) (lf 1826975) (lf 1826975)) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 927851484065415240) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035209) (lf 8855392020763685584954) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 1044926379994873894) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624500363) (lf 864774695634100248) (lf 13624500363) (lf 13624500363)) (node (lf 132503030833321) (lf 1008889885857529880) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912858317001) (lf 116011630624780) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312604388730732592) (lf 107759387836476) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12282159239) (lf 900825489529700416) (lf 12282159239) (lf 12282159239)) (node (lf 8120623129) (lf 864777994169073694) (lf 8120623129) (lf 8120623129)) (node (lf 1777753) (lf 7674728314962298044424) (lf 1777753) (lf 1777753)) (lf 2089211)) (node (node (lf 1026913085091496068) (lf 900806796556959774) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4362592317) (lf 7527136367765052981292) (lf 4362592317) (lf 4362592317)) (node (lf 1925349) (lf 792711603769704462) (lf 1925349) (lf 1925349)) (lf 3293453))) (node (node (node (lf 2617368583) (lf 3178861) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350157) (lf 1144027564714475598) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 9371864829330008408128) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 93465736609834) (lf 16846250155) (lf 16846250155))) (node (node (lf 113809185431691) (lf 878296495940796446) (lf 113809185431691) (lf 113809185431691)) (node (lf 133603213631667) (lf 9150422813661565763608) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085524113) (lf 950363986791481392) (lf 123709085524113) (lf 123709085524113)) (node (lf 1990771) (lf 8560172060188781084734) (lf 1990771) (lf 1990771))) (node (node (lf 1269899) (lf 927851487487967304) (lf 1269899) (lf 1269899)) (node (lf 105015911276715) (lf 7379562407478526738462) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711950553) (lf 765702099425329164) (lf 16711950553) (lf 16711950553)) (lf 14093884496544365527102)) (node (node (lf 26940786663461) (lf 954855489643642920) (lf 26940786663461) (lf 26940786663461)) (node (lf 55530505183301) (lf 1144016568389681198) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258149) (lf 792714905525813268) (lf 7047258149) (lf 7047258149)) (lf 3178789))) (node (node (node (lf 79791760605869319544422404) (lf 3219847) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026184060971) (lf 7526983234382605828120) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028197556239) (lf 7600977402648716738632) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438324303) (lf 1044931877553012784) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114910844559497) (lf 900827139132686376) (lf 114910844559497) (lf 114910844559497)) (node (lf 7852154917) (lf 9371846792941266337816) (lf 7852154917) (lf 7852154917)) (node (lf 102762974726248130400632852) (lf 738665108095467528) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 1153049061915164752) (lf 2023543) (lf 2023543))) (node (node (lf 105014032031887) (lf 1144027568137027662) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356244527) (lf 9372026940224896368670) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056403) (lf 96761050169356) (lf 2056403) (lf 2056403)) (lf 17249067233)) (node (node (lf 3288670217) (lf 105562780467246) (lf 3288670217) (lf 3288670217)) (node (lf 7822338331541218279556) (lf 954876376337989678) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 1153014974101405732) (lf 16040927463) (lf 16040927463)) (lf 3178801)))) (node (node (node (node (lf 1204359) (lf 3539273) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1080966174814896186) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 7527136375461634375738) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487591464) (lf 936838889694953508) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7379454313395251101828) (lf 112163273441356) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737416622121) (lf 7527046284777389129752) (lf 35737416622121) (lf 35737416622121)) (node (lf 1712209) (lf 9372063005305799114848) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 140749300400176) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 954846693886673028) (lf 918841538581725238) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974220161190) (lf 9372026936926361485336) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023641) (lf 7674638242969750470664) (lf 2023641) (lf 2023641)) (lf 141303956300021)) (node (node (lf 417827) (lf 927825095786348568) (lf 417827) (lf 417827)) (node (lf 140200686117051) (lf 8265006128515753967656) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457348696) (lf 140750642249740) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3252619))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350187) (lf 1117002668415320136) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262138234951729288) (lf 7527172407557188288576) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835670185) (lf 7231979452087373643814) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9887797121270128132100) (lf 900827138058944536) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 106114751733905) (lf 7084369463003828371480) (lf 106114751733905) (lf 106114751733905)) (node (lf 123709085573321) (lf 130856044576780) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363537) (lf 114356457701436) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10268893333) (lf 954868685058244672) (lf 10268893333) (lf 10268893333)) (node (lf 335897) (lf 1116979577059917854) (lf 335897) (lf 335897)) (node (lf 5973385241) (lf 8781587002582412951560) (lf 5973385241) (lf 5973385241)) (lf 17114816699)) (node (node (lf 88859811120685952419553314) (lf 1008893187614048286) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575601) (lf 8855301941074556616748) (lf 12953575601) (lf 12953575601)) (node (lf 1990887) (lf 1071934784022216718) (lf 1990887) (lf 1990887)) (lf 3244303))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723173) (lf 1144030863249358932) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928551661581) (lf 9150512907644345892928) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749317144652) (lf 7674728333653995716650) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 927820697673220230) (lf 878304192522305566) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1089973376620322978) (lf 7600923333064909127704) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8855446076609906966672) (lf 14160855100) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16846315699) (lf 1153035866567475262) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550627467) (lf 1117002671837872200) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109995) (lf 8265006123018195828766) (lf 138001260109995) (lf 138001260109995)) (node (lf 9150593986187708924056) (lf 882795691481792524) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 141304358985919)) (node (node (lf 3288670247) (lf 1144006673993547816) (lf 3288670247) (lf 3288670247)) (node (lf 46734412128261) (lf 1008911876090232878) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 1098959680723976212) (lf 7852564549) (lf 7852564549)) (lf 3326245))) (node (node (node (lf 92918464454791) (lf 3408255) (lf 92918464454791) (lf 92918464454791)) (node (lf 34637904994319) (lf 8855148807692109463576) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465358) (lf 8265069196502723313736) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110620845065368920025317422) (lf 140749300006960) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10134659219) (lf 1144021519011135528) (lf 10134659219) (lf 10134659219)) (node (lf 303125) (lf 8855355973274968883224) (lf 303125) (lf 303125)) (node (lf 134704738771093) (lf 639585917903945736) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523800679) (lf 1071984262045859944) (lf 8523800679) (lf 8523800679))) (node (node (lf 1581215) (lf 1144030866671910996) (lf 1581215) (lf 1581215)) (node (lf 35738356211743) (lf 7379472340983537303592) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056347) (lf 96764271394828) (lf 2056347) (lf 2056347)) (lf 141304358969537)) (node (node (lf 97318121824421) (lf 116557896908846) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 1144030862041055278) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1153018272636338212) (lf 16577847527) (lf 16577847527)) (lf 3326257)))) (node (node (node (node (lf 1597579) (lf 3539279) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 918839886764146752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614661) (lf 8855301948771138011194) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404841) (lf 1098968476817391652) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1138699) (lf 123158389719136) (lf 1138699) (lf 1138699)) (node (lf 62126769446953) (lf 9150359763266782461976) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412361) (lf 1004417075240370184) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856716849) (lf 1098976173398392882) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080563207) (lf 1144021519950659638) (lf 2080563207) (lf 2080563207)) (node (lf 9076653868811560468630) (lf 7822176178857304195102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728663) (lf 936823494652952584) (lf 1728663) (lf 1728663)) (lf 1153058410315284712)) (node (node (lf 1466531) (lf 1116976280136253464) (lf 1466531) (lf 1466531)) (node (lf 140200551866527) (lf 7527172394363048755240) (lf 140200551866527) (lf 140200551866527)) (node (lf 17248821465) (lf 127550597431308) (lf 17248821465) (lf 17248821465)) (lf 3178761))) (node (node (node (lf 13221568645) (lf 3195235) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 1008918476381487180) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 8855337980866691924032) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579047833768) (lf 1044926380263669798) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1171471) (lf 954870333587488792) (lf 1171471) (lf 1171471)) (node (lf 864788446778294416) (lf 9150404799263056248856) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085573265) (lf 1004399484933111844) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419314353) (lf 1071984262045827132) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14563877001) (lf 1080969474624847936) (lf 14563877001) (lf 14563877001)) (node (lf 8120705049) (lf 7379517371482252951582) (lf 8120705049) (lf 8120705049)) (node (lf 8120901705) (lf 8781695088973470040072) (lf 8120901705) (lf 8120901705)) (lf 17181917428)) (node (node (lf 127005875314855) (lf 774711504548495400) (lf 127005875314855) (lf 127005875314855)) (node (lf 140750441922736) (lf 8855355984270085161004) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925315) (lf 7674728318260832927758) (lf 1925315) (lf 1925315)) (lf 3424537))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 96768634470564) (lf 1117024658647875696) (lf 96768634470564) (lf 96768634470564)) (node (lf 114912724082885) (lf 9150539929242110165056) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429720636300764741676) (lf 1044928579286925354) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9731956873) (lf 918841536971112478) (lf 9731956873) (lf 9731956873)) (node (lf 499763) (lf 9150449835259330035736) (lf 499763) (lf 499763)) (node (lf 1745107) (lf 950373883335802942) (lf 1745107) (lf 1745107)) (node (lf 16712114419) (lf 8560226106682844512324) (lf 16712114419) (lf 16712114419))) (node (node (lf 10551960965571011592206) (lf 1008918479804039244) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1126004372998013082) (lf 7527172388865490616350) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007691) (lf 140748494503948) (lf 1007691) (lf 1007691)) (lf 140204578889919)) (node (node (lf 7046766631) (lf 918828891647868972) (lf 7046766631) (lf 7046766631)) (node (lf 117111747322053) (lf 918844280247222318) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 7674593222366639472676) (lf 15638241477) (lf 15638241477)) (lf 3309863))) (node (node (node (lf 110512261111943) (lf 3539327) (lf 110512261111943) (lf 110512261111943)) (node (lf 25841409253391) (lf 756688303369289752) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967755) (lf 9150666034429723279432) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192058063) (lf 8781505959779352690736) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7748434236364146507923) (lf 878307491996762156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852236837) (lf 8265069170114444247064) (lf 7852236837) (lf 7852236837)) (node (lf 1098997070630109332) (lf 7231862342004387381256) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 17114800375)) (node (node (lf 1253521) (lf 1117024662070427760) (lf 1253521) (lf 1253521)) (node (lf 69823350956063) (lf 8855211866882985787432) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 104457765879820) (lf 6241820749) (lf 6241820749)) (lf 17249018049)) (node (node (lf 128104984289447) (lf 139647641436206) (lf 128104984289447) (lf 128104984289447)) (node (lf 13490512007) (lf 7084387493895012302902) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 855774093315112996) (lf 15503777959) (lf 15503777959)) (lf 3350935))))) (node (node (node (node (node (lf 548871) (lf 3178821) (lf 548871) (lf 548871)) (node (lf 128104984289417) (lf 1008906381753581622) (lf 128104984289417) (lf 128104984289417)) (node (lf 1646665) (lf 8855301946572114755638) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 1071946878650122276) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 110511187370117) (lf 107212988088350) (lf 110511187370117) (lf 110511187370117)) (node (lf 61027123585063) (lf 9150341748868272947224) (lf 61027123585063) (lf 61027123585063)) (node (lf 113813078204559) (lf 8855392031758801862734) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144046262788374758) (lf 936845486764720176) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10268876947) (lf 113262784528430) (lf 10268876947) (lf 10268876947)) (node (lf 7986470967) (lf 8855392002071987912728) (lf 7986470967) (lf 7986470967)) (node (lf 974919) (lf 7674593206973476683784) (lf 974919) (lf 974919)) (lf 17114783975)) (node (node (lf 1843393) (lf 774702708455473176) (lf 1843393) (lf 1843393)) (node (lf 69823216705583) (lf 1080956277062221864) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843423) (lf 130849266171916) (lf 1843423) (lf 1843423)) (lf 141303956250817))) (node (node (node (lf 872488965) (lf 3490135) (lf 872488965) (lf 872488965)) (node (lf 837764100167843978) (lf 1116998270368809024) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107668906181) (lf 8855337977568157040698) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388489) (lf 8781442903887011250214) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476787339) (lf 139651064135806) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161333661736) (lf 918817891967942680) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 62128917192781) (lf 122607358050316) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 140750239547452) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12282175639) (lf 927848738104918074) (lf 12282175639) (lf 12282175639)) (node (lf 4362526745) (lf 7527046288075924013086) (lf 4362526745) (lf 4362526745)) (node (lf 1630359) (lf 7231979435594699227144) (lf 1630359) (lf 1630359)) (lf 2056315)) (node (node (lf 774711505958748292) (lf 819742003264143390) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1144019871287656606) (lf 7084369473998944649260) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 876647) (lf 738668411462385678) (lf 876647) (lf 876647)) (lf 3178765))) (node (node (node (lf 1105927) (lf 3228009) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 1008919575893114958) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893197963) (lf 8265060184905422045248) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 855777391849996330) (lf 16846282987) (lf 16846282987))) (node (node (lf 43433863667727) (lf 1144021517937393688) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466419) (lf 7822257240352062128152) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 1004399485067329574) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367650955440) (lf 140753461166140) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3959676955) (lf 1116999922857476160) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124558541550665770) (lf 8264979101420431556638) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885013) (lf 81367887151116) (lf 16711885013) (lf 16711885013)) (lf 2089087)) (node (node (lf 1035920284480454790) (lf 900812294115098664) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663171) (lf 900822184887795758) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1153011674492731412) (lf 7315726437) (lf 7315726437)) (lf 3473695))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941189349415) (lf 6862900447727854010392) (lf 26941189349415) (lf 26941189349415)) (node (lf 13960323268) (lf 9150666030031676768320) (lf 13960323268) (lf 13960323268)) (node (lf 69826572574799) (lf 855780690384879664) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114910844559503) (lf 1116999920575774750) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094058517) (lf 8265042148516679974936) (lf 4094058517) (lf 4094058517)) (node (lf 64327135043605) (lf 116012436258896) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 1153052359644790852) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10671579279) (lf 1008919579315667022) (lf 10671579279) (lf 10671579279)) (node (lf 4362575917) (lf 9371864810638310735902) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 1044928579017981964) (lf 2056415) (lf 2056415)) (lf 9408965512754617893054)) (node (node (lf 2751766537) (lf 1144008873016803372) (lf 2751766537) (lf 2751766537)) (node (lf 125908377247941) (lf 1008918473160097838) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 765702100633337892) (lf 7449944167) (lf 7449944167)) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 1044928033423917192) (lf 900822189719748666) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120437257) (lf 9150485880549023481910) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820840) (lf 855774096402137124) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 110512261243017) (lf 105564056191040) (lf 110512261243017) (lf 110512261243017)) (node (lf 1450033) (lf 6862963498122637312024) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297806) (lf 9150593983432754987092) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144045712696983758) (lf 8781695110963702595632) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14295441557) (lf 136352529055790) (lf 14295441557) (lf 14295441557)) (node (lf 135801968418983) (lf 9150593950447406153752) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777875) (lf 7674611221371986198536) (lf 1777875) (lf 1777875)) (lf 2039929)) (node (node (lf 303139) (lf 864774701003046936) (lf 303139) (lf 303139)) (node (lf 69823216672799) (lf 7527136365566029725736) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843297) (lf 104460852903948) (lf 1843297) (lf 1843297)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578863022218) (lf 954873081829687368) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262142083443769540) (lf 9150593969139103825978) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803273) (lf 91266713354278) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 909820593553129611) (lf 864780748853870616) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 106114751766673) (lf 1080947480969199640) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573325) (lf 116012436029452) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419363561) (lf 1071964470836232252) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1253401) (lf 900827140743299136) (lf 1253401) (lf 1253401)) (node (lf 532521) (lf 900806791724908574) (lf 532521) (lf 532521)) (node (lf 6510288981) (lf 882780301003620360) (lf 6510288981) (lf 6510288981)) (lf 2056435)) (node (node (lf 1026915284114751620) (lf 918821195066474526) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592305) (lf 7600923344060025405484) (lf 4362592305) (lf 4362592305)) (node (lf 1990885) (lf 8781442890692871716878) (lf 1990885) (lf 1990885)) (lf 3326221))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 59927477755949) (lf 1008922874427998292) (lf 59927477755949) (lf 59927477755949)) (node (lf 59928820162629) (lf 7822347334334842257472) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 140748897353770) (lf 15772246187) (lf 15772246187))) (node (node (lf 113809185431687) (lf 107212987285534) (lf 113809185431687) (lf 113809185431687)) (node (lf 133602945163411) (lf 9371783742546483036184) (lf 133602945163411) (lf 133602945163411)) (node (lf 132505178546321) (lf 1044957720908464176) (lf 132505178546321) (lf 132505178546321)) (node (lf 7986913395) (lf 8560226103384309628990) (lf 7986913395) (lf 7986913395))) (node (node (lf 1532059) (lf 954873085252239432) (lf 1532059) (lf 1532059)) (node (lf 105015911211163) (lf 7527136360068471586846) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885001) (lf 792723697592205324) (lf 16711885001) (lf 16711885001)) (lf 14093884494345342271550)) (node (node (lf 2751782949) (lf 1008898685172187176) (lf 2751782949) (lf 2751782949)) (node (lf 42336097181701) (lf 900825483422728238) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852630117) (lf 801722101559345172) (lf 7852630117) (lf 7852630117)) (lf 3195173))) (node (node (node (lf 9740205152083657170950) (lf 3416479) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 34637904994343) (lf 7600770210677578252312) (lf 34637904994343) (lf 34637904994343)) (node (lf 61028197523471) (lf 8265060189303468556360) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438324271) (lf 96764271493168) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14027202705) (lf 918841537642201128) (lf 14027202705) (lf 14027202705)) (node (lf 499749) (lf 7600977376260437671960) (lf 499749) (lf 499749)) (node (lf 102762974708232082422267924) (lf 74770817318920) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523817079) (lf 1071971067906326608) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191210140077751713934) (lf 1008922877850550356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356244511) (lf 6715389554328785485864) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728667) (lf 882802288551657484) (lf 1728667) (lf 1728667)) (lf 17249067201)) (node (node (lf 7046832169) (lf 109960827043886) (lf 7046832169) (lf 7046832169)) (node (lf 8412634141899923931268) (lf 1008919572671741998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 792723698397610020) (lf 16577798375) (lf 16577798375)) (lf 3211569)))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 1116994971833925690) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135164195684672269221896) (lf 7600923351756606799930) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205353373736) (lf 1153035864822644772) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7379454317793297612932) (lf 113262785069134) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62125695688745) (lf 7600833261072361553944) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535523156041) (lf 1004392885984198664) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946225) (lf 1153052358302613552) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1237015) (lf 927848737836482614) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161174) (lf 9372062965723380514840) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777815) (lf 8560081958509419560968) (lf 1777815) (lf 1777815)) (lf 141303956283625)) (node (node (lf 1351843) (lf 954846693550620696) (lf 1351843) (lf 1351843)) (node (lf 140200686117047) (lf 8855301938875533361192) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457348688) (lf 1044949469739221004) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293443))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 1144024266179592264) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769480) (lf 7600959383852160712768) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579048063176) (lf 8781505954281794551846) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1207006484530044938) (lf 918823944382414872) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 132504104607913) (lf 7527091320773662916632) (lf 132504104607913) (lf 132504104607913)) (node (lf 132505178595529) (lf 1071972719321268238) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363505) (lf 1071971067906097212) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268893321) (lf 954870336271843392) (lf 10268893321) (lf 10268893321)) (node (lf 991273) (lf 1144001175226794014) (lf 991273) (lf 991273)) (node (lf 6510288969) (lf 9002947931467330224136) (lf 6510288969) (lf 6510288969)) (lf 16846315707)) (node (node (lf 88859811084653856798556166) (lf 1080950781652107294) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197744817) (lf 9150449846254446313516) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892547) (lf 140747018305550) (lf 1892547) (lf 1892547)) (lf 3293455))) (node (node (node (lf 11208351879) (lf 3342703) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 1080987065535823968) (lf 59926403915789) (lf 59926403915789)) (node (lf 59929625468941) (lf 9371873836529263165504) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429734148749317144620) (lf 8560226092389193351210) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 927828394321764490) (lf 864780749256523806) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1089971177395601554) (lf 7822284261949826400280) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8855446076609906933904) (lf 14966161468) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9224480056519836713138) (lf 1044939574403203134) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269909) (lf 1144024269602144328) (lf 1269909) (lf 1269909)) (node (lf 855786745484361882) (lf 8855301933377975222302) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761931) (lf 936838887815544844) (lf 761931) (lf 761931)) (lf 141304358953199)) (node (node (lf 26940786663433) (lf 837764098355052588) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 1080969471201902638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 140747420958740) (lf 7852564517) (lf 7852564517)) (lf 3162407))) (node (node (node (lf 110510650499207) (lf 3441023) (lf 110510650499207) (lf 110510650499207)) (node (lf 61027123601455) (lf 9150296712871999160344) (lf 61027123601455) (lf 61027123601455)) (node (lf 100949364644900102929432590) (lf 8855365006862502707272) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735787) (lf 7231979457584931782704) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013707411) (lf 864785690750451747) (lf 12013707411) (lf 12013707411)) (node (lf 958501) (lf 9150503878454858579992) (lf 958501) (lf 958501)) (node (lf 134704470204565) (lf 7674485120582419595272) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800631) (lf 140753461166188) (lf 8523800631) (lf 8523800631))) (node (node (lf 1843359) (lf 1080987068958376032) (lf 1843359) (lf 1843359)) (node (lf 69823350956087) (lf 7527046293573482151976) (lf 69823350956087) (lf 69823350956087)) (node (lf 1126021966727823514) (lf 1098975073886666764) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 141304358904033)) (node (node (lf 92919941079177) (lf 123154966773806) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302198343) (lf 1117015860944044078) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 801730897652367396) (lf 16040911047) (lf 16040911047)) (lf 3359035)))) (node (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 927847086018904128) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128106595147973) (lf 9150449853951027707962) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 140748495093796) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1006739467) (lf 131954482741360) (lf 1006739467) (lf 1006739467)) (node (lf 11215908654132681343016) (lf 9371720692151699734552) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 62127843434569) (lf 1071972718918615048) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695761) (lf 140749434224690) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3691241495) (lf 878307492936286266) (lf 3691241495) (lf 3691241495)) (node (lf 532535) (lf 8264898036627138740254) (lf 532535) (lf 532535)) (node (lf 1827015) (lf 1044909887320457224) (lf 1827015) (lf 1827015)) (lf 1153058410315284696)) (node (node (lf 1351717) (lf 1143997877900525592) (lf 1351717) (lf 1351717)) (node (lf 140200551833759) (lf 7600959370658021179432) (lf 140200551833759) (lf 140200551833759)) (node (lf 17248821457) (lf 134148204101644) (lf 17248821457) (lf 17248821457)) (lf 3211529))) (node (node (node (lf 11074183301) (lf 3260771) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 1080976070419546188) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893214411) (lf 9150485886046581620800) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052578913616040) (lf 8781695105466144456742) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 25840603750411) (lf 1008913529116033048) (lf 25840603750411) (lf 25840603750411)) (node (lf 1080969475564863656) (lf 7084387477402337886232) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 132505178595473) (lf 122606552842276) (lf 132505178595473) (lf 132505178595473)) (node (lf 132506789224625) (lf 140753058463804) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 972861642219094152) (lf 1080971125838446656) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8120508441) (lf 8264961087021922041886) (lf 8120508441) (lf 8120508441)) (node (lf 5973286937) (lf 738668406630367244) (lf 5973286937) (lf 5973286937)) (lf 17181917428)) (node (node (lf 127004935774343) (lf 92368640786472) (lf 127004935774343) (lf 127004935774343)) (node (lf 1597507) (lf 8265096202707324796972) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 8560226076996030562318) (lf 1925283) (lf 1925283)) (lf 3522841))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96768634470564) (lf 1144046256412147824) (lf 96768634470564) (lf 96768634470564)) (node (lf 114362968260804) (lf 9371900858127027437632) (lf 114362968260804) (lf 114362968260804)) (node (lf 13429734148748914294828) (lf 140748897746986) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 97316511015049) (lf 927848736225869854) (lf 97316511015049) (lf 97316511015049)) (node (lf 417829) (lf 9371810764144247308312) (lf 417829) (lf 417829)) (node (lf 1728707) (lf 1071972722542493758) (lf 1728707) (lf 1728707)) (node (lf 136905641320661) (lf 936856481880997956) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10551960982613777399830) (lf 1080976073842098252) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126002723126591642) (lf 7822320294045380313118) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 614427) (lf 91263491948556) (lf 614427) (lf 614427)) (lf 140204578824383)) (node (node (lf 57727112241161) (lf 927836090902626348) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 1080973869248479278) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 8560036937906308562980) (lf 15638241445) (lf 15638241445)) (lf 3326247))) (node (node (node (lf 84122371432581) (lf 107213658325027) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026049810471) (lf 6715371531134182948888) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858300559) (lf 8265069198701746569292) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735759) (lf 7674728336952530599984) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220629) (lf 107214866432046) (lf 1220629) (lf 1220629)) (node (lf 7852236821) (lf 8855364980474223640600) (lf 7852236821) (lf 7852236821)) (node (lf 729159) (lf 7674584199774221926408) (lf 729159) (lf 729159)) (lf 16712130791)) (node (node (lf 1581209) (lf 1144046259834699888) (lf 1581209) (lf 1581209)) (node (lf 34638576148527) (lf 9150359772062875484200) (lf 34638576148527) (lf 34638576148527)) (node (lf 794719) (lf 107756703416332) (lf 794719) (lf 794719)) (lf 17248952545)) (node (node (lf 128104447402121) (lf 837769595913191478) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503843527) (lf 9371783759039157452854) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 882795691481989156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p28299 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x136c2978fb389da3ec64118efe9f5f057c285874a872b1cd437e858b0eea0e543b14fad8bda1d827d5c6dd0dc6170a7d4c8370f9121a641a883710d13e9e43987fe834300dc0d04fa58a8a13ea7d1c3dd09f53e8603587d78fae21ac3ce4f9f8bfa17ec2954f9d8c961a1a7cdc7350b7f1c243b140fb8b7616fc07d82d89f33176c31c4f9789ee1baa7c1c3050bd63e0a7cac0ab0aed3e4e2a7852a804b06740124f918c8a0a0c051821c9f1f17cc0fe87e09f1b02a42438f8b81a63e2602a852a8b37144c28a859a9f0f028c13e821c876f1adc1db82c49f0b1c042a786350e413e0e0c781cf050e06d27c0c0a704550f6e1e0845507b51eb641587ad01612036415880c9eff0d4c3e64f7d87f610da683c1d31a0d3dee2f785c29ef30ff40114f73814202e27b2c19d0b6616ec0e4801505b53d360ce8013003207242da82da9e97027c0584f258a8a14aa392c0411e491c7638e85150e49211e43088469e9305540a980228f5321b43d447e58fca086c79c478d8f1a00227a3c057045616cc0e448538bda1abc4294f458fae21ac3f6829e8f231e440044f438d36183a77dc64d0aed34de430884e9a6b32741524d198782175427383da8f7f065c77d479b8f361efa67cc57108c506b60cb85df0359326e0cb81ac87e70f0c1f948538eb61a1a403c5ed0c751f8e2f686388fc3015c0e347db8f5221b43f741a9832e06a23ccc7a701611e560cb8f48804b03dc7ac40079a3a001c012478f8cbe06be3cc8852800f001c07b82f119f1001e0d780070682065c7ac8f6486a721ac3eb41af832e064c0ca8d0f1a321e3c0d781a51a3a0bc41798cf91a6e03dc7ac86d30442088c1a6835506a6326a0d7c1951a32064c6878197035e3d1c67c4007800e1e3a3c9c197008617940d6478f9e86065c2f181ad007e3d3231fc5ed0e2e18e2003c007004b009468c43d99ee61f5a10dc7950fb5009616e8d1c800f3d2c67c8197007e3d147a58cf9032e001c77c86d31e85001e7bc8d0f004a18fc10d87e30f261f643f0878f100e1fb41808f4b19f2347469981a50462072c0128d1505e60ec469b82a10d221a8469a8d311a7217b40fc87171a0e3c1c79b81b3036a101c27284f70002001c2d183d91a59086e012821b1a2918fe6878d150c7e09a41848d289ef33d2c67c80f7032e3de47ac82d90dab1b543a14f799a3a06941a6835506a608841118c9b0da63d9264ec7d710d61fb264dc1971df203dc01f8c9b193a3dd47bbc3c70aed3dd62e180230382170c011870b05ff04b418d41af85fe065c0d7800d001e3dd416c85bb04593dd607f835302b13dce3c787ed0545086e67980a1046e086a7b8c7d910da1f8a10fc1f5032e3dbc0d585ab0b5a087a7b7c00b001a071c2d9822a9edb065c00681ae9ed7053c1ad4f69832e06ba7b3c3c3008617941f74f638eb61e2a7b0c3c3008617941f84f5d832e177c0d44f4f90d61f82012c025032e3d3a10fc1c7002608aa012c19704b634cc68e8cf31a1e009410f8d2d078617940d682031e9633e47b18f6707e23d747b04f6789ee3d961798d369ec30f0c7b083f29ec703dc16e8d189ec3008c7afc44308c53d7600a83fd022a154421b4f5b9e3605627a0c0b91e7f214441dc82b0f591b363d5865d90c2202a10fccf3006634cc22a85d10782347412d8d0f004a028432181930462065c36681ad0b5e178c69b865d109a213c3c787950fc2202c10f83db06820d0c2738d191e8233e2366ccf3006634cc22a825b1a1e02841188197039607d410182ab1a0e34c42f486cd0f1e3cfa366cd3319e617441e080a10c86064c68e87d70fc220ec79c821d043e16a467b827b06820d0c3668d291a320b6400a801902d6034a012c0a10c86064c1188197001e0094021803f1a5a33e41e085d108aa02e43d387ab0f1e1e543f0880b043e0f6c1a0834309ce346469b8f598da60b627abc0a1048a02e20d3c197034d3d560cb80430bca06aa7a9c84f0fa321843e84f518c9e02b41164f4f9e8e3d367a58cf885ff178c69b82ff1a393d2e1788d1c9e93178c36982d9001e06ba7a3c03f1e8b06bc2f18f439a6e0bcc68e4f4181ee0b6279fc7a701713cf60538f3b8c9608aa79cc193009a09f40db40d990e61f0206bc0d70026036279bc6d30dd53cd602585e9036d3cce61f8f3186622baa797c20304c53cb60a68f2b815a15da2cdc5870b3a166c3b08571091518fe6838d1504ce343a31ec63f0b5618f2794c6c105893c5e2c48f169e4f192c34447378c9a08aa21cc7390e6e170a219c4390a2610ca792c3c309ee17841f94f23832e17940d74f218eb21e2a78fc6490c8e15da78ec551027d3c6e0a5814d0045208e417861790de208a30ac6170b4618523aec58b0a561d742bb45058a1614143a54f198b120fe421f84ad09193c5e1fc84909e2b1ccc3a14f13887e117a346c64b045d1a2e34685b30d153c4638483a49e1f16140a3872902c23c363a58f0b8f9220dc43d481f844e08ac0a7864d0c9e15da1acc80910da207a1abc3590aea0d5a784c5e70c8a19d2783c5db0c6d3c161e084a9094e0f5a781c3751df93c0634c86951d753bfe2bf852f0af2165255ecabd06620c8c6044abd95ba0c7c55e4efd823e057a69acd351a661a5c68a4efb807e06ba77cc0f705ad35560c781a099fb33f4018802b19e133f66aa802719f9) (q (ReplayFast.packedGroup 6 0x1e464368790901321b440447cf90da1f3a41ec86710c9158e4378562902f21bc40b47f790e61fda3f5c8730fd51ff63fe885690571ff4425480f8ffa203a3dbc82b0f6d1e8e41587a28df3215437c478d90d61e323d8c86b0f611be643186f88b5320fc2d44829908216a2413c83d0b51158e41485628a1b209c28650398dde2dce394814716e540de2f481b9832206e22c8c57f0b2140d608f815f8b0a057a819c53b0b2715fc2c9501180320b627d1c5451f451d3e2c1874e9e0716147814fad8b163eb27f5c55320213e960ce8fea9a3313747d24035806a34627c8c1931f213e060cd8f808fc306643f04f59833a3d6267fc5f91e4d1cde0cd87368d1b066c34643eb87860faa1f8c3c307e11b5e27086d681fb138c07e41ab832e06aa0e4c1990391089e0cd82268b43161c2d041c78332071a0e2c1990389070e0cc81c289f7137427d444b878e112a1f6c3c307d90fbe1e183ee891b16242464405878a1012117c19b045d08a60cd8228845b066c116422b833608aa247c589091d122e2c4848a8923162424844938b12124a3b3c58b0ecd1d862c58760800f001c67f42d9833a0b6216dc19d05b50b5e0ce82d685a7067416942d5833a0b5277cc19d1df11d8e2c5876282df0e640b74faf8e5a3eba7c7c1991f1d3d460cd8f50843f096c10f503195220cd418a502f87f614aa816c15d0abe11ca815c3f9097210da806c4a1201a1e5a814c015022913f607f810309f93f7629d86d90dca2ec426d85791fb9409e39687690e7d409607580989f5b1c1c7d650238b120fe42954d37873204ac18b480b9a6e202a810c5df0c7516562bf8594a03f161408c815e9ffb12747fe501d89521aaa80dc7ff07654066398872f0b85405e2ba87429023219c408487190e6160c438874aa02b1ca42c183830dee1d2a7e9cfd32027140c28089bca0231c0439144fd89fa2ec27facff508e11d962c5867f0ec21d9438483a0a01f14e439483891fa540360688bae8b7f16341cf85bea00b163433f80d10ec2149480544eb89b613aa7fec3f708313fde2a384fc9fdf1da47f6c6fd0e3d3fa61e584149e7b162c3b48f3c8f2f129c25484a1175a2eac78c8bae8013002441587969f8316147e04f3b83363cea77ec585071e3bf27f2c58b1e793f6e0638ba49a1716141c58efc9a0734f468181d31a15206643988189f871dfc26544fd89ba13f27d1c4dd1fdd217626e8fa290b7217442d4fbd8a2e14a438f4fbb8dfe186438d4faf8b161da437e87628a5b1c242968ffc89fb1b9427e4f9b8ef21d02786c4b71e2d2dfe2c3839b0eda3e6a296c73507360544296816e96e70e244dec5831e1919ee1cb867a862b26f418a416f8b1a04ac0a8816e94f710fc2bb44f9887e118a18ac4f916fe2dcc7dd833d14f50c4e189852906293c36786815e8cf71c242c5876f0cf53cf61cd8f9a9703121406b407f9f4e0eca039c07f00e6008a3fcc86f0ff12df626d83cb09d1209643988250a191c0e38187070b852dee2b08fc2900b1374087854909f9132e2c384cb0a961682401c80510052de643c881b90ba206a5b8c4c908c514b679e835c89f313e45bd877b0a592c66081813289f314b43be84f88f83160c1c88fda8b2314dc254859089f313e42a38b791dfe20b443987c10aa629ec5b98fbd1fca2c6408c8fb71e2a2dc25bbc4e10aed13e67dd8a7b0a7613e25bac5f30c752dbe26e8fec89f314b43bc8b7d16e63fa45c08fbd1fca2c641be87430ada1ccc5b88fe91702160c7de8729028e3ebc7e988730af215ec4168b7916ee166427c84a907ba2dd2296c52d137b060c4de452d9f7a2dcc2968b7b0a9a1c7c380817716de3fdc58c452d96e63ef42969004a01712fc248452d9fd22e047de872906e23f9458c852d028e2dbc7d7870110e61c7c41685471dfe2de2804c7010e3d3f8e2848132906b1ffc4008873106e1f0441a8fe302bd3f067e081191072057c3e5c8050f950bf617e8dfa9fff20c43dec8670f791f2637f86fb0b8514b67f48b810b063ef47ff8fc310e221ec4398837105a1f24296855b1df9401e4398fae9fef3fa45c08fbd200a1ca47fb8f0b1f85401639f873316e1400e399873ea0031ffc4008873106e1f0441a815f0ab616527ffcfe91702160c7de85610ab23bf47ec852c9f4f3e9c4384fd78afe051c2c9882d10e604641c28fd69fb33f643e04fd58f923f541d94ffd8b161cd41ce87669ff7137427e4fe98ed23fa27f7c3dd09f114b62bf8eff0b2a2de4296853b09ba3fba7fcc4b31e253fde08f8fb69feb10ec2324ff389ba13e27f8c83710693fbe53d8fed821e13f27f5c0f705a53fa67de8fe78e5a1cfa7f2c1731379026e08c8fb681330264005809a9fc7140c2ca4fe18bda1c8a7efc4db1fbb040c27646778ee21bf42c586dd0dc61cb433b467b8e5a1d8a33bc7610cee19ec2e14fdb8cd21d327e9c5831fa53f66439882c9f5f160c7d74fd78f82057a7e9c595105a21cc7d7c7c110e23eba7decfbd1fa60cc45b94fd5906e20027e9c17f14f61b945bc818716f63f4636c8fb89f9f153c31787229f9b20b47e5c87310e13f2639987409f8f20b477f4fc585e204ca7e1c5830dee0e3c3a54fc18a761652083c10d020e008a7dfc3f9086d3ef653d8fbb82fa26f27dcc5351f67136c2bc8fb29f6f16141b7814702bd3ece0818fb29f6b) (ReplayFast.packedGroup 6 0x40143a14f1389623c4a824c39b0ecd411e3b4872d208b1bf43b05043859a1b5a820c5130a4e04fa81fc62b0b8540f636c9002a077154c09f50318bca0fca816c81b1065403e24c83d293b30e040a3903480c7018c4ec500d8cce11dc23a85090abe0572805c3f909a920a6330876680c705f403146038ae21d0a004c0090c0620a27f1c389203d106e20d841909ce3f8a802c57108c9024e01e80929633051c58c5001809e024a7fac81b0f8d3f76334874c9faf00f42334fbb8882170a7a3c8191f963d1a7dac44108bd3d1e238855d0e913cd62b0874a9dfb03647e58b7b96f63bf25dcc5c3088a19e42454bb78e6a15da5dac0a71e75018e03189d897671ca45d8c6ef0e952ebe78f848908952eb61fc848c97573eec80c873e974b110c23048278c1e209c4224b23807a0fb2094c12d0251018e0c28062952315343c285a091fb15343bd85a08f2f0f74233406380c62ecc47e8bad09462eac24a9031011a1e5c3198499175e2a4429d8433079240ac2a28bb1175a15ec2ca882f0c2e3d1a47ec063176623f45d5849d175e125427c48fda0621e5c15c8f35176e2ecc031849515220234319843307920f745d885790a761b1c36586610ed63bfc5dc882d105e1bbc7e586170e9213a439388f98db21d0a3e0c82309d11e5e5d98063176a1e5c2508baf174a129c5d6843f09522eac06680cf0b12403459188f911fa3fe41f083dd00463c6c5d884e31dfe15dc41687270e5a3f2c3e08bb89e6b2ecc031849520623cd45da863105721de43654f35895212845d58baf011a3cd27b7cfcd0b293cd62a7863520553cbe30b882f0b2920962bc88249e4713ac30b882f0b253c3e2f083ee974f10fc2454b198e520e044de48fb887a11ca47bc5cd1aa920962c9882f0c2e0e3240ac593104613b23cdcf1f0d111be6004882885ff06ec17f46658cca1c4a031ca9100c60ce45db46cf80863c8a332c5070829198e06c85a9905a087227ec73306b50f9e33f83d58e5a1d821e9c43d08e10e3636d84ec860f01041f741bf887e1232080c669071a1d3a031ca9102e606145918bb3023214ec0df80eb02022ec40318b18820306fc07780eb0a8e040418383d18dca3fca183cba7206218d41f183e51f6904060df8a91030a2ecc29d81731646046426284b317562ebc1fb821d105a036440c8f3480c72a4429d8bb10af240cc416882f0c2e018c5d683d102023dbc5d541019032036426d8a91023216143879031039623ec47b8407099e12e42a78635086a2ed45d783f5087a219441284710092030408084eb09da0f4c1ea86cf060d0f465d88a9107923d1a031ca910af240cc4178617105a206406c84db0a7604642c2870f11f623dc26284b309922eac5d78bb500c601941fb8865104a030479784eb09da0f241e886cf0b020c1e33286670cc616a437c8829060e00240a1901e837f2a440c28bb30a7605cc591811920620f9c7878547037e2eb42bd903310621ef409980ff05ea3fec27d80070dce00f404683ee837f2a440c28bb302e62c8c08c854709fa14ec81888f911fa06fc03a8081011a3f5c27d84610216110c01144fd8a7620543cd84fd02653f5e1e48bab082e118c1fb843f175d06fe8188fd70c620ae40df4f0f952206145d9853b02e62c8c08c8bb1163315e481988310f7a2c62435c7d3081320ec05d43e7952206145d98173164640c40308f0f0c620ae42048bb10a8e06fc5d6857b206620b440c83e710d63fcc27d86e702263ed2435d031057218c47b3821287cf151c21b886b0a4a2ee43b88fce837f151c81888f911fa0f9c7f984fb08c21b7c3738113021611042218f690b86008c0df820c87cf40c41f483e71f6b3da41094409952214ec2044f0f80c22a440c28bb30a7605cc5918bb51e1e151c7da821d105e185c7eb8ba71fba3fca5d3c54720622a443728ff702260c8c1f78ba70c563f6e38087209faf06145d98a910a7608740c28bb3176a3ed45d58a9102e62c8c08c882d1fae13e45d74fd7903203641fb8f349f6b151c8188a910c6a40ac2198437175e0f741fa8bad0af610f4819882d103211c43338bb91f0f1b948134f0f952214ec5d884098af240cc416882f01b2206430b8f0f175610245d68f6f87963d1e08184ea88132a447878bab02323cbc27583c908123fe45d78f359fb62192797c10315213c3e0308a91023240c40e588fb11ee101c2a78635205610dc2198baf07ea0f2443284eb01820314080c029020201ac3c8c7910f3d21ce1fc842e90df1984248486d807200f427d486b886e10cc81583f507ba2ebc5d6843d093211c43398ba4825304a401145818b023fd2433cf2f0c7921962c0902c8ecb40143b2457f8afe400241ac57f1069207e0cd881e90c7051c80748618a763f5a42bc5791f6921561c48f0e9097162480541a18bb20682420c19b1e8d20fe0c88f8687b717441ed483783be3cd22ccc19b1edd05862c28160836706440d9421d8afe16620dbc191036d06d60c881b48327064c10e43d787820f5a277c4db09dd11ce2c0847289db136c27644e989b613a2278c4db09e1165e2bf85968e97160c3a541658b0a05920aec58502b9058e2c281628e9b160c3a647498b061d223a8c5830ea111e62c0847888ef160423b44718b0211c223ac58108e9143641b850c902720dc40947a190c21e82413c86d104d))) (q (q (ReplayFast.packedGroup 6 0x51c80f51818bbe081401d81aa998b331412b825319ad45fe035917d8f461f4a662ccbf04b233128bdc42d0129334e6698cdaa2f30dbc50c5157a2ae2d6a663c38917f932ee65d8cbd039e331a65dc1d503c232ea8bbc643032545d62fc81c4a2e7015c0e14f0987223082660c6410cb132662358f08992f325c0f081cf03ce326264bccc1039632f40ea81ed197645b464b4c9983963304663916d193145c602881c6a2df01440e1516d80a245ae2f981c6a2d3159c3a05167809201a258cc6f716314596203844d09a1458e2c5858d069a0e928b0c37d06ee0dc459c47ad8f5a1f4a669c3b119a5457e0e08318a2bb15e48384383871e0e0c5a1515b874a0c5a8acc04b2281455e1c08c20a2ab07ec8a9c05122a317e40e3514f860a06d28a6c58b0b1a0e920dcc04b0371452e2098610a29316242c5868aa28f1a6c8a2c5e70c21450e0268289228317ac0db513f814e1a3289ec82d211b14bc8464b95972a2e4424c8b8ea277272c24c89c8a27317e43f05137814e015c06d51358aa61c8a667c2f105ea3822660ccc1199e07a465e4cc183c207bc660513380660f5c36680b2a26300ac6aa512f80ba015c246512d8ba644a47a98658a257179c2e690d7225300c46aa51279ece0fbc01e8212a24b10947b35121809a4482891c2a30fb602d2890c5e9223f09c41518c9d036d168e2d185a70cb1447640787a4a23702841338192a23319cc3a64c8187ee12742394c778cd6128423a4c6f98ee31c424e8c8098db129c636449f8936127c6374c6d894212a46364c778932128c63b43d18a8e0f4288bc67d07fe122a88ac53704393d1e29b83f7093a19cc10e8f4710593f763948fdca1cb015c872511389fe14242c98fd902bd417629e860920b91d26250866722221d2428085070b2640b4238511190f221ec40d8ff108e213fc2c94def9ada37bc12b8e6ea21f00f42ee842b07dd443608784faa203216c4194df58bc21d126f6cded1cea37d41298d789bdb37b470582491b1537b6123824d1ab9379e6f38ded1ad6094c7274de79bce090411d8d5c9bcf4404705423d847a379c6b1823f1aa1379e1228de6847b3614702823d1c9937ae886824104a637aa886cd690476356a885c2451d6944260b380a501a5441e0bf8bbea20b04e40485103a20644144a984a71295441625484a312bd440e4bb8951093e259a40ac52f1029429629790a4a203362c11e8e4ea1ff0bf431c50fd842e393a6f3c2571bcd43ee3258228a1f308040d3504d8bf2413287bc5ef0e1943d64cd84a7132543ce29c8594a1e311d4877c5570b2542ae31990aaa1db15ec2c950eb807e010c27d50e98b6e16f434450e78b5a1a22872c1c90e0e17e43b350e387ba3792378c11f0de214e41c790ad21c3424c2ca445b88b620ba86fc447004521762a2885ca1bb16cc31b50db829a052c04080750045436629d8594a1af1844844c82b0fa921c63948870a06b422481a50d58802033c24650d38b761baa6f2c08d1bc943463c08740a19f3f648194f2f8af23cba839d07307ad4336308806b21971e8c42450c9890a1352863c499218b10f423a4c89991219ac5fa5097a12e0592861c7d10f55379631984cf086508ce6f28233218a39041298d60846708cc12482471ac537968618def1a9e09046f250c3a18635341268de6a18b08ec11f8e6ea18708dc11a8d50a18316d43755029801640a285fc03f217b178c7b450bb801a006408a45338a7214ca85cc5590b2915063a78fcd0b2514ce2998541160942de2be84ec9d4317c42f7852a9c4315e42764c8f961214ec647445b902e116a17ec5db0e890bb61648a0685d3388417482fd1d3d0ba617482ed1c1538867108ea11d9121c64388592a16b0f2c27550b38da63be2858c00d045542be399835ea15b156c2ac89bc9d430b947504e998446170a6e7cdcf09ce3a62855c3f9096e10da842c14f210934661f281131a3142a60d78658898f131c853ccf90e81423e380908e90e321c441650a59fb24232851c54f0c5e10ba850c4c901e1427e1c8866920fa407a84ec6690e9d426e05380229083029c420509987260ef284bcff508ed425639483870e953f160998fc505c20d22849cefd105942463968740a11f1e1c7e7508d8af2164a845c67f091542267ec8efe977f018c0c38bbea0fb3c2c3a74bbf80c62efc83a507b8c021aaa7eec3871fb941de2bb835d1f67193c056822a977f018c3b78bbf00c63ecc83e5071828e0e243948fd29f67018c7d980630db2060c8388eff105a036483b90030efa1b6c83d4fb39f6641c23b7c72d0ede1d0283fc76f1fcd41de83b907f1fc6275a7f6c7751fd9421e0068f5aa10b1cd41ad50838d9a0f5a840c6350e453f8e0a38fe2a0ff060c4f3507d8306261a83dc18313c941e60d5800b038d41de0c1817513452efe83b8a990a762efa83bc5350a5e2a6a83ac18313c541ce40787d4a0e3060c4f0506f8c621c72836c6830d02170a40ec7610ec619841b4881d08ed2c6608f8b18903b20743e58160a0d70f2423250698ee63fb2833c44308c941967f88594a0c71cd43b350618a4a10da82fc3f9091519967fd84fb0db20f24332505d907a2044332505b8ae6118a82cc5e107e1415e1fb83d2a0ab154c829c6310e4541462bc852f09460f2c791504f819e008a797cf2f09d9413602b81c8a097) (ReplayFast.packedGroup 6 0x4fa93ec7090736418a93dc549021e2dbc4369279824e04fa93bc72d0ed60e843b1521d8666487293ac127011e3c72939c14f02b1487690e8a2302fa490243bc6ef028e0e243948bb110ea21dc3fc883d0e260bcc1718348a4830ccc9205271818e2622937c21b0f5549b636c87129fd312947f45241a43a490419c926b830a263a934c73523fe0d74225c64f0895499e1c88aa2a4cb192c302822b09ba42ec0ac4ffb8a863fea7bcc3c51ef1498e1bc89fca4c30e444f6525fa0321d0292ec7a90f3d3cae7959182a4b71ddc33f84bb0b36168292cc7090ec1158e2b187c2a4af0e145ed52558cd62f4a929c39117893cae1c28bd28c0b3cac40f40098c0a0022928c19100963e82383c7070ecd493e2b98158a48b1ccc92251e181b23f2c8f0524d8ed63f92925c6e90e85492625c8f16a48f1cb4922c76b0e8147b624d80c723d9490690e92409feb126c06381651fea47b2921c57502b148ae094922aa4830ccc19c8ad8a47f16c42db86369c7f16dc1e285bd078e38fa90ec17f243930961e58c24a47b049c18d523b809e034a90ec187243948e67e5874ea063010c81843eb87da0fac7b3803d0bba084a91bc3cb158d48d66fa83eaa1ff3eb487f5233807e326a918c0f705b1070e0e181c500b63e7a917c5431ff63c3c27d41019f960402916c0ad045d48ae1fe8f2484bb065c0cd825c9eeb06741658f74a453053c39a835ca44f11fc2bb5225807e0452186c04f01210c2e186830b0a55488e2888576a22310f424c867322221d3a90ac3fd086d0aee19282ba90c7126487642bb867248548f7921d0672218c19b82bb0f024262431c3390306218a827c0cd209d0aee15d82b713094886110835ca42f06f41084c318bc6326a5e4cc3107120e445e44c31a42e30c290fc1831369487619c81831331486e3778b72a43316241fc8f24a42f0e145fc52158306262a903c5390af6481a909c3852305218e2bd898d10c619ec4cf521185620ef2907d20f14312ece1c48bb2a41f460c1c289fca41b1e04801520b8932314a903c6db0f8147be90391ef2411402e21a900b086548260be8a24a40f47bc902c33915b546261fc9188a407014404a47c189460f2c3e08592a403123c24983f909b147fe2c587351e560d728fec4d9091547be0bf91eea3f7128c51951f986ca085c1a551f799721d2a8fac57b21b147ce0c18a56a3e30ce41928abaa3df060c8b0c33913352dce08c8b7297ff0dd41b78bfe968345845a08b4aa3db19ac86251eb8016003406951e98a9612d47df51e79fea11ca8f1c0d91f96478a8f2c10b0226008a8f1c37d23c32ec42b0901ea3bf3b142cf8eb4a3bb03647e581610ac22ec28edc4551cfd35de1e284df0a552dbe88685491e1e2dba6a2cd7709ce35128ecc12101f9475e0ce81990631475628d84e105b20c628e9ce691ce6139c6e54b4186de2d02038c4a70936291a037c06f000201c2468c8d111a6008a869c5ad21a5474625c8baca16b15f485a4b4186d60dc45a0512d84ae44b2890c1d92241131e3bf84c687070ddc1c1511b846e446a637cc6d18dd127e250849e8c7f176c31f510580724412080c6f7020120562bc8814999f0be46674c8f8a66323a8e3c58b238d41e62f09078a1f300ec87c5069814e089a0d0c54d20d1063e0c781a087b700cc1ed51cf820614ec2bc84ed1042036480f4f238a5e15e479144fb8a8613ea8e6c72906e22ec28dac3490ff61fe47d4887523693f567ea8160a1bf1244247840121bd1ab62c884a91066216c3564f2589ba3c928e5c49d07ee11c25d7c0a9175d10860298421080946860a8858d2341472621e8c80a38f137c1e285530dfa14aa3a4c7290e91387670e82f31d860bdc70251bd85c63b0a70ece1d05de3b0a6f1c5471fe534f62a18ff2897b0f1c2de83c50b6e12f48de44cd87860f142db85b10a9613342178431011a18e2681cd3d1a06077c0f58de2a38b1bf43ba9134a32f13148cb4fed8aa63fb28e1c3c3078e11928e0c589234946fe7748e850d2e3baa412c539104921c63778870a37b1a1c24551bb898a118271fc6870925386e10081aa9a7b34f471f81d11c3546e62679196a36f0f0c1e28551086946d60a391b3871246c63a591af8a16057a8d6c2b70c6208428d5c4c908bd46a60cf823d04aa37aa1a7c34f0aed469e2c584df078a463e384918ea34b0f1c26f91a3829e46863998576a33f12c422f519d892a428c22f919ba3361264251894ca337256424e894a88bf0f0c1e3845ea21b152488651998e5a162c1e384df029215da22dc57b093210f422d908ca32f0f0c1e2808b0aa210c28cac4bf21170f1c1e2908aa1470f0c1e290a2a327151c27d51918aa6137c1e28701231f049c2954dcf85e60b8c6e750a5a14a057a8c6c931079624da8c5c96312ae0f2c4ba5189819a111c2465187896e21ca83cc4f707e10d1e3729002868b0d1c2b08344a07f188481f4fc19f9a4052662c0c702c1277e2c4858713c6277c24e89da997315642b08fc0996717cc0fa85df20f132ae06386731971328e6628cab19460954659511f833a066c1af4837809a447a0c8c191106d461602880909997066c11685bd004532fe2bd9070997b038c06b4ca78be60712478c8f1194e32ac1238ca291e323c465e824d197d23ce009822a91e309241298cca80e723cc4788072a307)) (q (ReplayFast.packedGroup 6 0x16040be882d05763caa93cc46508ce10fc26b5255893a287a5d9cb8d17662e6a915c12722b5427e399858102fa20bc30b82bb0a721d0c36c927301fe043c84f52058b62170437551d980f249e25c9c4a9144920a62c0817d105e185c42a82bb1052286c5c9906b8db628825c9c53923b22e4c71080ff0a72476429c81590ae62e4c8359116a3b349d407f909f9c42288282ed27525213f9e62f8bb318313cae7e58a0d176628a2640c78b0e8122be16591d890534434332c3dd14351606418883d105a206406c8855057614e42c7815b031a481438488af0e5a19947958c81260a051c19c8adb15ae1b6c30484a920ba1c4c1e4850b0a0e3fe40af8ad506d220a42c04c819e561cb42c58831102220b440c814f24e60e6c8d2911f210a03fc85d90290596008c0208ff918a6209492a4665a40a0aec42a815b0b1e0634457872d0b1620b440c84dd248e3f9c982833915b619940ab8577087610fc56a909f190119962548609028e20c4408883d105a036429c86650a262a8c1c28161017a031c9558ad49fcf13742c5814f209215dc330843b087e472c98348af82b6163c15d818d115e0ce441786170a722b4456b84c50af21b6c9724f2b905e185c29c84c91fce493423386d9260a0f2488b8f2a915f481415d872d10aa1c242c584dd25a6055c2bb83c708864b8c9158339115d4b4e41680d910ba49cc9699302a40b0aec902833915bd48160ad858f05760634418883d105a3f2c29c8bb32612101c98292730e664814989c4c908ce4b143a15205a4da18249025309905a3f2c5d9870f0b1e4c243c58fc926094c2641786170a7213245b884670ae20f2498487430db2445c988c33915ad4c26264846707ba4c24987d2fb24e54c36408883d0a921992985c07b1e3949b638787470dde1e2c9364f2b905a03647958ad6a54310fc86a92a0a61320b406c8c1325a72b449699182a60f0ce456a4a7b988230dc2c5872d14f54c1619c8abea60721749398c1290ab0c9442a438d8af20e3297dc46708c613dc3014855857621540be833306722ad28b0d2fb102a15c447c48558666215288bc57909d10dd61b7837490ef10fc94b849290ab280415dc58f0756060c0bf88770d220aec19c899306724584377887702fe060c3c087410e662214441898d222e2154938d27113294ba62c48a7aa2c345842c7817f075621dc34882bb0306290c3c0874125e21d128b0d24710ef05fc0c1887722c143d621f84ad25d121de0c1817f0ede0ce443b899f0a7243d44c892c1106220f430487330dde23e438950f5830605fc3b78339260a267c377853913120e44334874f10f63fc410e8495094243d4974843f132921de4cf86ef0a72263498187290712215443b8bb1017a182443d89911fe23c6410e84a113294c164cf86ef132e3bfc4168fcb13120e4484e5303a60215ec4c95301933e41c44c652ffa02e056297ec57308c94bee0ac80ff20d63c8a97cc52500bd211640488448013142c08e811b00121c4a97bc2650bca119297ac43f095a417a88bc43f09623c4c88b87411bea4062877c7c701b2206c41690ef08e54bce2c4911725d94bc62b8846309864bbe2ba8571258e056223ac7610ec619841b490f102c2156c2af8593205a11d2976c5c308722dda975c55b0b254ba61ee8460a06720b481950f18f8e036440d882d21e14b9e1ff884aa5cb13a427683c901fe493c23052e386722b42629c4a918a549666988e1303a238e292ac53d18b6313c30483f7082a0f2492a858090eb496443a52e1894230da96fc3ff0a554b761928c00a22315ec888520b894e482a96dc6010d4d49b6936873ea5b32b5484fc0c71545315e62f8c5b0dde427c5e94c1798ae40e460b502395460e140af8161022e031c8118ad4a5af21845ed52d5988240e460952d398260e145e752d18952129c61a52598ff20d2a922d1ab127d314e24e8c528ecb14e43b5872d094643b4416924510321d9456a832520ae2ad43309258a59f053c88f52cd870a2a8a965cadf0de22ad2964cadb18d2486c60e4a8186720cdc54050498e124122963c465258b010483c52c38376017a3c8c0bf0f2201a295fc4a9257d4b06254821ca57f20b488a4c9d854632740d952bd8ffa1f7a80ec60920394aee1fb9115105a20648075065a0ca2002924c03f034d48de91b8ac2978302f4924437586ea2f025ffc37d17fd440688086aaa57318cc3c550438dc2410a95bc1d722b10d5e0ce819b06ad4ad66fa83f2a56700fc61852b185322a927f3c76b1fcd4abe1598264a55b40a406d52ab896606fa954cc4107222f3a953c499018e4312306c6090c1a2e5a5c9c33717251c0e381852aa54b15cc5b852a38f261192950c5731e360fa42304f8980b23e2294fc119182a40e4626529d8992119a5e0c37917812fd621f84b308c521b61bc8bf487cb015c069404587ca21b48758044a0af125c82b4fd586f2031c14c8fd4a537262414c899aa3c714e41be86ef0232478c65c9241905a49044de529987ba443294bc5190aed3de61ee85451ef201dc2185295906a4a4e14c83b2a457346491591e4a483156c2ca48fb893223ea90ed24103024872663c38f198d4a4619b89c4a51f0cdc5cd528d864a2802945d2690aed4a2635b82c4a50f043c0ac5285811e42aa817c70b205d4a0e0879272a50315245b7927f90da) (ReplayFast.packedGroup 6 0xd6c07b8115007e099436d8bbe8b03160452946db8e6622b40a7815b0b1e06341dc83bb06ba23c436d494182b6163c0c68113029e1ccc8e187430e8213dc37086e9077211941ad844308823dd477c49358efa0d1a458cfff026522b685f874290f33bfc529415d90320364063815d0abe31da42ac2cd1ee9030e42a8183029e00240ac80ff0f2e1e446358bd90722030a3cbc4c90e661e5c98948558b1e056c0c6873321a120f624e8a5310ba28d2414c669018e1284414887910f6206c7d4900c90531d343a785610a16141c84b4825818e2e4a411c6d910ad1e463998f9a88e740b4239476587fe1232395c4a1018e19ac87881628db7181427184dd0ad6045402084648cdf0f247fc46258c4a314c61e462589524b82276c3910cd232e43a6887b08333fc47d490d90ab6407a1e7c53b02320e3c37b90e11972156c4de43498a5e051677f88230b01030e65c853b023225044a28bd918ba15e477f8fd3105a20bc4188145028603647e586170f7a058c3a5874d1c4213ac09980c30dea1bcc33785d5005a1be21a2c6f713790cde2588a4a84330e4488c40bf8e7219e405f411d802e00741e280d30919046e312871c820b04640b140bf8b1210fc2589297174d002619983e1057614e4004817d020a046c50e857b0b2a20bc30b8a2120d6481c85b80bf1435046e093810f20ba043c940410585760f841c6800902fa041429c893525b90416941928d249a47bc50e84a718ae288441280bf866e03fc93a89c480130f8415d85390b1e056c0c6885502364c1408e88290af61654417861706722b5c36d84ed222e04141e488ad116214e42bd8595106220f441687f701b2051c54082f105c237948f78aa3070a057c0b08345069202fc10c872b0011047641492e3240e4c4208dc85505760e341f0853909ba046c2a2893d0e120ce45698abf0af6051c2ca882d01b2408a08dc85502b6163c15d818d071a0f8429c882906720cdc2bd88b1115a2b443b28abf0b2a128c8f78147105a20c430480d910224b340af81612226047408d841508320f3c3c88aa290ab0aec1c683e110a929ee2c5814f0e5a13742bb911f234a0e6c384904924d2410c925906c90ab1cb45408829127a493442a91ef24e603fc98884a711f2205249ec339064a2ad242ac4dd029e1cb488f858b234a0e6c38482ff23fe4794939482986722b4a378c0ff24e50e3619983e1057614e442a838d127a20a460a857b0b2a1bc4416882f1f96185c7f386db216e03fc93a8a7a905324f429c810f105215ec2ca86f1105a49d47e58a7b866e2eca414c82924ea0cdc5c7493d94f6305449e857b20e2304c9038c1894f729ec2bd927b0de129ee93d8828871b0aec387858f0e66320415d885502fa43d41f08a1d25064a3429c857b0b2a20bc30b838d14f6317c36d90d4871b4a4437785390af6165441786170aa249d404790ab01fe0e341c89111143d0e3629c838d17a543d642a817d07c20aec9418a1d18af28849038a1a927b24f4620485587c20aec42a8c570af60ce455f907115bd21562c782bb0e1e21547a3c78b1f91215642a815b0b1e0aec0c683e10a72133c19c8ad315be15ec3778595105a3f2c93391dd0e9e02f43308f1725b1215615d83e11e8e315c42a857b094643d483892d715bd43d66108abf24a646227a3c58f05760f8429c87331e8e47bc968821d106220f497183390c1249b456f4f47829e1ccc88f815b0b1e0aec0c683e10a7243d419c88b315a62b7c9658ad1240e15ec3778ad70b2a492c4168fcb23ba1d3c05e866123b22b547a38aa2a3b31ccc25f884b091e14941ff84452086170a8c4ccb9023214e437791e1248143d615d833924ce2b7a86ac0ff1c413dde06086710df13cae2fa870c926b15ec2ca882d01b224d2600c4b923111bc629c8595105a036460086f120e22ff260acc15189a4574622461b8c4e186a62bd29f15a5300661089d9181521be05e886e97270de40b14b77870a2ff253dc127251e49d46209281127b481c62f493594022764506461b8c36170a414cc4d0de23002332c17d205242ec0ab872d0b160e6c8d2904906b60d7488f82cb24ca008c01f804104ca03bc233460d89be3dda2c0d273200603fc36c8e2087d348e441643e186660aec29c85811dfe087433283e102fa491c30643e18cca162c29c8581043a125477f82bb0b1e056c0c6882907d224d449b8c5b0e5a4b042508c39189e3fe421f90d520be0f841ef8f1b16ee41b21f4c58b0e8e087424a84dd0e5a1e5c53d92c118a6491449e8ff9087e43541f48f1b0aed29ee26e8495125e24b461e84a1186e4a8453d4829a48e199629c8581043a3bfc15d882902fa1992306c60d25322882332c49508ce118c21f92550cca2882414c581057620a45c985390b2a156c77f8c5715ad2e4e15d8581105214e410e8495261e2e4c96092c8972720a429c8581043a0aec42a90f5172612849644c17a5f60562414c15b0b1e0aec0c685390b02087477f882897272b5408c8c1690ab2b4408c92d4905312545b8857302b24bec988460d9726286a2c0cf2b105216040be883110aa0aec29c924717261834835853905762154418858110523cac923817d1726183441786171442445c71083c901fe427e97e81588c1b1524886810f07d24c348d381590c1218340a6814b127a47640114f2ba13e)))) (q (q (q (ReplayFast.packedGroup 6 0x1de488b50b994a243d4529911d149e061c0c090b8a23b294487a8a5307c30f844d9817502e242e685c8996a1eb43d452a889b1132445c3be877b1442293c856911d092a1284231843f1489447644c889b222e1dec527877d144243d452a911f1422030c88e511f9902447619889b302e2265a889c82d1f963f744fa4c81990204344164135826a444a88bc7450e821b8c2b892ef20321194231854f08462ad2889c0f5022943d63b78a2121e31cb43a0876921ab0ccc52950b9867a288285ac37d182a406a856c37b13e90bfe1ab87350e120d7417f8f488fcb1f9441f50ab8eb61a2a84ec5f30fc141764e68067145d3de62ee83f09bd7113c20783d69a9b049c2a8902e8123004c0068090847b08f46f58259048635326fdc6971981371e34a8cc09a3300b482e806a974b028c7c880cb0f6e1f9a42ec7df0fd206dc002819285f7031c08f816285db131468c885d07ba2e940858f7923c90bae063837902c2444c8f342e785da284a172c2eb05ca371c1738dfa85cb0bec1728dd085d7382c6eb82eb1d3d425e69284111d6141e62a7854d09b141de00a801901a941ae22a912ca0bb45f40c750498f26326c2ef843490d344741eb47138a7218242c888690e250b5636982d482cb051c08f838102c912c621f84b108c5410e0248e9d804e01aa5c9c5c70bd2104c34f8610848f091c5c94e458e6a162c94540458a8a0112704c1d5229d37e67048df905de3a72704c2dd05be3822164c21706ca0b247225023a0263f348e650138a72087208dc6ff0df6170c7d5811aa01b122c247840101a5401e79d8013038d3ffe2a9871e9be700ec0d644098cb210244284def83ca44a26adc04d04e206da6a7c05103ee025a123cd4f1ab6091c1248d849ab7353c6ba82531bdd353e12a8257049635b25c9cd5b1726353c12c8dee9727093c5c94d5b9be6356c1268e049fcf1cb43b6873e9fa70eac1998abc9eeb19341144f65a4861d02439c4ad10e511c642c885f10323fc42cb821d0aae13fc2384f4d86f642727a3c16302c21424285855f0ac211e45bc87508ec31cd43b04f2f804e171c22a8f1388220f5a77ec34d0d193b4639990768f031e049084e21828e0dbc0b0450586fa14126f2c3a11f5d32060a3872920260872629c361076514167e580d90a092ffe3bc8fce8a07058c0b0850325d511de3e390f1103613fc23b46638cc6460a5a0cbff16812ebe2b98bae915f14bc710415382a622ba57dc52f222d293629890b48c7f1abc31f49458c9e48b241ec309069a3d347b2822e883714fc20d4073811201ca0aec54702b920a61ee83d082bb1df43729008821b051c7e580d90e5246ca061c8291aa2030c08680c3105205f400492470e66053c525815d14161c24093894482bb4a0c5298eff105a491c52e811f02ba27ea414c0c31052043621f873324e6118c2328743021a12b483c48298012030c0be817f107a2ae43998f9b19023b444148a4d148a2bec4f98eff0cd2314a414c0c302fa1ccc004817f107a3e6c55c8c811da212846f2882890db0df43338c1490532954436882913e93b4652f8a4914a227e41be8eff0ce6314a6f2c14f24e603fc8b04c5786fa199c62b4bf1829e1ccc88f851b0a421bfc2bb91a508822fc2640cab90e663e6c5148a251442287c3338eff105a498460a483d8e66053c2c788a3107a292c05f8c80907b2984513837d107a20b460a867313f520f677f8a53021e4a6441e911514693546399834898ef3b4c76886931d9d02fe21f8733223e02fa602c5f91f3902fe25880bf1e261d0c2f092f297e33eac3a14345823e0d12436c37d10d92bee1be837917e12b5e05383e49573043c7fb49418a5e0bc41798f2e8b033bf42c0487983fa0b12432c5030a0242b23cbc37d200d14160b081630ac21412332c6bb08cd11d60638474828b20b4877881910c9030e2c7815b01861e5c3b7818d0cca0024061879710f2163c39a81450a5e323c1a4c7690e8105161a4876f128205143b48abc92830c7c55c43498ede2b7456b8769069121e63cb80c3001221e40c189410ccb19949394941866214ec55e8769028a0c8c602479790f2060c0618735029e162c26e8577087e110c3cb860d001249cc089911f128204a43848945873641241ae8cff063525064a08abc90f3030c2c7815b0ede06323cbd2470187002406183310f2e2c5c399927301fe25044a28b0a8f2f030c198879710f249cc07f873306fa056c2c783ab031a31dc3a186d910ae2aac4148bf515f531de4a28b0698af3bfc629c82d182b03647e5874d0e9e15848d7487981861e5c43c8bb38e66250243cc3ab10f11e5e061833100121e5c93980ff0f222c2447cc857115b1ccc47c47978186056c2c783ab031a1e5c939457f86fa1ffc400857f1f963fc485c85048187002406188ad15ba1ccc939894101fe2b5c4a2c52f128922b606186db11591ab630586ac972709446a84ab58dfe1c8a456c183001226722c0c82d0b2d030e29d80c324e603fc2c08183115a1ccc4a08ab5128a317a55ac0c324e616040c188ad0e66250407f853b0e861b647978c5b09da2f4a4dec021002204524a2ceff105e185c47c8e2092831b943a148ad830621e62c78f468b03056c2c7818d0b021b6e399877d0e811606939894102b6163c0c6853b029e002443c882f0c2e1ccc2c083b90776) (ReplayFast.packedGroup 6 0xe06493867b12da0ad4272920502ea0e0446f878322ba259a1c0c73f223e490a15ad0f112ca0e0448b877d0cf625b40ba88df056a049c7de88bb0db2144449381470712473c4ac4511856a148c8d242b58702245c3be87010a22249c1c9909906360ad444b45118efa0e0448b8dcf0a22402436c90f112ca1c046bb896702ea237c33d896d028e0e248e7817f1175373e87889650702245c3808d7712ce05d446f91350cf625b41e185c10042464445d91a5124e0b640a383891b9e473a6bbc5870a9a35da15ac5b7002e0ad289ad0f1223f05fc4de4df3840a37ca1c0c38112b3061c4b3438187020c8c45d438192b225b41ca892721e225940bc91c711be045c0a38381129a42924acd0f1064622ec4b285790a5e43840bc88de929b46744b484a7095225644a69197112d0ad615a81c69ffb1c047fe511d87860c8c88bd10d11753ff62c6812b1aed0aee15d817511bd3d4e2b685670a5530ce29b8ffc8caf19042e986571ea644c23fec36f18651fa63fe87e8a2271c04384878a8f7319043dc511184b60b0a87fc16b247543d635182a6a1e7096c70d4fcd8c86446a5d8c72917623f348794bab975643c61e183d09757151c5d550d5853201fa85cc32706522a72856c18700c606040c28331130d424e1988062a0cb1c0483250538e02414a840cf6f1f8d41962a6878520a5406e086901a80ff01fc3a6505da1d642f24edc9dd0946276a0ffc1ff22d9186637f86190e4520767fa849b0a1220726dfc02d1b7d41161c582fa97570f443728df517553fbe229912c9cab040c72a40a582da02947f6d00d01ad01b6098802900d93f562f3861110860d4c13f81908f731a542f5846b019619d43fe87b89f8b15247f94fa9905618427cdc2310d9d3e4e118803b034d2dd611890f8901707f45ba4655901619527bfc5870b161e2a70dc03b1c351c6e292871a990b009c2288dbe96cf11445154845908a18521c6ca43190a0e345b34c8582e6290a1c6c38d030a32127b7c37d18293cd65b783ec9e27153c38090809cab395452643498e5a0d2276fc10f0a9204fa73dc7290e99396e2bc8f349cab208440c905696f32de41e94e3b8cc21d32603c39102c12aee1bd91109413301c55d817d1411301e71d8331180d38ee0c18a089c23153c21b4ddd890a1a2a6dfc5cb1e2520fe0a88735073a0d722d3c3531e9e3ce42d3883e9b7b396c13e8e3a833f067c6ee81df24b1067e0cf81eb24b133de6df8cf7082236f2687ce550822343a67ec4111c211c1e0168cfc838b07148ba87069cf3002490e4df79d8e393c13f8e3290ef162443b4cbda38e25225ffc7550aed2f0e27082d896730a644fd4b2986660c7c505437586ea2f0c59c836d16512f0e1b583731655295673c8e7d0d2639ea366c6cd0171294e208913294a3162c8c74a4f978a2cb41c08bc29477049c09183a0945f1b041614a2182da489a31cc63b0c721c047c94a1194223c0475986931d69284675b8ebd0d3e3b022f7c5470bdd281670581cf1c6527d639690fe93c30b8c17b8df6939b080c7ae49b380463d2491049978cf2417a44dc16b1979226601581b91efe35523fdc5d304ae44a23e2c7c51c2a174470847c58bb2174c76f47138dde1c4a0b2c39714a6059451081751366002488b471d894e165a1cbc16514421b6c1cb45bf83fa45aa1f0c729028e0e248da439787c20e5c2df871d14211c7e20c887b1fb91c760b28a210cf629444fa81651442295488b8387132e059451090f51fb90e5e0b28a21217227d438e85bf14221c7c0b28a21072e29543948385028e423c5178787113622643a286e307c2265c08c853f23061f0c3e287f90f7a3f14030905d235a06f480c90d08e3f27d45088385028e059451085bf0e3a19ec52a87290e3e265c3c089e123f21fec7d491828e3f1e1c38081271ffe44d482a831b062e18640e380151eb11c76529871d136616fc508871f07c2265a38fc1190e3e40e452a471f82ca19ec510471d82ca05d451045bf87c22814191899687c305940bf8a2082cb28ec0b290f10e3a29520b2d0d507c220b406c871f14aa1cb43b48faf1e7a05942df83691422265c8c189b28e3f42b47b78a3b0e3e273450843e19ede28ec52785950a72294c3808537145e2ffc5288597094e0f827b7ca3b149e15ec1f04a45a0ca0eca51dc3310302265a1f0c3e1147519de02e81c683170a641b683b282cb05947b78a2082cb059433d8a0482cb05e44d991c51fda176c1ca8a110eea226c44c86fd07aa19dc36e818b0cc241b452889f5149e291425080c708ee05927b7c17113663dbc18f8a049edf3dbc79e8a109edf154c44d889906c2051c39687691fde411433b86dd0dc627d4528906d1faa29124e6ca4f1e6a294c1f0871d1476273452884a72226165a4e6c7010ef20cc4197899720aa273279ac5391ede473238fca4f0662265c0b889b30e3e294439983331f36294a2bfc7ff0afe20d47e585011e691c7e1f08a3b0af6129c2cb882d182a19a44fa471d940a1c74528871f064e265a38fca0502e226cc1998b1914a61e44508471d940a293c1f08a3b094e15ec38e853b132e05c42cb909313651c761f08a3b094e1bdc2bd8593105a3f2c7a689f48bdf1cfc38e871f0bde406288bc187149d43d643d8419217305d44d943e19132226c85c90f514a6131c1f08a4ea1eb)) (q (ReplayFast.packedGroup 6 0x1336451817d12c20ad4091892b114614444bc88c50a76060c0b98863128e239c416811901b2209448742eb829e162c39a860c8247133409182eb0306228a266c5a90a4613341758009117e046481c897b0cf60cb448c47c18b8216c4375907e899b13341758183110d148e0bf82ea899b05d4175c8c305d50dae2a88a5085d7048c3e084cd12f20ad446f89731dfe20b47e582eb13021ca41b89119121d0bae09187c1099a25e415a82eb06d6231446f89731dfe20b406c809b0a450dae46f89730aa20dac4be91b911450dae4bc84a1211a20b47e588bb1302469c48d836b0a474664473436b86d6148a266c12305d63f0c26688a291bf0f0c29ed10d06622312175c7c102460ad417588df11d614f4461897912aa14dc4b288c5258220b406c8fcb013622ec47391991301230e19987c08a7b254c4be89770a7a12744b288c3204608744bf882d01b2026c8cc88e491d7237c17591c30f8223ac48b895312ee25c4903895e922f237c17591c3220613443e088eb024648fc15a8917124e19ac48183c30c123b7448283cb1211249e091910309a248fc493860921d23baa493d10309a225444a7894b211a20b440c82b5218a0d042de801d0b6e005c11789030d120db48f68dbd1da6236c1cf81c8922f440c26882b5078616f42db86850f163bcc7708667231523ae09182b512f225f44b984a1211a20b406c8fcb117626048cc88e71c42031c48748df8f8206140c08123110a0cf445142eb85d616a60c2812311460e362c7921c85d71f0409182b505d625544a885390012236c8cc8957239a21ec7f88863129646ac44942eb91be0e3415a857b087a12743e081230b5223ac175817311cd0bae0a382eb121d23ae0b9817d1cf20cf445445a98f82048c19988a2871b0ad446f87c102460e348e18894871b127429b91ab12c224142d4836d01b23f2c8e6838d233223740a38cc491bf048c45e48cb89be0f142a48a50917b48744bc47c191221f040c2893a8f83048c4a381730eeb002446c46ed8a5e1f022abc2b50b7a16dc34886670d0a1354779417b92e224744a741238aae05ec46588a70dda048c44282b5117a227429d8775113e128410e882d01b2484c44447758dfa1dd429d8fcf1112224c90980c7119b0fdc24e90ee9197060c2abc17b0aae22444a488cb23560aba465c557119624bc09188b3056a0f0c49883d1208e24dc3308e5491972474157489787860f1c8dd42afa1d2411a0bdc55702f62244157817311b10d0e4168862855f048c2ab817b11661bb41a1893a82f705ec1578175119d1c7e2be8896855f0abc0bd86ed12160d0e1c481470a76407c06c87cb105a21f415a890711bd0abe0bd8123115505ee38f87470b6e16f43478341003a08bc15a8673070e005c0bd80db11960abc6dd8dab076a36d46d7834304ce36c41848da8855f16f41a0801d045e031c1578e5307723982157c21704fa09ac46682af1cfa389c1848e7106863992465c5bd003a08bc2db801703920ea46dd8e3704fa394a38fc71f117b05d4443471f8dda22740918885070e051c38f8119124d08f68d4823c8e9337e417989e0824705fc09185571121048e3768557056a060c091432187860f444704123878624ec1e889370af2048c497808b232e46e48db8931127e18d421e88eb0e9232f409383211225048e49d83c307a224dc2bc88cb01b23f2c09188bd11b1048e2a98ffd0246244c80a8cbc919724ec24e913d126d22f64ec90711226049c65e46ed8aae061c0c288908aaf0cc42ab86ed030a2212376c1810aaf155c19888bf0dda0d0445e831f123122f62a983ab0b82137c01083c514a22532376c557066205c40bb88be8aaf0ad44ac88bd0aa60f0c00884df00420f1400e80170aae0f444708eff105a3f2c37688e5117623a4528831f11a122ee1b889068ddb0eac1a08779117623a439483710e961bb482a832f119522ee2a984df078a1bf452892768aaf0ad44ac88bd0aa60eac1a083c309be0f1449988bb0dfa471c52881171f6e1f1c06c881b105a3bfc2ab859707a249dc48b45578786155c2bd910d02ca256c82391970cc2472c4a7493386de0ad46409071094246742bc89329177051c1b7858f07560d041e185c100420f4445d894d8e020b6491548bd86622564454836f056a0f0c4a683d1190222f4463852f0dfa1da43968475115525668cc895892cb0f0c886495986620ad41e183d102e2231c45e872906e22534846882d1f964464455494d856a12848ce88c292670f0c1e8897082d31bf40b48d76924f0f0c1e8889f02ca4674852491d899e428a46fc3c307a23bfc46f821c882f0fdc24e8c33082e172c19d8826922f12844b849078e52199c3a648dfa33a25c245dc97b12ea40d448e489787860f444b74523828e40d21c0c39f1f5d05a60b48fae85771ccc15d42b5870222ec15a833112650e061c0818112cd0e061c0896b02e2002446f4381870205c446f43818aa60f0c8868965129a423441680d9070225b47e582b512662dec84089172322148c4b48669120d148e3bc8feb19a61afc6744381856a24cc26f83c50b164664528872d0c1a237c48b81411e050aee2c681510c190ad615a896b0702144415d89668a23161c8d24381924e0e044b2911d122e19ec4b683c3222e0ad44b586ef02ea2dcc46f4381856a25ac1c08325122d) (ReplayFast.packedGroup 6 0x50e0af890b022e05ec0a1890f2146240c251846e828705ec0d08901022e11d448883c700ca0f14246815f12161a4422f8905094622240a180d123c6233a0bdc11708ea24440af890b03422404032858908be24142bd84bd121e14e42c9882d1f9647340bd44bd822e117c48283c307a21de48518909112a3b820d0c183034111be2378904834305d408e416989762a420afc1851111045e0328881022e2414257845e822f12f444080650b120f0c396860d028213ec37e88fd02d20f447d78d77096a233c4848369022e240c2be853102be0f2c3e1861709d21b640d044fb897a22043b6890d0b6e16c448784fb1212225c2d0854b0c11225e48784fb1212220448680650b6e16c425a8609920618dc30483cb112d13ee0328589110212f4396860d0786055c27d4897897a22043b683c31dc512f644084bd002e0074266817701a522064868065078e16f41e285b7121622244408901112e1a1c2668911091602f406884b9119e240c28292be912f242c4448881120201942c483c3112e02f406888cf117622ac7fc91a5120a23fc8fa8fd91c4122ee0be8888912f222444b817d1155225e4868889110224044859199119e01941e391d112060f4c41680d90b12026c0bd48818306222243fd1c100c92096448889f0532222240bc6b9219115fe1be857e8f2f0a0c5d2471f86ea293a1cbc36f190100de01b83968e0f009c8b346f9814e43fa376c77917551a162e88dea849309246f742ed912e0bb2338c57b0dd9105e2718416880b0074202437784720dda336c57b0e3d16a603087068a4711144cb45118076353a1f3c76b07cd04761e3811c899b38fc03244bd897a0192225c56b175d02b6056844a88eb422c0324471a32a0192237d19f00c911b63f085b31f0102fe8cf80be88b305548ff44178a3a4752202c01b210d047608e806487a714dc96043cd86662a021dfc37d198d0e5e2ec9073031d0e562e98d5486ef09ac051917685f70bec86187fa85f700c422980b485d70bac0e781d503ba37c2175c2eb03c207a471242eb9bb207bc6ef42bb8932292215ac5d3226105862038404824719143a640c5818e0de40b0406580ca48740328009018a0aec091817311190abe339837b0e9d031603280c506662362062c12311aa031417d8065241a1c3c1e1910d2409031615782b511ca16f409188d50b6e0bac47486850cce0312157c2af00ca048c46a82fb05d61c3c190c17f0f150bee032833911510abe091851111a901960328123055e144444642af830a01920bdd1a511fd01960328123125205ec175897a82f71d1c032817b11c6048c49482b50b7a00742db8017234a242c06d868f195505ee032817702460aec4944065872e05cc0324143915624348dc8902818312642bd85010a0e164c81683d280cb0e5c8e184cd00ca03040a18905056a257c2508123124a19ac2d490e912c6031c37e927d20c624541b4817a828713348e1839700ca0abc0a1417b88ee0bea0a1c2b5093203040a1897f0b5224320a1c2b50182050c24c857b0b2e20b440c91ed02f621b4488417b893215ec2cb882d103247b448041438b7a16dc34282b5093215ec06081430b2e20b440c91ed1221050e15a86670b1e0ad424c83c3078a1df42388ee71de603ac2688da30a9e115496d84348183048c15a85bd0b6e235447280c1072a1a1447486670efa031667591a4818300840088017003a030446888dd056a031415788e8818b12641bb40c18b7a16dc47282b511ba048c46a80c111b21a2424c927d11d2199c190908d105a206480785071576233a060c5bd0b6e239415a8499024623541c983950d0a23a4333877d0a460ef2032c3972386133409182b5123a466c0bd847500ca235446f88bb11d1019615a8123099a470c1cb891d233605ec23a81831186237c48e8691077e23ac29d8119124603040e586f90b5219c4336837d1972087420c882d105e20c443d85050f2e205c40891f7018a11bc236855b02861bcc4818881120a105c22c8065082a0f347bb46f992c6218c41680d9104a2442060c0c1067623d2060c53b077e19c4336837d1972087420c882d105e20c443d85050f2e205c40891f7018a0304237846d0ab6050c379833b11de23b443f8459082e019437c83cd0829248e4a485a9120123ae46f817d118e16a445548c3923a2494491853710c620b440c91c9018e23fa23ac91d11d6249c49985372576230c23a4933923a237c4ab85a91205249e48e892682f724748cd8123056a1984475817b124f237495d88da82f724740bd894b0a6e466c15a85bd0b6e11d43a3868e88eb258c37e8735120a1dc423a4917a22a3dbc416417b923a466c15a90f10d22245c40c882d10c6423429b817a922f198448e9057254e240a475c92512460d0e29b905710320d0a46fc6fd0ee21d82461c5a9120922ee33988ce912b0f2c4814397899a470c1cb4459904e172c2e384588aaf153c21a4397912a155c1cb889e8b53031c339839108ee3d1a1cbc2b50246223424c83c307a21de41cb90030db21bc440a45578d220ad444a84990b1e0f0c1e88397055e229c2ab85a90efa22422d4c499211a20b440c8667201e141c55d888887d3031c60343778dee2364472832106ee199c1f4908c899b048c49584cd0576239a291c0ef1de5133626688a3024624ac0c280c312f1))) (q (q (ReplayFast.packedGroup 6 0x22522e4c5e70b9207bc3888f428a9707dc8b8430382d60e920dac1d5060617ac0da44fb864e01a225ac80f0f5e02ea257c35308e912ae23a827303ae3d121f3c4dd09c600ec1f3448982fa0592243c5e91ab5120e2e681d30bd2184223fc04b00d511d613992b6888f0124035441783f645b21f3c13902290f56287922286b30f5c1ac84aa876f17ac8a192bd0ce908d6235820fa2861f743db80ca8277103c22889c90c6628aa05fc2351b09029605280bf1ac2090c6b640bf84b2091472040a59aea390c1208e6e80b3179c01581eb0826435c6aa401b9136006c02c843f095a118a02cc89b00360f5409d816b01c647ac1da8059031a12d48f4859d0a960c3410086b7041d016644d801b07f20f5409d816b01c647ac2c483b50302154402c847f0d823ca420b808f086a02947928f5307e617843a140a588ea3c8202cc5510e060edc2a5401b87aa05ac1da801b0eaa1ccc1d2401b87aa05ac1da80a508ea04ec07180bf0036163c0c6855311360f9c2c4841700b214642238721074a1b648f58b6f24e603fc42b816488c31b0426c44478eb61dc48fe40598a5615dc02c9108882f14740938a3b074e053c5ff43e78b1215ac7c6415788aa338a052c16b01c647ac05f83b50036163c0c68b6f017a02941d287330e861b640ab8009029e056407f885706662d4a0abc58f144e1cd44dc40a587aa226c3ac83e707aa1d543ad875902d60ed407180bf0036163c0c6889b0b121364052856b0ae6111c24380d300aa13ec29540a58916029430640bf87aa05ac07191eb113616241da843f02ae105c0c680bf0eb21d543a1846308ca120c2f092c507e249cc26e8549147614aa05fc3a50f16053c05f4417913610fc257846282af226c21f83d502760ed40b5847502ae12bc2ce8773074a49cc23092c50e41055e0b583b507aa055c1d2875b208d055e0b583b501c606342a9847502761c8444d843f258e49ca00dc3d5113616241da80e302d6006c1d383a10eb21d6c3aa814f0c1a055c0c6841714b21dc42a984d9091615ac2238f8a882f05ac1da801b074e0e840a781571cf22cfc1948b5482af226c1ea87550c1a1d6c071816b0b3e122c2b584168037006c10781570efe0f5200dc01b02ae06041ea859d02d6038c24491eb076a226c3bf814f0b12444439992730c1a0d7c08a84dd0615225e2d585ad0d0d055e0b580e307aa055c3bc888882af226c00d814f0e6618340b583b501c6063409391eb1e6a2dbc1cd83d50b12444c26c878b0aa614ac51e815719c632b444ac45319c9055e51883cb02c9006e1ea816b01c612241da889b074a13a43ad875502ae006c0c6812707ce136444a83191eb21d0a0abc3d50eaa1d6c0b580e323d6226c2c483b509ba2dbc0c6922f02ae105c440401b87aa05ac1da83a50eb6038c24491eb1136167c0c08115003605642b9900c912b038c02b83e5221202a4306848a911326d473c8a58910313742bb47b9802e007406947618a622df239ac16514b2298477f864d8a0a20b2107c3b501c60b0c0b5826315ae083a2a5d05f1f7e111c91d43d582d60ed41ea8fc909d10f562a5864d07a91c0e2a8808f1f7d083e1da80e3058a0b0c09d82630df2083a326c54b0ebe1d022d0c5a11b2a3b842298ee48c5b103c5b3460d8b12146424385768a9705ac1da854a8b43168477884511b41168622784551b35166e05380d28a973f241d2413b82d6226c1da813b0d7a152a177c2ef199e370c17b8dd48a973f241d284e907cd122600a801901a5105e2cd844701a504ee1da80e3058a080c1618f8f113605ac2a5813b0742098c0ab8589014e08bc4a2864d082e15da09dc54b02ae0ed407182c505863e3c0b5889b0b1204ec1d384890336029c1a8834d0446034c3068055063216840bd4489876a038c162820304c60b0a09dc3b501c60b1410182c304c61cd4244854b02ae0ed407182c502d647ac44d80a701a6016431686231f5a04ec26e856b1ef21ee4245413b80aa226c2c483b501c605ac750859b02760632316c16b01c6029c069805500b20ed41618223069a1cd4967889b0b12152c0ab860d09120b14316856b0b36063409d87030b43080c2ed87488b37015402c859b0b4118b62c487350c1a122c2bb92ed0a36177431687610f7311942cf84d88913152c0ab83b501c60b1410182c3113616240b58b81091217b408e87b910ce1d7c34092cf25da176c13180a71dfa1d22433cf9d04c51ee607183b5058a080c161913f04c5152e2a586098ade05622a5c54b0c120ed407182c5040e05ac0c687b9207518260b583b501c6152c0c682c5040e182478e87b9a4e628ea304d2730c1205ac07191eb076a0b142a5818d040e28ec76f8f7902b215cc052927909b118261da80e3058644fc433454b876a038c1618f8f02d647ac44d801b01a6015430485150a9a152c93983a1074a0c642cd8efd10cd1d762b8874085df333c17782f31b8918260b580e323d6006c069805500b20ed444d85890a5649cc27445a18b1214ac3ac875d08fe168200dc013003600747ad45938142362a27dc13b02b10b7e16f8e9a89d33c441d044bd869e44fa237c64504fe11ba23ac7010dfa0e9a237d1591ee2064a1a7c351069d117e0268289013e1ee20d0c78b0e2e1d0a0bdc7051ef5057e6a28d6e828741b4823411780ca045c0a184bf1111) (ReplayFast.packedGroup 6 0xf045b583e1021a1ca40ca882118563f8c5b987c30f961bcc37a87f910fa209c091834a98572b9c3b08b0496d732441e58c7a8ec7061c90f473d830e0b5411b873d185e051c0bf896b195639e48c18c9517ee1f0c3e587290ff221f45b5473d96d205fc19c8a728dbb026469281ed139d0b56923814398560b546638d37030a334c0a186dd16da330236ec1850dba1bf6198899a8dbb3f9c36e83310dfa1cb439e9047030a264c4428883131a41b40a389950ec626220a1ccd3028606145148a0d071233020a1ccd3030a1cb47f3873d0dba49ac08c8a251f5e0da450e888f141a22444f68143028e3fd450f4cd39a7a0cc46694d3d830a26aa69bcc2b05aa331c67581850662338a675c18519cf48745134ce596b62d0c1d28b2d070e3a9a671d21d1339334e0c28982999f040c29a90b6998f424464c4c2fa43a30ba16ac18705aa30ac0c18cc5846e26d452b899914b6284c8c187cb10fa3f744fb42e7a2aa38ca16ac1870cf641fc16a8e9f03060b9a615c181185503ee07d8576985742440bf8c9897570dd45d54c25984a30aa649c9b9067a260a5b6c37d22f12d2604c8d251926263a3fecb49198a1ff46344b4996ae2db41b88b48998b0df41c48c1c99830e9475345119a4a382c2888e328ac7051c2b14945928a3bea65ece0b140a079c8aa8d24995748745874c99874a3262161c23105852fbe3338bee992f325c33b438f87220fa4339907c85bf0b7c7024345871e0d1264cc2371d4d324e4e2806714350d7621c835c8f0f1e1c8294c8f9f963f744f64c898e0a0b3469b4525896e149490c4c879be6349246fc70b11bd32060fc86c681a301940688239099910561fa8414988b023c1e4900a980f1ad40784bab87423a9a5bccf4d1f4e2eaa1aece9906b90abe157867316f12ee612890f494932924513489983a22262484c92721bd230e1d588c2902f171c48442fb813e0bea073c0e7102d2e4e34c8bb8920b077c5c948f5805623d237dc45512091b5e37d86d68df3037437c4685805a1a12124c5cd0491101600984048a4712dc291444b8aca112a5ffc0e7170117be37285ee85ff0e6c17f4bed829e3b425f1c1df1fa928862c48a2097730a0c64c419f80c2067a292c5250e0a2ee21dbc46b05120eda483cf0b120d054e0848152979325844dc48cd89923d7a33cc5371199194633c82230ca12f0e2c4870b25bd25a61e283c712d11e6e974879a975f04b40dd831897570dec9494ba986f626925d2c065097e249a59ccb390a092df61bc92948b2f12642cb90c6957719cc0608aba8b2f40b42cb4b7b866229da5bbc2230442170c011870b22bd2dae1a5826d0e992d9e2a8928496cb0df480d4b4786f60dc45954b3f8c2a432c0374b3984f23dba578c49520f52a46233846307be3eea33bc52b1f3e19da546c29913f92a067e08efe949f0a64522481d8cd20dec86a47638ec60da440e477793f626e452e877724b6035c52580c71b6d292659c8a5c947727ec14889e493c31c241cf872d0ecd233606388cd01891cf6371873c92ff16d44bf49d981da119a4cbc49d15d125fe2dd868886e70dcc66646ab8c161aaa4bbc413127d2076063881c80ff1ca403f4651888a19424bac3fb0d1d25c64ba8971190e19a45f649759912324a4b8c6730cce2fca4b5c96b1cea0ed4753496b877225aa4b6c7011ffd25ae1dd8e6692d3124c03249678dfa1d9a4afc95f030605924b2c3910cd230524afc95f1889258633482992169257e244833115e1256e4ad895f1c0609646ac495f84aa095c6c1495b9b3a38641298eba920f0e2448349598cfa4b9a4aac4a32229254e6928e0b03d63afa4a6cd8b1d8a091472748c3879a0cc41978a868e1b1b4438642dd929a0b74461494d9d3e0bc46e8494ba17a1d1249fc04b0bd2433211cc3c7047124ce3db87f2924f0f141e3848b00c91c6e3998f748a27144c38d4925a16206aa3b0c57d0ec1248e7ba874084730f144928064846f248c5e48b33070e2daa05fc0bf05e20b8473140bf9b960b746e440a5814a08e44938237017d249e11c8e4d049a35a211cc24f04a208e46b14925897e123208dc5530c323eac08d8ffe92472f245a349158a92244243ac729042e0e1c43a909492231b3c48842298452089c2d68f6c922341747f9490f8b5a16bc486d01104590a360a7835c842b108c96240d5817a08541464091809e035c06a817901211c7e7cf91708aeb15d43a0437f93a2129c4e44125824a4c2a0aac22b1f6608a40aa857685f7095c17d437586ea1c7c486837f07162d0a486cb7716751d563aa90b917510c1e69e83071ff5242e027848501c2240a484c693198124162e8803307ad240e05380d4920324041bd837d165d24065f1837916c91f5e03487d722b123fe3cf87a9016523d62e681eb1aa91916322827f03251b5e36e86d691df009c92848ed8bbe080c31d40298096064420980291f4114ce64785330a5e14d458748eba37a3a6a44ac8951a09237e0de831a91a3065c2f28f61205e170a467c00f0129230e1708dd6912b225471648bb94ce0db453248ab8e4237cc177489b807e06b244ac1eb1bb518362718bc282af18340ab8ce68ee709e4151475984a233523aac33d21722a320dac27303691cd634b864108aa1962243c1d9090d0bae1378e088417082c17583148ceb171c32c460d88a2)) (q (ReplayFast.packedGroup 6 0x2c2038f4b0f561e8482181cb19350ad601b8eb11b16002c0c985e500863494013840708a602ec3d587a11936072c0fa8e9d009638ca0c9cd25004e101c7058257032639d40f182b50fa620ec3d180b1000a01aa0c9ce0b04ae349401384070246163c0c98eb908463afc4a988f50fa620ec7a58db701ce3b1c349912a8327382c12b85d31a4a009c229898501763b1c3d587d1197a355201bc00b1b1600dc73a8ec501c3101c02940379d8a038401b800b080e362c3e183771d7210b475f8b750df6203442885d10246163c0c98817013e3b1c0738db686ef0ddc11882451c36460472785ad1d7e3e046db83c1813e25aa1bbc6fb101a21442e881931b8e028404f8ec71c9e36dc135c25b1769038601b8d8b0016038476241958066114484180ba832700cc36683d681c3382c01984070f861bec12b84b4806f002c2038d8b006e39d40298ec48193028488d81931c6609ac2f981f90fc236da029c03304a2115425a86fa806f00dc6928d8b0066002c2038ec50ba2115437d880d101e21243d787a5017608c41228e4f043e38cc02980c91d7e077c2f490430c2236dc3498bb51d8d032635f820301de0b02029c3c9139a10ca01bcd8b0016101c7628e0b1a4a00cc22a86fb04ae00dc407895303a21ebc7198f4b1f1e36da005cd8b001639d402980c91d623d9c591803d221e382c6f68b6f1d7e00c412487d310763d2c0ca8db71d72038480041e181c202520cac49f017503266c58033001639d476282510ba21154064869101761e3c3d740c981923ae402981230b1e03ac26c40f383ee454a049c5ed012503266c58ec508aa17440058e7504a200cc029898501763b1c3d587d10cba1bec2068ebf0bda37cc6c58e751d8a0944705818f039607348b88e328127081481040539a4a002c73a80531d623d9c70581e31bda362c0138cd919b63b14132840880a7014c692800b1cea362c76283c11d72009c091858f04a2174422a80bb0f561e9c3d7865d0f423d3c3d881af1b7e0f6c39a8ebf211a3b1c41686b101b2134423484851b6e012404f83770192032c727827104ea38cc753883d1d3e07b40ca87070f1a03cc80f40538126362c692800b1cea048c24a80f1030605cc0be805303c23ac47b38e0b03c6382c34884951b163b14364826508a644b45da86431c9d07863488e75081e114461a8b5d15c200241938c73181a078475f81f1108a32120f0c63103c22e72029ce751b163b1412886a308a62ef40298c7082871fe425391fa8127362c6928027001639d40918cd919b63b1412880931d72050c7588f671c1609940f18409856a1f4c41d80b1013a028432a4143824634944138251004e0f2422a85d1145602ec84b87af1d7e06bc35887351d8d024e6c58e751d8a094422989db1456014e132840f0ec5002e20486910286362c091858f1d8a1b0c75c80ed0d7e1ae42698ebf1d8e19040298e0b04ae2774758803d1e6a3c3c04c900101260ab415b800b00c641bc3aa4053840200ec04c809500a6013c2498573027205624eecd8b03d241aa361cec5092a127c4ee82b301be36dc04f8a1f1d7e1b0c8aa8e3312d63ac47b38e0b03a60bea4b5c40d12d5287e359910f23023b1c7588e0b0066174412b898493bb127c7628a1f1d7e28ac2068eb11ece00f479a8e0b0132095c15689dc943f127c359910f1d8e3ac401985d1130a08c412b91811c15261605d8f3f1b8d10260a18d8b0246163c4c28eb9093e10224c2c0ed09b1102607487f88287362c0a184091d8925ae22885cb2265195640f8e4e88131a4469284091d721afc35c86551d8d195e2e3845514a5195675f8d250caa3ac47b38e0b12a6095c32b46558c82171c22a86551e5d1026229840914560acc15c8bbb173a095c1228e0b1c9e087c71981df139a3afa204c4530d22009c209840f1d7e3ac43598f671d8e382c32082570ba610223b2c0e31b6d050e6928d8b02463b14413814301de3ae20a1cec508a6050c75f869f082631c20a1c12318de12547628fc9028608c412b82451c16393c47690691ea21d920a1c453004e02ec3d587d10cba1a147588f670bba382c40585d3028644a2413c58f09b23ae422987f9947e12a451547c388a6115475c8787884a3ac23bbcec7121636da3b1cf671d611cf61998b7a8deb4aa45a6400b8602072c0058047025a06ec2008e3300be081c1008ebf1c1640dc3ec87cf031e3ac417b8f0f1d911bce90e8bf68dbb1214793449f88a63b12091cfc9024605dc0918173093d14460b58ea6893f048c0ba817114460cc44cc43eba12e3afa1dac49f18ea129463f433b894a28f216ac2d50cd22fba16acc8d0cd62fe20a1c1d11c65048e0a1812305aa06040c28bab06760ed41f5851120ca0cc44c6899f130a07845b2451185aa2eac19d83b507d60e94753837d06f248745fd43eb899606140c08ceb20ca2d221dac1850302132c1f58ce486772eac16a84cb030a0604348925b01ae36dc1da83eb0a22419404c8d2524e21b74063833b13951b764f78067137d144673c877687d7260c6499065013234944d6806713410ed64d589ed018e287a16ad247193107863808fcf03da07540f08510846f48745d1412385aa050c39e8763030e1c3c34882371d4e0ea4847817f030625ac1da86dd039641bc3c386310db2151c75f83eb1d6228f461281470b96) (ReplayFast.packedGroup 6 0x19740c88dbf04f63ac4753845d02da1d7c2bb40a3813a00d476280931d7e362c0e681f52272087c6db8e4f0146195c0d741cd81263afc01a809d1c1607344a981d305cd07360058ec51b1600c412b844d10d61fea049cec5006a027400586b30bda362c0e681e111da024c04e80350396177c0ff8e4f0bda1acc4768407001611340138f570f56197437d81ae83c3073404e8cbd00690736005809d006a07347198d8b0bda1acc76281e11c16177c10188ed03fe393c0f180939a4a024c215846683c7002c226804b004e078c3d58f5683ff096c325892483c7101c3d08e9c83c3002c04e80351b1617b43598ec5089a095c01887fb0fa620ec0f080b91c9e027c7938db7090a13e20e6c0350bda0274359800b19b2336c0fe9175038e004c02e805b0c7216b42ef88970d123f9421f912f0d1a12cc13182c08193009c06440e18092032a01ac09d006a038411890f91d8a05e470540e1806a08c47638ec5039a038472782451b150386692809d0016113410f8e3303c63afc0ef8d8b004e038404e8cd919b60f5a0f1c9cd013907367058ec5006a05e612b8d8a806b3b1c762809d001611340bc8ebf102e21344278f4f0cba07340f18d2503fe38cc01a8e4f0b26191201ac20121e6096c2f185e51d923ac401a92491bad07fe01d820119b2336c10f80511c9e3e446db80df0fc20c3404a916f024e15447cf41e3839a3b1c005844d102e214441d884f0cba211c4268353013a336466d8dbf1d62078c71981df120a06448a18eb91bee0a1c6db845d04b610a475341e3813a002c226821f1c9e362c0508027017107360e68ec683c300c47b941cd8d261904705800b089a362c0f4912c82f33b140bc8c87013a362c763800b089a009c0e6820304b63d720bccec51d8e0274005844d1c16362c0188179039b393c05080b90f4e3d3c7c891771b6e3e3c6fb41799c16002c04e8ec5039a34946c58031089a105c0bc8db7013e02e43d587d1140a1fea0bcc20701be013c053923b12064bd404a80991fae1afc0bc82c4839b382c2e98ec71b1607840e68e3283c302740e891310f9a0d4c8ac9143050e36dc00d8ea6839b382c015809d1f1e36dc7a587ab0fa2079c3fd40e19b6e027c064d14324de02ca04ec0c91cea002c2268ec5013a078c75f86a10b8e038475c8d8b04a2078476380f31c6607642f49121039a36dc727804f01ba13e448141e18b8e205c4c28851000620ec05b41af8f263ac2070cec503c63afc2e38e750d420274064800b089a362c12880e11d8e03cc71981d90bd20734727890b224236da070cec50016032404e81e31b16038473a82511d7e1a84226881710a206bc41d87f503c238cc0ec82730545078601d800b089a07dc0f08db7013e02da070c0c91cea03843c341e3813a37cc06441e1809e0782049c42d0125073632182672152217204ecec51cea027475c86a31c16092c2e9800b089a362c1328031017626143d78ec708c606bc22186590c863cec727409d9d8a39d4705824b001611346c582650062073471981ff1d7e1a840f28249225a1f4c320864310763b1c72780b9013a3cea0e6c0311cea092c2e980c9001611340e683950f9a1f4c3ea8f4f107606bc7e681e283ff07fc06441e39e9637ec3bb8e4e8373009c04f88ff208506ce06584690d1103260f18d251cea002c2268ec51b16009c12880bb0f561e9c3d7883b108e086c32e87a11e9e06bc3f980c91c9e06cc75c84670d46168c0dc8ebf0b8e07c48a541b99b160944013800b089a02ec3d781af0f4e1eac423821b0cba1e8441d87f31e9e032472781b31d721a8c2d184471c66012c0eb81b909f62ee2223c1f90f250326128864301923afc35086748367113412884471d8e336466d81b31d7e1a842e381f11b7e168c15182a71d62183c22e849f1c66356c1378db7097a3a9a24fc49f1b6e0cf4383449f8bf2192c242913f209a3f9434741b3804e1ac42f686dd1b6e012424f8e3303ae09c40d98069064e0a7a24fc5ed0bbe33fc0fc8f190c75111e6fd8475102e17442e78e331d7e3ac476481f9008630c2214c34f20d1078e6928e751c16078c015800b089a3b1412583950fa620ec05d8d8a881300ac3d688f487b7025402881dd1c650dde2118f6681271ac404942fb80ae240a15dc67f146d0ad601685cb088e432c8a34123857628fa073c693228900de82190cb0c21002e01b8eb10016101c6c58ec501ce10a4212803d221e1f0c75c8ebf0d3e048c15a86cb147e02343c942b584021e4a0c9c0a10c86375c32c802f1e81048e75f8ec51d721a7c6c58e0b04ae064c719812304ca1b2c5de412399b2336c0918db701be07ec3f09173061a049c7cf419383a6120c84487fa8247095c01885c705f626140e982e71d8d039e76280371d620f0c00584071b1634940138193032e010c81880e71cea09441bb8db702463ae42118ebf03e21a842e3893f1c66015c7ad91e5014e098436741239a4a362c00580371d623b140c980e71cea09441bb8db70bca010c8188197004e0f0c203845301761eac3d08c9b0d9e072c1308e9d014e011c8f28f5a81cf002c01b8eb11b16064c7cd80371d62362c00581931a4a101c091858f19b2336c15a8eb908463afc2e383771b6e039c763869307ae393c5f18e3303ea1e4a1ebc25b014e207a1bbc0371d6217940218d8b004e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d042ba8159200a1d143978df51f2d0ac62b685671d424062154c1870f020ac43be817f02ea0aa40ae867b02ca0bbc84790d10e8a1b6497888890656266450989b5021a22c2195c7450db2215c07f8f6485df05d40bf8cc502ea3bfc4168fcb05de26a44d289b71fba26ea177ceff105a03642bc88ef11fe483a154c17502fe1e04158877d0ede240c1d483bd05520cac41381650dca0f443c982ee865726641958a06904f05d477f882d1f96209c4d48895134d209e77f882d01b215e4297883d11de209c907432b8656273a458c821105a3bfc6678a3c9113234452d47818db60ac60c382b0866f486c50a42b182ea222452c8889120a19ec19b82b1137224f44834337911226e444489050cf6241c3c0836907720e4c65c841910f629843a6866113f6249450b82190d920cdc4584781920a19ec44489070f0224f6530892593f613b452e490782fe2672444c88902fe002419c8906921715243c990eb18623f12482c175121624144d3490b920a05d44dc832d120a05fc483c175130524164838905030e2962483c905030e056c45549058012282c0bf876f001226741e78a6092071e047e483a8868b15641a248ff904e41c450a48279f8e043441348f3a3de2972477c17f260123465218671146d232e82d81588b0b251411745638b0a158c8c142ef8e923e9417744398c422ad21aec07d24290b4621c8f4900460d6c168835c8213042407e408589ba232c2a4802314a202140889040919f15ec2bc895e9163298465f8a40915739e44da4895a02a26ea43acacd0012299a435c01d0026003400c885c899b1ee4266485d86ae26ca428c53b023222c486c480d899a0394406484f84a239aa426c015119d21168808594907b28248708a5e904f25944f5481792ca2a82406c5b70b7a1a1c493413f8db203fc455813e8b231644254860b2201201e3498e888ff71fec25089968ff72bfc2548ae28f871fec25387c28ff72bd42508aee856b072c15a46dd8a623fa224bcfd30db90ed61da84968caf138c32b4739804e3d2a01ac1f10069039e2e380e6825b04b496146518e7219420e6c1f703991b5e39786d68ff3066c5bb47f3878623423f4d1c315211f960ef893e82371de408d45978af6165a3e9c1df11dd00a60ef80288f87126457f46ef86fa1bba2bfc37d0afd1ebe5ad800918d519d61b886748ddf0ecc2bfc7ff0afe03647e5855b0ab246c21c3c6ef070e21d42ad8bb08f1f3bfc0b2478d86f2293a3c3cdcd1d06139c7494777846228ea192c32514111d8e29a8fde8ebf16ac860438396820e0a03fc37100fd1d562c78ce686971ca41a5473586fa2d1a383c33918a91b3e367898e8df70c8c60146dd927a2af2367c339144d1b3619c8b588d8716b486e43838706455c6054675871219d21dfcb53071230621c1c3bf07051ac64838fe287070e0c59d468d86da2cda344c67315fd14961f185248ceb0e1c596465f8522262232dc41322fe23d232cc9c71e1a272a32ac0d707ca02a424542c185821952091c12314ad0c961928c66892f31bc63c8c83092e322a32bc14b0aed19567598d1d08223aa21dacc6d07691926921873e8c8f351c6bf84e71b11190e6a382e11af518e60ac8149031918c621690248c1f07e42ef8405880a329a2fbc16b15ad17ce0fc842d0076480a202c5f322d6017420245d38bf2401a2e7c5ab0b5a23cc0e345a5807601440e68d4d0129168e3f48b928b2708c411544fb8cb6169432f44d38a524be225ec2731a6a11d225ace492216360224fc01b1d4912160258e9c85cf3ecc3458f9d176a0b9a0d3c1a9034e16b485844478a8e153c7b044298a9e38447df8974880b016c31c43db81ae2e0427c43d78c8e1a1a1cac5ed0d161a1c44b8649175a201a173c5f709190b061608eab0826346a160c40d081e347a0f3c1e71c0607cc67d41e783ce07a468f42b5879a230c19a8adc847f391c6fe823f1d49092e125889484d736cc6a082571b49099e12b8d7c8497092c0e981df19f5092e7018d1f03a238b2124ceb51c02095c6c0413d813e195a09bc13d026e14aa0f1c4f91ecd07862029273045d073601d9184819304a418c40bb813e032205bc04308c9000e05b8003017506be3a292b31ec9064e32083b682db086c04e40a382d6063204ec2732281024e2f385eb1c59024620383ee806b104415a400b813a002c2268ec501263afc2e38d8b039a028c0e581af1a4a00d475c84670d3e17947aa90f3246608c40c98e4e806b00d404e81af1a4a455471981cd0076028c0e5800b1d8a024c75f8d8b089a03b435c809102da36dc727809f04fa09148bb87e710763d5c019878707b506be051809303e63afa051c1cd0016027401a8ec501263afc6c585c7089a028c6929155040200ec71985e9035e3ae4233869f0bca3d5487982311c9e190c3f286591b6e213c06f804f108e02542038610835f4554719820101da1ae40488db702da393c32182450fc905b612d82c081231ae4076848501220b12051cec501263afc6c585c7004e028c719816d1d721a7c4bb416d81263afc0518e330bd2002c04e80351d8a362c01381cd089a336466d816d1b6e027c32b80b31d621eac22e821b03223ce41428e4f1d4e096c1a790fa82db027401a86b900163b140498ebf1b16009c0e6844d19b2336c5ff8ddd04d6393c7ab87ab0436) (q (ReplayFast.packedGroup 6 0x21fc08f816900ca0f1c1e28887022e098c08e87b9092a124c0d88661105a20cc06c885b1a16222c446807309be0f1490988a3113e221480e836b112506c60399013211a25ca0c4c72d00e6481439f416980e622f208fc073240a3f9a069c7c100e7034c039880d01a621fc0b983c307a2072403285890b8200843b48faf05b20e848c889bd05b904163948e3a80e701940b481b10312047c03980d3022e08e405e847101a20cec0e4893b11b224c41c8866d0946433c08241c98306034a0d8c07301a611c40c18948831301cc06981b1117e062449d41b1823e01cc03280d3022e11c406884bf0b120f0c19d81b1232244340c483a7122624c48c684a31d960e2c46c41b181a601cc0c188b2823f01cc069891d030624ba039c0d3174a198423880d1123a0f0c039895111b6255c1909081116a44344a7407381a611c422c807302fa231a039c4590756034c08b837b00e606c45d2866108e2034419d811e83630eac22c806501a6045c1bd80730a6e2e94330847101a2162433684a3122e150445486f72322234a08fc3c311722374886908112bd01ce2c1806501a6045c5d2866108e2034425f85890786008400e85b7002e22fc4719191221a0cec288891905a607241d3896f12ba047c3a884db079614c443d8e351d9614340d8840b00e6349a22cc0d3022e08e405e8ba50cc211c4068853f08b20dec24e88e3020a1f2c43e874d0a231ca443f8928893b034c08b837b174a198423880d106420cec46e866d0b2a20b47e5874d0e5221fc46a445981a6045c11c80bd08e203444bd88e906760de4082896301b219b42519032864314ec1be8419197221ec3a68661124e25a424a80bd0c9a0872172c3611489034e06982e511090ba62068d2a85cb0b94198889085cb21fc3be83c307a20aa406980110b8200842d889bd05b23da417242b7856e1332130c2c51cdd034e0b8817f10fe01942c49191078e16f41e2801d0b6e005c069811d045e0e842498faf0d0e1ae4052422b8b7a0074115823c814b0294130806285a7246437b897a84c7045c41282a900c60a4c44f423d84c608f4031420984122cac5e6837d1789082610483791e1108265a5837b168505161b7868c80c7018c104814505a62a7c4c3817314c600241a48a9c85a7018c104817102fa268c4f380090692279210cc12f03190516849818302ea051409783ab177e060c03189e513ce1b9483f4145841200244d1406380c611644d18063041200244f2806308b208640a282090b1e151c7fb8ab90dca2444085818d02ba1df449a82d305d1018e24e845900c605f4531406380c608640a28209001212747fb817d1539018e104818300c60c840048511066208640a2810f153a08645d981448a23060c03183210412002410c8145021e127454e8a8f0a8e0d8448883e1058e1b943a4449d8306424a190c18300c608640a2810f064211660b9845902e2261a22cc17521250fde29c8870843308242bc821907ee1164838817d1e2a275a22cc21902e205f44d143f7843205f40b889a3041214bc2bc8595105e185c36c88af01fe08640be907124e6275a10cc2090af20864031845907ee41c419043f784320fdc0318331151d11660b9849d130d0fde1fb8173130e116410443f78412086403183f70a22420424e8a970ce62a2a288c20914c6116608188f887ef08242c78219031a14bc2bc8595105e185c1fb8459018612745498a9520a20be4338449d8432424a22cc2090a5e15e45928a6302064144275866f164d0fde104852f0af21654416821900c60c54190c33114c50c5684085050cc22f0210cc4e50756441a104d0ad0432082483a8062843305f44f1420986622a6a0e0c3c30efa37d42f7419f8a2236da0a9c2191e163d1a0a2c145177e05140bf8062828b0594198817d153104461fb849d0a6e04640a2911482130a3c0cf88b0810b1c2409391d70b16152426e815307360c6c22c867703760212044c19b1d3101e62da8111021201e416c80150b7101e618a810902fe01e4485817d01120444093854909ba054c0e0834d04c50706399870b0b6e21740e084030a5608241624315811205fc03c817d05790426093870b02120c740e081110b71082e34c86951c3238f40e88d3a8413147c8b486b70d7a17fa084c17f00f205f4044870b0b6e16d42d58111024e152426e83191f3e15a48a682bd02121fe48574079822201e40938ede81131c2c2da85b3024e152426e88d1122a237c18d831901123a841058233069a2432044c12709ba152446f8bc30b0e162c65d88f1062a082c10486210c3a188c04489df09ae0c8467448df8e163e7c0de8c9711e20c5203cc0790b71234646882a90e16049c1328261121606f446f91630631234608884dd0a92049c385852b080616e62dc85b7021e3d6a403c8071d0a3a3434a8e8e900f201c34f86991d21201e4038e86916346fc34e86a31de9067e34d86a51ddd001e0cf92591a0e001a088c127022122565a78009189522260ef8d4a907b20f469f82591b4d20f612a82531a85209e12c8e94822315240884817814e3ecc39b85768223044493f478189921b1a397c81710591aae8f78b128553060c1544689852e1aaa2bac965257d159e007802101ee032219dc3c31ff201920a1c14314620cec52b43bd8c42485a1d4c6ff1fc10cae3448aae85df) (ReplayFast.packedGroup 6 0x14c2163c56b08f641e4295424984920b1c58981bf23e10b1e3be8acb05520d94557864d21f9092636d83ab0d5506fe2888747002206fc0868a74837f1d1c008815d82e6266a086c15d021a06fc124833118b60ce4061810318ce312442b90510db20cd461e8f85172d09260df810d02ba004456d899b160e030c57a86f11dfe20b458a908120a22ba418a8248837f043400881bf00122ecc58941bf821a057419880091766319a086c15d00220cdc008815d0afe056c3fe8141037e0cc429d8119197210646348a25207241c4086887b18ce15ec416874d1fee1b94624821d0cc2042c0898fa3092a0f1c31241bf802205742bf815b02822b6c58a899b06c241c41cb833307c215ec24a8b13058e2bd47fb87011052044c8ad87fb0a4e04a406681be8aff0cdc2bf8b1522ba2c1a2bfc33118d2457462d4337983a0cc4565415d8afe05740c18a5f02ca457450a415d8afe00440ae81831336297c19b8a5c8aff00442bf815d0756060c479457f830600244cd816514ba040c42b877d207900460bf920903020042273c6ff09bf0c743a1401189be00440be836114290046008878b09ce13c226fc0110f1613c427386d50022137c278878b02b61ff437a8ab90afe0ecc14786d7185a3bfc4168b3917951b5e2a98ab920e20e5c58c83e1119e125450482c708c6119c09386d7014a09942b585650c9e1fca37acab90daa15fc1d9829117e615e4838817d14291b560be8a5e80230044346833302fa2972346d1ef18cd00462a981410d1a25b40938feb0dc600443a0468d94120c7c9044531863e2822238c77b0a6108c61188470847308c411c467784621c6a044c231102d018e044806285a30b44031466f90d6018a154c2a900c50b9e11882e68ba708c42e941a78462069a2e7c2310b9d194632880628cdb08c44a5464d8462248a323c231121d08a6118822882ab08c40aa463b90ce018a236c23108d9188611889cc8c3b08c4517461b84623dd2306c2311f6518161188bec8bff4abc03145ef846242f22e1d2f700c5170611886048b7b08c465945b9846246022dbc23121f516c61188bb48b3308c48344587846242fa296c2310a59160e11888408aef08c43df456384623d522a4c2310b31150611887948a7b08c439b41a38346018a29cc2311ed1096e12d80628447088c0314225844a018a0d4c231035106ae11881aa857b08c415e42bf84620afa113c231044d0ace1598062855b0ab4031422d846208b2132c26500c506960d280628a6708c440f42ab8556018a110c22100c514c63728744860f1b941e88df5060d144628684f1030a1442292c7290ac50f1e1e389088a2328940c086fc8a1b061c278d1f318c20cc4586817d14ad13be278886509dd139e0be8ab902ca49cc07f88f889bf05c40be89b6899b0f3439044bb86c62d9224ec8751591124e3888eba82bf124c0af824d049e364c6cf84e71a91057e3c3825902bd124e8e9864704a2374c75684e71d8511c60d380a48563192c164401180220ac222cc01124bd0226008808885a30044168440b80221492064c0110191046e008811a879b00443e4417b802205ea1e3c011209d0f1600885ee85ff004417f43c38022186a1c5c01121b50cee0088854865700448f24129802204a2190c011207d0c760089018820f004408342e580223eaa16dc0111eb50b4e0088f1a859300442e140238022008a124c32b16290666124819904aa09646ab42b79d1a39b412c8d7284c71d6c44b425fa2a21b1a12ec2a9048e018a11ccf3b047908ce203863a845719d492b8b5a83930f344618b9881f7183407d41b192021bd20bcc1791c16357412c8e1e82f306c40bc8ec4836309541298da0833338541298d98831310443e9416984de1f4a091c1fd080901c6091807102d2128451e416980e228e20a0c19b032e08f208fc709033206741cf812b063904761b08b6481a7066c0cb825d01a5045e12f80d38466018a039c733259d01962d590e6804300440cd909a803b1dac3654017804a1b5491840118022008400e801710fe045c03282a9199601cc0c1814080e71dbc032c11701a601cc3ba8064822f01cc0ba81731121034e90e806480e70ccc032c06500e60f0c0698979030e14f44a340d380ca01cc1e1910d118a034c198894681a701cc43f892b00221704010801d002e0aa40318ccb01a6260433d811712360b6c16440d380e601941e1910d118a14ec43f892b0e5205d44738389021a1064416887b043a1d3424a8661124d03461bd874c80cb0344032811f02d2034c25d811c81a7047c06880d3099905a60b4887f01a2034c039818911ce236447088d511d2396c4714189823e034c453816910fe062449b891f22ba24ea0c4c11f01a2062444e887f00e60e5c199892a8313125408e4169823e21fc06880d30022008400e80170552332c0a0c2a9002216c4052822b056e06aa08fc183067621fc06880d300e606140be81690a66233c2ca882d023e24ac00488d4823f3f2c039811f11ce23648e688e8823f01cc004810d1301034606980d100e6228c0ba83331121034e08f80d30e5a01942c483c709be21fc8cc8577028206243b581b1022e05a419d88cf00e6072447388d911ca235429c836d05320b920e4c073001225f4495894706c22df20d8c1890ed61cb4032858909be0f1c2bb81412332))) (q (q (ReplayFast.packedGroup 6 0x28944b289ec8977035429a8a230af216544178617020203540818a23115a22ba256ca230982059408780d50a7612b450684bb13d9130607f8a230a5e27b425d88f9141912ee07f888f097628943bc86ed02ca208c3a244bb81fe12ec0b288571dfe1b644168fcb1fba409c51444bb9f0e28a47ee887b1fe21c7410e8a1d092a4bea256ca2301fe2ecc47c816489171db484844798ae2123a1e3c9c70946273a1e1c7410e8a161c921439d80f21baa1ccc58f060e339a1c3c6c103310dce44a8c4684a7385c1298d9a86c71c042a6872286bf07ac0e98d088653357c6c381931b09099e286826704b209546a9426784ce37f218dcf150b0e49ca184c56308cd0b5e6f08e1903be340210bc7af18c9070620888490f46121209ecd111ada39bc7368dad027a39a20b7c81b08f1035606a899f02de07043b6818d023f03544cf81c10ed605bc18d82c31312263c0ae829b0e5a162c0a4821706c6263408f883f073a262c1b985c0842f05bc4c7814901aa267c0e0876b06360b0c4c4815d05361cb42c58cc90b82390441f82171319070606a9091133d05be06a876f133d035606a8983110605bc4c782d7001226743be81c102ca15e4838874c85af05bc4c78187133105be06a8983063605bc4c682d713320c1c0ae829b09750b5e06a82d682df03544c1816f133a0024671416f81aa0b5c4cc81018ef63f2206ac98901aa263418483c702ea263c0b7858d06360dec14881010c0a18340ae851919c2333435b86c10916337c3398994861303544c68175131e05bc1cc898b13120404194815d0f22267206ac16f01aa05d44c740d586360dc41b180d502ca15e4297830881ab220c1c3899d0dda057406a835e870f0c6c1b1838713110c6e154898f06360d7e18f898a86370aa44c7888306be0c6c18387790dda26643a281650db2215c07f863886370d7c38082a9131e0f0c4cf898906f6057494d80d50cd2260c60a8859063626642a6877b11fa2bc4391410181aa262c080831a878742443b4835f85521bf206ac0d502df05dc4cc40d58d22262494d837b0cd20c6c3f58fcb1fba26341cc816f01aa0f1a18dc82d07563bfc38e83d302ca264c4c888290df90c6609383c316dd0c2632f8a44827f1c0409385530af214bc77f882f0c2e2bec09f84ea85af163c1d5818c85ab13742719224851b07d4162415782ae32b4658844f195d017e0cb84e109ba138c28d851d05aa182401f811524620b5c09c805f043e0d3418d405f8ade15b42b5828d0612006c057805e85ab15b416a81f507ce182216ac6090a36147418c856b09ba035c7b084650ade15b416a825b06be1d0c154803f01ae138426e84e30bc64acc08a86eb055a0aac0b8818106920e841c1814309b2337216ac2d50c110f9e959874285ab161c3ac40d787ce1374818856b08c61d6426e83e72062130426184ad098a109436c844d0086179420384e109c61e4c37581cb0692182407f8115002205c434580d705aa1fe465a42d585aa215c4b847f9993e06e465b47598ada1d0a287c50f195232c41278ca48a1f143c3ac8cc88a1f093412c8cd087cf15bc0ac856d09c2137428c850f007e0f9c21a90490bbe18d437587428fe72c14538800916111fa66f382a88f930eec00547c19bc604523dfc291052628923dcc87724011d9e3b390630c3514367078d8f04a63a9223dc60d08f50dfe1bf89ce83bb0774717423f8b1e143202fc51d0a32138c02f423b847608fa3d6cebb0f3707cc69047959b32090472c47878f0e359c12c8e5c8f0f090c1208d9c8f033354658825319851dd6306834f0c311d461218da08c33183430d8f95044d09ae41e826a84771864121823b1c1d18666f482551ca116ce73a88271af1148e33b874089ff16cc22c411b8aa61de408d86190b5a116221ec0ad078d102e21e849906f2031c27f81630a06142423943c38a4613742a2921917861c1420583c3230d1c762bd871c899b050426641c183820f422b3c0190acd092601682488b4b0acc3c0452d82820c7208fc11f0a590ac60cd82b0833b067436982c8899745243cd44c7837a16920a9c0c70ce6054a183c77f099606140c084c70b1e0cc4671899113260c1c91a816507963ac41b0874d9f9226323a4c37d1751091e12382648e6f066c2d985bb0fd1017e02f80228e374a747b085fe8e233c5c42689088e17068c13246ff9b32093c6b842b580963e8423a42b18bda0ac20e4c2b503911bf6367833313391bde30684628deb1e7c36dc7a90e7113fe06c882d0f8e206c43184ff11f51b5e36b869d0d463bda36bcef10d2e3bca00ac019002a036c0b99076812f101c04b4359881a00cc2e5845106b11b560b28a1b07962872355c40d0b96065233dc7ad1aa919e6072818c8cc713c49058c488c4b00ec2f7457f80122b32293c60d16e111ee7cd8464883314ec33140fd81fa008a1f0c08d19350f1e399828c866f49742424315880604b2084c80702121a8445842498b9610443f241bf9f622bea0aec1bf02ba29d20dfc1bf162a09243b78ada84930eac12481bf162a056c1998b130ed23ebc7e483a0849306fc58a867b15b60924565833716260c542788aaf0ed2411c0a3872d11820cbc5428f1315d219e457f86830d020b9439f4337801213c418ac185133509260df8b1516fe3cf42788009162506fe1248adb037e) (ReplayFast.packedGroup 6 0x39bc0168cd519ae078c20381f31d821a740e98e2f0c1e09bc13b8ea502d644dc97a83f92056145c236426f830600b45eb817d04bf0cc40ae41f383c6101c07182470bca010c0c280a5014e0374069802d0b62192c89f82a902d2033c1fc81f305a217b43418e110f1507ce3ad885308523d8a0b4c0e3014a361406e8d211cde00b479390ab19fe17b47528e2f02d23aea0f1c0e3014a091c6c280dd1a423ad4737802d03c607cc7608f27215633fc2f68ea51c5e3aec13784130fa507ce07180a5048e3d9c22681e31b0a03746908eb51cde07cc7178173226d07ce34e802703ae3e6c0b641d383ae0ad206fc0cf05a1015e2f6878b1e0e1d4c3a1402d83e639bc071802d054e015c0f98e6f22a23b040e980df0b7e3aec7568eb50d2236cc23583591b0907ce06f8057005a0a9c8b5828f04bd037e0e98ead01be348438d8ec51d761b0435a8e6f1d8200d40728db280af074c75680df1a4200b402b8db303e61c6c7628ebb0d821ad440f8e6e83e7037c016805701e2037c69081d31d5a3ad4207802d00ae36cc02e82a71d8a1af435b8ebb08663b04425846b03e62e7a236cf672062145479241d381be00b4153846d03a63aec30a909d01e111b629384cf1d8a3d9c41e41d38c0200b415381d31b6644e436382b30ac611b411e41d381be348475a84131b0a009c01682a70d2202f402480f10566158c702823d03d617342e9806b1d821e942f38fa881bf03a407580df005a0144153916b0d8d037e0168051054e4542016c5271c5e00b469084831d5a443c06f8ebb1cde07642f482a70d22091c2b188370955037e2938e2f005a34842418ead221e3aec15382b301be03b42b18db31d6a381411e81d30c1a3b1435b8ec1091e11ac1448b84890738bc0168d21090603a475d802d1a4239bc25581d90b9617a40168d210d22121c3ef882b0c2210340758eb48907208c717802d1be634820b6c27322460a8c002816d0fe100b601681d703be39bc30a8eba805b0a9c293802d0906101c25a8ead1ece209c75d84131d6a3b1441ec6c1048d209e2938f6710473b1435e8246896b1a44124840f1d761c6c75a402d805a00ac411448380960a9c348806b0f4a20ac25a8ebb0492120c411cead0f26381225ac4b50c2b1af476244b59cde0ad441342a785720a9c12344af9c3a3cdc16f42a7854e12d475d42a78c2a348415382b9014a361473781cb0a4e18cc0fc8f671c5e3ab438d8eb501e2103c2d884851d8212bc3ce471b8d763b1225ac6151a420a9c15c80a51cde149c30082110e3636cc07884cf1d8a3d9c25a88228e3716c438d46159b0a149c04682051ece3aec75680dd01d636cc1e08eb4854f0ae47378691054e34840fb82051c5e3aec89084ab81ba36ca153c1a505721c2c73781cb0a4e1a4441e82a70fe2211c3d086151d7612ac7624615904a01bc19c8614907b0ae43858e6f0a4e06940e5869106620ccc76284ab1d76209459f48299d7609247cd8eac904f3b043578ec4904b101c20883ef1d59208e756881f806a3b0238dc2b901ca320412345278e3617fc293823c8e37065c40f929d254a010c2f28c9b02b22334411808d00ea0cac38d4823889a207c6c28173056639bc00187ab0f422fd494e80430bca326c0e580a509923ad47628d21214212ac89b8ebb1c5e104c242481f9f364a7240dc1d703e238bc84e8eba8957072c34886af03f23b0471784ab04e6012c18f8c9c8ff31fe4761481782820b221e3c3c71391186e11e8f150c361d0a406cf15044d1e063c0825504b23282403c56f029e18623fec6bd02f11d463a88e5f04b235aa3a8c2410ea116362c681648ff734b422a8d328f2b169c3d387388b47168c7c84789813e19ee018867a8b5f16d42d784de8cb700ac32d45b390761ce228ac51520c112d62d88c06849f093c2d94243896a1e5412c82431ac90ba61748d291d96104476742e985d2349c2098ecc85d3103c174423f8f1208fa3fcce7304a236223f5c6e10dd20b222c1c64b10a50e4e15485990726160a26bc6bb09ad0b866e982e11d351a6e7378ebb0d363b0234fc69f0d4a39ba3e0c3bb048d160652a85810d421a5c76c45818b023b5a373c5470e41089636f86e70656089416447b9917629a23b7cd0d048a33c23accf9b01ee161c01f87c0858f21dc16387b88eab13043a6c33101a90d8e0be836289f71d3427d45818d363b6a1a2c5810ab60d123a6cf3f00051c8e59484c08dfb177c29c46d799562bdc0048a6c8d9f0cc437e465f8c6a4ae2304c02700d1093e1278251049a3b12127cda1049e362a2cac28f048d163608180d4829b0534224888080f31ba43708079059115b636b8e951d2e1a54745451d874e42cc7b5451ba00a1d02286c2f305c6398a270cf15002d13062568322897705c406a44ad86920e461c88101095a0c8a1c8c39102ca3fdc1914391897604045118eff105a28a4447817113560024513811b098104063aa810108e20592080c1810201054e1c881528647289c1918438897704043674439867203521b1ca27064705c40c089ab0012288a080c88f01aa0404506832302ee0d242a6877b135628a458c8a01066a0d8c4e282fd08721162191c101141a03540c684bb144a13841c0832314011386511857901aa14d45148595191e20b225dca2301aa1de47dc86d90e89040608084ba8983)) (q (ReplayFast.packedGroup 6 0x37a079c02901bf3ca476240bb9c0a3aec6c28031048e00a471791430fb21f3c47b80ab016b187476240b3857a02ae1dd8ec4806f381475d8d85006207a401b8d2100920bd46e980ab00d6101c17b92c51d8502ae702823d19aa335c3cf87cf11ea387416f802506aa053c2e04069880e4b1201bce05084a0bd470e92c51ba500b60cd8db31b0a027c33080291d6a11ac0168d21006e3aec50883591d5a00f40f4802f1c5e07ec026c711139500de0168d211b66361475a809f082e02d4717402d9b663ad42358d85013e19840168ebb009a177401b84070c2a202c71781d1005d01366c28eb500523ab4233862d08a23c5c51c40379d6a335466b85dd006e072c0e88e2f0c2a101201bcdb308d619840148cd519ae00bc71781fd0cb21012016c5cd0bce1a640f58413006d00a606f8db300d236140148e05009a3aec2e680b303a634840778eb50826410c3d2882b005a3b045089144805b00b40e98d2100d202cc0268ebb0052381406f8db3009203bc75a865b047a183466a8cd7047216dc17380ab176d02ce0268ebb0052381403481eb03650136014823d00d202ec2d585ad0bb6013471781fd038e004c78a822e809b01a406f8db31b0a00a47028031017617142ee8ead009a34840e880b301db103c2288869208501360148e0501be36cc6c2809f00d203b420b8eb51c5e013476080b5839e00ba026c0df1b6601a420b8e2f009a03b475a80bb0bba27641038ead0b8a36140148e05006200b40328469016a0a1475282631d8902d6228809f17d2032c3da87b30cba1ea478280b517ce061c15f40bb805208f4034802d19aa335c0918e2f0176072c15580f31d8217b411c8f27180218dc76281898e2e3872079c0df1b66361404f80f300d102ee03481b301be36cc66b8cd5005a01a40918e2f005238146c2809f03a202ec76080f3805e02ca05dc0291d8a18fc70e405d809a0a241074029805a335466b80290bbe183c02e8e2e805306240798d8503a6348401380df1b6601240148dd3007e02ec0348ebb03c6017471781f5035607cc0358bf5104907ce04f879f0f5202c20f1c0df1b66074c69080bb1b0a01a42f28ead0822410c3cf8809190a02ca0c4cec103a634846c280df1b66078c717805d051217942ef8ead03123aea0f1cec103a634846c2806901be36cc01681f5043e393476283bb057e3e442d987e681e700a46e9803f00d200b4032805d1c5e07d464d405d83a6348405d8d8500d2037c6d9805d04b61e54726405d805207ca017c04d051208d2014c06901d201a401481f5043e03cc75d8e4d1b0a00bc05d80df1b66027c0168cd71a421f2407782bf1d6a168c2098ec1208645443cf805b00ba1ea440480b5190a11340edc46d1d5900a603480b31c5e361401780bb01be36cc04f80690052096c72685a70f3100a671781d31a4201a406f87c901fe36cc01682bf04063aec01482e104fa0a241428e4d1d823a941a685b683a703a403440bb80d202ec0d9c0e91a4102ee05d8ebb039603cc0aac1db1c5d03ce2ef802d19aa335c20240bb80c21e6a059c0ef1d6901a60348e2f0176072c05940698176072c06f8db31cde01a47608279005a335466b80f31a4205540c18bd7075e36140528ea5013e009c3ba80b10fb61dca0aac0bb00d21a6c0fc824681e702ec0fb82468177037c6d98e6f00d23b0413c802d01763aec34d81ef170d02ee73780bb1c5e0754059c0b3048d02ee0168cd519ae183c12340b381be36cc0268e6f00d23b048a187d90fba1ea43d187b701761a7475a80eb1a423ad406f8db31cde01a47608279005a361404f80272086477c065840708d202cc26840bb81be36cc0348ec122861f743db804d0bd639bc13c88371b0a027c065846b1d6a02ec07980eb1a4103ce73780df1b6601a476085eb105220da05dc0df1b6601a47608e6f04f201348a187dd0f6e361404f80cb08d63ad423487a3005a16e469090430176477c8b24069805a335466b80691c5e091c307824700d238bc73780df1b6600b475d818301e6348402481f11b0a03c40528c0519fe12e42598ec51ece1d6c7568ea5082209d474e8bcf17be0a6c37a406982aa17b406f8db31cde09c4026802d1b0a029404f864b00d21e743d881b280d3078c0aa81d3048e177c6c280eb1a42009c73781d701be36cc026806904df04c40f9c5771ba5078e0e98d8501d634840138e6f03ae037c6d98271009a1bd40348331053e1b6c3f741d382aa037c0788df3048d06762ed819c82ab029475d81d31a42192c73780df1b66121c1a987ed03b209c466a8cd701d63ad46c282470d4a0a8c1e08ead0bca158c046912719f205520e9ce6f01be36cc24387dd0f461f643d481d904e236141238027013e410c0c484071d5a3d9c059c44d0165037e07280de82d3075c02582730fad037e7628eb51b0a074c756845101ba34842078467030a060c07180a5014e091c73780d3005a037c5f38be917ba2f44250869d08660a6c14e8be51d82177c5c180cf227e17b42c1870b05a1037e75a8d8503a63ab422880dd1a42103c233818301c6029405382471cde034c0f1869d0d3e0a4c14b82991d823aec5c7913f02d217b42c185df0e16037a0f1ceb51d5a1144690840f005a335466b8c71189210cc14882950c1e000c19b8e2e83a703746908d85004e038c05282471d6a) (ReplayFast.packedGroup 6 0xb43308029009900be002800100423ad402c802d0cc200a436386c90b7207e469085631b0a199409d8eac800b00bc71780050002335466b80a5014e14ca017ce2f00423ad402c8db3005e027c6c24005800200a40598001005a001469080211d6a080c7808828800b0004016802900d9000601b802d0052335466b805d1a4200ec0008e2f03ee073490187e10aa2131c0e14001805a017469080590052000412d82011c9a09fc4df40019b0a008475a80591cde1a7413982a30fe21fbc10d87a9013a000400280b080bb36140108eb500b200b4030802700ba38bc0448e6f0d3a0ad40b68407081e11347b38eac811300b412d80a11c99017601b8d8500420164016866100520174737825b03ea3e3c3f08e4d137e45cc2fe82810caa3a940958089073e19cc4ea408980423ad47808ebb00b200b4330802919ae272c1ac8ba703b5017601b80211d6a0164016866100520a3c34e80a515ae013413b805182d63a92026c9bf190227e201bcd8500423ad402c802d0cc200a46d9809f08d6017471780371a4201243cb8e4d04b639bc34e8279054624cc0704037832e00ec0fb804c804300dc737805900a200a404989c5075e3a940108e2f011236cc13c89be804300dc737805900a200a404989c51d8a028c4e886bb1d7600846908d85004e00b4139804b049205a475683270ac63272051c0371cde016402880290126271404ac299137d024e02880371cde00b43308029012602540fc8e2f04e627b204ac02907221a6c512876b0d89024e02880211a4200dc737849500b200b433083af23be3a94049869b053607e4717847500961f643ee87a90f46361401487390c1236cc09780a2812700dc7378ec5005a00a404986bb03f238bc13989f8812700dc73783af1d4a00846908059005208440448db304f239bc66a8cd71b0a0294013877505461f6c7a540898bee0292028c08900a205d41d580211a4200dc7378059005212f47178ad7014902260bf82a90042348401b802d0cc200a434d85df04de0352028c0371cde061c76283b91d4a09dc0bf82a9075600846908059005a19840148db301aa04c46e9803f0b0e3b0c6c28051054a1bf434d4051813e008469080371cde0124762805900521fc43f688470f421ec42e4904301963aec203846909ad008601b80a5011200840498e2e804300b401d80371cde0164330802919aa335c0fb8051039a480c2f98551080e109475d869b1d5a172c8a3882b0fea1dcc6d9802102421c7a049c0891b0a00dc04987d90f5202ac6d9809f012902ae01b802d0112024c1a987ed1cde09cc01d80590cc200a402786f91d4a0ebc150869b040a45ea049ce6f0bd6016417591431d4a1be46d94089805a00ec01b8e6f0b723aec2f3808903ee38bc0498db301563b0c2e4884306a60bac0da8ea51d360d342cc40ab8c4a00b2049c02d090e1f7c41585c90bde3b0a044cf93005901b610080b2806f00b4036803704b501b602c802d1c9a0224100820303ea348475d8e2f0126012c13f80a122b21f743ef87a3105602ac75685cb0822184c03684931ba6161c76140ab9f3600b204ac0950059028602c846f0142361204ac0b1000600cc22691251d59016602c8db3039600a404a80ab057a00b46c2825b1c9a02d47c887e71076027c23580b100021e5a05aceb50396022204ace6f0396025469081ef03aa3aec8b68e2e812b07b47374059839601646908095103639ba04ac0591a4202547c78154812b1eb402cc1cb005a00a466a8cd7016a361401680590176072c01480ab057a096c72680a11d6a00ec02780951c5e19143f3883b03ba3aec2158ead0066114405c40bb8052072c01d830d009e02542a88cd519ae39bc052802102421c7c71781d91be63aea02cc1cb005a00a466a8cd700b202d63f084c722e5016601681cb0052013c01d8095085a077475d402d80b200b40e58247011302ac079402d848e00b402c80b5006e022205ac5eb0bce02d2044c059005a38140448ebb1f1e38bc05d87d90f9e063c70e82f51d5a08546e940bb805a02ec7024089855200b411e80a70112348402c8e050052335466b85cd11ea1f343ea83531056048c309840708223b1475680df08c211740a88167234216120a8c0a70052335466b859b07ca011c7179141206e0a1c1808ea5069e0e82091c2a90112348470288f50f9a0d4c09180df81be0162091c23d0112348402c802d0cc2048c7178191050e127a091cec50e1e1b043c5872d014e00a466a83e505f6278451090e481bf12548ef4037815600da044c089005902d675d8f8f1c5d016601680591a4202260278e0505be0bd46e9803901ee008411e4059805a381466a8cd70b2a39bc04480591f1e38bc2f580b50b8a17642eb8ead1d860b7c17a86d31ba6009439292c51df203dc02084f7084e107c18584af022a2fc491e40bb9f06127a05ac899060a127a02cceb50cc23aec50885cd00b102260168661047a00a466a8cd7014e16643068fed02a2022201bc029016900b66d98e051b0a091c11e802d006e02ec69080ab0d7e00a416182c510f2072c71791430db61f6205dc247006e1afc014820701560b1201bc247005200dc0e580de806f00dc7568ebb0bce38142e68d85048e00a405d8d21009210448218d190f4a20ac05586110d220b0a05dc247005202ec0fd80df8156)))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc989927281c30384079c17d146903860078f3281bf003c61d80df02fa28c206fc33115cd032e004817d067a2b9a05fc00f058502ee0078c3701760cc457140bb82fa28b205cc00f072102d60078a26816739ac688840f1cd102c62088d828157346c22a8cee814700ec12340a1801e063204cc2d301f9025600782be8127003c6f24089801e27045c5817d066229fa03ec25104b2091c2678f671cea1aec02bc0eb01ca04f2028c05700a20002038c24300df1b04052406d8ef2434a02ec24708f6029202cc1410026003485d82da80630e84007c00f0f820aa40bc800f830e003c18d82a8801f0aa4007864d001e1fa4154800f0cda00fc324854105b9003e1dd825d02ea060c0bf877d07760aa40078365093a0ce450b400f8002029400780310c8e14e202bc057109e360202bc2590dfd0146743824d1b31013e0268569100d01363a1858702b1011e6c18251056d00de3a8894c8063003c2f787f90a1a0b8c1288d7a801f0034007803f014a08b42dd82d9017e0944321402f8c3e3df2014c6cf072100762d585b50739001e681820b000d006e6ed8e311c56357c3208fee800b04a418b40039abe09147114001800600141d5800100523b143c28398800b000434880030052040411f8ec4800300040018029000a0c8c3c18ec4800b000c0008029000a29744fd848b14c205dc5e440058052000c0c0833d01a900060018029030e0d24080800500023a943a49263137500060028003030e0d241d280011d82335466b8003029e3c7c1a4854d0d0e1dec1d4400582ee000e76280030f820014001817f05523e6c00d85870eb223aa00dc005000605fc0148dd323261632002c005000605d401489fb13ee00244d2400580063b141dc8ea5077639bc15480011d8209d41348db30b623932001c01b000a39bc0018ec5005200bc0b880d5003a27b414d89f90ef20cf43bb401d8052000c0028e6f1d8a000476082910f7e0e4435a86af003900be4d582911349006e0028e6f00063b140008ec10052056c0c6801b1d4a1d6c1c88291074a27f44fb814f21024a1c0b2401b8052056c0c680051cde000c762801b075e0e443b8836280371efc4fc829b13d9001600280039d8a00a400d81cb0062098401781710036072c762800300023b0401b8ebb0c7e011c0f68d20808f3b0c01486310132443c75a84071d5a17540ca8d84806f00a40f281f103b200da018c00100623b0201bcd211c5e0734702402f80363b140008ec1005e00c635b86af1cde07bc75d402f8052063400d81cb005e0e44008829d04c100be00d81cb00063b140008ec10052335466b875b0ea61d5c0188eb5028601c42a883f9005d00c60008ec11d8a1d5c3a9875b0036072c001802919aa335c26c84d50aa21204017ca51026e0b140e28d211cde075c717401b80063b140008ec1005200c475a86b5003627144e789c913a21c74419885b012a1aa200dc02900023b04762800300623ad40178db30d6a006c0c684d9080e04bc0478d2100de1e7c3d487391b0900c6014801b031a000c76280011d82335424a803102860dfc038870307f217b432f875b0ea60dac3408ea506ea1d0c0a7819d09f900c6014801b031a000c76280011d821adc3578ebb00620f1c3858f3516de3ab40b286d5081a1aac4d68a2b1462116c84082bb145900c60008ec11d8a1abc75d8691005206340978407006200dc4e788ab011e2cfc6904037880e04bc014913b011e348459f8009136212644d74031831a2d9c4e789a100121de44e9401b82e2006a017c6b52191006e014875480073b140008ec10052335466b844d0036101c0178d8500061eac3e8821b0cba1e8401b80311c0a065c02b818d0c72052478f80471a4206e46df84851b663ab471783df07ba17e489c904d059207d464490bb0b0a0292023c029039a38bc2f48051008e013c03e81b71b6601341388e6e80a300a488282011cde356c17580511b65015e0cb8407025e01bc6908139007601ec16d4037805e3b140008ec10052072c0f78036809b00047608029251100de9448e6e805f00bc0008ec11d8a3aec35785ed003600a466a80370cbe1d4c265905b08464bf201bc6af13a2273c31f8fa302ca3bfc419885b0d4e125425084f9139500be0008ec11d8a3aec35785ed0036072c0178629028200dc026831d034101360008ec100521d6c75283af04c100de01484ac805f18fc35787e30bba412a00dcec500023b04014801b039600bc93c8793058a091a017c6b70d6a00b6123879308cd006e76280011d8200b473786b7005e11340148d8500061eac3d387d1043600c4702828d04b638bc72685a71b66006c1628ea5040209ec0c88d20806300c447b402f80023b04762802d1cde1adc75d85ed11da062402b402d9d8a00047608029051e034c0168ebb0d5e015c12380a524f21e4c38b862b0b5e0ac2016c28f005a36cc0008ec1089a00a46c28247014a000c89f87ab24e60f6c32e803f02e240046908dbf1d5a4b1478a402d851e034c22680011d82361412380a50006192c3d5821b0cba121c71785f903c2152c6908dbf1d5a179496285af059100860c0815c800b0004760802905861adc7624001800a00040168029004207d40594021800a00040148e6f005e008413c826d04ee1efc6d98e4d07263a92010c0211d6a39bc34e800500b2) (ReplayFast.packedGroup 6 0xad40b288050dd21164177801d1482032c50542b594b202d453082a701aa29740b889b9210219a44fd42a982ca01fc38e929914810a9e19880b4854b088c110833a8547384c33d8d96839f073c71c41678566038c0b340298582090c3c3840d08261dbc697400f801e00a2150c00f0f710a7e0078362853b003c391429b801e1d5214bc00f0a390a5600783728527003c2604217801e085a0e4c00f03910a460078678851b003c3314289801e1a32115c00f045508260078208850f003c3d74285801e0c92141c00f07050a0600786cc84ff003c24b427d801e1bea13dc00f0e0d09e6007867484ef003c1df4275801e2e52138c00f0c7109be007837484db003c8ad4269801e0c0a131c00f09d1068600781a084c3003c7bf425d801e292212ac00f11ad093600789428497003c49c423f801e0af211cc00f189908d60078c42845f003c5a7421f801e312210ec00f188d086e0078c548433003c6274215801e2b52107c00f1721082e0078b5083fb003c62841fb801e317a0f9c00f183107c60078c5883db003c62e41eb801e2e6a0f4c00f15a507960078adc83c7003c56c41e1801e2b7a0eec00f183d076e0078b8c83b3003c5fe41d7801e2afa0eac00f1835074e007878a83a3003c1d241cd801e2f420e2c00f17a5070e0078bd48373003c55141b7801e2d620dac00f16a906ce0078b568363003c59d41af801e2d4a0d5c00f1685067e0078b2c832b003c5ad4191801e29a20c7c00f074d063600783a28313003c6354187801e30220c1c00f18cd05fe0078c6282ef003c62d4175801e2f6a0b7c00f18d105ae0078c6482d3003c61041678c1a123a0b1d2c502b105567cd824682a73e6c11e860d08c6003c0a98247057218740bc4153801e158c0a984c9057a091a0a9c56302871bdc11e413d8a9204e64ad824b027209541af41398496256c16b8259111233b206bc4dd01ae3d82095c14b029e3d62091c7790e8a050437186e502aa3d947e490bb09fe08bc052823d055a06ba045c08b00fd0486219807e81e7293417c8760818b0de406384a10cd611dc0b180c50a0614242af847281c3054c2b080c702a60fa41c7855d0f8e141c0b740dfa0be01fa05dc00f17b101fe03f92470176050c05d80e101e602ec070807f0246037a070d24700ff01fc09c80e081e7061451940df869231f205dc12b063e02ec06f8b3d02e602ec50140df817603cc50180df017603cc0048121181d03ce0958333027a03cc090c349024104f6193812a81bf061406f412180fe02ec608812b064e0386576817d146d02ee03f80bb01c204ac0be833115d9038603f8a370177003c09080e10176086409e415186de106209ec121027904060078218817704ac19980bb1e7a04ac198815081770484070810102ce3ebc09080e10256037c5b18be118520de405d4167824203840b381018256040406f416786d242443b4812101c2037c5b18be1185202ee0be8aeb0232106429d872b094e02ec5fa8c7282a305f45754121830a0d240c0812b1e62048419e812a827b038406f813d01c205f44d680df00120d2451a413d94d600241a48aea81c304ac0b9817113220cf41c08a3480ff04e403f8173097501fe0708139027a01fc0a88141023629aa0a8c15102e205f44d64151825629ac0b9929a82872d840b98a3281c304ac198807f0256038414c814302fa27ba0a1c12b00fe4ac4070c12b028204f401080df01c2050c560815d22ba1bb4572414382821d1c09e811f82360042065c4a7068901fe08f807f019604e455240cb8256060406540e181c204aa08fc07f025604e408f802101c3032c070815c823f04e408f8137830a04860c080d4823f04ac09c807f027a1c3c06f80cb023e3bfc09b8f14823f01fc09580cb027219a41bd882d182a29ac0b9811e80ff04ac03f83610242054203fc12b02a205dc06f8171027a01fc4908ac10a762f1c1bd813b148a309c2bc86ed184501fe095815102ee037c0b9872906e201fc1d987ff10021fdc7e58ff10e961404522821d0ab60d2c4f7849502560dc4394817702e604f488c82830176067c3bc84f90285054609e8151157205440b3817d02ca04f43a3814102360044095818101be45748408669178d059e0a8818101be2d140b48b5f1dfe059c4168b611f963f745974169957204f20b3c13d02ab050408d415182a204e4535415182a20474095415182560cc4560413d827204f2010c307004104f6095833301e703cc575413b86f62de440e82990a0215645224139866204aa09bcaeb0dca2b92098c071006d04ae007812b02e6286a095c00f1436003c5a68131188204dc5e781391826003c09580df125a41c42bc817d18722b4437684ed187904e60078b4d026206c45e7800f026e3104007813902fa2b4209cc00f0256037c0618c350af624b4276811921b232e461e882d02a6036460a80bb02c6198425f80bd091e2564222877905ca400a09bc00f0256037c0048c3e8263003c5a6800f0256037c0048349187d04ae00781851435032e095817101962ae424440cb81c20ccc0658b628257037c3a380e1002205c40be8eff105a26b44b289ee8247002406f412182e6283a065c0cb066631f2065c0df0242032c0618c730e3a20b44b28be082430ccc51a40e182421e4407041218e1e0ccc0704101801205f419e8a6a81fb)) (q (ReplayFast.packedGroup 6 0xbe2a485cf07e500366c382571c0d002e005800d0082010c11e9273044d002e019800b005e011c81883f30bc2186a023c4c508c6416c67c804d0c1a08f2017cf6107da416411e880d01de3d7a005c033005e03bc0718185001601447b3823d008e0662028d05b182d011e1f78f0f076a16ac3a180d506923e7423c402f8066002c7cd818507ba0f8c11e8ca301de00bc06a8725100e0562017c1410a8a1b943a1802f0639011621a807e806b1b0c2c94033801e000407e8155006601fc01a824f008a4a7403e86bb016235fa022c11f048e00cc01a805d09a2162428780a50636186201ac03300fe055400080fd00a202cc20782511afd00ce1238155006601e42ef80350c6606a201ac00f006603c4052815500f200042d880c302fa0112019c155000203f400784cf097200cc0be8035008b0574022863506620a2201ac001008e0294072805704a2049c6bf8d411abe00d467f8d86808b08c41234033848e08c40008653001e133c00584c5014a12e40568155008a00cc050ccff042101162878247014a177c31a85770a720984006804512be057c86991a304590276072800e811f3e2406d404b898601fa019c0b51ce21a8475e401b8036000435a86c1048e046c00786910992133c7b3807f011e02840258d1119de346c055803302d9012e025809d1cda0924734409d84e60f6404e41279afe09246c1411b80361b041238001008e02a403f80fd0822003c264807d1ece35fa07ecd1104a233ba054c4cf001d006e03c801b001e03f408d820d1ece40c42a284370a3e0d747be80430bca03c406982d305b60cac054831d1101046e03c801b0f26091a07ec1530bfe1e4c00ac1530b4a0294078913f19f217fc02180d701fa4a9446592e902fa005408a40fda1c603f200dc01b001d040675f8d2503be38ca013c027001d00ae20383eb02a63d9a013c10105660ae401386c1099e05e403f856307d5009e15c82b302021a4403c856300363afc6928e331d72382c20985cd00561f9200dc2b9056601e42b186910d6e0e1c4ad80e30002006c2e3811b04d6104c19480270fc9047e0c2800e823734146918d1d032633d2080c0010d7a1acc35f86911d723b1c7198641076e36dc079c0e3001d03560e980cb8e5a1d0a061c0c30d461a5473840c39cd61a5c75b40b58d2e1a4c73640a19a463abc2088ebc811f341471484111c5901e621982c100fd0076208807e801f0a4c00e800f00f21e44047874d1572059405a88cf02e2028406180b900fe354406a80f3019626ea079c9410275035600e800f157205942978171134a03544fe90e113d103562c7801d001e2ae40b28eff105a01e4399814f0e023cf409389fd0a0a21b47b780bd13e619842c483f9058e1242065c079011e007400787910b1e1d3455c8165016a02840b888cf018602e403f852f0aa6250418f832f0f1a27a44df813f0c6a3112061c52f135e27c44a0878c81731bc482840a1856a007400780790f22023c2c780a100223cf4298408f803a003c03c87910a22023c1988136811f0ad400e800f011e0d2452d408f936a27dc1bc801d001e028455c8165016a28f44b089650cd220840708a4701e60bcc178832f00fe13bc4e783f90c6a023c1e48556816b007400780790f221ccc0a783491f9205643a180b90ef6068407f86d90dca1c640b2885714b6144405a80d502e226d41be89f700f21ccc3a186d9029e056407f885712ca19a441080e109de291c1e4887324f102d600e800f069202d200ec70f003a030c0b8843881871c3c0508333053d01e603c80c301aa046c14f40c3825e060403cc349054e003c0a080c3023e2ae40b280790196284c08080b902e226a4840866913d501e614d8079054e003c08080cb157205c40b2829d04b901e60a082a7001e02e403c811f0e9901e6153800f00f20aa415b807f1f0a1b64372816510ae03fc93a858c856f0aa408080b907a612a441683971f963f744d282b5866212ea154c1010e52032c05c8361103a27da03cc079001e0a9e19980b8853b2c6454089b484bb040406589a713fe4574503407980f205c406140798196097403c816484bb2ae40504079819602e41978078820302e4080874c8303035419c800e820304040b889ba820302e4080811b8666003a080c0cb143202d406a80b916da296c4528ab90236059452f85790a5e0d845468a4481970604061c0d5016b0cc405c408587f201fa03cc9cf138627548ae89a0803b0e34007c00f03020212007c0b514b2032c4dc810101aa0974530800f142e41c41cb915d0af612540b28a41021e232a007c29d054e003c06589b914b2030c52080b50202007452e8f1501aa22844fd840b1496194403c82b6854f003c06589b914b2030c520801d14ba02d4080825d14c2035445086ef051e0a7419789d313f61c2c2058b39149620b418c878e8203032c080425d803a491c52e40cb854e12ea007c0b50eee032c00e8a5d248e003a065c0cb003a297452c80b5248e05c453086ef1371032e1b380b4803b0074042c2a701a9007614e8171137229640428839100602d400e837913f502161e98eff05510076348801d02e226e412e80b514b20ecc15a80cb142e021415bc94102c90ad605a80c306c2285a065c147016a0dbc52c8a410af620d4629401d94c2074c52c8a5d11420a9c06a81711372) (ReplayFast.packedGroup 6 0x1fa043c08700fd02662a2807e812b0ff403f407187f601fa02dc54f00fd01561c485248023016c02a809502de0044288807102b902560078185001a0574396805500b613c400481830ed23e1c39f8fd102ed01c61e7810d1411016e0d98055801a097a00dc01b1a71013e31a807e809b19cc070400d82fa003a005d031009e1b947b3800d0f2618cc2f281970006188c22c82610a5a1b841bb800b0086035c01480a500ae3cb40318585009a015407c8022809b40c402786e51ece00343c986330bca065c001862308b2098429686e10016029403182c90c9e03ec06b802906ee015c0fc841f009a1514295807121ee09a4189404f801a17947b381970f26188c26f400d9ece17948188197009e11642a2800d001601340148793042206f413f404fa062010c7b38545009e1c943c9805b06ba065c16d405b8052002c0278793042240c439281970bca010c7b38545001a013420e8095032e167c04c858b1e4a016c16d409983a6133c1384095842215142fd87eb0a4214a439d800d029a01c438681bb061e0262038c70904fd017e2cf81d2809f40c42f28f670052013a02bc0f1001d013e0cb8545001a1d0c396831d0a8a3df42cf85451efa02a40e9400d8dca139c390400ba0623d9c2a285e5032e000c0068123078a1b947c3847109ce002c390400d8086179464d8003009a40c47b380430bca065c01482ad009e1c943a287430e5a00340e9404f80060aac1568203032e3d94027876d04e1013e2a281d305b6167c1ae404d9ece010c0cb804d024a0b6a006c7450e86167c006404d821e40c2014c00f005203a41234049839e384a014cf67007a17941f0800e804f10cc03f80290092009c68a4049881a104c6894029886601fc7428d17081e3a02005c1a103a6187c18e40038006091c052831b0451000e014823d0016000c05f877f00923d92005c029001601340be8131017d013600180bf04e2012601f8029001601c433640038052002c02b8095040608047cd80ef0866000c03f40298cee00a201ac2531d7100a6014800b0e82013c1c380be8053002c014805f063601342b48618805303bc0cc401b9dda104477040038006006c00e82411a1d006e7598d970482395a005c00f01d2000c00d8057001601fc0c2802909e2128c1b3821e8053129425483670439006e00584951ebe006c406905b02c6119a00dc01b092a002c11e8035040208f403f8f9b005100d611e856313b2012200dc4951ebe002c00d823d04060c2200dc057101a14f43a087170069002e00580c3092a036c00d80b481b7030c24a81428017030c24a800b047a05f40cd82ed00b2030c24a800b047a1cdc2c940c3801e125407480c30c423e6c21940c3847a183400780e901c6015c001818523a2030c1b3828d0942126c10e40c386ce0a3411a84a703f902d611f8201040610ca00ecd9119e6365c219801c80331c1401d8019059e032201bc1230ef2148c01b40b380ae003a058c7790e8902ae2a8807e811f06dc43081e480fb0d5c168405d8be217b424840578566015c35e86c100fa0174074804880bb0acc15c81a70566015c03e86c10d7a03a44ad8199000610cc03f8413081a017203ec0e301d202ac04780570d6e1b0415982b90ac608f4306848f0332054c35e8173030a02c4059807d0272173c1f740b384ce0eb413a40b184ce1e04651823d0a2a1d9c302804681570acc0748002811f0acc15c8563047a328c3c0877480fb158c11e803d027901ae174812080bb33c412c8d2e80af3f248488173056607443268047078608ea023c04704560822024c433005201fa023c735028a0822019c55700fd00c60dd826f0062029467f858112ce097c142402f9766074a005c00b08cd009e73f84111d0900562a38f890655002e005905b02b23e6c01382b300564b149598633002900ae67c8742804f061482d815908c611048538f9b088615945fa800b02e61e4c0be82ab01e2009c27b92ac804f179406b819701aa0f34223808e8017065c005838b0ae64a8a005c19702b203ac23384630f26110c046807506563d82001c027008e002c00185a900660004017805700f20664342840f101e1e9402e807d04d60124015806a80fb3e3c04a8d5f039611fa02ec0010d0a203c3d2840f04ae01741358f8f012a376c0e5848480bb174401580ec80af009c03e8032804f000c01980270d8205e2017cd7f04ae37fa013c0030066002c3fe80788007002c001803300f2009c03e402b83960252013c00b000601e401986b90d82000402b8047020200ac7588ebf1b1638cc76381c101cd000e001800100ae00cc2ef8203047e07fc01386bf0d7a362c7198ec71d72117c3b24027805e00ca001c0330006080c04a86bd006d000e005800100ae000c023803300f201740ef802700fb03bc05f4057806607d411f80ef00ad017672582451b05015e019800b0b7a01e2023ccef001600cc0008d25008e01e436080bf006633bc0008d250016011c0778078808f00cc12b8cfb0d7a00be10180948037054c05f400d801a188c18e400d8b3a3df418e400b801e00cc00582b90ac6054c11e81790d7a003401781390035003600580330572158c0bc83870d6e1b0411e8ca302a6137402387750002003411e82b901c6059c135846b17422e14229828b1af9011e019800b0572158c0bc86bd03cd))) (q (q (ReplayFast.packedGroup 6 0x88409b839b000901462c580ad029e0d3c722404b9e56012c189814f04c5012e78f85f5059100fe0598010806f0294053805680630e6c009400b801e002a016d1a3002500ae0a08458804b0ab40d28246801f003c01280370056118c30180510ebd00ae007802b001e00b42338069119500b60128141006202fc071831d0e821af40164031804a02cc0129247001e013c365803109621a3a018c025001e01b407d8fb4805b003c0164025804a003c001846308ce13e482d80510c0605642f080690dd600c405580ed12fe013c09d81c88063003c82d81590282118c221860308ce01a42b5802500a2178437586d105de098402081350a560254083875f09f2108407381c9000604ec07b80a1009d0096007814108c6119c82d80510ad61594220875d0c06056417287190e2a01040348071026a14aa007c00f001a01bc01f87930086012c2f1805f0006096c012814100d2048c0ac927324863d9416d8ff70b3e0524148813f028603ac07e803109a62ebc13f403183f200c201fc00d0a36167c84f804b007e13d438c8125001d00fe0378003213e00fc02592b308ca110421f85650a36419c06b805f04b6050400780eb013a021c372871705ca04d47cf8210810f178c05880f502161d7c04340b1a56600fc0a0811500461fac201812d04fd021e0a087eb102e40a436881610a55012e025808700df03bc123404b8e8a167c3a280cb01c21d0c39881410b5e02c4190804b024e004400180cb1e2a04e409f813b031a0a0c34585808097012c97f86030006119402081230276170a025d2ff0c06119402087450e86032c0a0804b022e03ec07280c301aa04d42738f5280bf000c11e800f00be01bc30180b7021206940918464821308f403780878c064a8a037c23d01ee4acc3c9909e80bf017c08d805f0a8e150c065874500de074a02fc23d0006021c06587430e8a3fcc39885e50f2602941568203099a017a043c23d010e30c407bc00302760292012c025001d035e2b580d708c90096012812b02110096084802500d20562012c1090da6000c0a0909f20ce009407b90b301de03ac04e8247014a178c01f92b300c60c54011411b89e613d484f411780b6012c0e9410989c24bfa043d0eb047901ee043807b004503462f68232815f48a40094093840a013a040d27d0025016609e8010809f042401ec6c70021008604280f10201007e333900e802f018401e867109460f2c20d81ef1cfd004e00983350041004e06880130dca005a009c01301d2046c0098081028201d416981590236004c040814100ea0b4c06880930e0204e4010812f2176045409484e3003e03dc13681f70b16161408b40178236004c0688093024e081410382468027034408d80930282008409780030276054c0d181a5002e004c02c82db077a013c22184df09ee1192027c0d10236000c0a981a3002e00840978059034a02bc02740178006046c0a981a30126050409480d101261c0409c834904da005c0ac814b1eb2405a0a9c003023604ec12340af81220f42027c16301a2013c02d80af02a61b647ed8092815f0234001813b01a2013c02d802102ca024c7ed82110426178c0de81bb015e0cc40f940af82821b7c0ac881709ee0cac11281210892027405740938126059c0104165811a000c09d814101a2016c04980210ade15a412381a305a602540b28167866207620b2c7011f1204b20a9cfb90041046e010833103b5024e08d8093027206aa049c021023e054c18f830102b603441e7809302d1046e193802081a303440ee81391cf206aa086c10d005201fa07ec05105de03860a181d281a30cc4010403d807a046a010c00d0041031600880e101f900860628011004200dc56640218042054c00481648043031401081d6818b047c0eb815301a22b1409c8a67018a2a820afc08501e21242068c1d702be2b0c0a984a701a202140b38ac7211a20b409c8a6701e205b4567850510de3dba0b6c3491cf22b320b3c16503ae059c5678f8702d9059e0af8ac302a61cbc38e40d182be2b0c0a98955105a3f2c0b380d11541059e0b3816f0226075c0af924b01220f440b6416f83ae3fdc0b6c3331599059e0a9815f15862b1c91b9051037e03fc36c92fe81a3075c393872d159e19a4068415f82be059609c8a6682c7047c0a9415f823e054c0af8acf069215fa0afc11f02a6057c08f815303ae014427c8ac718ae2b120afc1d7092a04fc0078ac50cce245a0aec03700210556923801081fb03f4042810c82a70034564833103a905360428490828b016c042807e802304e400840f9810a1232007c0f9001d03c6078800e8107020c007408d811a003a03bc077001d022e045800e82871324007413f8966003a09ec4bf001d03be077800e81d303a400740eb81d6003a040c081001d04ee155800e80eb01d400740cf819e003a066c0cd001d037606e800e827305cc0074137869a0a92098ccf70241049e38086e6803f007c2b34125880e1552091c40707e1046e20383ec821f101c31e407f886e01fa086c42f00fd0406218807e81fb12dc03f40fb87ba01fa07cc4c500fd03c625c807e81db109c03f4083810601fa073c41f00fd039620e807e81c718cc03f40e18c5e01fa046c08d00fd036e1f1807e81870f7c03f40bf8c4e01fa05ac61f00fd02a6314807e80ef01dc03f407b80f6) (ReplayFast.packedGroup 6 0x10641fb808f033d005e0118139013a047c045803d014e003400b804a807b008c01e800d009500f6011811f011604e40b38f87204e3f4405140238272008c198811f001a0292011c331001a00f418f80230146003404980970b1e02b401f816d0e020f447fb802900de05041cb811d026a0a3c00a8056815b008c051800d0b1e02b2011c0b101a23bfc416800d007e04b401140b1863e163c06880b1001a05b407e809281a3003401e40b181620dbc2bc8147106a0d8408b40b1801a008a056cf8702d9005e0ae801680e3023c05d4041825a02ea01cc0410072048200dc01b0241014e07480eb1d16366c12381711de2002c0568ee11dda014c2ef80b08057004c022851300e21b8c015401181a20042058c0b10021026e04d801082e315b4008414f829e0042003c0070021007e00f8010821b31dc008400f801e0432087c00f021d009601280108053003c014402f805e00420b7c5750021035606a80108297052c008416d801e1b5a0b4c00f25690196032801082cf003c14a41658e3a004209fc13f00210586344801082bb13b400841578b2200420aac845002105263568010826b003c09a801082871ac400841298252004209bc6dd002104b64b28010824f049c0084125824a0042091c1230021045e0c5801082231c4c008410990da004207ac00f022d039e1e9801081cb3fd400840e382120042065cfdd0021031e007844a818b03d400840bf8cd2004205bc667002102b63508010814f003c11c40a5801e2bca051c00f12bd0276007822e812f003c45b4093801e2ada045c00f043901f6351801080f3126c0084075894a004202cc4a7002101463058010809f181c008404b801e07a201fc00f15f100f60078a6c806f0a64008402781960042011c00f154d005e00781cc80270bf405a84588023055400880bf0272038403c4011817e004c00880170215006610580090435004600180130346069405f80e10272004401f80b701a6009c0a480a5023603b40ae8159014e04dc36c80e301fe215c00c8baf065606bc00481ec80330c440bd8210800b1c240024013807e091a008c00d002600dc01f8247014603ac05f81390022025c050924f002f4acc08d40118026000c05f803f014a029c051824701d602dc0698075002207dc049802301ce039440b807d0032063a009c037000602fc01f80a5014e091c00580a301d6034c0138149027200340258017002207dc04986610686085413e827b0e02004a00bc0270292012c00b883112a9005e0078149004e012c29b80dd01d6018401f88110f7a00f410a820f04160cfc08c821b02a6464c00b8218807b0d0c61986610c0200f2025c00f03d208bc0e68235018e044201bc003017e00fc05280a70146091c07580b701a601dc0468023006e003c27181ad1936013c2d580510d1d00de046808b007e091c00580c50391009e00180bf01c200fc06980b702860164025806d048e029401b80270bbe05ec04e889b02b102762ef870b03f2004a025c03f00da003c01f8059048e37cc027815d014602940a180d3001a04e40a4858f017e0cc40e486d7002207dc04e815702aa04dc29087050095027601f80d3048e0294008870b0016029c00981f7004d01660a1803f017e003409c814900b203ac04e800f01a603842c7811b02ba056412380a50db203fc95982d5014e02b442b802d0a3e04b419583310fe5050e05f80e10272055403cc11b01da050c0ac4027807e01e41d880268293047c006814902c1058e5568afd009a2c4205bc0b7014905860ae811f0185033608f81b4802b13742c480cd0029054e07f813300c2015a062c05b01890526198815d1955030e90e817e817f047c09c80bf018605540ae86f3001e00245f58cbf17f5030e0078b33166205540ae857b008e2cdc5d88b34817f00fc0018153018602fc1c28162817f030c01f800302a6003409c8149017e058a0a4c0c30006047c09c816102920db401f815302c704e40aa8001019235f4751845509f505860ae816082a7002c13240c3823e04e40a9815502ba48741b080c282c306d419e8b6882a7047c09c83610293003c0a4815d052905262bd815502ba011c0618bb1050d030e0db817f001e056c14a8cbf042d02fe0618148802702fc00940d18d220342058c6910161026e348809a800b0014009405180a2004a0a7c6910465043e21e8012804b1a440874011804a0042017c691005e004a09bc1370025011e1a08046817302e400940d58d2203520a5c69107ad05261a082a080cb1a440324143852e004a0a0cbb3002504fe348897e80e701cc009406380c6004a03ec07d002504f63378012826b1a443e1412b868209da094c6910729049e3488f98824b1a4431d41238d22068208dcf150025045e53d8012821749cc00941098d2227d2083c34700250406842801281fb3cf400940fba006004a07bcfe5002503d63488f9c81db1ccc00940e78cfe0042072c67d0021038e1ad801281c3053c00940d7859a004a067c2cb0025032e34881d281930d040e840c3870a0dbc0dc40bf826e032205bc223002502ae055808b020102ce0748120816317b41028232814f088400940a18802033c246409b9fee074a04ac00f0e4902463f58742810f03647e58e7b164207ac04d8a8880df03bc036c00b048d01a61a881d080bf003c048400585fe)) (q (ReplayFast.packedGroup 6 0x4240044025872e0022010c0e5002d007e5268016803b414400b401b8796005a00cc079002d005602c801680270de40044011806e0022005c3330011001e1d980088003002c000800701e603e492780950c05002e00080f30002001c00f8001000604ec003815f02520d2401880e28003091c0698007010a04e4000800b01560044010805b0e7a0022008c007011a00ec03b80dd05b603e49598602800f005c03a8007048e002c00a4007800e004c00d801100620bf2009c01b002e001c00080130142454403a801900a23ba46cb84551dba002c0244019802e002409c80011636001c00986610b12047c00680e901e62c7c24689550a3220b4016836d010e42443ad80288027005c3308075018e004c0018603249e03a404a92b3026200743e287fb013e0a8c3c48cfc8027005c1478075027201447748d97023e00340748457004e055c539400781e6123c222849107fe100400080130036005c2b88139038e493c08f80e901fe0f9c00388c9163e02448288b1c8027005c079848f0ae201d4009813b0c1a090a009c0190026009200dc00302750006000801b005600cc018c5ed00621cb40a540338056006c000811f01e6017424785710246000c3a183490276049a018c0030e8604ec31f402b802e0004015807501e61d7407c402b802e1684015800101e603e42b8924f012a1cfa015c01b0bba000402f8043006a03cc09d80188037005c000802b006201d407480f31a72006c6e08d9b1dda027c001800b0812385a018c0310242021403f80990056000407980f9249e00e40b4402b800200ac08f8031028a048407980f9249e025406a403181d20002015c11f002e00040798e79001a00ac03a828f000604ec0188349161e2a1c2bd80e70a6e01440ab81491062365c3308455102210542484031802e002400080e9004e03cc73c8075069208dc5c4832702a20de40448031005100ae000811f000604ec006802b005f0cc40044027802e01d40288026805700241978a83151205bc53e4029802e000c03a8ecf1b1a01ac6dc804f00a2002c3c48e0c804f019c6984001848e002c000401980ba053a000c009002a006403e83b10001006600b8015003235bc2298e828033005c00a844f08a235d200ac01500120ec40138000802b00646b8400f86c2002608f813900520034004801700b215ec00a800f02ea065443081e08053003c0b5800986920022013c0171b021154754402382ca005a00ac01500120d24007811f02d5007e07780b28033005c8ed8e86802b005c02c8009001e046c1a486d90dca07ec846882f0c2e333c00681e08013005473c8017002a056c08f80c300b2007c00b8023001e062408f872d0006030c02c857b0032093400480f701ea00c404081ed020202bc09e86810d06423406b80cf00c620bc30b80d50db206742f087610ec6009c0904023802e003c0c4811f0e5a000c06180590af60064126800900de008c07080f701ea00c404081ed020204f4340868308fa120484680cf07aa20bc30b80d50db206743b08763008a009e03d81e48047005c08f8015018601640ad801f801a007a00cc00d04fd005609c800d05020642004c11f002e04e406180150032059441680d9001206dc0c39045017500260068139001206c41968190802b00540fe8139003100560618017002a162c006872d004603d40408031021e03840578661027e0194158802d0cae05641ea83430a320454041803e804704e4011800906720642011c017027201e400fc0170af601c200ac00f0272085a009c6e30e85003e0068017023e003c0dc81e302ca20b409681390321003e00b8747023e005424a807500b201e4061824b03fa021400f805b001e03b40918012803f005c00a8059023e04e40da8fe30f9621f401e4015802e04e400a80cd0a7643b44168fcb003e032c0cf401f802e047c09c8015019a14ec876882d1f96206412a80230e8e0384076802900de03ac078820b016e030400f874f07ea0da4087802707aa00ac09180328053042c09c8015019a0954011802700b601041058085005200bc6f9800e8083005c29d90ed10621ef441688190af602dc2cb801f017a0fd42848153001e0a3c3008154805f00a407482468053051405a80a900261c5c26f402782720a0400ac0230e8e047c00180270186092c01784e51fee0f443728029001601bc06d84e7002a07f402681c2802b051400a80b5024a0532017c017004e008c08f81f109b615f40178389028601547f181fd08761f2c07880df10fa0412017c017004e047c0f885350afa008c061805b0232042c07f81c3009a04b40fe87bb104204cc275806107920082013c0171cf215ec0ae9071021603fc01381c5102a1b6408d4027828202ea011c017008e14fc08f813900a6009c011810701f6030c36c857b21da04444168041036d008e0238053004e1d1c08f813904f2032476a806f07a2008a013c04700a61d1c08f8139004e012c1e886e50226002c037805f047a00bc3a185ab0bba031403482790219014e09c811f035e07c40b781c480971d1c08f81390136042c0d781f102561062014c0170272047c3a3806100a600a401383d1035e07c42bd885120e203fc08540478206005c1e58139023e29347918821036a04b40e1403f80fe01bc022403d8196070a011c0c3002e1d1c023812f0af6) (ReplayFast.packedGroup 4 0x2f0272000c0068001001629da000c11f000604e4006834914f229cc00a800514de000403783d114e242344168fcb14ca032c070815901fe007400d400582720034001800914c9000e00680030032008c41680071566009c554800101e2006400a8003000e2acc012810b01fe001473c8ab100da00741e88aaa800f39e400183491561001673c800315620064011882d01de0004554802706922aca001c003003e00040378019001a008c416812d000e01cc076810b1cf2003c1e88113249609fc58b80050391003e0038019003e0004078811f002e0034011882d025a056c3f983491615001e00c80231072200c0088013001e001a00fc019001a008c416812d005a2c0c848876900162c0200cc00d0031006e07880008033047c0ad8cab155a004c00f801915fa00041a4806f162203241e88b05000602fc000806f092a0044078802b00362a0c09d8e768033007c0a3811f155a004c655801900421424285834900522c4200fc11f1956007c000834902c5007e08f8cab0692047c655806f07a22c14070815901fe2ab45888163025a03c4410801e805701440b0885910be3f2c409874f0a0e00aa00bc0b9002d00260048abb002d00b600b840b001100ae09b8016805300241578016804f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28299 : (runProg 6 (evenMask 217) (s28299,get4 s28299 0) p28299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h64 h70 h78 h80 h87 h90 h94 h118 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s28299 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1027,(R Z4839 u8 8),Z1027,Z1027⟩,⟨(R u107 Z1828 107),Z5664,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,(R Z7455 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z179,(R Z3918 u87 87),Z179,Z179⟩,⟨Z1163,Z4942,Z1163,Z1163⟩,⟨Z2028,Z5819,Z2028,Z2028⟩,⟨Z2827,Z7668,Z2827,Z2827⟩⟩,⟨⟨Z463,(R Z4384 u87 87),Z463,Z463⟩,⟨Z1360,Z5039,Z1360,Z1360⟩,⟨(R u43 Z2213 43),(R Z6789 u118 118),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4728,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1584,Z5326,Z1584,Z1584⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7003 u70 70) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z4862 u8 8),Z1076,Z1076⟩,⟨Z1867,Z5716,Z1867,Z1867⟩,⟨Z2663,(R Z7488 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z200 1),(R Z4038 u8 8),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1223,(R Z4968 u87 87),Z1223,Z1223⟩,⟨Z2057,(R Z6042 u70 70),Z2057,Z2057⟩,⟨Z2853,(R Z7732 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z542 107),Z4518,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 (R u26 Z1415 26) 28),Z5207,(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u107 Z2236 107),(R (R Z6852 u94 94) u118 118),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3102 u92 92)⟩,⟨⟨Z906,(R Z4768 u8 8),Z906,Z906⟩,⟨(R Z1619 u87 87),Z5390,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R Z2482 u110 110),(R (R (R Z7033 u64 64) u70 70) u118 118),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,(R Z4880 u8 8),Z1103,Z1103⟩,⟨(R u109 Z1924 109),Z5760,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),(R Z7569 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z315,Z4106,Z315,Z315⟩,⟨(R Z1250 u87 87),Z5003,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2086,Z6332,Z2086,Z2086⟩,⟨Z2886,(R (R Z7791 u94 94) u118 118),Z2886,Z2886⟩⟩,⟨⟨Z618,Z4577,Z618,Z618⟩,⟨Z1466,Z5257,Z1466,Z1466⟩,⟨(R u43 Z2252 43),(R (R Z6892 u70 70) u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u126 (R (R (R Z3208 u94 94) u110 110) u118 118) 126)⟩,⟨⟨Z982,(R Z4787 u8 8),Z982,Z982⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5521 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),(R Z7162 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3460⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨(R (R (R Z1145 u70 70) u94 94) u118 118),(R Z4902 u8 8),(R (R (R Z1145 u70 70) u94 94) u118 118),(R (R (R Z1145 u70 70) u94 94) u118 118)⟩,⟨(R (R Z1991 u70 70) u110 110),Z5779,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2787,(R Z7631 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z386,Z4232,Z386,Z386⟩,⟨(R u28 (R u26 Z1310 26) 28),Z5021,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6626 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2978 126),(R Z7822 u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4640,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u26 Z1520 26),Z5281,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2311 45),(R Z6959 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3258⟩,⟨⟨(R u28 Z1000 28),(R Z4807 u8 8),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1770,(R Z5556 u87 87),Z1770,Z1770⟩,⟨(R u113 Z2556 113),(R Z7407 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1036 u92 92),(R Z4845 u8 8),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1841,Z5669,Z1841,Z1841⟩,⟨Z2645,(R Z7459 u94 94),Z2645,Z2645⟩⟩,⟨⟨Z184,(R (R Z3996 u8 8) u87 87),Z184,Z184⟩,⟨Z1167,Z4951,Z1167,Z1167⟩,⟨Z2038,Z5842,Z2038,Z2038⟩,⟨(R Z2836 u87 87),Z7675,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z489,(R Z4400 u87 87),Z489,Z489⟩,⟨Z1397,Z5044,Z1397,Z1397⟩,⟨(R u43 Z2223 43),(R Z6802 u118 118),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u80 Z820 80),(R (R Z4737 u8 8) u87 87),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1588,(R Z5337 u87 87),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7007 u70 70) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1090 u87 87),(R Z4867 u8 8),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1878,Z5722,Z1878,Z1878⟩,⟨Z2668,(R Z7532 u94 94),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z233 65),Z4056,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1238,(R Z4972 u87 87),Z1238,Z1238⟩,⟨Z2066,(R (R Z6066 u70 70) u94 94),Z2066,Z2066⟩,⟨(R Z2864 u64 64),(R Z7776 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4536,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u28 Z1420 28),(R Z5223 u87 87),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u107 Z2240 107),Z6857,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z931 u90 90),(R Z4773 u8 8),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1624 u87 87),Z5451,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2505 49),Z7092,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1107,(R Z4885 u8 8),Z1107,Z1107⟩,⟨(R u109 Z1936 109),Z5764,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2719 113),(R Z7599 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z322 u8 8),Z4190,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u26 Z1255 26),Z5007,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2091,(R Z6458 u94 94),Z2091,Z2091⟩,⟨(R Z2890 u118 118),(R (R Z7796 u64 64) u94 94),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4588,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1489,Z5264,Z1489,Z1489⟩,⟨(R u107 Z2272 107),(R (R Z6913 u70 70) u118 118),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z988 u87 87),(R Z4791 u8 8),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1731,(R Z5537 u87 87),Z1731,Z1731⟩,⟨(R u49 Z2524 49),Z7227,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3465⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3863,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1150,Z4927,Z1150,Z1150⟩,⟨Z1996,Z5785,Z1996,Z1996⟩,⟨Z2796,(R Z7653 u94 94),Z2796,Z2796⟩⟩,⟨⟨(R u80 Z396 80),Z4252,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u26 Z1314 26),Z5025,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2176,(R Z6672 u64 64),Z2176,Z2176⟩,⟨(R u126 Z2989 126),(R Z7833 u118 118),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u80 Z756 80),Z4660,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1572,Z5304,Z1572,Z1572⟩,⟨(R u109 Z2321 109),(R (R Z6967 u70 70) u118 118),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u28 Z1004 28),(R (R Z4814 u8 8) u87 87),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1775,(R Z5562 u87 87),Z1775,Z1775⟩,⟨(R u49 Z2579 49),Z7415,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1040 u92 92),(R Z4853 u8 8),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1853,Z5679,Z1853,Z1853⟩,⟨Z2651,Z7468,Z2651,Z2651⟩⟩,⟨⟨Z188,(R Z4012 u8 8),Z188,Z188⟩,⟨Z1203,Z4956,Z1203,Z1203⟩,⟨Z2047,Z5856,Z2047,Z2047⟩,⟨Z2840,(R Z7682 u118 118),Z2840,Z2840⟩⟩,⟨⟨Z500,(R Z4420 u87 87),Z500,Z500⟩,⟨Z1404,Z5050,Z1404,Z1404⟩,⟨(R u107 Z2227 107),(R Z6820 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u28 Z3067 28)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4742 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1592,Z5375,Z1592,Z1592⟩,⟨(R Z2456 u64 64),(R Z7016 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,(R Z4871 u8 8),Z1095,Z1095⟩,⟨Z1885,Z5746,Z1885,Z1885⟩,⟨Z2672,(R Z7536 u94 94),Z2672,Z2672⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4083,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1242,(R Z4976 u87 87),Z1242,Z1242⟩,⟨Z2078,(R (R Z6086 u70 70) u118 118),Z2078,Z2078⟩,⟨Z2872,(R (R Z7781 u64 64) u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u28 Z579 28),Z4560,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u28 (R u26 Z1425 26) 28),(R Z5227 u87 87),(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u43 Z2244 43),Z6869,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z941,(R Z4777 u8 8),Z941,Z941⟩,⟨(R u28 Z1636 28),Z5467,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u113 Z2509 113),Z7125,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,(R Z4890 u8 8),Z1111,Z1111⟩,⟨Z1956,Z5769,Z1956,Z1956⟩,⟨(R Z2731 u118 118),(R Z7608 u118 118),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z335,Z4206,Z335,Z335⟩,⟨Z1299,Z5012,Z1299,Z1299⟩,⟨Z2096,(R Z6478 u118 118),Z2096,Z2096⟩,⟨(R u113 Z2921 113),(R Z7804 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4604,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1507,Z5270,Z1507,Z1507⟩,⟨(R u107 Z2277 107),(R (R Z6937 u70 70) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3237⟩,⟨⟨Z992,(R Z4795 u8 8),Z992,Z992⟩,⟨Z1745,(R Z5543 u87 87),Z1745,Z1745⟩,⟨(R u49 Z2528 49),(R Z7247 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3491⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3880,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1154,Z4931,Z1154,Z1154⟩,⟨Z2017,Z5792,Z2017,Z2017⟩,⟨Z2804,(R Z7657 u94 94),Z2804,Z2804⟩⟩,⟨⟨(R Z402 u70 70),Z4294,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u28 (R u26 Z1319 26) 28),Z5030,(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨Z2180,(R Z6724 u70 70),Z2180,Z2180⟩,⟨(R u43 Z3009 43),(R (R Z7839 u64 64) u118 118),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4680,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1576,Z5316,Z1576,Z1576⟩,⟨(R u109 Z2325 109),(R Z6976 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3295⟩,⟨⟨Z1008,(R (R Z4818 u8 8) u87 87),Z1008,Z1008⟩,⟨Z1781,(R Z5571 u87 87),Z1781,Z1781⟩,⟨(R u113 Z2604 113),Z7429,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1057,(R Z4858 u8 8),Z1057,Z1057⟩,⟨Z1862,Z5711,Z1862,Z1862⟩,⟨Z2659,(R Z7479 u118 118),Z2659,Z2659⟩⟩,⟨⟨Z192,(R Z4026 u8 8),Z192,Z192⟩,⟨Z1210,Z4960,Z1210,Z1210⟩,⟨Z2051,Z5984,Z2051,Z2051⟩,⟨Z2846,(R Z7698 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z519 43),Z4496,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1410 u92 92),Z5193,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2232 107),Z6833,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3090⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4746 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1610,Z5379,Z1610,Z1610⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7023 u70 70) u118 118),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1099,(R Z4876 u8 8),Z1099,Z1099⟩,⟨Z1889,Z5755,Z1889,Z1889⟩,⟨Z2676,Z7552,Z2676,Z2676⟩⟩,⟨⟨(R Z272 u14 14),Z4092,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1246,Z4996,Z1246,Z1246⟩,⟨Z2082,Z6160,Z2082,Z2082⟩,⟨Z2876,(R (R Z7786 u64 64) u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u80 Z602 80),Z4570,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u28 (R u26 Z1429 26) 28),Z5247,(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u43 Z2248 43),(R Z6873 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u109 Z3151 109)⟩,⟨⟨Z960,(R Z4781 u8 8),Z960,Z960⟩,⟨(R u80 Z1661 80),Z5472,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2514 113),Z7146,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1115,(R Z4895 u8 8),Z1115,Z1115⟩,⟨Z1964,Z5774,Z1964,Z1964⟩,⟨Z2757,(R Z7619 u118 118),Z2757,Z2757⟩⟩,⟨⟨(R Z351 u87 87),Z4216,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1305 u90 90),Z5016,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2101,(R (R Z6598 u64 64) u94 94),Z2101,Z2101⟩,⟨Z2946,Z7809,Z2946,Z2946⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z4624,(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨(R Z1514 u94 94),Z5274,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2300 45),(R Z6941 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3244⟩,⟨⟨Z996,(R Z4803 u8 8),Z996,Z996⟩,⟨Z1755,(R Z5548 u87 87),Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z7399,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3500⟩⟩,⟨⟨⟨Z175,Z3884,Z175,Z175⟩,⟨Z1158,Z4936,Z1158,Z1158⟩,⟨Z2022,Z5807,Z2022,Z2022⟩,⟨Z2816,Z7662,Z2816,Z2816⟩⟩,⟨⟨(R u65 Z443 65),Z4330,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u28 (R u26 Z1323 26) 28),Z5035,(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R Z2202 u110 110),Z6758,(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3021⟩,⟨⟨(R u80 Z809 80),Z4700,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1580,Z5321,Z1580,Z1580⟩,⟨(R u45 Z2330 45),(R (R Z6981 u64 64) u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u126 Z3301 126)⟩,⟨⟨Z1019,(R (R Z4822 u8 8) u87 87),Z1019,Z1019⟩,⟨(R u107 Z1815 107),(R Z5580 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),Z7442,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1028,(R Z4840 u8 8),Z1028,Z1028⟩,⟨(R u107 Z1830 107),Z5665,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2633,(R Z7456 u94 94),Z2633,Z2633⟩⟩,⟨⟨Z180,(R Z3974 u8 8),Z180,Z180⟩,⟨Z1164,Z4947,Z1164,Z1164⟩,⟨Z2029,Z5828,Z2029,Z2029⟩,⟨Z2830,(R Z7669 u118 118),Z2830,Z2830⟩⟩,⟨⟨(R u26 Z475 26),(R Z4388 u87 87),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u28 Z1362 28),Z5041,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u43 Z2214 43),Z6790,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4734 u8 8),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1585,(R Z5332 u87 87),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7004 u70 70) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R Z4863 u8 8),Z1077,Z1077⟩,⟨Z1875,Z5719,Z1875,Z1875⟩,⟨Z2664,(R Z7492 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z206 1),(R Z4040 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1224 u8 8),(R Z4969 u87 87),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2060,(R Z6044 u70 70),Z2060,Z2060⟩,⟨Z2856,(R Z7769 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z545 107),Z4520,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u28 (R u26 Z1416 26) 28),Z5212,(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u107 Z2237 107),(R Z6853 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3103 u92 92)⟩,⟨⟨Z921,(R Z4769 u8 8),Z921,Z921⟩,⟨Z1621,Z5409,Z1621,Z1621⟩,⟨(R u49 Z2490 49),(R (R Z7035 u64 64) u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1104,(R Z4882 u8 8),Z1104,Z1104⟩,⟨(R u109 Z1925 109),Z5761,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2688 49),(R Z7574 u118 118),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z317,Z4108,Z317,Z317⟩,⟨(R Z1251 u87 87),Z5004,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2087,(R Z6334 u118 118),Z2087,Z2087⟩,⟨(R Z2887 u118 118),(R (R Z7792 u94 94) u118 118),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R u45 Z631 45),Z4578,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1471,Z5258,Z1471,Z1471⟩,⟨(R u107 Z2269 107),(R (R Z6897 u70 70) u118 118),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u126 (R (R (R Z3209 u94 94) u110 110) u118 118) 126)⟩,⟨⟨(R Z983 u87 87),(R Z4788 u8 8),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5522 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),(R Z7193 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3462⟩⟩,⟨⟨⟨Z150,Z3855,Z150,Z150⟩,⟨(R (R (R Z1146 u70 70) u94 94) u118 118),Z4922,(R (R (R Z1146 u70 70) u94 94) u118 118),(R (R (R Z1146 u70 70) u94 94) u118 118)⟩,⟨(R (R (R Z1993 u70 70) u110 110) u118 118),Z5780,(R (R (R Z1993 u70 70) u110 110) u118 118),(R (R (R Z1993 u70 70) u110 110) u118 118)⟩,⟨Z2790,(R Z7634 u94 94),Z2790,Z2790⟩⟩,⟨⟨(R u80 Z387 80),Z4236,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u28 (R u26 Z1311 26) 28),Z5022,(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6630,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z2983 126),(R Z7826 u64 64),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z749 u16 16),Z4648,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1521,Z5282,Z1521,Z1521⟩,⟨(R u45 Z2312 45),(R (R Z6962 u70 70) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3260⟩,⟨⟨Z1001,(R Z4808 u8 8),Z1001,Z1001⟩,⟨Z1771,(R Z5558 u87 87),Z1771,Z1771⟩,⟨(R u113 Z2557 113),Z7408,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1037 u92 92),(R Z4846 u8 8),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1844,Z5671,Z1844,Z1844⟩,⟨Z2647,(R (R Z7460 u64 64) u94 94),Z2647,Z2647⟩⟩,⟨⟨Z185,(R Z4004 u8 8),Z185,Z185⟩,⟨Z1168,(R Z4952 u87 87),Z1168,Z1168⟩,⟨Z2043,Z5843,Z2043,Z2043⟩,⟨(R Z2837 u87 87),(R Z7677 u64 64),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4404 u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1398,Z5046,Z1398,Z1398⟩,⟨(R u43 Z2224 43),Z6803,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u80 Z822 80),(R Z4739 u8 8),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1589,Z5353,Z1589,Z1589⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1091 u87 87),(R Z4868 u8 8),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1879,Z5738,Z1879,Z1879⟩,⟨Z2669,(R Z7533 u94 94),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z237 65),(R Z4068 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1239,(R Z4973 u87 87),Z1239,Z1239⟩,⟨(R Z2072 u8 8),(R (R Z6068 u70 70) u94 94),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2865 u64 64),(R Z7777 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4544,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u28 Z1421 28),(R Z5224 u87 87),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u107 Z2241 107),Z6858,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u45 Z3124 45)⟩,⟨⟨Z932,(R Z4774 u8 8),Z932,Z932⟩,⟨Z1625,Z5464,Z1625,Z1625⟩,⟨(R u113 Z2506 113),Z7104,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1108,(R Z4886 u8 8),Z1108,Z1108⟩,⟨Z1939,Z5765,Z1939,Z1939⟩,⟨(R u113 Z2720 113),(R Z7600 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z323 u8 8),Z4192,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1292,Z5008,Z1292,Z1292⟩,⟨Z2092,(R Z6460 u94 94),Z2092,Z2092⟩,⟨(R Z2892 u118 118),Z7797,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4592,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1490,Z5267,Z1490,Z1490⟩,⟨(R u107 Z2273 107),(R Z6932 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z989,(R Z4792 u8 8),Z989,Z989⟩,⟨Z1742,(R Z5538 u87 87),Z1742,Z1742⟩,⟨(R u49 Z2525 49),(R Z7229 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3467⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3866,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1151,Z4928,Z1151,Z1151⟩,⟨Z2006,Z5787,Z2006,Z2006⟩,⟨Z2797,(R Z7654 u94 94),Z2797,Z2797⟩⟩,⟨⟨(R u80 Z397 80),Z4276,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u26 Z1315 26),Z5026,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2177,(R Z6708 u64 64),Z2177,Z2177⟩,⟨(R Z2996 u90 90),Z7834,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u80 Z758 80),Z4664,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1573,Z5306,Z1573,Z1573⟩,⟨(R u109 Z2322 109),(R (R Z6970 u64 64) u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u126 Z3292 126)⟩,⟨⟨Z1005,(R (R Z4815 u8 8) u87 87),Z1005,Z1005⟩,⟨Z1778,(R Z5563 u87 87),Z1778,Z1778⟩,⟨(R u49 Z2588 49),(R Z7419 u118 118),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3658,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1041 u92 92),(R Z4854 u8 8),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1856,Z5708,Z1856,Z1856⟩,⟨Z2652,Z7474,Z2652,Z2652⟩⟩,⟨⟨Z189,(R Z4016 u8 8),Z189,Z189⟩,⟨Z1205,Z4957,Z1205,Z1205⟩,⟨Z2048,Z5859,Z2048,Z2048⟩,⟨Z2841,(R Z7683 u118 118),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z503 78),Z4476,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1407 u92 92),Z5051,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2228 107),Z6822,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4743 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1599,Z5376,Z1599,Z1599⟩,⟨(R Z2457 u16 16),(R (R Z7018 u70 70) u118 118),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3761,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1096,(R Z4872 u8 8),Z1096,Z1096⟩,⟨Z1886,Z5749,Z1886,Z1886⟩,⟨Z2673,(R (R Z7538 u64 64) u94 94),Z2673,Z2673⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4084,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1243,(R Z4978 u87 87),Z1243,Z1243⟩,⟨Z2079,(R (R Z6088 u70 70) u118 118),Z2079,Z2079⟩,⟨Z2873,(R Z7782 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R Z587 u16 16),Z4564,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u28 (R u26 Z1426 26) 28),(R Z5230 u87 87),(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u43 Z2245 43),(R Z6870 u118 118),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z957,(R Z4778 u8 8),Z957,Z957⟩,⟨(R (R Z1649 u16 16) u64 64),Z5468,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z7141 u94 94) u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1112,(R Z4891 u8 8),Z1112,Z1112⟩,⟨Z1959,Z5770,Z1959,Z1959⟩,⟨Z2750,Z7609,Z2750,Z2750⟩⟩,⟨⟨(R Z347 u87 87),Z4208,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1301 u90 90),Z5013,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2097,(R Z6492 u64 64),Z2097,Z2097⟩,⟨(R u113 Z2928 113),Z7805,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4608,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1509,Z5271,Z1509,Z1509⟩,⟨(R u107 Z2278 107),(R Z6938 u70 70),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3239⟩,⟨⟨Z993,(R Z4796 u8 8),Z993,Z993⟩,⟨Z1748,(R Z5545 u87 87),Z1748,Z1748⟩,⟨(R u49 Z2529 49),(R (R Z7261 u94 94) u118 118),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3495⟩⟩,⟨⟨⟨Z172,Z3881,Z172,Z172⟩,⟨Z1155,Z4932,Z1155,Z1155⟩,⟨Z2018,Z5793,Z2018,Z2018⟩,⟨Z2807,(R Z7658 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u1 Z423 1),Z4296,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u28 (R u26 Z1320 26) 28),Z5031,(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨Z2195,(R Z6725 u70 70),Z2195,Z2195⟩,⟨(R u43 Z3011 43),(R Z7841 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z4684,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1577,Z5317,Z1577,Z1577⟩,⟨(R u109 Z2326 109),(R Z6977 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3296⟩,⟨⟨(R u28 Z1009 28),(R (R Z4819 u8 8) u87 87),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1782,(R Z5573 u87 87),Z1782,Z1782⟩,⟨(R u113 Z2605 113),(R Z7430 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1063,(R Z4859 u8 8),Z1063,Z1063⟩,⟨Z1863,Z5712,Z1863,Z1863⟩,⟨Z2660,Z7480,Z2660,Z2660⟩⟩,⟨⟨Z193,(R Z4028 u8 8),Z193,Z193⟩,⟨Z1216,Z4961,Z1216,Z1216⟩,⟨Z2052,Z6006,Z2052,Z2052⟩,⟨Z2847,(R (R Z7701 u94 94) u118 118),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z525 43),Z4504,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1411 u92 92),(R Z5194 u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2233 107),(R Z6849 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3099⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4747 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1611,Z5381,Z1611,Z1611⟩,⟨(R u80 Z2479 80),(R (R Z7026 u64 64) u70 70),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1100,(R Z4877 u8 8),Z1100,Z1100⟩,⟨Z1890,Z5756,Z1890,Z1890⟩,⟨Z2677,Z7554,Z2677,Z2677⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4096,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1247,Z4998,Z1247,Z1247⟩,⟨Z2083,Z6296,Z2083,Z2083⟩,⟨Z2883,(R (R Z7787 u94 94) u118 118),Z2883,Z2883⟩⟩,⟨⟨(R u80 Z604 80),Z4572,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u28 Z1430 28),Z5248,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u43 Z2249 43),(R Z6874 u118 118),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u126 Z3185 126)⟩,⟨⟨Z970,(R Z4783 u8 8),Z970,Z970⟩,⟨(R u80 Z1671 80),Z5473,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2515 113),Z7149,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1122,(R Z4897 u8 8),Z1122,Z1122⟩,⟨Z1967,Z5775,Z1967,Z1967⟩,⟨(R Z2758 u62 62),Z7620,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R Z352 u87 87),Z4220,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1306,Z5017,Z1306,Z1306⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6600 u64 64) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u26 Z2962 26),(R Z7812 u118 118),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z724,Z4628,Z724,Z724⟩,⟨(R Z1515 u94 94),Z5276,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2301 45),(R (R Z6942 u70 70) u118 118),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3246⟩,⟨⟨(R u28 Z997 28),(R Z4804 u8 8),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1756,(R Z5550 u87 87),Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R Z7402 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3501⟩⟩,⟨⟨⟨Z176,Z3885,Z176,Z176⟩,⟨Z1159,Z4937,Z1159,Z1159⟩,⟨Z2023,Z5810,Z2023,Z2023⟩,⟨Z2818,(R Z7663 u118 118),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z449 65),Z4331,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1324 26),Z5036,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2203 u110 110),(R Z6784 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u80 Z811 80),Z4708,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1581,Z5322,Z1581,Z1581⟩,⟨(R u45 Z2331 45),(R (R Z6983 u70 70) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u126 Z3302 126)⟩,⟨⟨Z1021,(R (R Z4823 u8 8) u87 87),Z1021,Z1021⟩,⟨(R u107 Z1818 107),(R Z5585 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),(R Z7443 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1031,(R Z4843 u8 8),Z1031,Z1031⟩,⟨Z1833,Z5666,Z1833,Z1833⟩,⟨Z2639,(R (R Z7457 u94 94) u118 118),Z2639,Z2639⟩⟩,⟨⟨Z181,(R Z3976 u8 8),Z181,Z181⟩,⟨Z1165,Z4948,Z1165,Z1165⟩,⟨Z2032,Z5831,Z2032,Z2032⟩,⟨Z2834,Z7673,Z2834,Z2834⟩⟩,⟨⟨(R u26 Z479 26),(R Z4392 u87 87),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u28 Z1365 28),Z5042,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u43 Z2221 43),(R Z6797 u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z4735 u8 8),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1586,(R Z5333 u87 87),Z1586,Z1586⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7005 u70 70) u94 94) u118 118),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3307⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨Z1078,(R Z4864 u8 8),Z1078,Z1078⟩,⟨Z1876,Z5720,Z1876,Z1876⟩,⟨Z2665,Z7507,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z231 65),(R Z4046 u8 8),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1226 u8 8),(R Z4970 u87 87),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2061,(R Z6054 u70 70),Z2061,Z2061⟩,⟨Z2859,(R (R Z7772 u94 94) u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z547 107),Z4524,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 (R u26 Z1417 26) 28),Z5213,(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u107 Z2238 107),(R (R Z6855 u64 64) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3104 u92 92)⟩,⟨⟨Z922,(R (R Z4770 u8 8) u87 87),Z922,Z922⟩,⟨(R Z1622 u87 87),(R Z5421 u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2491 49),(R Z7073 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3359⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3794,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1105,(R Z4883 u8 8),Z1105,Z1105⟩,⟨(R u109 Z1930 109),Z5762,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),(R Z7579 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z318,Z4112,Z318,Z318⟩,⟨(R Z1252 u87 87),Z5005,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2088,(R Z6336 u118 118),Z2088,Z2088⟩,⟨(R Z2888 u118 118),(R (R (R Z7793 u64 64) u94 94) u118 118),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R u45 Z633 45),Z4579,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1487,Z5259,Z1487,Z1487⟩,⟨(R u107 Z2270 107),(R Z6905 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u118 118) 126)⟩,⟨⟨(R Z984 u87 87),(R Z4789 u8 8),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5532 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,Z7200,Z2522,Z2522⟩,Z3463⟩⟩,⟨⟨⟨Z156,Z3860,Z156,Z156⟩,⟨(R (R (R Z1147 u70 70) u94 94) u118 118),(R Z4923 u87 87),(R (R (R Z1147 u70 70) u94 94) u118 118),(R (R (R Z1147 u70 70) u94 94) u118 118)⟩,⟨(R (R (R Z1994 u70 70) u110 110) u118 118),Z5782,(R (R (R Z1994 u70 70) u110 110) u118 118),(R (R (R Z1994 u70 70) u110 110) u118 118)⟩,⟨Z2793,Z7640,Z2793,Z2793⟩⟩,⟨⟨(R u80 Z388 80),Z4240,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u26 Z1312 26),Z5023,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2155,(R Z6638 u118 118),Z2155,Z2155⟩,⟨(R u126 Z2984 126),(R (R Z7829 u64 64) u118 118),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z750,Z4652,Z750,Z750⟩,⟨(R u26 Z1524 26),Z5284,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2319 109),(R Z6965 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3261⟩,⟨⟨Z1002,(R Z4810 u8 8),Z1002,Z1002⟩,⟨Z1772,(R Z5559 u87 87),Z1772,Z1772⟩,⟨(R u113 Z2558 113),Z7411,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,(R Z4849 u8 8),Z1038,Z1038⟩,⟨Z1849,Z5672,Z1849,Z1849⟩,⟨Z2648,Z7462,Z2648,Z2648⟩⟩,⟨⟨Z186,(R Z4008 u8 8),Z186,Z186⟩,⟨Z1172,Z4954,Z1172,Z1172⟩,⟨Z2044,Z5846,Z2044,Z2044⟩,⟨(R Z2838 u87 87),(R Z7678 u118 118),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4408 u87 87),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1399,Z5047,Z1399,Z1399⟩,⟨(R u43 Z2225 43),Z6811,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3047⟩,⟨⟨(R u80 Z828 80),(R Z4740 u8 8),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1590,Z5363,Z1590,Z1590⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7010 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1093,(R Z4869 u8 8),Z1093,Z1093⟩,⟨Z1882,Z5739,Z1882,Z1882⟩,⟨Z2670,(R Z7534 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z239 65),Z4081,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1240,(R Z4974 u87 87),Z1240,Z1240⟩,⟨Z2076,(R Z6074 u70 70),Z2076,Z2076⟩,⟨(R Z2866 u64 64),(R (R Z7778 u94 94) u118 118),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4554,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u28 Z1423 28),(R Z5225 u87 87),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨Z2242,Z6863,Z2242,Z2242⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R Z933 u90 90),(R Z4775 u8 8),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u28 Z1626 28),Z5465,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u113 Z2507 113),(R Z7109 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3810,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1109,(R Z4888 u8 8),Z1109,Z1109⟩,⟨Z1943,Z5767,Z1943,Z1943⟩,⟨(R u113 Z2725 113),(R (R Z7601 u94 94) u118 118),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z330,Z4196,Z330,Z330⟩,⟨Z1293,Z5009,Z1293,Z1293⟩,⟨Z2093,Z6462,Z2093,Z2093⟩,⟨Z2893,Z7798,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4596,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1503,Z5268,Z1503,Z1503⟩,⟨(R u107 Z2274 107),(R Z6933 u70 70),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3235 u64 64)⟩,⟨⟨Z990,(R Z4793 u8 8),Z990,Z990⟩,⟨Z1743,(R Z5541 u87 87),Z1743,Z1743⟩,⟨(R u49 Z2526 49),(R Z7234 u118 118),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3488⟩⟩,⟨⟨⟨Z165,Z3868,Z165,Z165⟩,⟨Z1152,Z4929,Z1152,Z1152⟩,⟨Z2012,Z5789,Z2012,Z2012⟩,⟨Z2801,(R Z7655 u94 94),Z2801,Z2801⟩⟩,⟨⟨Z398,Z4280,Z398,Z398⟩,⟨(R u26 Z1316 26),Z5028,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2178,(R Z6716 u70 70),Z2178,Z2178⟩,⟨Z2999,(R Z7836 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z764,Z4672,Z764,Z764⟩,⟨Z1574,Z5309,Z1574,Z1574⟩,⟨(R u109 Z2323 109),(R (R Z6973 u70 70) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u28 Z1006 28),(R (R Z4816 u8 8) u87 87),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1779,(R Z5566 u87 87),Z1779,Z1779⟩,⟨(R u113 Z2602 113),(R Z7422 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3660,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,(R Z4855 u8 8),Z1042,Z1042⟩,⟨Z1858,Z5709,Z1858,Z1858⟩,⟨Z2653,(R Z7475 u118 118),Z2653,Z2653⟩⟩,⟨⟨Z190,(R Z4020 u8 8),Z190,Z190⟩,⟨Z1206,Z4958,Z1206,Z1206⟩,⟨Z2049,Z5867,Z2049,Z2049⟩,⟨Z2843,(R (R Z7684 u64 64) u118 118),Z2843,Z2843⟩⟩,⟨⟨(R Z509 u90 90),Z4484,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1408 u92 92),Z5053,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2229 107),Z6823,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3079⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4744 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1602,Z5377,Z1602,Z1602⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7021 u64 64) u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1097,(R Z4873 u8 8),Z1097,Z1097⟩,⟨Z1887,Z5753,Z1887,Z1887⟩,⟨Z2674,Z7539,Z2674,Z2674⟩⟩,⟨⟨(R Z270 u8 8),Z4088,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1244,Z4992,Z1244,Z1244⟩,⟨Z2080,(R Z6090 u70 70),Z2080,Z2080⟩,⟨Z2874,(R (R Z7783 u94 94) u118 118),Z2874,Z2874⟩⟩,⟨⟨(R u80 Z592 80),Z4566,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u28 (R u26 Z1427 26) 28),(R Z5232 u87 87),(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u43 Z2246 43),Z6871,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3147 109)⟩,⟨⟨Z958,(R Z4779 u8 8),Z958,Z958⟩,⟨(R u80 Z1659 80),Z5469,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2512 113),(R Z7142 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1113,(R Z4893 u8 8),Z1113,Z1113⟩,⟨Z1962,Z5771,Z1962,Z1962⟩,⟨(R Z2755 u62 62),Z7612,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z349 u87 87),Z4212,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1302 u90 90),Z5014,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2099,(R (R Z6586 u94 94) u118 118),Z2099,Z2099⟩,⟨(R u113 Z2937 113),(R Z7807 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z664 109),Z4612,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1510,Z5272,Z1510,Z1510⟩,⟨Z2294,(R Z6939 u70 70),Z2294,Z2294⟩,Z3241⟩,⟨⟨(R u28 Z994 28),(R Z4798 u8 8),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1749,(R Z5546 u87 87),Z1749,Z1749⟩,⟨(R u49 Z2530 49),(R Z7263 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3496⟩⟩,⟨⟨⟨Z173,Z3882,Z173,Z173⟩,⟨Z1156,Z4933,Z1156,Z1156⟩,⟨Z2020,Z5797,Z2020,Z2020⟩,⟨Z2810,(R (R Z7659 u64 64) u94 94),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z434 65),Z4312,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 (R u26 Z1321 26) 28),Z5032,(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨Z2197,(R Z6739 u94 94),Z2197,Z2197⟩,⟨(R u43 Z3016 43),(R Z7843 u118 118),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4692,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1578,Z5318,Z1578,Z1578⟩,⟨(R u109 Z2327 109),(R (R Z6978 u70 70) u118 118),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3297⟩,⟨⟨Z1016,(R (R Z4820 u8 8) u87 87),Z1016,Z1016⟩,⟨Z1784,(R Z5576 u87 87),Z1784,Z1784⟩,⟨(R u113 Z2612 113),(R Z7433 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3688,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1065,(R Z4860 u8 8),Z1065,Z1065⟩,⟨Z1864,Z5713,Z1864,Z1864⟩,⟨Z2661,(R Z7484 u118 118),Z2661,Z2661⟩⟩,⟨⟨Z194,(R Z4032 u8 8),Z194,Z194⟩,⟨Z1219,Z4963,Z1219,Z1219⟩,⟨Z2054,Z6008,Z2054,Z2054⟩,⟨Z2850,(R Z7703 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u43 Z530 43),Z4512,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1412,Z5202,Z1412,Z1412⟩,⟨(R u107 Z2234 107),(R Z6850 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3100 u92 92)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4748 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1614,Z5382,Z1614,Z1614⟩,⟨(R u80 Z2480 80),(R (R Z7027 u70 70) u118 118),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1101,(R Z4878 u8 8),Z1101,Z1101⟩,⟨(R u45 Z1892 45),Z5757,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2679,(R Z7557 u118 118),Z2679,Z2679⟩⟩,⟨⟨Z300,Z4100,Z300,Z300⟩,⟨(R Z1248 u87 87),Z4999,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2084,Z6304,Z2084,Z2084⟩,⟨Z2884,(R Z7788 u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u80 Z609 80),Z4574,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u28 Z1432 28),Z5249,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u43 Z2250 43),Z6875,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u126 (R (R Z3205 u110 110) u118 118) 126)⟩,⟨⟨Z971,(R Z4784 u8 8),Z971,Z971⟩,⟨(R (R Z1673 u92 92) u94 94),Z5484,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u113 Z2516 113),Z7152,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z4898 u8 8),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1970,Z5776,Z1970,Z1970⟩,⟨(R Z2759 u62 62),(R Z7623 u118 118),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u80 Z384 80),Z4224,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u28 (R u26 Z1308 26) 28),Z5018,(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6606,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 Z2973 126),Z7818,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z746 u16 16),Z4632,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1516 u94 94),Z5277,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2309 45),(R (R Z6945 u64 64) u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3250⟩,⟨⟨(R u28 Z998 28),(R Z4805 u8 8),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1768,(R Z5551 u87 87),Z1768,Z1768⟩,⟨(R u113 Z2551 113),Z7405,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3505⟩⟩,⟨⟨⟨Z177,Z3886,Z177,Z177⟩,⟨Z1160,(R Z4938 u87 87),Z1160,Z1160⟩,⟨Z2025,Z5811,Z2025,Z2025⟩,⟨Z2819,Z7664,Z2819,Z2819⟩⟩,⟨⟨Z455,Z4332,Z455,Z455⟩,⟨(R u26 Z1325 26),Z5037,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R Z2204 u110 110),Z6786,(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z4712,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1582,Z5323,Z1582,Z1582⟩,⟨(R u45 Z2334 45),(R (R Z7001 u70 70) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u126 Z3303 126)⟩,⟨⟨Z1022,(R (R Z4825 u8 8) u87 87),Z1022,Z1022⟩,⟨(R u107 Z1819 107),Z5653,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),(R Z7453 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1034,(R Z4844 u8 8),Z1034,Z1034⟩,⟨Z1837,Z5668,Z1837,Z1837⟩,⟨Z2640,(R Z7458 u94 94),Z2640,Z2640⟩⟩,⟨⟨Z182,(R Z3984 u8 8),Z182,Z182⟩,⟨Z1166,Z4949,Z1166,Z1166⟩,⟨Z2035,Z5839,Z2035,Z2035⟩,⟨(R Z2835 u87 87),(R Z7674 u118 118),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4396 u87 87),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u28 Z1367 28),Z5043,(R u28 Z1367 28),(R u28 Z1367 28)⟩,⟨(R u43 Z2222 43),Z6800,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4736 u8 8),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1587,(R Z5336 u87 87),Z1587,Z1587⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7006 u70 70) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1089 u87 87),(R Z4865 u8 8),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1877,Z5721,Z1877,Z1877⟩,⟨Z2666,Z7509,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z232 65),(R Z4048 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1227 u8 8),(R Z4971 u87 87),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2063,(R Z6056 u70 70),Z2063,Z2063⟩,⟨(R Z2861 u64 64),(R (R Z7775 u64 64) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4528,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 Z1419 28),Z5214,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u107 Z2239 107),Z6856,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3105⟩,⟨⟨(R Z930 u90 90),(R Z4772 u8 8),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1623 u87 87),Z5444,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2495 49),(R Z7078 u118 118),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3372⟩⟩,⟨⟨⟨Z88,Z3795,Z88,Z88⟩,⟨Z1106,(R Z4884 u8 8),Z1106,Z1106⟩,⟨(R u109 Z1931 109),Z5763,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),(R Z7597 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z320,Z4120,Z320,Z320⟩,⟨Z1254,Z5006,Z1254,Z1254⟩,⟨Z2089,Z6356,Z2089,Z2089⟩,⟨(R Z2889 u118 118),(R (R Z7795 u64 64) u94 94),(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨(R u45 Z634 45),Z4580,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1488,Z5263,Z1488,Z1488⟩,⟨(R u107 Z2271 107),(R (R Z6908 u70 70) u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3211⟩,⟨⟨(R Z985 u87 87),(R Z4790 u8 8),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5533 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R Z7201 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3464⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,⟨Z1149,Z4926,Z1149,Z1149⟩,⟨(R (R (R Z1995 u70 70) u110 110) u118 118),Z5783,(R (R (R Z1995 u70 70) u110 110) u118 118),(R (R (R Z1995 u70 70) u110 110) u118 118)⟩,⟨Z2795,(R Z7652 u94 94),Z2795,Z2795⟩⟩,⟨⟨Z389,Z4244,Z389,Z389⟩,⟨(R u26 Z1313 26),Z5024,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2175,(R Z6658 u118 118),Z2175,Z2175⟩,⟨Z2986,(R Z7831 u64 64),Z2986,Z2986⟩⟩,⟨⟨(R u80 Z752 80),Z4656,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u26 Z1530 26),Z5291,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2320 109),(R Z6966 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3263⟩,⟨⟨(R u28 Z1003 28),(R Z4812 u8 8),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1774,(R Z5561 u87 87),Z1774,Z1774⟩,⟨(R u49 Z2576 49),(R Z7414 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1039 u92 92),(R Z4850 u8 8),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1850,Z5677,Z1850,Z1850⟩,⟨Z2650,(R Z7464 u118 118),Z2650,Z2650⟩⟩,⟨⟨Z187,(R Z4010 u8 8),Z187,Z187⟩,⟨Z1201,Z4955,Z1201,Z1201⟩,⟨Z2046,Z5854,Z2046,Z2046⟩,⟨(R Z2839 u87 87),Z7679,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4412 u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1401,Z5048,Z1401,Z1401⟩,⟨(R u107 Z2226 107),Z6812,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3052⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4741 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1591,Z5374,Z1591,Z1591⟩,⟨Z2435,(R (R Z7012 u70 70) u118 118),Z2435,Z2435⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1094 u87 87),(R Z4870 u8 8),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1884,Z5744,Z1884,Z1884⟩,⟨Z2671,(R (R Z7535 u94 94) u118 118),Z2671,Z2671⟩⟩,⟨⟨(R Z244 u70 70),Z4082,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1241,(R Z4975 u87 87),Z1241,Z1241⟩,⟨Z2077,(R Z6078 u70 70),Z2077,Z2077⟩,⟨Z2871,(R Z7779 u94 94),Z2871,Z2871⟩⟩,⟨⟨Z565,Z4556,Z565,Z565⟩,⟨(R u28 (R u26 Z1424 26) 28),(R Z5226 u87 87),(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u43 Z2243 43),(R Z6865 u118 118),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R Z934 u90 90),(R Z4776 u8 8),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u28 Z1630 28),Z5466,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u113 Z2508 113),Z7115,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1110,(R Z4889 u8 8),Z1110,Z1110⟩,⟨Z1955,Z5768,Z1955,Z1955⟩,⟨(R u113 Z2726 113),(R (R Z7604 u64 64) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z333,(R Z4200 u87 87),Z333,Z333⟩,⟨Z1296,Z5011,Z1296,Z1296⟩,⟨Z2094,Z6476,Z2094,Z2094⟩,⟨(R u49 Z2895 49),Z7803,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4600,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1506,Z5269,Z1506,Z1506⟩,⟨(R u107 Z2276 107),(R Z6934 u70 70),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u28 Z991 28),(R Z4794 u8 8),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1744,(R Z5542 u87 87),Z1744,Z1744⟩,⟨(R u49 Z2527 49),(R Z7239 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3489⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3875,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1153,Z4930,Z1153,Z1153⟩,⟨Z2015,Z5791,Z2015,Z2015⟩,⟨Z2802,(R (R Z7656 u94 94) u118 118),Z2802,Z2802⟩⟩,⟨⟨(R u80 Z399 80),Z4284,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u28 (R u26 Z1318 26) 28),Z5029,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨Z2179,(R (R Z6722 u70 70) u94 94),Z2179,Z2179⟩,⟨(R u43 Z3005 43),(R Z7837 u118 118),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z776,Z4676,Z776,Z776⟩,⟨Z1575,Z5315,Z1575,Z1575⟩,⟨(R u109 Z2324 109),(R Z6975 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u28 Z1007 28),(R (R Z4817 u8 8) u87 87),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1780,(R Z5567 u87 87),Z1780,Z1780⟩,⟨(R u113 Z2603 113),(R Z7425 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,(R Z4856 u8 8),Z1044,Z1044⟩,⟨Z1859,Z5710,Z1859,Z1859⟩,⟨Z2654,(R Z7478 u64 64),Z2654,Z2654⟩⟩,⟨⟨Z191,(R Z4024 u8 8),Z191,Z191⟩,⟨Z1208,Z4959,Z1208,Z1208⟩,⟨Z2050,Z5972,Z2050,Z2050⟩,⟨Z2844,(R Z7686 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z512,Z4488,Z512,Z512⟩,⟨(R Z1409 u92 92),Z5055,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2230 107),Z6824,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3089⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4745 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1605,Z5378,Z1605,Z1605⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7022 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1098,(R Z4875 u8 8),Z1098,Z1098⟩,⟨Z1888,Z5754,Z1888,Z1888⟩,⟨Z2675,Z7543,Z2675,Z2675⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z4090,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1245,Z4994,Z1245,Z1245⟩,⟨Z2081,Z6158,Z2081,Z2081⟩,⟨Z2875,(R Z7784 u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u80 Z596 80),Z4568,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u28 (R u26 Z1428 26) 28),(R Z5234 u87 87),(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u43 Z2247 43),Z6872,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3150 109)⟩,⟨⟨Z959,(R Z4780 u8 8),Z959,Z959⟩,⟨Z1660,Z5470,Z1660,Z1660⟩,⟨(R u113 Z2513 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,(R Z4894 u8 8),Z1114,Z1114⟩,⟨Z1963,Z5773,Z1963,Z1963⟩,⟨(R Z2756 u62 62),Z7618,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z350 u87 87),Z4214,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1304 u90 90),Z5015,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2100,(R (R Z6588 u94 94) u118 118),Z2100,Z2100⟩,⟨Z2942,(R Z7808 u118 118),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4620,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R Z1513 u94 94),Z5273,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2299 45),(R Z6940 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3242⟩,⟨⟨Z995,(R Z4802 u8 8),Z995,Z995⟩,⟨Z1754,(R Z5547 u87 87),Z1754,Z1754⟩,⟨(R u49 Z2531 49),(R (R Z7264 u64 64) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3498⟩⟩,⟨⟨⟨Z174,Z3883,Z174,Z174⟩,⟨Z1157,Z4934,Z1157,Z1157⟩,⟨Z2021,Z5798,Z2021,Z2021⟩,⟨Z2815,Z7660,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z440 65),Z4329,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 (R u26 Z1322 26) 28),Z5033,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨Z2201,Z6742,Z2201,Z2201⟩,⟨(R u43 Z3018 43),(R (R Z7850 u64 64) u118 118),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4696,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1579,Z5319,Z1579,Z1579⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6980 u70 70),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3298⟩,⟨⟨Z1018,(R (R Z4821 u8 8) u87 87),Z1018,Z1018⟩,⟨(R u43 Z1789 43),(R Z5578 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),(R Z7435 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1067,(R Z4861 u8 8),Z1067,Z1067⟩,⟨Z1866,Z5714,Z1866,Z1866⟩,⟨Z2662,(R (R Z7485 u64 64) u118 118),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z195 1),(R Z4036 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1222 u8 8),Z4965,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2055,Z6018,Z2055,Z2055⟩,⟨Z2852,(R (R Z7704 u64 64) u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u43 Z531 43),Z4516,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 (R u26 Z1414 26) 28),Z5203,(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u107 Z2235 107),(R Z6851 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3101 u92 92)⟩,⟨⟨Z883,(R Z4750 u8 8),Z883,Z883⟩,⟨Z1617,Z5383,Z1617,Z1617⟩,⟨(R u80 Z2481 80),(R (R Z7032 u70 70) u118 118),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3771,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1102,(R Z4879 u8 8),Z1102,Z1102⟩,⟨(R u109 Z1918 109),Z5758,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2680,Z7558,Z2680,Z2680⟩⟩,⟨⟨Z314,Z4104,Z314,Z314⟩,⟨(R Z1249 u87 87),Z5002,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2085,(R Z6316 u94 94),Z2085,Z2085⟩,⟨Z2885,(R (R Z7790 u64 64) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R Z615 u92 92),Z4576,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u28 Z1433 28),Z5253,(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u43 Z2251 43),(R Z6886 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨Z972,(R (R Z4785 u8 8) u87 87),Z972,Z972⟩,⟨Z1678,Z5494,Z1678,Z1678⟩,⟨(R u113 Z2517 113),Z7158,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3439⟩⟩,⟨⟨⟨Z139,Z3831,Z139,Z139⟩,⟨(R (R Z1143 u94 94) u118 118),(R Z4900 u8 8),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨(R (R Z1990 u110 110) u118 118),Z5778,(R (R Z1990 u110 110) u118 118),(R (R Z1990 u110 110) u118 118)⟩,⟨(R Z2760 u62 62),(R (R Z7629 u64 64) u118 118),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z385,Z4228,Z385,Z385⟩,⟨(R u28 (R u26 Z1309 26) 28),Z5020,(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6618,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2975,(R Z7819 u118 118),Z2975,Z2975⟩⟩,⟨⟨(R Z747 u16 16),Z4636,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1517 u94 94),Z5279,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2310 45),(R (R Z6950 u70 70) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3252⟩,⟨⟨Z999,(R Z4806 u8 8),Z999,Z999⟩,⟨Z1769,(R Z5555 u87 87),Z1769,Z1769⟩,⟨(R u113 Z2552 113),Z7406,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3506⟩⟩,⟨⟨⟨Z178,Z3910,Z178,Z178⟩,⟨Z1161,Z4940,Z1161,Z1161⟩,⟨Z2026,Z5818,Z2026,Z2026⟩,⟨Z2821,Z7667,Z2821,Z2821⟩⟩,⟨⟨Z459,(R Z4380 u87 87),Z459,Z459⟩,⟨(R u26 Z1326 26),Z5038,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2212 43),Z6787,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4720,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1583,Z5324,Z1583,Z1583⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7002 u70 70) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u126 Z3304 126)⟩,⟨⟨Z1025,(R Z4838 u8 8),Z1025,Z1025⟩,⟨(R u107 Z1827 107),Z5662,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,(R Z7454 u94 94),Z2626,Z2626⟩,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28299 ok28299)
