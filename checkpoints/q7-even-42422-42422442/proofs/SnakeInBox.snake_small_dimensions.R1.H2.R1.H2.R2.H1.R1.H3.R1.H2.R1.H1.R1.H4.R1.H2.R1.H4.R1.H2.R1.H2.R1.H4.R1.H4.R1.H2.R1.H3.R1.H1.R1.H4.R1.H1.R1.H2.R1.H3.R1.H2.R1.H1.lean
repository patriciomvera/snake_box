import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s37707 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 7231889378995314442276) (lf 57349)) (node (lf 128104447402149) (lf 1144014371850010678) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 7600878300367170224158) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 1144024264971583560) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 3408201) (lf 7674701309857208188966) (lf 110511187435657)) (node (lf 16040468623) (lf 6862945479326081286160) (lf 16040468623) (lf 16040468623)) (node (lf 12249124504285802504260) (lf 9371810772940340330536) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132507057873069) (lf 950363986388828202) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14026940553) (lf 3375481) (lf 134152230699068) (lf 14026940553)) (node (lf 105015777091751) (lf 1143993478646005776) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632900) (lf 105565599039546) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464107209818288) (lf 936823494652624904) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12819095695) (lf 954870333990141982) (lf 1071984262045827132) (lf 12819095695)) (node (lf 69823350956091) (lf 7379562404179991855128) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056403) (lf 1144014369366573110) (lf 2056403) (lf 2056403)) (node (lf 2089087) (lf 1153049057083326472) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335435) (lf 3326245) (lf 7674674287159932289060) (lf 1335435)) (node (lf 128105521160329) (lf 109964249628744) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120437257) (lf 7600923336363444011038) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 1144037459111116896) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187979) (lf 3391829) (lf 1098975077511102506) (lf 1187979)) (node (lf 1071961176328683662) (lf 8264916043329066860560) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125297862) (lf 9372026945722454507560) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735787) (lf 116012436815952) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1243006692703223812) (lf 3539327) (lf 1071984266475061352) (lf 1243006692703223812)) (node (lf 9076653869361651826838) (lf 6715371531134182948888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 581655) (lf 139650862661696) (lf 581655) (lf 581655)) (node (lf 1675405039932047444) (lf 7010510420318724866056) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 417827) (lf 11543273516) (lf 8707908142365311565886) (lf 417827)) (node (lf 105015911309471) (lf 83570937397272) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517712) (lf 8265042167208377647162) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099733975230) (lf 1153022669206519822) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13221798021) (lf 3506477) (lf 7674728330355460833316) (lf 13221798021)) (node (lf 129205167038635) (lf 1008922875703066708) (lf 129205167038635) (lf 129205167038635)) (node (lf 119311039013061) (lf 1008893186003435550) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789388457) (lf 140752454746120) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961593097067841052682) (lf 3490145) (lf 1098971775351881770) (lf 9961593097067841052682)) (node (lf 8855301943827363070096) (lf 8855256889685120040976) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 53331750395977) (lf 819749698234925100) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 122609505796156) (lf 1974385) (lf 1974385))) (node (node (lf 10671546503) (lf 774708756306296856) (lf 1044936275599523896) (lf 10671546503)) (node (lf 101717107875993) (lf 774702706844860440) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023575) (lf 13825409102) (lf 2023575) (lf 2023575)) (node (lf 16577781943) (lf 1044931879700856840) (lf 16577781943) (lf 16577781943))) (node (node (lf 1026915284114751620) (lf 13087752250) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 175926223011896) (lf 92369580261406) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990885) (lf 1144016568390189114) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 93462515236884) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 936845490657034278) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 8264825971336519286800) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 11275272232) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 1044957720103157796) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898505) (lf 3211631) (lf 97868346523698) (lf 44531361898505)) (node (lf 1499191) (lf 8265042144118633463824) (lf 1499191) (lf 1499191)) (node (lf 132506252353737) (lf 9371900847131911159852) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363537) (lf 1071972722542493758) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14563877001) (lf 756694358199435294) (lf 936853181466918972) (lf 14563877001)) (node (lf 34638576115755) (lf 819738700165857304) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272265) (lf 8855274924974350483510) (lf 15101272265) (lf 15101272265)) (node (lf 2056427) (lf 140746615652360) (lf 2056427) (lf 2056427))) (node (node (lf 8486322021408760414342) (lf 1335416) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 8855211861385427648542) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1080969471739166784) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 140751447654420) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548883) (lf 3522841) (lf 828759099465728036) (lf 548883)) (node (lf 101716168335497) (lf 1008913531397734458) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217785703672605851654) (lf 9371765731446508404766) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 1144027563506122828) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379382255801213173892) (lf 3391821) (lf 1153029267886997542) (lf 7379382255801213173892)) (node (lf 12819193999) (lf 7600815242275805528080) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929465414) (lf 927833887450169384) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177901) (lf 1044951123436044330) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456905) (lf 3473785) (lf 1062953977476120638) (lf 11879456905)) (node (lf 135802102669479) (lf 6715326495137909162008) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098997070630109380) (lf 116560715481146) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7852679219) (lf 6789140484234552836104) (lf 7852679219) (lf 7852679219))) (node (node (lf 1581215) (lf 107212987891742) (lf 1099008059235991612) (lf 1581215)) (node (lf 34638576148511) (lf 8265006119719660945432) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321741) (lf 8855446061760190873654) (lf 6510321741) (lf 6510321741)) (node (lf 14093884494345342271550) (lf 7674584203072756809742) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1089541) (lf 3260711) (lf 855774093315112996) (lf 1089541)) (node (lf 8560118005452542083208) (lf 1080973874818842696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874249) (lf 9371810767442782191646) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 950352988990685192) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1417361) (lf 3408215) (lf 1153019372550635562) (lf 1417361)) (node (lf 16174686381) (lf 102264245534736) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092016033906830) (lf 105564659515436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 129756533489772) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 878288798419763216) (lf 140753327489132) (lf 1237015)) (node (lf 35737953558553) (lf 756688305382555672) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827033) (lf 123158724870216) (lf 1827033) (lf 1827033)) (node (lf 2023543) (lf 1153012773199069192) (lf 2023543) (lf 2023543))) (node (node (lf 1466531) (lf 837764092583575587) (lf 8707800059272789360708) (lf 1466531)) (node (lf 140200551866527) (lf 927825094175735832) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101272273) (lf 1008908577555447866) (lf 15101272273) (lf 15101272273)) (node (lf 17249067249) (lf 1062927584633257998) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 4764803079) (lf 3277107) (lf 8781587017975575740452) (lf 4764803079)) (node (lf 1417261) (lf 1080987068958376032) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 1144001175227400222) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110461608) (lf 14160461844) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 113809185431691) (lf 3195235) (lf 8707718980185845383210) (lf 113809185431691)) (node (lf 11289920813158002606098) (lf 837748700628860944) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53331750395921) (lf 8855274919476792344620) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722695761) (lf 129756532932668) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253401) (lf 819744752580083736) (lf 140749836877880) (lf 1253401)) (node (lf 105565532897432) (lf 105563317338136) (lf 105565532897432) (lf 105565532897432)) (node (lf 5973385289) (lf 14228062292) (lf 5973385289) (lf 5973385289)) (node (lf 13872496543863466164312) (lf 7674647250169005228040) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10847144904496058220550) (lf 13087801408) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 17248559295) (lf 756691603917439006) (lf 17248559295) (lf 17248559295)) (node (lf 1990887) (lf 927847081589702720) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 11811651604) (lf 3260675) (lf 3260675)))) (node (node (node (lf 22541666230281) (lf 3522881) (lf 801731997163995174) (lf 22541666230281)) (node (lf 15906250925) (lf 6346391609265000529936) (lf 15906250925) (lf 15906250925)) (node (lf 15772278987) (lf 819747499211669544) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 950352991003951142) (lf 16040943787) (lf 16040943787))) (node (node (lf 149538950225934) (lf 3375473) (lf 855785096081817656) (lf 149538950225934)) (node (lf 31339772698647) (lf 954842291477512208) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008921229322158224) (lf 1080958476622889004) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132507057856721) (lf 140751649931332) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080595987) (lf 10603487262) (lf 140750239547452) (lf 2080595987)) (node (lf 137451705688242) (lf 8855256894083166552088) (lf 137451705688242) (lf 137451705688242)) (node (lf 761883) (lf 7600923349557583544374) (lf 761883) (lf 761883)) (node (lf 17114816699) (lf 8707718961494147710984) (lf 17114816699) (lf 17114816699))) (node (node (lf 57727112241189) (lf 17046986878) (lf 57727112241189) (lf 57727112241189)) (node (lf 55531042086981) (lf 105563719991326) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693605) (lf 954873077803089992) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 6789149506826970382372) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 936845490522816548) (lf 1204357)) (node (lf 97318121808009) (lf 105564055633984) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503843527) (lf 7600896314765679738910) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 131949449314380) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379454317793767399556) (lf 3359055) (lf 8781695105466144456742) (lf 7379454317793767399556)) (node (lf 16040583335) (lf 9371702673355143708688) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644899552838074382) (lf 1144006672785178664) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574827) (lf 140751649718314) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1204243) (lf 3219847) (lf 1044942877501489220) (lf 1204243)) (node (lf 100617327796375) (lf 711652309108768792) (lf 100617327796375) (lf 100617327796375)) (node (lf 729171) (lf 139650460008506) (lf 729171) (lf 729171)) (node (lf 16577880243) (lf 8560027915313891016712) (lf 16577880243) (lf 16577880243))) (node (node (lf 1843353) (lf 837761900606865448) (lf 140753863868476) (lf 1843353)) (node (lf 106115691405495) (lf 7600959361861928157208) (lf 106115691405495) (lf 106115691405495)) (node (lf 1040479) (lf 1144014369366933558) (lf 1040479) (lf 1040479)) (node (lf 141304358985919) (lf 765690006005432334) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 2483200005) (lf 3162411) (lf 1062939679261163556) (lf 2483200005)) (node (lf 10994520700901422022666) (lf 116561319460940) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 99135754527527676485877768) (lf 927828389892030494) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 855758701561626632) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 17043571204107) (lf 3391835) (lf 8707691958588081111082) (lf 17043571204107)) (node (lf 12953460881) (lf 113259361976336) (lf 12953460881) (lf 12953460881)) (node (lf 62127843434573) (lf 116559775957036) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773485263) (lf 116010825252920) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2080563207) (lf 878301992559493136) (lf 882803388063383602) (lf 2080563207)) (node (lf 66524279136281) (lf 756688308335345688) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728711) (lf 13825065036) (lf 1728711) (lf 1728711)) (node (lf 8121147447) (lf 7674611221371986198536) (lf 8121147447) (lf 8121147447))) (node (node (lf 88255274378863047984037892) (lf 1008913530458210348) (lf 1153051260133146692) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 954846691940007960) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 927843785873408058) (lf 843877) (lf 843877)) (node (lf 141304358904001) (lf 1153025967741452302) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 10134560903) (lf 3277113) (lf 1153049058962374692) (lf 10134560903)) (node (lf 59927477723173) (lf 131954482544752) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035209) (lf 102265856147496) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992018976014504) (lf 116010289233956) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10671480971) (lf 3178857) (lf 8560226092389193351210) (lf 10671480971)) (node (lf 133603213631667) (lf 7379562399781945344016) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843385361) (lf 7600959372857044434988) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792662171728) (lf 134154579509308) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10330573011789929414664) (lf 107212584878104) (lf 1153029269094957112) (lf 10330573011789929414664)) (node (lf 1531963) (lf 116558433779736) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 139653010145376) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543862660726840) (lf 1153022668803866632) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 11342766215) (lf 13826023502) (lf 11342766215) (lf 11342766215)) (node (lf 17248559281) (lf 9371702681051725103134) (lf 17248559281) (lf 17248559281)) (node (lf 1925315) (lf 1144019866924712000) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 140749836845076) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79790579942186610048679940) (lf 3227973) (lf 855775192826740774) (lf 79790579942186610048679940)) (node (lf 12819243179) (lf 7379409277394614468624) (lf 12819243179) (lf 12819243179)) (node (lf 59928551710789) (lf 8264979106917989695528) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722712141) (lf 950373881725190182) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1187983) (lf 3482023) (lf 1071957878195994680) (lf 1187983)) (node (lf 93696104730989123407855654) (lf 1143993478645645328) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080987069898621072) (lf 109963377180726) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507057660081) (lf 140752455336016) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3959644171) (lf 819744752982736926) (lf 1071964470836232252) (lf 3959644171)) (node (lf 35738222026797) (lf 7379535382582227583000) (lf 35738222026797) (lf 35738222026797)) (node (lf 679963) (lf 9371810780636921724982) (lf 679963) (lf 679963)) (node (lf 17249034477) (lf 1153029265873731592) (lf 17249034477) (lf 17249034477))) (node (node (lf 31338833158153) (lf 878304194132918326) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115943859833552900) (lf 116558836432926) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 1144024264971223112) (lf 15906709733) (lf 15906709733)) (node (lf 3490065) (lf 7674593222366639472676) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1098975077108449316) (lf 1204359)) (node (lf 128104447385737) (lf 1008913531800387648) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259987013) (lf 837756400163045406) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 8855446074954330406990) (lf 16040911047) (lf 16040911047))) (node (node (lf 1663115) (lf 3490127) (lf 882802295396925482) (lf 1663115)) (node (lf 1071961176731369638) (lf 7379472327789397770256) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858267791) (lf 8265096200508301541416) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438291535) (lf 14966718524) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013723795) (lf 3408255) (lf 1062963873080770640) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 8855148807692109463576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680007) (lf 116561118134336) (lf 680007) (lf 680007)) (node (lf 66528306159701) (lf 6272640657369000624136) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1008911880251703440) (lf 107213658980392) (lf 8560226103384309628990) (lf 1008911880251703440)) (node (lf 140200686117047) (lf 9371846792941266337816) (lf 140200686117047) (lf 140200686117047)) (node (lf 2089183) (lf 8855301948771138011194) (lf 2089183) (lf 2089183)) (node (lf 140204578889967) (lf 96766553194510) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 11074084997) (lf 3309867) (lf 7674701308757696561188) (lf 11074084997)) (node (lf 12550774955) (lf 10939727948) (lf 12550774955) (lf 12550774955)) (node (lf 110514274869385) (lf 1144001175227039774) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 1004417075240370184) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43432789811215) (lf 3375457) (lf 936842186350624810) (lf 43432789811215)) (node (lf 132503030833321) (lf 9664659472) (lf 132503030833321) (lf 132503030833321)) (node (lf 44535523123217) (lf 139649520484396) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114718439) (lf 140751649833016) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893319) (lf 107212048367632) (lf 1153035865762168882) (lf 10268893319)) (node (lf 66524279021593) (lf 6862963498122637312024) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023647) (lf 983116) (lf 2023647) (lf 2023647)) (node (lf 17114783987) (lf 828759097586679816) (lf 17114783987) (lf 17114783987))) (node (node (lf 774711505958748292) (lf 13087719478) (lf 1153052360450097232) (lf 774711505958748292)) (node (lf 1441187619047702584) (lf 9371954879332323426328) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942187) (lf 1008908579166224442) (lf 942187) (lf 942187)) (node (lf 141303419248833) (lf 936838887815544852) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11208351879) (lf 3277117) (lf 8560054953404329705510) (lf 11208351879)) (node (lf 1351139265865949220) (lf 6198790635077291409424) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 8560226109437932765320) (lf 113260972589096) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 90166329311268) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892706439) (lf 3178861) (lf 8707908131370195288106) (lf 13892706439)) (node (lf 1089973376620322978) (lf 864770301345923088) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178595529) (lf 8265069181109560524844) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363565) (lf 17181696060) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268893321) (lf 1143997876691820568) (lf 1153049060304551992) (lf 10268893321)) (node (lf 33539064487979) (lf 139648178307096) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901657) (lf 7084387493895012302902) (lf 8120901657) (lf 8120901657)) (node (lf 8523833403) (lf 1044909887320457224) (lf 8523833403) (lf 8523833403))) (node (node (lf 12282290311) (lf 16107044899) (lf 12282290311) (lf 12282290311)) (node (lf 581699) (lf 7379472335485979164702) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 9371873836529263165504) (lf 1597603) (lf 1597603)) (node (lf 3547567) (lf 130849266171924) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261111943) (lf 3211591) (lf 1062940778772791334) (lf 110512261111943)) (node (lf 11879637135) (lf 711647914015047696) (lf 11879637135) (lf 11879637135)) (node (lf 12249052440094493458500) (lf 864783492532666408) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 110016382146554406048989228) (lf 122607359049770) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14026940559) (lf 3195253) (lf 114361021104188) (lf 14026940559)) (node (lf 105015777091763) (lf 1008885489422041104) (lf 105015777091763) (lf 105015777091763)) (node (lf 1990867) (lf 123157516910646) (lf 1990867) (lf 1990867)) (node (lf 141303419117745) (lf 639585917903945736) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10551960982613777399822) (lf 878307491057238046) (lf 1062963868517138492) (lf 10551960982613777399822)) (node (lf 173727132655660) (lf 8264979098121896673304) (lf 173727132655660) (lf 173727132655660)) (node (lf 104576584825608356753915930) (lf 9371846809433940754486) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17181917428) (lf 9002947931467330224136) (lf 17181917428) (lf 17181917428))) (node (node (lf 10920940896786378440712) (lf 954870335600754742) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 954873085387358340) (lf 139648580960286) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443613413) (lf 8265096218100487585864) (lf 16443613413) (lf 16443613413)) (node (lf 3227925) (lf 792727003911766052) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 155653) (lf 3424537) (lf 7674611236765148987428) (lf 155653)) (node (lf 101716705222823) (lf 1144021519950659638) (lf 101716705222823) (lf 101716705222823)) (node (lf 5302198343) (lf 7822239229252087496734) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 1008919572671742028) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261177481) (lf 3424585) (lf 8560145025396877279270) (lf 110512261177481)) (node (lf 12819194023) (lf 7084306408210998558736) (lf 12819194023) (lf 12819194023)) (node (lf 1695823) (lf 900812289551695912) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 950367284923760682) (lf 15906726061) (lf 15906726061))) (node (node (lf 1450129) (lf 3408249) (lf 17181311036) (lf 1450129)) (node (lf 105015777091735) (lf 6198817661073102192664) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762089264516544363790356) (lf 109963645616186) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464106941382832) (lf 6125057697579801018376) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 999903581552427150) (lf 1008913529518686238) (lf 1099005860212703292) (lf 999903581552427150)) (node (lf 35738356211743) (lf 864774696439644184) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056395) (lf 8265069186607118663734) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902529118) (lf 1153051256106614792) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597579) (lf 3162407) (lf 8560118002699601379364) (lf 1597579)) (node (lf 6789194545579406164104) (lf 1008916274136809507) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57730333745221) (lf 8265006123018195828766) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 1144046255204139120) (lf 1908841) (lf 1908841))) (node (node (lf 11611021451) (lf 3424597) (lf 140749300908074) (lf 11611021451)) (node (lf 11879686313) (lf 774698308798349328) (lf 11879686313) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 1144006672785539112) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194347) (lf 122609506582608) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981044251920580612) (lf 139651063988259) (lf 140753059053672) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 6862945483724127797272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974871) (lf 13422395464) (lf 974871) (lf 974871)) (node (lf 16443662549) (lf 7674593206973476683784) (lf 16443662549) (lf 16443662549))) (node (node (lf 1351843) (lf 13087637548) (lf 1153049060707205182) (lf 1351843)) (node (lf 140200551866551) (lf 1143997876692156440) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585320401457348696) (lf 900822188109135930) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445881521099197104318) (lf 882783596854083598) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1105927) (lf 3162419) (lf 1153029267752779812) (lf 1105927)) (node (lf 12550758539) (lf 1008922877850550356) (lf 12550758539) (lf 12550758539)) (node (lf 128107132035269) (lf 9371954882630858309662) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 950352989393338382) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961593097067841052678) (lf 3514795) (lf 140748897353770) (lf 9961593097067841052678)) (node (lf 1466419) (lf 9371765723749927010320) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 7084387488397454164012) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 127557509644348) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282224791) (lf 878296495538143256) (lf 1062950674377441336) (lf 12282224791)) (node (lf 106115288604825) (lf 9371720692151699734552) (lf 106115288604825) (lf 106115288604825)) (node (lf 9076798002143725928598) (lf 139651802185806) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1144050111280365750) (lf 1062946278210371592) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1368103) (lf 12885426211) (lf 1368103) (lf 1368103)) (node (lf 106115691389105) (lf 6862945487022662680606) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876163) (lf 900825483691229248) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 936842186350477332) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3440961) (lf 1044931881714122790) (lf 1122313)) (node (lf 15906218155) (lf 684626316250775568) (lf 15906218155) (lf 15906218155)) (node (lf 5302231115) (lf 139649252048936) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 1062965521542905892) (lf 15906726059) (lf 15906726059))) (node (node (lf 149534722342920) (lf 3244399) (lf 936846590839750706) (lf 149534722342920)) (node (lf 34638441930803) (lf 8855337954478412857360) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085524113) (lf 8855446056262632734764) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419363505) (lf 140751649882174) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14564139161) (lf 878294296917508126) (lf 1044939574134423612) (lf 14564139161)) (node (lf 105015911276715) (lf 7600878297068635340824) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564270233) (lf 837769594302578742) (lf 14564270233) (lf 14564270233)) (node (lf 2056379) (lf 7231979435594699227144) (lf 2056379) (lf 2056379))) (node (node (lf 1384489) (lf 983107) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 774706005379743774) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 9372026958916594040896) (lf 7047258181) (lf 7047258181)) (node (lf 3211535) (lf 140753326931988) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 96768029589540) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 102265521111098) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893181639) (lf 7084387480700872769566) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 1080987063388209228) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454313395251101828) (lf 3440973) (lf 8560226090190170095654) (lf 7379454313395251101828)) (node (lf 16040583339) (lf 8264898028930557345808) (lf 16040583339) (lf 16040583339)) (node (lf 100948774286038799349235726) (lf 1008898681950797864) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906676909) (lf 1062965521945559082) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940553) (lf 3506553) (lf 1071961176730878014) (lf 14026940553)) (node (lf 105015642841255) (lf 6862900447727854010392) (lf 105015642841255) (lf 105015642841255)) (node (lf 118761551708356) (lf 123157785346106) (lf 118761551708356) (lf 118761551708356)) (node (lf 16577896691) (lf 738665109706276872) (lf 16577896691) (lf 16577896691))) (node (node (lf 1843359) (lf 1144021518340046878) (lf 140753326932028) (lf 1843359)) (node (lf 69823216705591) (lf 864774699392434200) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241820749) (lf 1008906380142968886) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 8707601871202370748430) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 882795691481989156) (lf 1409359877)) (node (lf 8560118009301034123400) (lf 109964249989192) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485877828) (lf 900806791993557022) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642313) (lf 116010289004552) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1417349) (lf 3424599) (lf 828755793951522858) (lf 1417349)) (node (lf 12953460905) (lf 105562780467216) (lf 12953460905) (lf 12953460905)) (node (lf 1712209) (lf 109962706092076) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 129757338796140) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080579607) (lf 878294295977984016) (lf 140753461706862) (lf 2080579607)) (node (lf 66524816023607) (lf 7600815246673852039192) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777863) (lf 131954818023496) (lf 1777863) (lf 1777863)) (node (lf 8121147507) (lf 792727002032717832) (lf 8121147507) (lf 8121147507))) (node (node (lf 1351717) (lf 954857689941966892) (lf 1153035866970128452) (lf 1351717)) (node (lf 12819292319) (lf 9371873814539030609944) (lf 12819292319) (lf 12819292319)) (node (lf 17248821465) (lf 1080966172667117626) (lf 17248821465) (lf 17248821465)) (node (lf 17249067233) (lf 1071934784022216718) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 1153035864822644772) (lf 2617368583)) (node (lf 33538124898341) (lf 123156242038880) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595131529) (lf 94569274638376) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 129756532932628) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731956871) (lf 3228003) (lf 1153025969620500522) (lf 9731956871)) (node (lf 11289920815357025861650) (lf 8264979093723850162192) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62127843418129) (lf 837764096744439852) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510992464) (lf 129749620613180) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13745439023113) (lf 878301993096364056) (lf 7231979461982978293816) (lf 13745439023113)) (node (lf 101717040758936) (lf 109961363914776) (lf 101717040758936) (lf 101717040758936)) (node (lf 8120901717) (lf 139652204838996) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543863466164280) (lf 828737102253850632) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88859811120682653817520134) (lf 13423370312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953526449) (lf 7600815249972386922526) (lf 12953526449) (lf 12953526449)) (node (lf 1892547) (lf 1008911876090331200) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 114361021104148) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852274697) (lf 3547567) (lf 828753594928267302) (lf 40133852274697)) (node (lf 15906218149) (lf 86871082516496) (lf 15906218149) (lf 15906218149)) (node (lf 13893197963) (lf 9371765736944066543656) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 122607359016998) (lf 15772246187) (lf 15772246187))) (node (node (lf 1225023080250851336) (lf 3408241) (lf 936849889374634040) (lf 1225023080250851336)) (node (lf 65424767508519) (lf 1008885487811264528) (lf 65424767508519) (lf 65424767508519)) (node (lf 1080978823360086160) (lf 9372026947921477763116) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507057856689) (lf 1062965524495695952) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2080595979) (lf 10940039198) (lf 936856480001851452) (lf 2080595979)) (node (lf 137451705688234) (lf 819738703118647320) (lf 137451705688234) (lf 137451705688234)) (node (lf 778315) (lf 7822284278442500816950) (lf 778315) (lf 778315)) (node (lf 16846315707) (lf 1153025967338799112) (lf 16846315707) (lf 16846315707))) (node (node (lf 31338833174537) (lf 17046683715) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412128261) (lf 109961766567966) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 1008916274136842312) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 747687702123823140) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 1044931881579905060) (lf 1335429)) (node (lf 128104984289445) (lf 107215269232704) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893165191) (lf 7822257243650597011486) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 1144046255204073548) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885804043) (lf 3408207) (lf 1153049059096592422) (lf 2885804043)) (node (lf 16040386703) (lf 94567664025616) (lf 16040386703) (lf 16040386703)) (node (lf 131405666967755) (lf 8265069178910537269288) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574823) (lf 116010826203192) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1543675923) (lf 3416479) (lf 1062957276011003972) (lf 1543675923)) (node (lf 135801968418983) (lf 7600770210677578252312) (lf 135801968418983) (lf 135801968418983)) (node (lf 729159) (lf 109964048269376) (lf 729159) (lf 729159)) (node (lf 16846315699) (lf 8707601867903835865096) (lf 16846315699) (lf 16846315699))) (node (node (lf 1581201) (lf 900827139132686376) (lf 7674728344649111994430) (lf 1581201)) (node (lf 12953575611) (lf 7822320290746845429784) (lf 12953575611) (lf 12953575611)) (node (lf 778271) (lf 864793388137316410) (lf 778271) (lf 778271)) (node (lf 141304358953199) (lf 8707628892800135020558) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630683653) (lf 3195179) (lf 1071946878650122276) (lf 4630683653)) (node (lf 10994736881380184383522) (lf 123156241842252) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 99135754527527676485861384) (lf 1008893184392658974) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487820840) (lf 936823494854443016) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 43431850270731) (lf 3490139) (lf 1153022671085568042) (lf 43431850270731)) (node (lf 16174817457) (lf 116557896908816) (lf 16174817457) (lf 16174817457)) (node (lf 44535523155985) (lf 123156845821996) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718443) (lf 950363987328352312) (lf 17114718443) (lf 17114718443))) (node (node (lf 3691241495) (lf 89619861962768) (lf 1044932977064640562) (lf 3691241495)) (node (lf 35737953443865) (lf 9371702677753190219800) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023635) (lf 14227767372) (lf 2023635) (lf 2023635)) (node (lf 8523800691) (lf 8560054936911655288840) (lf 8523800691) (lf 8523800691))) (node (node (lf 10773348921001831055364) (lf 94568939716652) (lf 8707908152260916215888) (lf 10773348921001831055364)) (node (lf 9371810785588751548574) (lf 9371900836136794882072) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 876645) (lf 9371873833230728282170) (lf 876645) (lf 876645)) (node (lf 17248952545) (lf 7674728318260832927758) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208302727) (lf 3178813) (lf 8781713118765142343716) (lf 11208302727)) (node (lf 1351112876580225060) (lf 1144046259834699888) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 128107668906121) (lf 105564391079976) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925227) (lf 122607359000612) (lf 1925227) (lf 1925227))) (node (node (lf 13892706443) (lf 3211625) (lf 8707800044979138199594) (lf 13892706443)) (node (lf 133602945163411) (lf 864770298393133072) (lf 133602945163411) (lf 133602945163411)) (node (lf 62128917192721) (lf 8265042159511796252716) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792662138960) (lf 17180549180) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10330573028832560988180) (lf 1008913529116033048) (lf 8560226100085774745656) (lf 10330573028832560988180)) (node (lf 34638710399027) (lf 123155503644696) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288921) (lf 16107110512) (lf 6510288921) (lf 6510288921)) (node (lf 13872496542763149099064) (lf 855758700152324104) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15503532199) (lf 14228676692) (lf 15503532199) (lf 15503532199)) (node (lf 1153027620231119024) (lf 94568603549726) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925283) (lf 8265069192104676802624) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 107756703416340) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605864921497911300) (lf 3260741) (lf 882796790993616934) (lf 79791760605864921497911300)) (node (lf 11879669903) (lf 711647911062257680) (lf 11879669903) (lf 11879669903)) (node (lf 59928820162629) (lf 837761897721184296) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722662989) (lf 1044957720237375526) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11879456911) (lf 3506545) (lf 140749837828152) (lf 11879456911)) (node (lf 93696104730989123407855638) (lf 8265069165716397735952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 696403) (lf 12214435894) (lf 696403) (lf 696403)) (node (lf 141303419314385) (lf 1062977069569114216) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1302559) (lf 878301993499017246) (lf 1098986069003108412) (lf 1302559)) (node (lf 1423172670715281452) (lf 837753098675372056) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1007691) (lf 8265042165009354391606) (lf 1007691) (lf 1007691)) (node (lf 16846332141) (lf 8560226073697495678984) (lf 16846332141) (lf 16846332141))) (node (node (lf 57728185999397) (lf 864791194952532022) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377215173) (lf 123155906297886) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 8265069196502723313736) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 8560036937906308562980) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 140749300858916) (lf 1335431)) (node (lf 101716705222793) (lf 1080971125838446656) (lf 101716705222793) (lf 101716705222793)) (node (lf 40136939708425) (lf 9371783745845017919518) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 8855446078252865290324) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3539279) (lf 936845490925469738) (lf 11476787339)) (node (lf 1071953479747289230) (lf 774698305845559312) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405666967695) (lf 1008898683561574440) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584177088541573222) (lf 116011228856382) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 115460667523219) (lf 3441023) (lf 1071971072335528016) (lf 115460667523219)) (node (lf 9076653869361651925158) (lf 711652312061558808) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679959) (lf 123158187999296) (lf 679959) (lf 679959)) (node (lf 66528306045013) (lf 792724803009429512) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 303139) (lf 1144021519011135528) (lf 8707800055974254477374) (lf 303139)) (node (lf 12953575583) (lf 927825091357147160) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 864793391090106426) (lf 1826975) (lf 1826975)) (node (lf 140204578889919) (lf 1062946278613024782) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 13221568645) (lf 3326251) (lf 8560145024297365651492) (lf 13221568645)) (node (lf 11611234443) (lf 13087211596) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 927828392710619166) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404841) (lf 1044957718224109576) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 43432789794827) (lf 3408225) (lf 1044928579018129450) (lf 43432789794827)) (node (lf 132504104607917) (lf 139647641436176) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192783) (lf 7822239236948668891180) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 140752455139384) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282175639) (lf 1144021517400522768) (lf 855785088431390776) (lf 12282175639)) (node (lf 11511308765289750265880) (lf 7822194189957278826520) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1826967) (lf 17046683724) (lf 1826967) (lf 1826967)) (node (lf 16577880247) (lf 96766150541320) (lf 16577880247) (lf 16577880247))) (node (node (lf 1026915284316102818) (lf 12482723875) (lf 1153055658985029712) (lf 1026915284316102818)) (node (lf 1441187619047702584) (lf 1080947481506611224) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 9371954898024021098554) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157564758318907584) (lf 1071946878649925652) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 13355835527) (lf 3309885) (lf 1153014974235623462) (lf 13355835527)) (node (lf 11879686315) (lf 83572547584016) (lf 11879686315) (lf 11879686315)) (node (lf 8560262138234951729288) (lf 116559507521576) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 936838888017231908) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892837519) (lf 3309933) (lf 1153049059365027882) (lf 13892837519)) (node (lf 1089971177395601554) (lf 9371810759746200797200) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858284177) (lf 8265096202707324796972) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192107217) (lf 950373883335802942) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12416393367) (lf 1144003925751349272) (lf 1153051259327840312) (lf 12416393367)) (node (lf 33539064487963) (lf 6863008534118911098904) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101272277) (lf 7379535399074901999670) (lf 15101272277) (lf 15101272277)) (node (lf 8255266875) (lf 1062924286098374664) (lf 8255266875) (lf 8255266875))) (node (node (lf 15503646887) (lf 16107044931) (lf 15503646887) (lf 15503646887)) (node (lf 614467) (lf 774706002426953758) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 8265096213702441074752) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 17180360724) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110511187370117) (lf 3293511) (lf 1071947978161750054) (lf 110511187370117)) (node (lf 16040468647) (lf 9371657637358869921808) (lf 16040468647) (lf 16040468647)) (node (lf 12249124497688531386436) (lf 7600923341861002149928) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13429720636300764741676) (lf 950357389318963242) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114910844559503) (lf 3277173) (lf 127555160834108) (lf 114910844559503)) (node (lf 101717107957927) (lf 9371954874934276915216) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728659) (lf 131953610063926) (lf 1728659) (lf 1728659)) (node (lf 9445818464107210014928) (lf 7674485120582419595272) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10551960982613777367054) (lf 900827138461597726) (lf 1071971067906097212) (lf 10551960982613777367054)) (node (lf 1564735) (lf 8855274908481676066840) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 927841584031563830) (lf 1827019) (lf 1827019)) (node (lf 17181917420) (lf 1153035862943596552) (lf 17181917420) (lf 17181917420))) (node (node (lf 97318121824421) (lf 1008906383028650038) (lf 97318121824421) (lf 97318121824421)) (node (lf 1026930679425286276) (lf 6863008537417445982238) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 954873080219074632) (lf 15906676933) (lf 15906676933)) (node (lf 3277077) (lf 6789167521225479897124) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90119) (lf 3473689) (lf 8560054952304818077732) (lf 90119)) (node (lf 97318121824393) (lf 878307492936286266) (lf 97318121824393) (lf 97318121824393)) (node (lf 6912860231) (lf 8264961087021922041886) (lf 6912860231) (lf 6912860231)) (node (lf 1892455) (lf 1080977167783411788) (lf 1892455) (lf 1892455))) (node (node (lf 110512261243017) (lf 3457353) (lf 1153025969352065062) (lf 110512261243017)) (node (lf 11476983951) (lf 7379454313390888255504) (lf 11476983951) (lf 11476983951)) (node (lf 61028331806735) (lf 900812292504485928) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175177957) (lf 950373881993625642) (lf 16175177957) (lf 16175177957))) (node (node (lf 1712273) (lf 3424633) (lf 936853187909517374) (lf 1712273)) (node (lf 135802505339063) (lf 6346391613663047041048) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632852) (lf 12482871354) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818463007429755056) (lf 6272631650169745866760) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1302681) (lf 1080971123556745246) (lf 140753058463804) (lf 1302681)) (node (lf 69823350956087) (lf 7600923333064909127704) (lf 69823350956087) (lf 69823350956087)) (node (lf 137453853360330) (lf 9371873831031705026614) (lf 137453853360330) (lf 137453853360330)) (node (lf 14093884496544902398014) (lf 6272631653468280750094) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597587) (lf 3211559) (lf 8707691955289546227748) (lf 1597587)) (node (lf 8560118009301034123428) (lf 1008916274136809539) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 48933166948361) (lf 8855301933377975222302) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642343) (lf 1004392885984198664) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1417355) (lf 3473749) (lf 7674647268860702900266) (lf 1417355)) (node (lf 12953460909) (lf 9371720687753653223440) (lf 12953460909) (lf 12953460909)) (node (lf 8781650092566125297806) (lf 100067101294636) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735783) (lf 127557510234216) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1243039678052057092) (lf 878285499884830736) (lf 1071986465498316908) (lf 1243039678052057092)) (node (lf 1515577) (lf 7084306412609045069848) (lf 1515577) (lf 1515577)) (node (lf 103367511432038938879508502) (lf 113263120072776) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443547861) (lf 8560036922513145774088) (lf 16443547861) (lf 16443547861))) (node (node (lf 1368227) (lf 819749701120606252) (lf 1153051259730493502) (lf 1368227)) (node (lf 12819325087) (lf 7822347312344609701912) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457348688) (lf 9371846811632964010042) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881518900173848766) (lf 936826793187835918) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1006706695) (lf 3195187) (lf 8560226089090658467876) (lf 1006706695)) (node (lf 15772115115) (lf 1080980471888609364) (lf 15772115115) (lf 15772115115)) (node (lf 114912455598217) (lf 1080950780041494558) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789159081) (lf 116008006680590) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9961593097067773902854) (lf 3539297) (lf 7674701312056231444522) (lf 9961593097067773902854)) (node (lf 11289668611578869858322) (lf 7084387473004291375120) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 44535388905489) (lf 7822257251347178405932) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946257) (lf 127558314950716) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282159239) (lf 10939990040) (lf 1071957873766400056) (lf 12282159239)) (node (lf 864792845495894168) (lf 100065759117336) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777753) (lf 123159530176596) (lf 1777753) (lf 1777753)) (node (lf 66528440295481) (lf 140749300629512) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10846928731713944436742) (lf 12886237248) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12953575609) (lf 7084306415907579953182) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 8855337980866691924032) (lf 1876131) (lf 1876131)) (node (lf 3227907) (lf 1071950177184858132) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13745036271623) (lf 3473729) (lf 1062946280223637542) (lf 13745036271623)) (node (lf 11879686309) (lf 9371630615761105649680) (lf 11879686309) (lf 11879686309)) (node (lf 7181279307) (lf 7084369471799921393704) (lf 7181279307) (lf 7181279307)) (node (lf 16846282987) (lf 140751649669156) (lf 16846282987) (lf 16846282987))) (node (node (lf 1225023080250851336) (lf 3285391) (lf 140749435174962) (lf 1225023080250851336)) (node (lf 31339772796967) (lf 900799098364952592) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178546321) (lf 1008900882584829996) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507191877809) (lf 950373883738456132) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119309428007049) (lf 774708756708950046) (lf 1062953972912341052) (lf 119309428007049)) (node (lf 138001260109995) (lf 7822239225953552613400) (lf 138001260109995) (lf 138001260109995)) (node (lf 761931) (lf 9371783759039157452854) (lf 761931) (lf 761931)) (node (lf 17114816755) (lf 7674701293364533772296) (lf 17114816755) (lf 17114816755))) (node (node (lf 31338833174565) (lf 1597560) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412161093) (lf 100066161770526) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1144019866925072448) (lf 7047258149) (lf 7047258149)) (node (lf 3244303) (lf 6272640672762163413028) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 855780697230000164) (lf 1106053)) (node (lf 128104447402121) (lf 107214866939962) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503794375) (lf 7379535385880762466334) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 123153356161100) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379454317793297612932) (lf 3457357) (lf 1153035864956862502) (lf 7379454317793297612932)) (node (lf 16040419471) (lf 8855193839290336739344) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644900102929465358) (lf 1080956277062467624) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994218402152620) (lf 1071972721200316458) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 114910844559497) (lf 3539321) (lf 140750240481342) (lf 114910844559497)) (node (lf 105015642841239) (lf 7084261376612771282968) (lf 105015642841239) (lf 105015642841239)) (node (lf 134154915848402) (lf 131953878499386) (lf 134154915848402) (lf 134154915848402)) (node (lf 16846332147) (lf 7010501413119470108680) (lf 16846332147) (lf 16846332147))) (node (node (lf 1253521) (lf 11274616867) (lf 1099009158747635772) (lf 1253521)) (node (lf 69823216705567) (lf 9371810764144247308312) (lf 69823216705567) (lf 69823216705567)) (node (lf 794719) (lf 9371954895824997842998) (lf 794719) (lf 794719)) (node (lf 141304358985975) (lf 747675607495917582) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 936838887815741476) (lf 2483101701)) (node (lf 8560118009301034107016) (lf 1144024269602144328) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135164195684672269221896) (lf 900806794946347038) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642281) (lf 122607358771208) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 94567664795780) (lf 3490135) (lf 7010591503803715354666) (lf 94567664795780)) (node (lf 11879653521) (lf 109960827043856) (lf 11879653521) (lf 11879653521)) (node (lf 44535523156041) (lf 11543347244) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114734831) (lf 17181597872) (lf 17114734831) (lf 17114734831))) (node (node (lf 3691192343) (lf 10939924496) (lf 828760191998033970) (lf 3691192343)) (node (lf 31339772715033) (lf 7822176175558769311768) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023641) (lf 13422755912) (lf 2023641) (lf 2023641)) (node (lf 8523817079) (lf 765686707470549000) (lf 8523817079) (lf 8523817079))) (node (node (lf 10773096719422698307588) (lf 954870334929666092) (lf 8707908145663846449220) (lf 10773096719422698307588)) (node (lf 17114325175) (lf 8265096191712208519192) (lf 17114325175) (lf 17114325175)) (node (lf 17248821457) (lf 102262635069498) (lf 17248821457) (lf 17248821457)) (node (lf 17249067201) (lf 140747018305550) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 8707908128071660404772) (lf 4765048839)) (node (lf 59926403964965) (lf 123158389522528) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668971721) (lf 7084324435803647606824) (lf 128107668971721) (lf 128107668971721)) (node (lf 1049465172316979368) (lf 1004393987374891044) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113809185431687) (lf 3309923) (lf 7674728333653995716650) (lf 113809185431687)) (node (lf 92487031319406406267060242) (lf 837748703581650960) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 62128917192777) (lf 9371783753541599313964) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662171752) (lf 129757338239036) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 31337759285257) (lf 864780748853870616) (lf 7674701319752812838968) (lf 31337759285257)) (node (lf 864792845495894168) (lf 10201169944) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973385241) (lf 131956428636256) (lf 5973385241) (lf 5973385241)) (node (lf 13872496543863466033208) (lf 7674674271766769500168) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10847144912192639614982) (lf 1335372) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197695665) (lf 8264898036627138740254) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892515) (lf 1080969471202000960) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 129754184122388) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40134926016521) (lf 3178821) (lf 7674674288259443916838) (lf 40134926016521)) (node (lf 1062946280693907620) (lf 6862900443329807499280) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15772246155) (lf 7084387486198430908456) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 116009617293350) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 149538950225928) (lf 3441009) (lf 1044936280431722552) (lf 149538950225928)) (node (lf 34638307680295) (lf 1080943082922934288) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080987069898670224) (lf 102266795671606) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419347153) (lf 140751447679056) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3959676955) (lf 10603749406) (lf 1044942872669356092) (lf 3959676955)) (node (lf 137451504287914) (lf 9371765728147973521432) (lf 137451504287914) (lf 137451504287914)) (node (lf 680011) (lf 8265006136212335362102) (lf 680011) (lf 680011)) (node (lf 16846250171) (lf 7674728314962298044424) (lf 16846250171) (lf 16846250171))) (node (node (lf 57728185999399) (lf 17047249022) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681079912863791333380) (lf 10603823134) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 1080973869248512072) (lf 7852564517) (lf 7852564517)) (node (lf 3440913) (lf 7010510435711887654948) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 1062946280089419812) (lf 1597573)) (node (lf 101716168319113) (lf 954870336271843392) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486430125394151096454) (lf 8264979101420431556638) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 139646433427532) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171595) (lf 3440975) (lf 828759099868381226) (lf 1171595)) (node (lf 16040583311) (lf 6715389541134645952528) (lf 16040583311) (lf 16040583311)) (node (lf 114912858300559) (lf 927833890268758056) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574799) (lf 122607895969848) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3422724115) (lf 3359103) (lf 140750643134532) (lf 3422724115)) (node (lf 105015642742935) (lf 7822131139562495524888) (lf 105015642742935) (lf 105015642742935)) (node (lf 974937) (lf 12885524544) (lf 974937) (lf 974937)) (node (lf 9224480056519836713138) (lf 8781388844198808289288) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1843345) (lf 927833893154439208) (lf 8560172060188781084734) (lf 1843345)) (node (lf 140200686117051) (lf 8265042148516679974936) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843423) (lf 7600923351756606799930) (lf 1843423) (lf 1843423)) (node (lf 141304358953151) (lf 1153014972625010702) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 1098968476816998436) (lf 4630814725)) (node (lf 10994736873683535806474) (lf 123158389325900) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912455614661) (lf 1080950779504328734) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807456308923179341512744) (lf 950373879711924232) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 17043571204103) (lf 3539291) (lf 855777391849996330) (lf 17043571204103)) (node (lf 16174686353) (lf 123154966773776) (lf 16174686353) (lf 16174686353)) (node (lf 53331750412361) (lf 131952938975276) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943823) (lf 1004417078461595704) (lf 16040943823) (lf 16040943823))) (node (node (lf 84022336846697872777953286) (lf 107212048007184) (lf 140749434224690) (lf 84022336846697872777953286)) (node (lf 66524816023593) (lf 94568200896536) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728663) (lf 15033172044) (lf 1728663) (lf 1728663)) (node (lf 8523800679) (lf 8707628889501600137224) (lf 8523800679) (lf 8523800679))) (node (node (lf 10773348923200854310916) (lf 107213927415852) (lf 1153049061915164752) (lf 10773348923200854310916)) (node (lf 1581121) (lf 8855446045267516456984) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 8265096210403906191418) (lf 876647) (lf 876647)) (node (lf 17248952513) (lf 8781695092272004923406) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355786375) (lf 3195197) (lf 1153051257985663012) (lf 13355786375)) (node (lf 1351139264859291684) (lf 139651063988344) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 8560262142083443769540) (lf 109962437656616) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 90165524004900) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671480967) (lf 3228009) (lf 8781587021274110623786) (lf 10671480967)) (node (lf 133603213598867) (lf 8265006115321614434320) (lf 133603213598867) (lf 133603213598867)) (node (lf 101553901283135817486237712) (lf 1080958476085723180) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1657386792527921232) (lf 17181597756) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10330573028832560988168) (lf 89620399194136) (lf 9002947957855609290808) (lf 10330573028832560988168)) (node (lf 34638710399019) (lf 131951596797976) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901705) (lf 139654083887216) (lf 8120901705) (lf 8120901705)) (node (lf 2056315) (lf 882780298319200264) (lf 2056315) (lf 2056315))) (node (node (lf 100616656707719) (lf 15033720928) (lf 100616656707719) (lf 100616656707719)) (node (lf 1597507) (lf 6715389548831227346974) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 8855365002464456196160) (lf 1990851) (lf 1990851)) (node (lf 3449251) (lf 127550328635412) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760605869319544422404) (lf 3293509) (lf 936839987327369254) (lf 79791760605869319544422404)) (node (lf 16040468651) (lf 8264852992934283558928) (lf 16040468651) (lf 16040468651)) (node (lf 59929625468997) (lf 9371783751342576058408) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722466349) (lf 140752454991910) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14026940559) (lf 3539313) (lf 104465416306748) (lf 14026940559)) (node (lf 93696104703966975552176150) (lf 8855364976076177129488) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1745107) (lf 113261912113206) (lf 1745107) (lf 1745107)) (node (lf 141303419314353) (lf 1099008065611399276) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10551960965571011592206) (lf 878304192522305566) (lf 140750642249788) (lf 10551960965571011592206)) (node (lf 1423172670715281452) (lf 7600896311467144855576) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 614427) (lf 8855337975369133785142) (lf 614427) (lf 614427)) (node (lf 17248985325) (lf 8707800026287440527368) (lf 17248985325) (lf 17248985325))) (node (node (lf 57727112224777) (lf 878307492667850806) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111478853765) (lf 131951999451166) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 8855365006862502707272) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 8781397866791225835556) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 801730897652367396) (lf 1597575)) (node (lf 128105521225897) (lf 105564055994432) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729796874311) (lf 7379562407478526738462) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 1008922872817385556) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3244369) (lf 1044931881982558250) (lf 13624270987)) (node (lf 1071961176731369614) (lf 7600833256674315042832) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 113813078204559) (lf 9371954888128416448552) (lf 113813078204559) (lf 113813078204559)) (node (lf 13503521126143666995278) (lf 122608298623038) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 46730922074131) (lf 3473791) (lf 140751448440912) (lf 46730922074131)) (node (lf 9076653869361651925142) (lf 9371657641756916432920) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778263) (lf 131954281152576) (lf 778263) (lf 778263)) (node (lf 1675405039932162148) (lf 6789149491433807593480) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 319523) (lf 11543085091) (lf 8781587032269226901566) (lf 319523)) (node (lf 17114341567) (lf 1008889885857775640) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 9371810782835944980538) (lf 1843297) (lf 1843297)) (node (lf 140204310388927) (lf 140749300678670) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1351813) (lf 3391789) (lf 8707718976887310499876) (lf 1351813)) (node (lf 15772000427) (lf 139651063988300) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 954849990474891294) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608430249) (lf 1062965519663857672) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961376916589078724614) (lf 3440993) (lf 1062942977796046890) (lf 9961376916589078724614)) (node (lf 132504104607913) (lf 6863008529720864587792) (lf 132504104607913) (lf 132504104607913)) (node (lf 53331750412305) (lf 8264961094718503436332) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718415) (lf 116011630624828) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671546515) (lf 878288798956634136) (lf 882806686598266936) (lf 10671546515)) (node (lf 106115288719529) (lf 8264916047727113371672) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023623) (lf 123159127523406) (lf 2023623) (lf 2023623)) (node (lf 17114783975) (lf 882802293115224072) (lf 17114783975) (lf 17114783975))) (node (node (lf 8412490009117514285188) (lf 12483584058) (lf 1153052362060709992) (lf 8412490009117514285188)) (node (lf 175926223028284) (lf 9372026936926361485336) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892581) (lf 1080966173204283450) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 91263491948564) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 828759099599945766) (lf 11208417415)) (node (lf 130304007577771) (lf 6715299469142098378768) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769480) (lf 123156577386536) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 950373881590972452) (lf 16040960235) (lf 16040960235))) (node (node (lf 7600770206283894702214) (lf 3342701) (lf 8781713122063677227050) (lf 7600770206283894702214)) (node (lf 1089973376418857106) (lf 900799095412162576) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132506252353743) (lf 8855392013067104190508) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107185) (lf 1044951124778221630) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101715094462601) (lf 1143997876692082712) (lf 1153052358839484472) (lf 101715094462601)) (node (lf 67624059232307) (lf 7084369463003828371480) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368585) (lf 837769591349788726) (lf 14564368585) (lf 14564368585)) (node (lf 2089211) (lf 1071931485487333384) (lf 2089211) (lf 2089211))) (node (node (lf 15503515783) (lf 16107724912) (lf 15503515783) (lf 15503515783)) (node (lf 1614019) (lf 7822194193255813709854) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1008911877701107776) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 936853181466918932) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110512261111941) (lf 3342663) (lf 1098969576328626214) (lf 110512261111941)) (node (lf 12819243151) (lf 92368640737296) (lf 12819243151) (lf 12819243151)) (node (lf 12249124504285802504266) (lf 8265006128515753967656) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13429734148748914294828) (lf 950360687853895722) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 1187977) (lf 3309941) (lf 129754184122428) (lf 1187977)) (node (lf 101717107957911) (lf 1080943083460100112) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 12214796342) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014896) (lf 1152999579059339272) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10671546511) (lf 89620801486878) (lf 140751447654460) (lf 10671546511)) (node (lf 35738356244535) (lf 837753101628162072) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056415) (lf 1008906378532192310) (lf 2056415) (lf 2056415)) (node (lf 16779215084) (lf 8707908112678497615880) (lf 16779215084) (lf 16779215084))) (node (node (lf 101716168335525) (lf 1008913531129298998) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670170696942895236) (lf 7084369466302363254814) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 8855446071655795523656) (lf 15906676901) (lf 15906676901)) (node (lf 3293461) (lf 765702100633337892) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155655) (lf 3490073) (lf 1153014974101405732) (lf 155655)) (node (lf 128104984289447) (lf 954870335869190202) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302181895) (lf 819742001653530654) (lf 5302181895) (lf 5302181895)) (node (lf 7449944167) (lf 113257751363660) (lf 7449944167) (lf 7449944167))) (node (node (lf 6198790635083801870468) (lf 3375437) (lf 7674728331454972461094) (lf 6198790635083801870468)) (node (lf 16040419495) (lf 756683907336044560) (lf 16040419495) (lf 16040419495)) (node (lf 61028197556295) (lf 9371846801737359360040) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057823917) (lf 1004417077522071594) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14027202705) (lf 3449251) (lf 1044939578966605886) (lf 14027202705)) (node (lf 101717107859607) (lf 86871619387416) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771141) (lf 113262180548666) (lf 134704738771141) (lf 134704738771141)) (node (lf 8255348851) (lf 792723703497785352) (lf 8255348851) (lf 8255348851))) (node (node (lf 1302673) (lf 89620801847326) (lf 1071986461069115452) (lf 1302673)) (node (lf 69823350956063) (lf 7822284261949826400280) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 8265096208204882935862) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544365527102) (lf 738668408241160206) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 1153022670682914852) (lf 7158066364012550996100)) (node (lf 8560081976655523119240) (lf 1008916280780783688) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259970569) (lf 864777997927317534) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 1004393985495842824) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187973) (lf 3359063) (lf 8560090984400371990570) (lf 1187973)) (node (lf 11879686289) (lf 100065222246416) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125265038) (lf 102266124582956) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192058063) (lf 127558315540584) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1243039678253408260) (lf 734173610343907344) (lf 1099008063262589036) (lf 1243039678253408260)) (node (lf 35737953558569) (lf 7379454317788934766616) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777875) (lf 116561655005256) (lf 1777875) (lf 1777875)) (node (lf 134706416615636) (lf 8781397851398063046664) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1400995) (lf 878301994438541356) (lf 1153052359242137662) (lf 1400995)) (node (lf 17114325179) (lf 8265069170114444247064) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457315920) (lf 954865381221695546) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9408965512754617893054) (lf 1044913185855340558) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617319431) (lf 3227955) (lf 8707800041680603316260) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 1144030866671910996) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107668906181) (lf 9372026940224896368670) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461640) (lf 116009885581332) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731956875) (lf 3162467) (lf 8560145027595900534826) (lf 9731956875)) (node (lf 11289920815357227327522) (lf 7379535378184181071888) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 62128917192781) (lf 8264979109117012951084) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 129749620514876) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6715326495144419672198) (lf 13087473688) (lf 1098979471933276216) (lf 6715326495144419672198)) (node (lf 105565532897448) (lf 102264782405656) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510288981) (lf 131955623329876) (lf 6510288981) (lf 6510288981)) (node (lf 66528306077753) (lf 801715504489578504) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10847144912192706764834) (lf 12885450816) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12953575601) (lf 7379454321087469649950) (lf 12953575601) (lf 12953575601)) (node (lf 1925351) (lf 900825486644019264) (lf 1925351) (lf 1925351)) (node (lf 3252619) (lf 140748897206292) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13745036271621) (lf 3506497) (lf 140749300875302) (lf 13745036271621)) (node (lf 130304007577765) (lf 6198817656675055681552) (lf 130304007577765) (lf 130304007577765)) (node (lf 7181295691) (lf 8264961092519480180776) (lf 7181295691) (lf 7181295691)) (node (lf 16040943819) (lf 140752454975524) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023080250851336) (lf 3342703) (lf 101166881407032) (lf 1225023080250851336)) (node (lf 34638441930791) (lf 927820693310636048) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080987069898670280) (lf 9371954890327439704108) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419347177) (lf 1062965523690389572) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 972878684850667656) (lf 878296495940796446) (lf 1071961172301299772) (lf 972878684850667656)) (node (lf 104466155454634) (lf 8264961083723387158552) (lf 104466155454634) (lf 104466155454634)) (node (lf 1007709) (lf 864791189114060854) (lf 1007709) (lf 1007709)) (node (lf 17114816747) (lf 8560145008904202862600) (lf 17114816747) (lf 17114816747))) (node (node (lf 22542605918217) (lf 17046683683) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336097181701) (lf 102265185058846) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315693637) (lf 927851479636213832) (lf 7315693637) (lf 7315693637)) (node (lf 3293455) (lf 792724804888477732) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 882802294994272292) (lf 1138821)) (node (lf 101716705222821) (lf 1144021520219095098) (lf 101716705222821) (lf 101716705222821)) (node (lf 13490512007) (lf 837756397210255390) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 1144037459110920268) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454317793767399558) (lf 3490125) (lf 8707908129171172032550) (lf 7379454317793767399558)) (node (lf 12819161231) (lf 756683910288834576) (lf 12819161231) (lf 12819161231)) (node (lf 100949364644900102929432590) (lf 92367030419496) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 1098994318964588586) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 3187075) (lf 936856486444400708) (lf 14027202705)) (node (lf 135802505322675) (lf 7379409281792660979736) (lf 135802505322675) (lf 135802505322675)) (node (lf 134154714497220) (lf 12483231802) (lf 134154714497220) (lf 134154714497220)) (node (lf 16443662515) (lf 7674584199774221926408) (lf 16443662515) (lf 16443662515))) (node (node (lf 1581209) (lf 878301994170105896) (lf 140753461166140) (lf 1581209)) (node (lf 69823216672799) (lf 900803493458673688) (lf 69823216672799) (lf 69823216672799)) (node (lf 778319) (lf 9372026953419035902006) (lf 778319) (lf 778319)) (node (lf 141304358985967) (lf 792727002435371022) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4630585349) (lf 3457321) (lf 1044925280483246116) (lf 4630585349)) (node (lf 1400875) (lf 116559171977292) (lf 1400875) (lf 1400875)) (node (lf 99135754527523827993837576) (lf 9371846796239801221150) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129453998121) (lf 116007604027400) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1171471) (lf 3359067) (lf 7674674290458467172394) (lf 1171471)) (node (lf 16174686377) (lf 9664299024) (lf 16174686377) (lf 16174686377)) (node (lf 53331750412365) (lf 113261241024556) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194319) (lf 17181696176) (lf 16175194319) (lf 16175194319))) (node (node (lf 2080563219) (lf 13087408144) (lf 7010591508201761865778) (lf 2080563219)) (node (lf 66524279136297) (lf 8264898033328603856920) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777815) (lf 139651399532616) (lf 1777815) (lf 1777815)) (node (lf 8121147495) (lf 7231889363602151653384) (lf 8121147495) (lf 8121147495))) (node (node (lf 10773348923201055662114) (lf 1008900885470511148) (lf 1153049061109858372) (lf 10773348923201055662114)) (node (lf 140200551833759) (lf 8855392002071987912728) (lf 140200551833759) (lf 140200551833759)) (node (lf 1153045214564909264) (lf 1144016568389828666) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141304358904033) (lf 7674701296663068655630) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 9597689991) (lf 3506487) (lf 8781695104366632828964) (lf 9597689991)) (node (lf 59927477723179) (lf 1144037463741677664) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311039013001) (lf 100066832859176) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080992019110232232) (lf 950352990869733412) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13892722831) (lf 3342691) (lf 8560172049193664806954) (lf 13892722831)) (node (lf 102816619585683) (lf 9371783738148436525072) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750363153) (lf 900814488574951468) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577312605488510992464) (lf 130856044576828) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10330428896601853558792) (lf 89620398833688) (lf 8707718987882426777656) (lf 10330428896601853558792)) (node (lf 105565532782744) (lf 113259898847256) (lf 105565532782744) (lf 105565532782744)) (node (lf 6510288969) (lf 15033368672) (lf 6510288969) (lf 6510288969)) (node (lf 113643491687329514818043960) (lf 8560117987306438590472) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12282306727) (lf 1597516) (lf 12282306727) (lf 12282306727)) (node (lf 17248559289) (lf 756691606870229022) (lf 17248559289) (lf 17248559289)) (node (lf 1990891) (lf 105561169952832) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 17181310996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926082057) (lf 3195205) (lf 8560118003799113007142) (lf 40134926082057)) (node (lf 11879669927) (lf 7084261372214724771856) (lf 11879669927) (lf 11879669927)) (node (lf 1053955576127045770) (lf 837761894768394280) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 122606687060006) (lf 1941613) (lf 1941613))) (node (node (lf 9731956873) (lf 3457393) (lf 1062950678941237304) (lf 9731956873)) (node (lf 93694038668630720082395158) (lf 79172890886160) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8855446076609906933904) (lf 105565330604086) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419347121) (lf 140751650029648) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3959644179) (lf 13087522846) (lf 1062957271447273532) (lf 3959644179)) (node (lf 1126004372998078634) (lf 7084387477402337886232) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007699) (lf 864791192066850870) (lf 1007699) (lf 1007699)) (node (lf 17249034485) (lf 8707745983091911983112) (lf 17249034485) (lf 17249034485))) (node (node (lf 57727112241161) (lf 837769597188259894) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115941660810297348) (lf 113260301500446) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 109959216463944) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 7231871364596804927524) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 1071953479344177188) (lf 1138823)) (node (lf 128105521160357) (lf 1008911880586788928) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 8855274911780210950174) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 8265096221399022469198) (lf 16577847527) (lf 16577847527))) (node (node (lf 1400971) (lf 3457359) (lf 96768432242730) (lf 1400971)) (node (lf 855780697633505422) (lf 6862963493724590800912) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 131405666967751) (lf 9371873823335123632168) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438324303) (lf 14161412156) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3422740499) (lf 3383707) (lf 1044949474571255888) (lf 3422740499)) (node (lf 135802505322663) (lf 8264852997332330070040) (lf 135802505322663) (lf 135802505322663)) (node (lf 729111) (lf 113262583201856) (lf 729111) (lf 729111)) (node (lf 2007157) (lf 1153011673687425032) (lf 2007157) (lf 2007157))) (node (node (lf 1843393) (lf 1008913530189774888) (lf 1153029269497610302) (lf 1843393)) (node (lf 12953575607) (lf 900803496411463704) (lf 12953575607) (lf 12953575607)) (node (lf 1827023) (lf 8265006138411358617658) (lf 1827023) (lf 1827023)) (node (lf 141304358887615) (lf 828759097989333006) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1122437) (lf 3260715) (lf 140748494700580) (lf 1122437)) (node (lf 10994736881380117200906) (lf 131954482479180) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128106595147973) (lf 86869472280606) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751456828358694338600) (lf 936823495659749384) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 43431850270727) (lf 3318163) (lf 882798990016872490) (lf 43431850270727)) (node (lf 106114751766697) (lf 131951059927056) (lf 106114751766697) (lf 106114751766697)) (node (lf 62127843434569) (lf 11543707692) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773452495) (lf 1062965522885083192) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893331) (lf 1080971122617221136) (lf 1153025970157371442) (lf 10268893331)) (node (lf 66524816023577) (lf 6715389545532692463640) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827015) (lf 16107044940) (lf 1827015) (lf 1827015)) (node (lf 8523800631) (lf 1153014972222357512) (lf 8523800631) (lf 8523800631))) (node (node (lf 125905692598437) (lf 12215148598) (lf 1153051260938453072) (lf 125905692598437)) (node (lf 35738356260921) (lf 1008889887468552216) (lf 35738356260921) (lf 35738356260921)) (node (lf 942183) (lf 954865383637680186) (lf 942183) (lf 942183)) (node (lf 17248821441) (lf 90163980304404) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134610055) (lf 3244349) (lf 765703200144965670) (lf 10134610055)) (node (lf 1351139265865949226) (lf 5829855753602429288464) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 7969930299079227113608) (lf 11274911784) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742795) (lf 116009483075620) (lf 7315742795) (lf 7315742795))) (node (node (lf 113810124955783) (lf 3342697) (lf 1153035865225297962) (lf 113810124955783)) (node (lf 837769598262853778) (lf 8855301925681393827856) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085573321) (lf 94566053675052) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107241) (lf 17180647484) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028832560971784) (lf 107212585238552) (lf 1153035866164822072) (lf 10330573028832560971784)) (node (lf 34638710399003) (lf 10201530392) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973286937) (lf 17046683768) (lf 5973286937) (lf 5973286937)) (node (lf 8523833459) (lf 936823494652952584) (lf 8523833459) (lf 8523833459))) (node (node (lf 127005875314855) (lf 15033983072) (lf 127005875314855) (lf 127005875314855)) (node (lf 565315) (lf 6862963501421172195358) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 927847084408291392) (lf 1990819) (lf 1990819)) (node (lf 3514795) (lf 129749620326420) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187370119) (lf 3342661) (lf 1044926379994873894) (lf 110511187370119)) (node (lf 12819243175) (lf 8855148803294062952464) (lf 12819243175) (lf 12819243175)) (node (lf 100344827939109294114947140) (lf 7379562412976084877352) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429734148749317144620) (lf 116010289283114) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731956873) (lf 3178869) (lf 107763951239228) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 8855446040869469945872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728707) (lf 116560447045686) (lf 1728707) (lf 1728707)) (node (lf 132506789224625) (lf 6272532570977943535624) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10551960982613777399830) (lf 864780749256523806) (lf 1044949469739221052) (lf 10551960982613777399830)) (node (lf 173726931304492) (lf 7822257240352062128152) (lf 173726931304492) (lf 173726931304492)) (node (lf 1007643) (lf 900819989085880374) (lf 1007643) (lf 1007643)) (node (lf 140754267570412) (lf 8781587002582412951560) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 57728185999369) (lf 100066497495094) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026937276696404162) (lf 10604183582) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638241445) (lf 927851482454802504) (lf 15638241445) (lf 15638241445)) (node (lf 3195157) (lf 1153012775078117412) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 828752495416639524) (lf 1204363)) (node (lf 128104984289417) (lf 1144021520621748288) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729796874309) (lf 864777994974527518) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 9372026976508780085344) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3375445) (lf 1062946280492073002) (lf 13624500363)) (node (lf 1071961176731336846) (lf 7822194185559232315408) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 131405532717199) (lf 1080956277599633448) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503584176538450182222) (lf 114361021128784) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 46730922074117) (lf 3506559) (lf 1062977067220303976) (lf 46730922074117)) (node (lf 9076626847213796245654) (lf 92369177608216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974919) (lf 12885884992) (lf 974919) (lf 974919)) (node (lf 1675403390463279188) (lf 747672308961034248) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 352291) (lf 11544059948) (lf 1153035866567475262) (lf 352291)) (node (lf 12819325111) (lf 1080947480969445400) (lf 12819325111) (lf 12819325111)) (node (lf 12986944728738600517712) (lf 900822185156345914) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099734106334) (lf 7674674275065304383502) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1613957) (lf 3440941) (lf 1153025969217847332) (lf 1613957)) (node (lf 102815948431499) (lf 1008919579315667022) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147913) (lf 8855446048566051340318) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 140751649439752) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961593089371192508422) (lf 3473761) (lf 1071950177185005610) (lf 9961593089371192508422)) (node (lf 132503030800529) (lf 7379517363785671557136) (lf 132503030800529) (lf 132503030800529)) (node (lf 62127843434513) (lf 8855256905078282829868) (lf 62127843434513) (lf 62127843434513)) (node (lf 9372026984762366017742) (lf 116012436029500) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282159251) (lf 878294296514854936) (lf 936849882932019256) (lf 12282159251)) (node (lf 106115288719513) (lf 8855211858086892765208) (lf 106115288719513) (lf 106115288719513)) (node (lf 1630359) (lf 131955220676686) (lf 1630359) (lf 1630359)) (node (lf 17114783927) (lf 936845488643768328) (lf 17114783927) (lf 17114783927))) (node (node (lf 1026913085091496068) (lf 12482797626) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 175926223028280) (lf 1143997876692516888) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925349) (lf 9372026955618059157562) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 96768432095252) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 96768163807270) (lf 13356032135)) (node (lf 11611234469) (lf 684626313297985552) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443753096) (lf 131952670539816) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 1004417077119418404) (lf 16846266603) (lf 16846266603))) (node (node (lf 1187857) (lf 3162479) (lf 1153051258388316202) (lf 1187857)) (node (lf 8929061901273685835922) (lf 7600959357463881646096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178595473) (lf 954857687056285740) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074417) (lf 1062965523287736382) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12416393353) (lf 1144021517937393688) (lf 882809985133166652) (lf 12416393353)) (node (lf 67624059232299) (lf 7379517368183718068248) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564368537) (lf 8264979114614571089974) (lf 14564368537) (lf 14564368537)) (node (lf 2056435) (lf 1098953083654209544) (lf 2056435) (lf 2056435))) (node (node (lf 127005875298439) (lf 983075) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630403) (lf 8264916051025648255006) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 9371954901322555981888) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 936856480001851412) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92919001391241) (lf 3375433) (lf 140748628918310) (lf 92919001391241)) (node (lf 16040583345) (lf 6715371526736136437776) (lf 16040583345) (lf 16040583345)) (node (lf 12249124504285601153092) (lf 864783495485456424) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175177963) (lf 116009885728810) (lf 16175177963) (lf 16175177963))) (node (node (lf 11879456905) (lf 3252619) (lf 130853695766588) (lf 11879456905)) (node (lf 135802102669491) (lf 9372026932528314974224) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 139650191573046) (lf 64327135043605) (lf 64327135043605)) (node (lf 8892402629997261095088) (lf 74770817384456) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12819095703) (lf 107212987531294) (lf 1062977062656868412) (lf 12819095703)) (node (lf 35738356244511) (lf 9371783742546483036184) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728715) (lf 100063611813942) (lf 1728715) (lf 1728715)) (node (lf 17181868268) (lf 8781695088973470040072) (lf 17181868268) (lf 17181868268))) (node (node (lf 92919941079177) (lf 107214598504502) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276495052932) (lf 819741998700740638) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 9372026963314640552008) (lf 16443547845) (lf 16443547845)) (node (lf 3277079) (lf 7010528450110397169700) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p37707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17042ea8f790bda4ab40da81af005200d40f48f6d1ee648741fd52ad85d63c3c0cd8817121e208c95685c90b82087432486f51ef5498616b82fb1e460bfc17e82e125563cfc1758f0f03360044012811105a63c0401892af1ef2498439384fd024a1fec472881d036a491c0d685e51eea078c7b986eb04d2040c160526185d63c3c0cd85dd0be606d47b988170c1207a493052af85d63c3c018819b0bda06d440b881d121e239441187fb024a13f427f8f6d255e17d495652af85d63c3c0cd8e351c720ff490e92ad9ee618240f481c685af4aac0d482eb1e1e066c16c82d70e1e04447bc8f010bda00c40da881d11ca1fec090814906914aae1758f0f03523cfc9528f312553092c7ab52a59eae0bac787825125494a9e12582511e624a967ba80970cc64a6a951c2731eee3bec30592a18096073294fc355046608c42da800503994a7630885daa537096c12346778d8619da94cc40f004d4a5e1eb84ff07dd4a560cd81aea52706a400c82daa52320d447f881b035d4a3e1bf837d17c9470e32d91c2a51b0bac787819b035a4a2e1758f0f251300c478052819eee182c32d9280a50f20c44118233046216d400281c8a50b098c123464da43a150c309864ca50715742a148d5833617940da405f80be0782175c2eb1e7d1efe47f88d486eb20c43df885306e9108e2fb8422a503067c41188310392001411a527f922e240293ec8350f8e48f293dc65b1eed1ef63de800a8f831f04005527991fe215a1b9c12106e605241da834891fb067417381c7038a182c0258f77051a3bea421c24908450fc61eb85eb09fe0fc2404c90f10851f660aa87d91011236638f8125118f1f3c47e46778caa181c33b41bf834606fa33bc6770b76236448788c6837f17dc0df5277834606fa1ffc3ff1ed9016e02d8542a4eb0f741ff527380be150a47dc87311ca23ea938c6010377068c0dd526f8c02490e0d1803d037d23760d192428fa71f4c46e526d921e208a935c1a30082180c0df52698c1e19223e3c7c7104d498e92f86591076233e2dd87d3119d497e32c8232a4b7197c330858483bf176c01381df0bb6009c3a0924f828a0c8271bc7751ef538ce488883285d70bac47bc1fb0fab09940dcc1a3007a06e23e5c26f1e611f0e92c88528383068c0e044238346108a175c2eb1ef20994383c1a30c02108e01e81c088331bbc7bd42eb9e4609940d1925f05d63dcc109925a85d709949278f4d03da18243a385e11e021f0c31b841724c61c8447b87bf104609949278f4d0e8e178478081ed0c121f0c31b841724c61c8447d87cb10e618cc17582e905ce1c5c71b8e331c6a499c7b683d70066108c20c83f10a4a22ac3ea88951236143c3838cb10cea3dd2933c3dd0082180c1fd470791be231c36086090bc2067471b85fd0d1a194c32e86630b763ddc7988707247a1e1434f8463091549963cb87baa4c713f427f8f6d24270f74020860307f91f0e132924f1e9a1d1c2f08f010346234c3e188f90e4213fc7b680412425497e791819d1e0209949278f4d24be078c1098f730bc21d1c304926309fa13fc7b683dd0082180c1fe84170c6e498446852639e46497c1098265249e078c7918f730c123d343a3819d24c2178447b8720a4bf3c04132924f1e9a492c7b685eb09fe497c7b9874724c61c823fec19d038d1f3e3e787fca4c707b4304819d11ee49863df8823038d497e132925d8346496e2fb81baa4b3243c4185257904a244442252558a5e0c82929c55d0a1921c647f8870a4a31c3c16e524f807a083c926c1a30371492e0d180410c0606f2924c8ff1035491e2f4803103694916335809f048d490e300870f05ba00440e052418f8e232c2dd523f9062243c46c523d833e012c0e4523b8fd248e648b880aa46f17ec3bb52358e1e1c9a918d237246a48c426184ad15e948de91b923115c612c456f5237a46e37b42598df4a46f132c25f8de696430cd41958337164148d626884c509723812919cab916ae01ac696523195ce2bb425b8adca45f011c30481c8a45b027c2c2522b8e5a1d44914c3bf244f241448388628b5716542d585a90f3e160c250522591e22212328cbeb17ee18ac5fa464f8ca216f432752238b2a13d42ad8542a443165c8ff521f833a066c0cf8fe4a43b111c21b8542a43743b436490eea433199435f52178eda1dac2ed445f8c12072a22cc45f0a56116290ac1a32427180c0e052118f2a1eea332c6670cca1612907c4690b0a1994254520d8ac6059a905c8bb2413244c450520788c611e244cc46b09511e6e2cc85430f3616123ebc7d711311476291851d0f0948163b1920384720daa900c59509ae47fe20584a6a3fb102c2ca84d7094547ee3b487a2a3f31d8c3be51f78b321cfc3b487a723eb0a341b551f38b261564095833702f605548f8c80b122e20028f7c59302da1d640bc91ed8f0a47ae40988c3123d47a63a085daa3cf181c32d869ca3cb04f40c151e3836e190c11251e18be6191a8efc6830d16176a8eec08508b5476e4f289e10bb547662ac83310e99475e1c191cea3ab1b1c362917ea3a716342a385870b452bf62c485a5098e132457e51d196ae347c1948cfca39f04cc0bb51cd8b12132423c51cb8b1a134c2a985a6a39316242c684c9238f154c2cf51c5813216128e1c19f06aa08ca8e0c19b036146fe2f385ef20a5) (ReplayFast.packedGroup 6 0x16e616b8f49058a3de438482eb1e1e0dd47b2819b04e609bc13a8efb1e463ddc176804b0c160b1c92b81cc858b0bac78785b9058a17a471b8f748b730dd47b282d71e920bac787819b0b6a117c79182ed0b723ddc13a82811e623bec1b0804b039a2094488883325563d5a2dcc2d71e920dd47b28cc305d63c3c0cd845f1e4616d416b8f4906ea3d94176865b1e6209cc77d804b039a209448888450b720b1a22fc26f04f649ec79842c586ea3d9416b8f49058a181422f82e105da0b8c7918f4d04f6080c7bb86071ee617cc32482b3068d117e30283751eca0b5c7a482eb1e1e066c22f8f7704ea09ec1408f311e463bec1b086090096024c7b982370be61b7c41a88ff104e07140f1864888bf16dc1ba8f6505ae3d241758f0f0336182c791826f04f23cc477d8361012608dc41a88ff108e0b1a162cc4d1eea117c1628f7688bf0dd47b282d71e920bac787819b04ea09ec1408f311e463bec41882ed009620d43e381cc858b31347ba83751eca0b5c7a482eb1e1e117c4888819106621144188f31058a330e1a98f56858b0bac78792bd05ae3d241ba8f6504de3c8c17682eb1e1e066c1628003036920c60cd8361049a497a22fcf7b104a0dd47b282eb1e1e117c7b985f30dea20c47a681c725463c8a418c6f50be631347ba83751eca0b5c7a482eb1e1e066c10e86490c2a3c8c17681cd0002012c77d82731e6209344188f5688bf0bac7878f572512117a626d28b189a3dcc22f8f568367066c0d9445f86ea3d9416b8f4905d63c3c0cd883104963cc4139826f1df63c8c02582ed03d2117c95a81b2989b4a2c1ba8f6505ae3d241758f0f03361bac7ab883104963cc4139826f1df63c8c02582ed039a208c4878817049206cc0818cc303c60b02418c2d71e920bac78783751eca0d4c0cd81b5102e243c4118831046649847988f2304e60bb49508efa8f970734002823686eb0bac78783751e624aa462688ff106a1f2c79f4c4d989a078c1758f0f0336209c79f827704fa09fc7918efb1eee0794025860b1e9a07341e182e1068d31366268f2304ee3cfa626cf5706ea3cc41758f0f04960dd479882eb1e1e4a340d788171df6243c14a928086eb09c479f42d785ae3cfa1b9c663012e4a120e3c2e70c16071a16bc1a906ea0b5c6268f5685af0dcc1388f3105ae0bac787827704fa38e479147cb84fe49ec1758f0f033609f494f437585ae0dcc1758f0f06a20d8c7988f5704964acc94642d786e60b5c7a682eb1e1e079413b8f2286e71f2c1758f0f1eae092c798810306ea0b5c7a682eb1e1e066c04b80ad005200fc7b685ef04de0dcc791882303ca38d2930c26f25563cc246ad27910351f2e66187cb06ea0b5c7a68ca918960cd465b47cb8f960d441758f0f0336078c9308f3125223c8c46a9286a523078c9308f310f960d441758f0f0336081c7b985e504f63ddc32d929104651f2e3e58cc387a23dea3e5c1a91eae313416b8f4d1eca0edc1ba8cc306aa3cc43e581e324c34a3440b890f104649823e5c2d71e9a0dd40d487cb189b0bac9538f0e8f970edc1758f0f189a330c0f283550f963c8a95fc6eb0be24a8e30a82070c914a7e20c8efaa4c30b5c1b98f4c86eb0dd412d8f3091fb1844388830f0f2a1d0a1bac24905ae3d341758f0f06ea23f4791437585ae3d341758f0f1eae09240cd827904ee3bec7b28093076e0d541ba82309e03196c20c48fd83ca23f413e8e399df606be025819b1c7207242d885b5035e4aec20c4e398336208c412890f1222205c41981af0b66106247ec2eb1e1e0794124819b1eca0b9c7ab929f11ab243c40b928c8b5714ac29685aa90b3239442c4419812608d21ffc3130a85071e0cd81e5038d0dce1758f0f04de09c47918f6503ca23f216bcf3f24c23d5c1b982fb1e460be47b282d705a20bfc17e82e11e7e0bac787819b1e0200c495f8f3107fe235412482511eea198c13a82731eee106477d860b0d1a012c2f881cd1ee6208c0f48e35921e205c0d948d5a57e3cc41758f0f0336235440b890f104609d495143ff85d63c3c71a8e390bda17941ff48d585d63c3c7808031033638d471c88d4a57f0bac7878f0100623d5c0cd8e351c72092c94f890f102e23560da88d50bda0ffe7b983ff1ef14a7e4118831253d4aae1758f0f0496066c955464d8b6a07321ffc5f30c990dce1758f0f07fe3dd41b992bd84a23d5a1b9c2eb1e1e4a241758f0f06e64ae47bc85ed05ae0d440cd81b5103623fc42b83771ead4aee92c8816a557470c9558230a57306a438782daa56f06a438982da90eb22dc43a43ff9e7e09a41ff52b5a4da205a959c817121e20c41758f0f033609fc93d823291ab0bac46a8f0ea563066c0da52ad8352170416d43ff86e63cfc0d482db0b82173c20c868c86e7007c008837304923cfc08180ac86e70bac7878f0100620b5c088802500220d440cd8f57255a3dd41b98f790bf20ddc42b88ff10361fe40da81250bde13f41ff437385d63c3c018819b0bda06d440d881d11fe239442b87fb06e54abe206845ca55b3c040888f3f255a05241a482ab06954ab61758f0f0336491c40e88e50ff600c409052ab81263ddc1408efa8c9b087432642d79e7e0b5c930c3cd1ef51936393834f0abe193428542d785ae0bec79182ff05fa0b849558f3f03520bac787819b1c6a38e493082dd24a2)) (q (ReplayFast.packedGroup 6 0x4e0e2068542a7030f94216537f82ea15d4245537d88c611da9bdc12d238f154c2c681552586471a9bcc55323a61f663ec88c4a6ef4bcc3a6537583b618829b9c037010d4d16085808ea64717243244f77825a0bda626c4f50e4a4c8a350c7250e461a82217c631085d230633f92ee911f028401348858b2e102c2a1443f887e150a440c8c3111d201e2019207085a220444448038b321da462645098b1a3ddc46088bd1186241c4858803268910be27a806f0ab20ce49b985230a3e0554402880711e2230c442890b085e1d4c1f187170a114d162ac833900de18c49a245a38b1a168a9b9c4f50ab20ce431893710ea2148448488f1110a10bc1f1850aa6e3156419c806f0c624dbe0aa845f0ea14d062c9812b02ed23be2cc886310ca241c478890511de1d4436987290d1e1e7a913c4b526810ee691383b8a4ff20c41df480b8a2e202a448d27f11214db642f83bca6d71d843af85daa6d318b439687509107241c4415367868a45229b1c68526c54d962ab8154a68b4d140aa53638cfe176a8ffc6af23fd4c162c893048d4b1ea43ae86a4a6c31d741d8932aa60b1d64982535f8ea2240448ac9170b2224543c2534b8b321ab49a546a58b321a92423c8ff108d4d764228750a6b71d642c8838b0e6e1e129acc38d1987330c9abc5170a2a47b29aac4fb0a854d4e39f85990d1e0eb43d353518aa21d641c68cc2865f0cbc9a7c7310ea14d36318806d07ca10ca2dcc59b075e16e29a5c3b10f4547fe2cd80db23fd140e2798502a69314241f9868ca68f01b47a253038b264c0a405c593077e217c4318917120e202c4828177268b148c3a853438cba4bba9a0c40308614c8636a8905120e23b2984c3870e5a0cd42c9812b26424c223e6c00b116e1f3299ec76326794b162c992c4a67f04ac0a9450d89ea143299ec3a726554cee0348154a39f164c1c791ce8c0b1664302533983ee3c5a793c43110d7489440247f390d61fca78acf7f1e2a07a47934157922e22420a7c1570a2e053a99bc7b325d14cd694088e8a657166499553339096217a998d2c110c54cbe318855500da100c25c8430a65b21a41e0532b8f521ab43d1532991e223ba964c585259211ba993c62d0ea14c960f38f38a6470fcc2845321922e4c7e42f83bea63b136491052bf8b264afa419c37f02560eec4198efaa6371af49005319874647dc9895317871a47b62c891eca62b4bec3a64f6d8b223db2989c59b0286060a988c7b505660f4a987c0af01c94c36149834f06414c2e2308584a613202c48a81770aee1e1218dc45f0e990c6618c854106354b3e9678748a3db47b40bb53078e7e4b962cc87ad25c918161d18604a60b1cb41c08f6ca60705dc980c833077d4bfe2c8872d07021d643c292fd90620ef297dd2091205494e27a9252a5f313cc1f28500a5ef00dc056484b922e212a97ac6b325dd4bce9408900a5e3100c453c917114e1492977c7390e7a176a976c7790ef619742fc868ca50f4a1c1df52618aee4982286c55f0a194bae38b874ca5d3165427085610b5d21a64358868a5cf247444bc8f1112d4b963ae87a0a5c701ac0aa52e18b1a1cc43ac838b0f0a4a142d152df8aaa4b763158750a5b3485c96c459f8a9e13342cf52db89f2161296cc39f06d20dac1688f78a5af133c96ac06b00054b4e8e28026a5a31d7c3bc44df89be129a967c51f08614b362908150a59701ac0a852c98cfe1d843bb52c78a9e133c2d0528d90be219c48b88c3101623049468176a58b3ddc09588c502ee20564358814909b241c42652c3917a4b064838802a57f20dc0bb52bd8ec61de2959c2c306d14aae42f8867122e230c40588c102ee15a42d14f3f870a3cfc93d483190622452944d289101538d63b387650bb5204e4098e3507794aa62cc876907521e9a953c4f50a194a960998efaa54713d428452a19186230294fc12b1df502462cc83b10d5a1e92047c08f001a0242948c59907621e82946c5170b454a2e35986b90bb51a96356879e8d431a8435285da998716446615289922e22e2661c5a31172245c405891519854a1e4608e359186219a450ce3511414a1645c9281922e245293dc5910e6e0e143c252799172474a930c5910e6e0e3c3c24f79848a176a7bbc5530b453db63c28f3f922a245c42f83ba9e47102c22e4efb8b260dfc0b681769103244c44048a3920e228a71cc4f30a8e141471bd20b23a538d64898918998705dc2918784989b0e9c3d048cb9186204a424c06301d5211646088c3121520de1dd8833901620c648b885e904f04ec39f831c836300d40d848238aba142a40dc3370ab205523e5c0731046243c3ed464d8c3e18742a146058ed216e639f87a080bf069430f805e8007000c79f445f92160dd64618806858f17c432442c58be619220dac5f10d19000e1ba8f6505ae3d241758f0f03360b147bc85ed0e120b1c1a883611e62069c139826f04ea3bec7918f7700960bb430581cd104620944878911102e21141648003254a06d2163c2d71e920b147bc870905d63c3c2f6819b0b723cc41638f2304f609e422f8f771df6024c11b883511fe206c42388cb0596000c00481b50b7609343038f75257e3dca163c5b91e620b5c7a482c51ef21c241758f0f06ea3d940cd82ed058e21244728829106e181477d82811eee196c30587ca8c0b024c025864d046d) (q (ReplayFast.packedGroup 6 0x3292a35c193154148be034922ea8d34ac4a33c87710412a7e0c98a9ea8cb064c54946b78d6e1ac42ed54638bf60feaa2ec79f0f421a3c1bd945d091d105620a8542a8c304cca01545f81724f2a9e0c5012782120297dc50125f61d22a2ec89b102a05e2a17d42f02e9516e40a890ca8b3242ca2bd2a10b4551563b487a6a8a714f422e545188161282a27c57308f9513695085a491831a14460544b807e0fe2a24c5ff07f9511e05c8178a88b100c94640cd819a009aa21c1832883034406a8026865f18c4197543f880638e2a1ec3a30f4d50ee0368631259d4d660b6935889bf1abc26f543983a20182a1bc2d10e2950d6295853f02cd50ce3019274a85750ac2815431912e22faa17c521091550b6257928ca8570f8c22d5429871205b49c854278aea05d2a12c40b09d9508e34787a6a8431974346541f80a60892a0ec53d0951506e3ae87a927c54f6603593d8a83302e446f5417871a4d02a0ac03f07f521ee2c8812d0e6e21ec48f8782a82712249738782912b4b0444a5411812a02b2a07c46108ed503626c93cea7bb188c4418430a59b10cc21884ff259910b62ab87170a1e0f8c21993dd0859502e0eb87410c41502601d8088a80f1cfc1d787a6a5231d7494854058ec64fe2a01c16d276150060278088a7ef1cb49fb4e39817238e29ffc7690f414ff63d0879f06f61a3c0bd848d27f7225c40853f98ef61de42c285f90cc21a329fbc6950f054fd6311845aa7e715d423c53f18ae61e0a9f7c5770f094fb6121836aa7d7471405653e990024f9e91c928124c349848e753e58f561d749f1c73f075a1e829f0c55b0b5d4f7e3968782912b203c44a8e38a7bb14843a38154a7b700dc056801701114f662a9862b086610c4290851f02a213fc3a453d78eb24f563968784a7a71c5c95353d18cca127c237534f86624d3a9e7c40b09454f36096833102a94f2e201848aa79322b446953c780760fe29e2c62b259d47be0a291eea417482c28053c3a50a168a9e0c88d114922ae455890aa77f22ac48f53bd89121b2c3ebc7d711e54ee69dc87a6a77704f401353b98d1e123a9dbc5530b4d4ed62ff83faa7674bec28053b18eb20e248f653af88c6122a9d6c57509154eae2f291c0a75316849058504a74f04f408d53a58bfa089a9d1c35d10b94e863ae87a2a73f1eac302539d8bea0fea9cdc1cf053d4e660e78320a49f0754927534d8e2e4762955c8a925564d341f187170a1d4dfe3de87f4a69305549609348a6f71d743d05351908a169a9a6c62b0ea54d2645e85a6a5c348e4963c8b90b4d4aae44188a90c5610ac28f8750a5371d743cf46a18d421e7a946c4630911498e0e78318a4bf1a5424452478056047403987c10fb948be196937aa42b00ec285520f828a47de02a8542a3df04fc0134e398b1e4dfa57ec4f52691245e0cf92629227163457e49118b1a4aaa487c58d2519241e0b69350920b15249a648ff8b0e38e247cc55125c123c62cb920e91cf00f490a48e5873e47da46fc38d23dd137e2cb84de91af163496341b18bde06c2466c1a7253510660ce8418919307bc91748c3833e497a45bc19b248d05e62c98178838b06740e245a78b1a169a166c1a105990b260d082c88597068416541c9833a07220e6c19d039908d60cf82348463067c1184233833e08ca11bc19f046d0fb61eb83ec87df0f5c1f7448b8b1e122a282c4f30a09140627985008b4b16342d247858b221e120bac59302e905ee2c9817a8f0f16443c347838b221e0a3c5c5910f1512462c78490891f163c24744898b1e1222246c58f091906b60cd81ac9157230c455487b918621ea3f8c8c30fe11f1647f87c48ff323fc3fc48ad922222b23e0c9110f8122d648888f890df24444374855922221523fbc9110fed20664888818911b23c444647ef91e21fba417c8f1105d149648385249153241c482487d922621f2444c913111120f6489883c90bb245c45447d190ba1f42459c85d11cd22c642e88d690ef217443b4409916e10223f3c8b70fcd1f7e45b87de826b239409a485191ca21423fdc8e50ff51ef648787bc915f243c46f45bb919a16ea456c8c90b7515e645a8578915722cc2bc48a9915e15e243ec8b10af11496455852490f722b4292487991521492204c87b08111ffe43c84088fa321f420441358ffe04d2005c7d100151f263e4800a8f8b1f1400553978e5a4e563ac931782da4c5a9c9c609039706740e5459f8b1a167a9c8c13302ef164c0bb538f8aa616862c685a0a71b007c16e538b8e1e046417e82da8f1316443c451d98e6247628ebc59323ad47fe26c91fea6571d74995482389ea208a1f8c03307e13c060cf8f00a4a3180491a51fb835249427a4c59923f522662cb889887ef0f741fb43fd87ba0ff238ac4f90e29046e27d811a837b068c0de41e1834a07822d7c5950b5d143e27a850e8a1713d4285446f87c211ba1fcc3dd07f10fee1ee83fa8947165c251441587be1052123c1a7048d12962cb84a48943165c25044a78b2e129a254c59709511e9e2cc87a68f3f16643cf47a38b321e8a787c2eb1e1d0b5e16b8f4885bb06a416e42df83520b7a16dc1a905b50b660d482d88f4316643d047a58b321e929c4c3a126254c1e1cc930686e7069c1b95245834e49128f2c59b23c94d36262934ca70f00ec043538582860eac0c1c59b0305) (ReplayFast.packedGroup 6 0x11f25a0c5f316814ec65f98d511a16353c67c8b5302561cb49d854cd8496428aa65d29511ab23541bc54c98d1202b2a63c73719c7338c2d054c58bfa09ac0e054c38e5a1cc456154c1825a054a281c3e50a0552fe3a68845908a1682a5ec72d0e622db2a5dc72d0e623632a5cc12b180d08c60498230a96f15a42b391eca96b0e4c90154a984720db2a45c2410bb551f63988cfea8eb102c26c845ca8df134c2d25369870604cc48883baa6870fd4411533b894e14ac2d74ce5a9521152671c91511713386944946499bf0cf4a3a43958eba0e549a192bc99bb21dc0054cc580d203aa5efc09b004d2f7603c8026968317c43bf4b3f8c461b5259dc0db09512506654819712812ce637885ae966f1374582c6af0e0526a639f94a0928325046548189166e4c1c5828ce3167a2f7c6738ce50f6a04ac396933b13512c16983818917ba2cec59f8b0516862d042c387b5120e4cec59c4bdda60e06249b48bdd19c2337466f812b0f6a4cec9cb8cc4a6d3062465a87b526762f4c9838cb927b2522a99dc763072232fe9b492bc97c30e5c9884b37a91a32cc0c48be116762c1459b94b316852f866588be10b0e51ba5f1c33926752f860c98189197e2f8ca3e8be10f6a474c95e88bd0e2e22a48ec4cbf8ec632fc3da92bd19d70e4c1b4870f295532fe6758cbf2967474ca58d3e7117152be0299372999f13242678ccea95b0e4c1b454ab85b6007c00880aca91b500c3d6875d0ef617e439385d70baa5232a54c03b24e9529ea0187ad0eba1dec2fc8599072a3d241b592e50cba069c29992ef294b0f842c254a3867a0af41e954a18d5a1e92a4fc8b1001552764d585a2a9371ec41ca94998d5a3d22a4bc84523a5525646287f301d55246159839307a551962c385a0a7b34a248e949419952065c4a052ed8e2e4af2552c75d078a4bb43d1494199662cd4654894128ca32c48e588bd2582220c4548cab154a32da66dd239285132ee2a08182954b134c9ec4a9fa3a626ae1c489a582da22e491c9390928332a44a08cdb134a32ca4d4d395198d269659a852d154a32dc6588189134a51944d48bd283f30ce4316806903f126a6269930723a623143f988bd115222ec90488b90b0e13cc2c6852f0a5a105c0959487189626ac38b85050a02047c08e83d7153e26a465c4a9f8a5e14b41c893989357134c095948718964c1c9409239153e0f249cc49a5a3a626ac45e88a9117248e4a01871723b22694a3e4aa5878a4b945524941928232ca427c84f109a232c4d1c91b24c1250665489411976336c4d1542b839e312a4d1c9a3166926be0b6838d0eb2330a4d1cca92856268a4d3c72d0e99268e4d39465239622f445488b9247206244d19495292126a60959239282e1cb44d489aea92b1d8c1c8836905a2494465b8727290217cc62582ab2927073c11249a3a39622f445488b92472062465b94811896268ca48ccb917a6522ea0b8ca693471d8c1c8836b06d24af40d382cf07a2268c65c80970e5a1d240e78623291308ac03c807d004d50ae65489a728ca32c46548cb7285632a4a39c18917a550ae2c384f3239622f496088bb2412222445c92812472134c38b858d0256521c6258a9f0792268c4cf8cb90e5a505c4538ca708021d8c1b583690efa0914168947302a6054454a942aa8e719bc27f848119592a7e3bc92bd0eaa522c666816d29124d0254ac63d0c86176a4d7c8a70e921d34312814d01ca02c405c80b5135b1f4400549a7934e472c4d5c189194a22e49409239197249845e949a7953e2a5493c4941928226c44d7948c9283269c4a089432919269ea3589a7135a26aca4649a7a60e474c45c88bd247222a44d2947d23b22f8a4d2d30728e647644d289a7291b0e74a365473a60e26d44d98cc128da0dec1ca939102da332aa36d4030eba1eb49a1c77b0bf24b949a187a2a8d71c5ca01c7ad262f1d743bc4cbb99b60f141e7948d154a2cf4a358ce703122f7c0958cbb262e1c5ca018cbd067a312ca418ce4a80732ec98b9403198e1d8c9b4c3690ef61c3c9acc5f90e4d4c5e95e8779198e1d5498b4cbb8e5a3392552c325154a1c5c9ac8b3b153e33840c491cb17ba22e445e812b24724a04960815524c201a465d833d18954d6659a91d3117a22a49ac833d1896520465b5359864a51b465b4aa5879e2a9459d8a9f19c2062495e91cb17ba331445c9239282d2a961e78587154a2d0c0c492bd160a1de459c875526b12a968e988bd11520f3c3bf866f064a524419e8c4b29262a949b49472a927474c45f932909a601a436a93790c5a04ac5f154918b0e0f3c95e946f996e329c65288f919712a56940923928de2a549308aa4a91b0f3c1e28cdb0eba4b943d1873d0e7252344d889af0ef61de4a47c5f90cba176aa46c3c525ca1ca41e7875d260e1de438b948d16762a7c65d8cdf239621148ec548d864a474c45e88a90e9a32daa45c72d0f0a52261bd9474a90f01a419c91c6a90b1da41b4548380d2520419c890b06ea0552a40c3390c5a1d4aa3fc6bd0f4d509e05c942709192f8e0c48be2a8fb06245ea547b8aea11f2a15c063029a50aaa3cc24506d551de05c8174a8eb0aac1e9541782da505a552c193154951ce0c98aa2a8e30e5c1e94a9583262a52a37c193031229a266dd46f1676154c66d546f8a9a151c59e546da3a622f4454874d0e62)))) (q (q (ReplayFast.packedGroup 6 0x92c84e546d83d24a524f8c551098e52fa4f7c9ef13e24bba36bc6d7058d43d63ae877a944f29343158a26a01b4034884825121e9432e1ac90ca947f28fca368a29098e2882a36c4cd098228da51fca49144e12dc51f53a98a8e4ea2972d2e506c20d4c85d52e5a2c60d6486352378fe62312670c54719c1267e3d6875d246e4b9429993070b325294a36899f054a0f4c0c7955aa6b31624aab5237a5ca1eb43ae87a30ef614b49ac92370cba0924356868caabb23e41a5555b824a0d2a91bc725246e4a8a422c8450ea155660f78fe6aaaf1544316935d0b455556108924caaa717f40dd439b8c221d0a1a1c5510b4504961a1839b024a062458355518d421deaaa7c48d2a9b15942d054758c8a51d2aa3c5890b4152c62648cf28737049419e839b03122f921cdc12507364e460c48bf68737065c1cd812511f24e440c494b729622faaa5bc553099e01ac2d392c3279952c62ae935117da4f2645e91c8a72304940c4819314d5337666e83eea6ff4f2431a5317834a068c11351cf8082142a2ddc06b1a5d0e5696e8b58824b0e5409281970736473c2dd8d3b25bb04cc3988551071e52dc93041258b76065c1cd91cf0aa20d0c2c4812516b24986a5885a2824b065c1cd858911f216ec8e78551064a49842d18197073623e42dd8133239e1cc41e785510b1a13f419288b9117a48e442588a9258250a4aa5954302aa0494031838f1aaa27b468889e9057a4af43b187170e461c943bd874f0cfe188c2ed81d3298a089a930c7310aa24b742d188b924724a04aa692611a5d0e562dd83cf032e0e6c8e78551272216241ca85a3262e22f2092c02b268205ec2b8816b02d20114292812507b24dfa1cac197073616242dd83cf239e15441a18945128e0e54a4e8b46a7230d0c5a687810b76473c1e7819707361544aa79551262e203c45e85a30b4e15a425d939106f6551aaa8d429101e4c5e454934d262d553e69b83cf0eba23e44e689cf2a031dec35087788b770f3c8e78197073623e419e950119e633c42c4855d064a3134aa78cff073a1d744db89b90b764b92aa7c5510e5a26bc2d18ced117a4af445492eaaa030cf4679819707360d0c19e8b4502e6540419285890982471c0358193154d55362a8855d26a2246c45e92610b4654fe2c48d3aa6a322a4a9f52dd8aa213349a892dcaa9706740d082f4a9734ca436851cf879e064c0cb839b06862d5c2a9833d02e652e44ef89e319fa23e427e83251572552caa691cf0ad205ac0b485a1238e22f4033806525821f240a987fb0249553691c88b9271e55262c48d38a39f50a48e7939102ea343c6ab837b01725522aa5c4c91a715526aa28d4090d71564315806b02aa21ac21955479a76341469895458d7a3d22aa1c55902a554fe9e991d8aa7715cc2444aa587c610ca1cdc39b067a33e41a18b5313ae27546a7953b1a160f3c55292bd1aa21c5c8ec890124724a04930953eaa7723e4a9d839b06862d4c19e8cf91a9e275c4ea8325154a3544398855926b6246c45492c10e9a53ec38b92531a512a961e7932b25ca1d7455287390e7a55068ef877aaa7f06245f9553d847209b2a9dc193156954e63a692f30f050e6e19e8cf91a9e1cc41cd839d07262fcc6a894611a1554de8f281830a7e0504251953588d6009aa99c4a72a6314fc0c1552f8cc211baa96c55d08b954ae08d8026aa53171c3235527807e142a350c75d11821a82a92d2ef0f49031e06380cb004d531601e94c4a5eb38d43d0c7a10b774bd43d144098ada118c23288a70b76012420455238aa6168aa90c1b32a3b18d44588820a93f527c31a548d8c8a1c0a47cc343032e23e419e8b4516a632fc5a38189160e2a7c5a853b18eb2338a47cc19706860cf447c8cbf0312342ca4693b0a92f14bc29f845a91f30cf447c8cfd1a9232fc0c48d0f153e2fda9ecd3d9272123e619e88f919ee525c38b818917e247644809239197e50a46845497831223e45f888f9067a33dc0968cbf280634249cb8d4a91f30cf42c394970e2e23e465f8189280633b45f2890719fd23e6a4b8717280654742c388f923a622e491c928124c232fc0c48be6aa3b32fc0c48d11153e2fe2a4bd51d292e4762a8fcbed095e2fbaa8ec587067a32fc0c48ced17ca241c0b68cff2a260dec9ec9340aa3717948e09519a56a0722a8bc5cf0e4d53be04194eeaa2b0a340c155138f5a4d62447c0a7111d5446a3383ec997f0f141e78763197d543e24d84ecaa1b12bca85c46309195426344877aaa0f08e41b355058ec60da2a81c5830f455406096812b17c952e609694b8a77705049dd525f8986118c201925ea9ff1a3c3cf52f18b1e4bc2a7ec8a90ea153ee2ac806b279953e691c928126b650a45fc531587ca4c5428054f78b9e1a32a7ac46f0b0953ce09591eca783162c1f293c0a9e3091c14687670f4d53be32284e508b15396a7794e519fd53bea778d1107122fe2a77c38b071e2f9aa72d4e519d953b6125824d21f953ae5a0864729d3172439354e78c0207029acd4030eba4b943bd870b26b14ec65f9816d276153961c68be4a9b71544a6d54e38d1209b2a70c06b238d537e2b385a2a9bb1e2494285a0a9b7152c2ac8bac8a0b162c28254d9889a10ec2a154d78c2618442a154d58d7e0a6aa69d4d3094538765d885531c39534e14a84a0a9a3180439354cf9112) (ReplayFast.packedGroup 6 0x1d429b7c55926dd596e265867509021b54440c88111e559663d5937aac43118c2019620acaf18ec3208e34967f2cfc114509fa02a53b484f5655874e1da490156538e621cb46b84f938546073c8f7823b052d3e2e7d48f8b04963e4aa6ac5cd034e174ca6a5651848e16fc0e0564f87be13dc2a154f5803e13eca7a564d8cea1b429d9c54b27650b1e16385f12b91592e13d82770f4d5926afc855f2c8f4ed495340cb81960764b1c564584e209bc1905019a032449c12690a0ac8704dc08d500fa1ee403c1289112ac8304e4030563fa98a08b2b1ec53309f20b7418f563ba1ee440427f8fc8ac73103c0305637870e0e045f3561b86fe586ab1ac45d08ae58ce2fa9274ac4b157cb125631809e00dc0454af38996131c2588af2ac5f13cc2c5887c8faf542c3eb86d28e971d2c28a8752ac5b1abca28562b8d2a1e24973950aa7674ecc3a95399875a1cfc09d8341273125ce069889892e325c44b98026ac530dfc1c18abcac4f090c11c80acac4b57e4953872528294b262c283e108de4b24a8bc5bf2a2d588e3579220ac431cb43ac86952825587e3b1920506d6090c05654238806118c279858b07ca10ac43f815710ba12243aa9422ac3b033c35e84a68a07162c281561b86fa0e046044e279c4e56ca4f7c73f13dd486e90d90eaa9e3026ca784be38ab22f8aa40c5592901579e33195e683bb06940ee55c7821a571aad0c3852b4137d66f38df4aadb12ecab6557b83e655ea9d4c587275151b62f2946c9c3b536c70e534f8ab24d3a9e6c55927991f461ec87d08fff0f643ff54af840a52ba36bc60f0dad555601c95548363066c0d856198ab6142a626c55d1899585e3ac838127a954ee34a953b0f0d54d640981788827129c25284132a69167e2cf84cd117e4ca436a528389ea4a0ab0ac4f527a3161404ec09d27a1584e26484812be65192518c4631461558e3ac9562ac230e744cf4a099412293ca3089fc9feb156c9514f7f87ba0f7c2e585c30ac2138c22a84570106192278acf7f1e2a07bc0fa8ff4ac1f165cafe560d898e24d2848c5c30baa17442e591daa09f1cb49d841bd842206f27dac69501723ed27bfcf7f2122079c82749f18b1227c2513ca27149157c627295f0a8e30a94a38560b871a58263c296078a4605dab02c069238d580e3b1877aac03158c1ee83df0c8a4772affc59909ee0f7caf5c73f2bd557f61f084f72bf71d8c2c25447871a511aafcc55f0a1557de3ae85992beb0f8427b8584abe7223445f55f187ba0f7c040856308ad3c6e78d8f412026079c83155ef84264972af6c52d0a1557ae09d854299c333840bb55e982860c82af3c25d0d19291e51e8a2d07ca291a466c0971199336619b954299a70324668c46b09452a860e7839f06412a762cb8595153a2a8466c84b919a52a8625e84cf19a12a762cb859515422a7425a8a98a58b159c2bb92c49cf3063c4a04e539d32394c1258e78abcb0e4c1b955e3801a578600b80ac9d573a6472982511d5532066408bc5071e3192aefc03f2bbb17ec93a46a38d521a8c2ed55db9cbe2b3e743824b1d812b0e5678389158539d62cb859509d939ce2cb859509da3bc2733c1a9034e0db2730c66d0bb5393604b836c919306744644e41a56a06ca71dc5990b2a1eea713ce250dea39d473381e71c8138967138e4d1cc207bc7124e279ce6389c0f48e3a9ce7079c0fa8e72a95f03fca5755d980a6021aaebc589135d57562cc85950dde1eeaae9d5cb0365574632d8232ab9f1c2416555cd82da4d02ae5c7df103d57262e3868cab8f087c37b82c0ab8b15f490155c38c360782ac9c45101153a9eac9829c83bb172c0ee80269c5b394c71681f51d4d570630a81e0ab7f29ec1bf8aceab7b567461455bb871a3562adcc8350c16012c3e381cc9cd73a5472981e51cd556de02981e0ab6b196411a536f82564dba91fd23f1e0156ce7358e2d03ce394aad8c6550cf156be24291e6ab5b394c75381e91cd556ae2be9508a8c31cdca3055a9a56a56329d1c35b27451c762f687090e392fee1c3838507022feaad3c57d0b32166ca5483b2ab4b161c4d755a3871a3202ad0c38f0716302aacfc0472b1156761c48d9cab37024c11a5599808e072aacbc4290c69564e2cb859b2b25565607a950eab270254077957cab23181c31a558f86c60ecaac6c04b2b11562e02581c498eb0e1c63a55898c160722ac3c09501b956160258609039151962a39464ab070724ac0c6352aff22c4416557d809e037295dd2bb04690bc674a8ea703e6394a177c2f10a460bbaabdc1f51e7155e601691c0aaef1ed48375575888a499aab9c0b9097a4b840bc4a31880612d42454a2f946228bc013557181b64e226facdf51bda12d4702556f82320c3416d4de7898e379aab6c4b1096e37aa6f3c4bb099a379a6fac4af098237d2ab5c6a708221282ab4c44b0bea00ec1fe53c18a924f02ab3c54f0b4d19de2ef8676aacb144c29085a1251205daab1c4bb0d2a55843c185150a3e1684a188488aac3247448f88972542122428985a0aa7300ec2fa844b07f541be33185fd04c21a327f9cb57065a3182792c72d2a713c4679290231fe607ac7884f25a0de07940f88f24a0df3d3c0f3906ea9731544a5c85a6aabf4ca445f54b9a97222faaacc5fb0bfe1dfa78dd55903ea07a478d5559aab23c1aa52d0fb2026)) (q (ReplayFast.packedGroup 6 0xf4c0e1837b05ed29763d882d714ca064c2a885890b4622e491c942914ba2d1a532c5512d2222f445491d9117248e4a14858924c21c5ca3596951a211ffe2c485a2809b13cc2828501114e04541f5804d0c1a04843fb87fe94bb544c39885510b12526c52e84c90b4222f44548e4d2d45297696e8a648f6329745838a5d05ae1ec40c98be528762fac5359613239201ac9838e39117a5a5c44192c1085950ee2c4839117d61ed428494a31781297616b87b114ba2d140c98589169613042a885a1117a220c4548a5b2d421ed41c8969529461c5ca1d8b1ea83f507c1164a5d83260b5ca1f9691118a1fcc45e92c111724a0491c812b0f621624b098a5d07225a7c28496a52ae629f2b52c06b01d95a7e5568be30f6a528c62a569995524e5c55d561389821324556543f8f62064cb4f969111724a040ab92390256162467889b9136e2a9c284943f189e33d409287b52d3a5a9467f47b18f622c1c3d88be50326584c92993070e2e4d0cb5596978aa216245358bf917ce13248e4872d0eb2338c45e837b11525a62b09c1931c7335d498387b50aa216245f88a6b17f22f9c26491c90e5a1d6467188bd06f622a496094a3178201a419c814f0e9a1c5c27f877f0cde584a3d8c1930f61267e2e180cb004d1ec64cf87b12686494c411871707ba0fccb5596ad0e4638e439685510b12168c45e88a92d2e1d3271cd3070f6a15442c48a6512b6168c26488b9117a48e40ab88a9072e0acc98886a3064a1d343a585230a3e188c71c870309b22eaab56d691117222f491c9281258229760958a5cad570e44b0f47b1933e1ec46ba85892d415a5e1cb9696ad5302bcb53c4d92c455a865a39307120e2d626bac3910f6a5a543b1877b06d21a1416887268f635a4445e92c111724a0491c812b133e1ec452eca5d0e5a505c6ba837b15522f8c3da94a318a1297652e9307157529760958be314ba57341bd930718c655ce3da94a294bb4c1c68847b1ad2222f4960812b07221ec43968a5d2a271c5cb4a4a5dad2222f445485512d311ec63d8839115761ed45f194a318c526b605889ac8f631ec4302499f94ba267c5a24e4d864a1d324cfd253268616242a885a3117248e47268ced282e57341bd899f19fd39363da87230ec61dec34494c92956393252ec5510b125574b508a5d1292252c3da96a316b605b44838b6d2a265a741bd957316c55a8e3da9490ad4355742c485510b4622e494092392d4a5a8c67696a12b995a9639696a11ae95a8ea538cfe8d031a042ed52558a5a4952a0fd41f01115a861bd9310ad3f13042648abe93530e349eb439987321ec44d452eb864a4baab4ec6ab0eba1e7cb4dc8c10ef55a663a69697864a4c42b4ac7b5257958b626c962c95ff132457f42d785ae062468e4dd5895e3752b49d5650855509622d942508b1517605c945c85af0b5c68e4cd38816334ab44c3e52355589e10280530115482e26083e524161682a56c4a50952102c2784d8f8b0a19946c74e1f8b321da4916836a9b1f1af42374d6183ae478266dc12b17c53286933850e85af063c16b4bb589822b8a16bc2d717e92b06837877d0ec2025c12f824685af0b5c5608bb50b122ed42a88b692d26168ca5388b919b62dea560c2d7025635843b194a7295a387c6c79691117a22a496091d9269e4f3438b862300c64af43be819307920f3c1e88ac106d62f8cabb822d194152b66b0876302561cb4b138d890662213c1c782f3058652b2b13d2dd19f5317eb13803d006e08b216bc2d72d12317ab46c14d01c95a2e2ac81550ea2018c311822aad1304ac983968a98bf0b5c983968885af0b5c5aa8d4d260e3554b4888bd258222a42c485590ec60e441b482d1059e0dac3968c5f267e1d3438b81930efa025c13180ad0cde4d0c6a38ab709fe584a62fc3250672317c4ee948895fb1df42ae8afca913069c15581cf048a090c54a948885af0b5c5fa4d75a58a1e1216bc2d71aea2d546b0d68d2806267c38b837b1ac23534b48c5892a45358645c88bd247222a4ae691d91ac135d616b94a71ae937fe2e085cf0d1a1df26bad6912d26353409585590b12548c45e92c102aa064c560806b1bfe4b746ba4ac195fe4b745605693976a2ef496e8b68ad232d541988cfaad1f19bc38b877c85af4c1c16b96892d1b04acb45cd0d272e3552b44cbb5177a2dec2c4890685af34ac3b1839103260b5a550c52d0a5e2a8216bc369058613c45aa8d4d156e130403582d724064f6ab43d32910c95a1619b8b4aace759cc36a568382564e52b0dc38306fe35925fdcbfb2c36306ab40c56109ae3c8ab3fc86310ca22a4994874d0da253fe39494feaceb5954b3a522b870e245428b922a901705b41bf880b2ced59d62ca87ab2ce959f623180b902ea4fec2455321a6421d42999c2c3077e4ccc179566ba4724a04b35567b87060cdc91491d8a9531d8ca545679870e4afc2bb8f6cacef05b41bf9302aceb0e9ca02853327fd59ce47488eb250222243c2944f8ace513ab38c7410822488ab37c39f240924563968387077e4c0c42f857712292f7654a8bdcacdb0efc98188610ad215d4a674bdd8ac2135c205845508ba00ec5ee566b870e59a69ea8577268119ce33986711159599e1c0927f2c2d599688185ad21f1598e8c585ad22f1598607487e92cbf48e494081790aee4f52b2ec559066e) (q (ReplayFast.packedGroup 6 0x171c32442b1876a05cc35086c10f62282464e82b116f21d8c663836b07a24af43bd85f92bcd0ac6504961117721ec41da81730d421d641c693d5123a4ca415582b1054a2cbc5308b3d0c5a132c673c6750da93276504961117721cb412087b1076a05cc35094db2806298426582ab054a2cbc59e862d0cea4c82504c7b114123272663c3912d65327664e94030f6209041da81730d421b0415582a5198e1d8c1e88ebb1d724fe2663c72d0f02536c66386752d3e2b2c2658c710c5a4c8264ed40302561ec41da81730d420aac152961115f6327467384cb0c5a2f8c33a96daa8070ac43d8cb530f625acca7b94a70f6252ec3b18193025609041da81730d42536c1c9920506d60da44a082c3280633e4af6c84f071e0bcaa01c67515f6132ca019321283f188c62f4e958e9a240491c928127de4d023d8d4f70ec6064c12083b502e61a841c8836b06d20b441678e950f62275c6a28ab50b164814a4489411a5218ac1f2965a9d2b53dc3b18241076a05cc350839106d20b3c168819306d61b0455a84cb240a250433a8e9521d657f42789489283d53deb0894f2a8071b0464e862d00d243b48758f39266b114432746cda66a1b32120c19704821c5ca0191f904821c5ca41540384821c5ca0194f39a163544b4f8b52a9371d0439d91dea907143c92996b52829516e2e285d30d19507eb6e8b52a73b1d841234241832e0902964c55b254e4ed4b0c5019888a48541fd4a0985561ec2240c5c129ed0ade331824684830adc0c983b502e61a8424087630efa1dec3928723079e0f241e8836906d6358412087b1141239ce9a1961e94131b0480c4241812e06a43608a090156097c1208e732d664ae400c8f830112208c54a844524353e0e1168a952dc139ce0d482cf03bd35861ee95fd0a52142a504d4ab019a00f401b93431ac112060c986c12d6a1d8c739868d04d2098c1b583c507225acc50442b79f060adc983955a88f711ec2b284809fa33f441c683891b193f466dd838f1abd3e0e1da81730d420adc0c98f83079e0f141e5910d1fa22ee41c68b789fa304ac2ac8fd129065aea7e8cacb071a2bea7c1c125056d3ad614c9615052d2af68ec945b28510adeb0883b502e61a840c982b70f623ad47e88f83157a1dec3aa8d0b1aa22d4c0b6872d071a53ca55ec7250e461ec436083c907a22af49358823203313c4327921a957b1ec413681a721d208f4964901929762d4c55e855902561d34a4188a9193a268c63352c98d8219242ed921b07ba208c278501983b61d04b634f838f620ed40b986a10d82331c33a8f830792526a7e8c7b12dca1dd415290f29d6b494cb5c4a0981564b2487942b783265b9c80c82b71fa2097c0db8ca114120f4cb7190f294130ed40b986a107921c8c3b78a09273a5aca504c1a30d8213d4874939d157a2824265941f0bb63ad4100921b09da165c23485849d6b0a5c14c950f1d6a5852a0fc6c103a60a5c14c950f0c1e486a9cec1cf052e0a64b6385392c293f4605582b70492078c7e895ed0a1e494c9ce941e9fa30ed47e855ed8e461c9415b826d0792069c11e95ed1412176c0e9822504462a543078089009e0a7aaf6c1cf044a088cb6395392bd9526e8a7949b1a154066b738193076a05cc35086c1198e19d47c183d1203200f40e087250c06143a80cc4f51d56406401f803726865b842875019815a03348e2876f20315b9e0f181932dca0adc12483b5298a02ac9648fd187a65b8c7e89149204e00c446a81acadcb5ad41da81730d421b04739868c998f331c59e969f19cd39ce33087610d8213d42c285290b2e4a9c57987751ce55b8e1cb96b2adc308b4111861523c14b263ba96b525915b7e221939cadbb3174316812b156a132c5f196db8daa4ca440256d98be2524ab6bc76906d55b56230847cad731b0427896b8a59f155431584c3259d5ae6b5c9154ada71cb409593709ac3088c6b0822cada3103c03c845aad9f07441134ac38172122a55ecac3071a0e3c55e56cd809e021ab65cbb307ca2e623d8c7b116a55aceb598b52ad93073cb63c319064204fc16e56c583b20c82b61c6bd09d95b0612d80ccad73130cb5c56bf8bfe5af601f9274861b0c3c1868542ad7732741c68c709fc714a42c24f839fc6456c55a8b53099605348db8f8309e2111441156b989962b82b5bc1cf052d5ad62fc85fb0a1d5ace1988cf8ad63152c2aa8df8ad5f103c22e54758aba51d2b56c4af2a8d5aae2fe81c0819b025c05640c981920332a89d39719d91aa63548620a9370e346a84d758c0249da3d8c33918b91a863d88bf31aea1ec416b949b0d4132869298ca0a9372d4ca4d8d51134622a4a8991d8ad4b2de4a308bb89347203c4d156a3901e5a769608be2873b0e748b452c9a4a60fec28746a196a6342c19882e113ae2754aad87b51d723aecb4f8d5128061d74b4e877b238a1a8496456a183865a2a6bac7b117e61ec45a987b105ae33e41cc819302565a841c88d510f6a35d439694a31c9a31749b88d28ad4304ac68593971aa15a7e3969682ad2f07542958060aae736843188c70a8d7165c2059282a87f1314201967ca87708e414c4e4da6865aaa71cc6310b160f949d94a658fde038a52ec0d9004d1ec616b87b114ba2c1c0c9812d06621cc42c48a6b09924724a4387b5117222f45e0884b11524b0415e81252d16) (ReplayFast.packedGroup 6 0x22864508500a46302e40744849a4025a0405788489f4312cc2454eb9898a118ca2f445f96920b1e1638fa108be1eac95e87690ef617e473385952bfa4e7c19b87690b2a0d2475c92c89d2b1da41b586690d7a090c13a84eb246211bc750858485fb0bf42a147af8f5e0e9ca4c45bb8ab64a9a163c45f1f4216ec74a876306a259ec38b877d058e5c2467f42c7a66e1654afe81952cde0e7c24082c6acf7117c7d085bb1d2a1654afe8763032a59ec67f966f073e0da416882c78ec60dac12282431cce4cdc2b085952c3e00dc01f967108de1614298845b08ae2a542d682c70ef559c62b0840b09ae115a94cc4692ce2176a74ac763066e04ac39683871d2a59acb7587171202200495e877d2cba206c2d6862300c6577c22c486b87be4a6223fc57308fd16ee7d085bb2de60cdc095886aade73e8419b812b122a5c722ddcfa1066e04ac48a8fa12e3e117c09583510b76206cb8488050fde34bcb799721898a03b2b8fcfa108be5c7474a8717257a06543d98ab6ae3b065455d5713873e0daa7fac7b32a1121ae48a8337099634bc7fa886b1a954f4e2fd826c9f43117c7d093d32dee59d2b7ac33119dd4f4e7d0819508be5c4c9e9833906625bd4690571b8ec60dac90282450d195bd60958c531392271467796f50ec60e7c1b58369048a090c16882cf17b95c663f480eaadeb2aaca1f8d16a7a75c64b898fa10ac2065422f812b0ec62aac2658d210e5a50fc68b840b09ae4f4c445971b0e2e1df433793fd19ca188c9b780632dea115ab8dc12b0ab21d34485837502aa018cb1a803f08ad50fe265943eae333e849a1819508be1d8c69096eb06f6587aa1fc0b9287d5c4e7d093371a3959fe337847aacb31fa407452c98b0a198497788029f43117c96483311a2633bc7d08d1d0c56065455589ef1a32162c1f2965b2cde32a27d0cd130ec63e82964c12b259206544f78aab1a3221ac68952c988be1d8c68e8d131f431ecc0ca92bd0ef62aac38b866f13de13149e08d1893df156ca9392c888bf3e84b89971908be1584b8e87ab0eba16bc3bc877b09561c5c2fc866f0eba1eac19b85592cf659fc1df837b2cb21e8c32e89eea77b4dac9de445fae325c6c3d5875d0ef21c5c0ca8aa9066e04ac22f967b27ca356ab8ec33702562454688571bae320cdc688872d070e59a4681890125bd5c66b8b8d111a1a27044de88ecae2f0cdc0958914ae2b1cb4b3c57139f425c4619b812b2ced5c3e553871715795bce0358d2f27ca33c2a1fc6952a16226c44b8815123a05d42bb93de99cb135c205856119ca5a029fec5fb0be211529e9c55911524b043a881550c46018cb40486b899621aa7d0cd011f420cc467793e52de53e86b79875d0f5605b4095819527a650fc55584cb2e1e15842d784d71a2e118c05c817527fa204439f88970692542c7d0868f21e609f43d1570f899604ac689886b1a3150fe68e9337155605b4095970f287e344a9e9c1950f564f849e9970f2e22135c68b57118f564f84255812b15563fd4689570f9a3a16ac68b53d38f564f84255855b032a05b49e98aaa91c318ac68946cb88c61b2a34fc8e10d3d21ae1f2886aae1b0f9426285a923555c2e10e834ea7a704ac2ac80b92cfa05d428f880f11524f4c3a65709866e04ac39883832e0f0b2cb82c863077d5c0e39f83ad0f4d528639f83ad29413a5619b85590e5a0e1c74a5701814a47bab7fc7af29415bf6265867508f95bee057868f24011aae91d80e88b571ebc35584dd0b5616ba3cfc73f0f3d5be643e880cadef1ebc97456f587c611ea7fac86b08be0f8c38b8ff488bf1564035862b02aa117c3a556f3825634049cb8d20ade31f243fd8120ad371cc4195874ca57f0cac09992be85970cdc45492c1109a4d3c8ec8cd910360bcc17b8709022a0b2aaa8c3870706363292bc7df00e50b2e165925711914cce05080a723dd23b63ae87a92d361a92085cb5302165acc12088ed0256346c67c873107065bc43b483a726660da29d2c7630f52554495e4e93acaa32a2085cb5311da09040b985591a3627544eb83370ec65bc42cc83a30e7e5154b72948506d61a3c6a682d10cd259bc35e8275050e090c9458cb31a7a11bc33a8463096216143658ea11d263aa40cc862302164e941a756f191da1d8c1208d1b066e04ac2ac81731aa21cb41c393092dd659a462e8d4512022004443874d2cba206c0a981990e2e13fc95e877d0f7619bcaef94ef08f610a469456ef8ec64af43bd87250d195bb61cf829eadd71cb42ac966912025ba63a6871729061df2b34d239250259a2b73c72d0ec61a3c3c4891b11521d3438b92bd0db21df2b72c7a90c09230639286850ef91dde3ae86a50f5223043bb48ed91da342ab71c1cf055a0a5a476c8ed048205b468d8b53066e04ac98154fd8eba1ea4a8453bf8eb24efcb0b53bd8ef61de439191de91db090468d837f1a151b2e36593bd11da147ca7e56e1912e2292b6ec7232515365eb6e8d97070e36eab6ec37f071a377ab6dc57f09515aee32681e0ad73170c2e58648a9ab0694a6a46478b86172c3234241831e0902a7bc5c50b9a1922a19c57308f1500e13295549d770c8418c873b05b909060cb8240998f0104a194c9d87f20fdc933803b0bea08b259ec3e500de3dc2504d55907ed0ac63968759071a4d7a120c241056232fca7b47b18b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cfc685880b0c5a1a963528d4c914b229428b9676914b0dfca5d48a1a73231c2365c2410e7e042c09d85630b3222443b483a3113e1b2c27a88850a09227e19a888c8faf1a3c1208b650b16353426586d111d6595435e8889196634f423196fc8d9709041d1873f28aa042c5b286cb07d64e6464c43eb8d1e0fac35686bd1c36385c31680b90fad1b2e12083a30e7e5154085854b0d9622369cc8c5c8d971a3c1208b6507d61ab4b2a86bd1a9a32cc69e862d0cea1b2a282ce1f0b090fae25984cb0d5a1af470c42419aa2227c74d8b651122042c44682410e2e1434b5883eb098a229419587471abe361c1f2891887d73684a308d728483042c0a48b6511223a6c44f82411b2e2234b1296b1114251841f585051b0d2286b588da10a0a36d2446ce9b021604ec4528325253235145b288a1098a22940858e9b02760c9494c888d0e8e5ac4448889f07ca342c48cc72d2c2e4e5448d8521273d228674d8d28911b224444f8e9b11411416262872d0b160f94446850087d75ac43968a231b4228946fc961711be4e542c58919016a02c409792090a0214141f596f091435ac46858d451a52585c2c583e511412296b15889f9aa22244550945f1d39223644f88a525022234a1987849d3b2a844488e9d19f12a8644883871d362d941208aa1066a34a491584c50e2e1d1c95e87630f761df437386ed073e4662915c891070e1cb40858c5d1a522ebc2aa8d4507ca162c28092fb113e18ac940965f1a9a452e3c480af0d1e32761cf81cf055e0a7a550c891070e3a6c0858d29154248ac1cf8d4d18ba0abc5d78341193a35141f2914aa45718c49154e9b91223a6c98d945f2c56354298dcd512cc2224419a931b0215598674d962b91225546b338d0aa97759dc2919228a63723bc62e4e9b8216224412087631cce4c6c38b92bd0efa1eec3428e9b19f235449e0c32b1d3b04cc48a4e9b8dde158c09d8d5113ae0e1c1cf92d91d363a749c1c74127054c6e448810b2636145c9e0945f122a35427d0c0b908c63e829e0c5171aa223bc62e833512294c6e448931b2782517e1958cf8a7fb0cd41958c66a7835544a5d9228a637224408588ef26354efe1cf961ea767097c066531b9aa231743968387066a48a2964c24927d54a662af9649242a059a552c9092bf248945524ce58e7e0e8ca2a4baf8abe592490a8b6896f718b419a880a87ef17ec1fb4b6982760d040b3445f8b1634a462e83e508bd2d9655a818d02152d0e1cf920291df04ec0428341241922461208d1a88bf18c49d9410b8482042c163971f08be22444778b652e6a5cc49f293012cee02bc05c813316c64c6c5af48ef9122117c1638b43175e5cc42628555082e1eac3ae80df0b2a4f945b4862b11de0efc1bd83830f463a545ad4b6996f62da495e873107061c5c9144baf858e117c44892c916875cc41bf816d260604ccb974891a532117c163889116862ebc9df832b066a2d64396838716aa58ac5a38b4b168a1654afe87631cce2c7c5a78ce50c7a190c96c53bf96b21cb41c38b55099648ac1df885f10c24a0444493d50f12159c2b986c308f92ebe163889116cb4cdc5a54b4396b24e5c28d8b510b162d2cb94973291234a6422f82c7098a2d0c4488b470ec62d64396838716a2162c1f28b550c564bec38b877d0cde59ca550c62b245522465a184c50aaa4a6422f82c70f662244192832b066a2a8426e93bf0ec64af43bd87170cde4ff49e08387174a02e4b304aa18f66105c2d78b47141246ac1f28b6515422cb2448c7b3098a15545d793bf0ec64af43bd87170cde4ff4396889127822e929fec4171766162ca2f53bf96ee4ff45ba4baf8f6613142aa841709ba16bc2958b47141246acb6583872dce129c0579660968713142aa929908be0b1c2c9816d2dee5c9c19283351686585c9cb89191236247428d85212412220c9948bbd175e18ac36a842b08e211d49df4bbd8aaa162c1f285010e8e10aa5a1c4c5082e2eccb658bbd1666162c315965b16860a8c64e91150b5a443ab93d6fb2cce2ef2b7dc62b10155bde22f84c5058e5ccc3d9837f09ba16bc8cf852b0d5e129c13e911ca533117c163972d25325bec5a58b4f2dee02e4b939735acea2d1ab93d73126015bee94c972d08be0b1c5a58b59169e4cdc39683872c562d5294cd72d058e4a643d593e109ae2d2a94cd72d0ab613d422f82c70b2a5c9c5a58b59128a251c5a39343189a0e1cb7d876310be16141df846b06562d148f79298ae4f156c27a8b4b16b225144a38c4d0e5a237c9cb9461015e04a4b938b44ae672d645a794198e5a5062b98c32b2e5f4f945a2572d882e27bab95c7b309ba4f829fec58b0966118c1f28eb91126222423c4ce58816135c2b08ce508aa17fc9fe877cae531cb42c9816d071a1d6446f93d5015e24648fe846110f94bee2a592faae4f47f494cc8850e764a62b8fc2412e3e042ab92c1cf044d5c8e38b8748adf71cb4940965f2df61e22b8fc2c7032a296a980c16d06fe4c040bc571d8ac2135c2d7562b899602e4b1556ff8cde11f28f5c5690ace05e48f593d4a7a7499c9e983fa9f4305ec9fd8fa09123155475c88910e995bce39f83ad2dfd5bae316874aa45348a43a64e1f8ed2387c1b596e18cd611bab3dc4b3240d526605a87bca8bf2ecc5d596cb1d725b84280539f910610aa964c7af168d) (ReplayFast.packedGroup 6 0x27c1b6836b07224ae21c9c4bd0ec61dec33f86850d12399c95e8a3d07260acca488369197e1c3c27a85db0d4652ac2c281db0e8214dc31086e91d4523ae47c88eb0b062c140578b991756257c4ad82b30d5e12a4208936b0d0a2d0437e4b9982da1544095975728524d041bd8b990b12521c6bc94a3192e50349888c6b190d35e66c2940d262235e4635c32529c12e667048d81281a1abca518df109523244035863108023c9c5f14b0591d6160c0b68551160a2e8c5d585890b4222e445e9239110650a40ba817916da14841bd962d29462e64599806d0c6210c2582c551025654fc0ba48eb91d623e625584c9099e38245d18df111f202bcb1148f9825605b40ba880f25822f8c64882bd0c8a2c12475c77b0d1205b4bac80af2eae50a447c8c6b17560acc35783970b2e0a7492288eb095131ae3bd812b26820deca518d3b0b12521c64b82b30d5e0dcc14e48f99b0236145b685890b2e04ac9a082b30d5e521c1bd8c6b26220a7447c92452eb713d42c2575982da5d5c0ba812b16b15d5e2a8953fa47222e4a9f85a0aeab15440b68d3b2e9f12f42c485a1117248e40ab974eaea7176c90b92daaea315a42d0574f88c650be05c942ea71f05d4a13856902ae22e49c7554f902248e444b88b92a9d5d363bd87790d0a1c9aba5c4e50aba18e420680fd08b95d263168ce6ae8f0b3c08d57458d1e5d0a845c5832e053dce7b9904503ce422a2cfc62b0b3d5d0e3ae9702ae670764b2052d38a6a04e496957238822150a6eac4c71ba94fb69f68026adcf5c8c3bc4b858b4622e40ab82bf2dce2e1435780cf2e615b9e5188a41015e5cca967c4c12582220c45496e7029a10b49675741839e088aa3fcd0128fe5732b9fc4cd098e370ab69c2d71b9931e66e88dc318f25b4c5c1573d971a4b745ae559d87d656746b8573b96920ce462957398e2e5a6ab9bc02d2e6b17a40d957338d1e5cc60e796ecae5f0e1c5ac572d86560cdc5b3543d8e7e50f2b94cca519da152cb785727809a34dab8fc22d298a1df2b7dd69100994e7e9cf8b7eadef3bec68856f186e20ef2b73c4cd0aaa4aaab6ec8672542559ab65c4cd0b4d5ac63a68d979202365c485567392060e52b36c8b3105931d61bf8c74ac8f591c285566b89822ef2b30c4032ace22e40ab942cacb701346455457a8ae219aa2cc72d26be1d442b39458a6bf1cb49af547f86f651fab15c335066e2c7ab0ed69106fe4a2694495ccab771544add561b82660e0c0bd55bb90be219c6cbd2812542365aab9c32b19e1542e1409702a97f0e1cb0d54bb89764b82a2fd55f0da536961bf83871b49511e0268b8ea6ef1cb49bb9616a88b19143dd54338e4650da9d7c04d1a690e561ca8b44a73f22e4940961716b14c6e0ea9638a48f18b436940cb8816587205dc1450195012625d85870aa204ac45e92c102aa4cfc45c8157285a542c28f80490176555c92353158352069c1b352fbaab249d2512c72314494ace62696dd24a5137e06784dea4770c943a8522b8e923a763968d209d3717d4324432f9a26314c1978cee9137226c40a81749d2b0cc40268d669c7305cc3508d369c3704ac70bcd93272e37426fcc04f004d0cbe2aa832e9b6b00b40d94d97a9be4f526c4d46d256a4e4a6c3c38302664c0a6b9c0af02f532f691d80ea8d571aac0bc4b659002206a552c86907792a860b69446948717bc9584813902605da520c4ad2889289694597029447073c39f83ad0641240e2a883870e5a04acb3592c5113f22e444f91ec91d714c42c24833866e20ca452cc5727322d32450d69b1202242c91c92a123ae227e2b485a291231544a5f488d843a193a405d32d12191f5e35e97028ea70cac365c33716891a9619a83be821712bc9d7404d82160644026454b86fe0e0c676445f866a316a1f5c38f2b7509068e2846e809b042c4488241009a1c5c28683eb08be0cd41958c992732361a22fc10b009a1c5c28686cb07d637e4120889108be36d4b7d8e1b148629043bb445f96ca042c02687170a1a1b2c1f58df9098a0904448876908be361c1c181332cda19bc3be445f8d9609042cc8b6501be1cfc30283a30f523a54a2a43eb91220fac1958cf902162244120889f07d70fac02686cb0482224422f8cf90266152c38b8d0b2df6288a2a5d6771b41117e1f586cb04822244694873f1a165bec35243eb8482224408583eb066a0cac4468cf887d7090444883eb08be0e9c405445f87d609042c586cb16ca34a41f2965511d632f4315965a87d709043b4804d0e2e1cfc1d194552dca1df433787d6809b1b2c5b28891021605241f5804d2c4a3512026c38306561cc42a5858b262a01321f5ccf902160fac120889f11210fae1f5845f0482224408588a51141117e3658b651122042c0f188a51b4255cc26285551c7201b43a98aa51b690fae120810b1122227c120873f02160e8c446824128aa1b2c5b2810b08be58941f5445f83c6117a365c8910d96517c481469f8ce219cc34f49198a96162c28049038d96224448c890319f1288e4eb89d50eee3532481c1332cee342a026c1330e62164c2a5858b0e9a24044819239109648240bd82f705e602e402649198d96090444883a719f2202e1c1880b10964c7a405c769101523ae99e8d88901733e4398813325660bca365c10b0482224444f82410216223444886cb0482)) (q (ReplayFast.packedGroup 6 0x63c00586c10d420af40c78b4c8723247c26792a10b4d0c6e2ae8454857b0af496e872d0f0216740c783b502e6002c36086a10326154409593970f6a0e5418d93c505660e5c9888a65064a31bc0348be326de20049608623250222f42d185a70ace12ac3c1868f0e050c6e0c9800b0b3a063c1da81730d821a84557800b0326063c15e87b50aa216741da81730d821a8439692dd02564e5c1ca839129465a5438b831b18ad0e566ae87632d2a52d4675431b86720c6c5f143938c8a115215ec59d031e0ed40b9800b0d821a8415e961117450af62ce818f076a05cc00586c10d42064cb0883950f6a0f6415e87632d2a38243bd83930cfe23e21ecc7b51b5e5d5447543958326584455d400b831e002c1da859d1c710de6267806b2691002e1ec800b2c22154426985a7117e4ca445e88a911724a040c78b59072a251c4a2872d07d226a45a383910ec60da41b582d1059e090c1228379169618ac3a4968f0da90de69a181df10d647bc1e583cf05fe0de21f4c55109a6169c45f9329031e2d442c389af168e59bc3068b35169618ac1f4460d87221d8c1b482cf05a20dac0c78cbf128e59bca448b35163e18b41f4cce716990f66005818f0326296a1bcceaf2505002eb0881930aa2002c1f4837909a6472c45c88bd1152220c960860d247204ac1ec92dd272e59a46768cf106f639ca1ecc12b17c6318c09283d887d3064cb08800b06f204ac8e588bd25822f8c45f9329115222e491c84d3031e55741ec92dd272e59a46768c4f06f61d8c155920506d633cc652941f19cd0f660958be318c633fca1491d9269e4f3468887170c46018c3b1877d055658fa1bccabb25ba2a9a005c5510256002c1f484d3239622f44548883258218345f181932c220f641c8859d1c9a13c46918c552cde0cf41558cab06f219d488c460d80d610b466f43e9ac22002c0c983d907d21cb41c8812b0aa224b4497876306d60da416882cf2cde09141218aaf2dde5bec1e783d1117a22a40ef8aad0c564dc43a48a7d0e2e0de43be41df989a4d0c0ef43e983262aea1ecc3d90e5a04ac2a89487272e472c45e92c117c622a41cb8c511a0a0cf415581cf287e2994683859707d2340c62693430b3e1d2431194930382494c3b7825f1d69167e38b925287d3472c45e92c10aa24b3c96543d9a90e04ac8e588bd25822f8c45f9329110622a445c83972472134c2a889e91a22318c4f68d3b02da0cf4ba781751a8602bc15581cf053e0c6434786b50d76593465c83d919be34bc62693430bb63e4c1698eba87b3472c45e8717291a4b3c9298d2e82a31544b6584cd255622f2005c12b0aa2002c1c8815109a6472c45e88a911064b045f18763197e0dac1b482d1059e0f642cf871707d2316a2cfccdf13a6316ca448d2687b304ac8e588bd118a1fcc45484d30aa2164c306872d07b24ea43a6814d01d90f668e588b909e6154445383d90b0e1d8c45e92c117c622fc99488c50fe622ec44487170e361c6495e877d07a219bc0c78cbf09a60e441da85512cde0de44a08c57131a339cb7e859f281918361c8876306d20b3c168836b197e04ac8e588bd25822f8c44188a909a658442a88c6313da0fa438b8cdf291234ba1f4c3910ec64af43be83d106f31d8c1b5906f2db25c6a0a8c00b072258440c98763197e0dac1b482d1059e0544559855123a62aec49788bd0e5a22a43a494810c5629f4a448aac82a30e443b18cbf03261c5c95e877d07a22acc3b1836b23a622fc994966f15262abc837971b098e17c4a49974914f9002e0959611032615442c9948709a6472c45c88bd118a48e445488830fe6002c66f81510e5a505c3a687490c4a34244dd89bf09e64ea468288a7023e04744d6968c82a3064ca438d4b0256472c45e92c117c622fc99488bb241222e41cb923909a60b841da85510b0e4ea42808c6313d6279c6888d3b023e0474092816d07d205d40e782ab015e02d40588319053e1f34347881f1056216cb2681b3038a0de47f5925120f9002e0c99611290e04ac8e588bd25822f8c45f9329118a1fcc44188a911720e5c91c84d30aa2164c38b8fef0e5a505c68489bf18a213cc38d8719024a073c1558d05114e5a2ca1f874719ce002c0a8806304461b4c36a8ac10d26245c7df400b937e26ec38b84ff023e0474b46814d015e02d405892cd052e002c6818ac10fa20894111860d08a254e48434fef8e2e064cb0894870256472c45e92c117c622e41cb923905c2352c38d8c6313d6279c688812502da05d40e782ab015e02d40588297053e1a3ca4684ff023e047456087c10f7a08941118825102e54e40e281b31fdd52368e588bf265222f496084d30aa24cfc3a386d2a90f04acb4c542787a208b24d6d43f016a26b2a06c625081203b252ec0d314b94f16564939715e13c9e29e80609b0b076c14f4b99973236126f8c86f11a5361625e942690ab21544124c6b817231aa6bcc3392aad337e03593c498d7509c5ccc521091d29961cb8cde947b204491c88971172553424542bd825628f425584c9099e37c43579221015e0af4648806917c6299440242bd857a5232582c5972ad65d4a51ec12b0ec61dec33785511a7616242d088b9117648e444496d50b2e57f43b1877b0cfe1a1473385852ea614c427a86a72ad632fc25486f107a602bc1bd817a91f31d8c2bd846f29ea) (q (ReplayFast.packedGroup 6 0x2c19787630aa231343e887bb257a1dec38b866f135234ec2c485a3118a21a45ac91dd15d126a62a8872d070e5ac41c3872d1206154422f8b550b12131c2d18ce3117615cca6747d1865e01ec0b9859d0016066434987d1135233fc62687631cce27b4ba592d8935315442c485a3118a21a445c92810d261cb41c38905acbe1e24057868f077e2414365445f866e2d32197c76300f6002c2ce832f031a589422f889f8f764af43bd85f911c1117eb1287630aa226a42c485a31176222422f889f142715442c485a3117a22a445d888911724a04396838727aa1d3438b877d0cde584ca27445f8aa216242d188bd110622ec904888911724a0419a832b2c26227c39683872cbe4f543c480af0aee15cc34795651426117c5de8c9d18a9117e1c392810e5a1e24347965f015e327422f4a13ac2616246788cf707ca11e24d4d6250a1234ec47cc3870a5356ec1df4509866a0cac69d8cf31a66315c396838723a622e4940914b2cbd0cbe03d832f0a1215443e885890b4622ec4448529113f16243b18d4b1c7234ba294c5510b12168c4628869070e0efa284c551066e5a145098b512e5e2d34260872d0b0e474c1f2920b19c622f43a3857711065a4a197c1730b3a002c0cc832f0f7613d43b180a9014e4fe42949646865f01ec44f88f913521d8c460858902e6167400581991cce2d644f68d2f0a12318c07894150a1e1c8c1974a13866e2d624d4c7630aa216242d188bd115222e4940872d070e597c3c480af0d1e5ba4482cc9d2c5523e603d86932ce633fa44fc07b0fa3077c69d432f8d4632720efc903169901ee005807b0aa20cbc68a407b83be0634005859d0ec601ecb6987bb257a1dec33785f90fa2227c470c7270e1e52a4240489f8aa257e41f1889f0b12131c2d195f308f5227e44f8d268fa316743dd92bd2da658944d484f129d623848da407b83be002c2a887d11a2a16242d188bd115239cc03d8e9d0ec606343a68717257a1df434486ed0ac61d8c67588f9015901ee00581df0fa239cc192813b031a0e7c2b1816700f6587a47cc0972e25227e9a193be8fa31d8c0ef818d00161544b128d150b12168c45c88bb117a48e494088892412220c690872d0fa24f542bb81770a422aac264889f11221c5c3be866f289d227e689966b1a311f4600581df2c4a063468a8d210e5a39cc2a885890b4622f445487631cce05cc1bd836906d60b44ba687d10e9a1d4438b86230efa19fc34286ef0db2090cb0f800d002a176c3a081db0c420a7c20880dc8fa3002c0ef9625031a34542a885890b4622f444187d11a263464555890518a51f4600581df031a39cc192837b2c3e0abc0e7803d006e088a0efc00b0aa2077c70d832f8b1223e42d141df8b3a002c0ef87bb065e0dec3e8839f2e791f46005889e865f4af43b1877b0bf25c6a0efc00b1692002c44f832f02e61674005819909ca1d8c733837b06d22e04b9d834f18f20b3c0ef80a1014e03c407e886b2c6a14a4afe8b8483bf1d8c1bd836918f20b3c1b5812b1cce15440ef9691117a22a4960815500c61f4492986230e2e48aa0efc76306f60da416882cf06d6399c5098243048a077a63cc12b0ec61544b298d272d2222f445492c10ea21d340aa86230e2e018c3be845924a6577a5c0c76306f60da419781730b3a002c0cc8e6729de020c15f83dd17020b3c07893332636223a3e8c4f52686157422e8537245a21aa197c00b065e386c2c48d01135e3482197c00b0ec60cbc2a8859d2da65cfc2d388bd1152344c31587d11a410cbe005832f1692227e69092c5025615443969669113d2e062a88d272d2222f445492c11bd10cbe0b9859d001606642a8837b17025cec1a78c790b12168c45e88a925822d243b183691cce04ac0aa806301e20cbc16789c9170b4ccc44781d91e4e0c825c0c1730b3a002c0cc85511ac22e0cb9e8b810b122e126b0c1730b3a002c0cc82bf0ec615446d39691117622f444488a9258237a46b085511a26421c68c4d618ec60dec1b482d1059e04ac73388c1247605540318d61014e03c4999888f2d2e591a91dc37b064a272496c81cf0d461d0431d940b0a7e0c826f4c12b0ec60d24b7a96530e9a1d440aa87170c46018cb8f4da780163452574c337077d136e26d80ca872315446d38ae91bd20e44b0b491992325a3c23b52318a7a129a8eec37b2e353aee2c48eba99a7136c66950878b1238e6260920b07ca1c5cb3f877c8c7f18fc71c4e1b9c362e0a7f7c3a72c3d3e4e01e93b29dcb158ca4b81669d7713041f284791dca4c2a739ce7319dd3ad627a855f110a5892739d2dd1a41393628692eb253138e631c85da9b8b55945de4d279ba24b746b34ceb807e00dc22b8459286a188c91d4489917248e40ab8efb0a422d3c5aa84bb0911339e6868b471a060cdc0a84c6f86fe05b445c88c5247221a40bc86a516b5316e5548d0d18a2134c9234b5b94fa02e462c4ac1866a5baa4f5c4d30b4d279e09596f6935326a456884d31b89274e75f824b1d0926b62e185d50e4d26a626784cd15ad2636b8186bd1a2d23e645c928111f1245e27c872691f334844d48d0091d70b3cb21485b80ee48323e8c7810e5a1eecb7346a1a3b22d22349c55106560e0c099860d92220efa280c56323b90fa60958cd887b30cdc5ad43958b0e140215ec4bd2461002e2ce8173076a) (ReplayFast.packedGroup 6 0x4eb203dc12b02f50126005818d017601ec3ae80cb0092506c2a893992e061a3c35e81750b12168c45f8c6f2652316a0bac1491a0a34dc5bd88a4809315442ce854b02ea01242c485a3117222ec45e88c50d2648e490488a9110621a46768aa7137226dcb9486a502da3bec2648c4f2aca05e4ba781290a460efc15180af19ea0c9435e82ad065e33dc5de95730ac6102cb6d8884865f51ac72642ad8eba14f439c873d094e12a48ef84f108d21df404292ef0c023e0a0bac693137226dc47640cb8016063403d81750eba50f41d1836b0cd25b9409d873f031a16642ce86bd04ea0a1c12184ed064211bc0b1815f0b0a14c47f7803f08ae37d475040498d2633ca005c2ad019602ec0b9859d0016066406f807b0eba5c0ca0d868f0d7a154419785890b4622e491c847f02560cdc1f48efb1a1a34244df89bb1a0e131cb30804888ff15442c485a3168e2d3c231848887d304ac77d89bd13824acc673432f9a0a34dc5a68d3106fe52ecae642ad819601ec3ae83a306d650f4143873f0b321af4334824308de161429a8321064a14c413a88e52caa5214167868f065e5b9473395fd02e6167400581990176154415685890b4622f445f92c126520fa4263847f2c9a2cd223fc12b1036018c030888e87d315442c485a3117a4b0445d9209111222e40ab8b551a8e34fc1f484af08c64a3448c851f09fe2242156cd371a6212ec0828ea0819702ec34980cb19da33cc5a2854b25125a42065c0bb02e6167400581990d260d2403d8cf30d964cf4082810319f6131c87540bb80f61d7400585510176063406582ad1a023454555816d2e9e2632156c00b00f602ec0c680cb0aa20ab215ec0851dc90ab66808d1519de1624a4e40cb81961d742ce8d151a322aac8e984c9117e4ca40ba96e5287a5b4c347964d1d2505d63ae9655074e4cf4a4294ab0e1e37fa065d62526863fba05dc07b001616740b981990176032c15e84171a0205b406f875d0b32167468a89c713862d2468c812b2d2222e491c95cd285205d41bd8cef015e136cb81932b1a2e1a3c35996d3009253d4192973b01060ab40e796e304460c6483791fb0ef90af6680816d0eba15442ce85931a2a27144e48b491a32344c2c496910256482c26088b90e2e338491c837b07121ddc67796d30e7e18aca3f94231a2d032e05d81730b3a002c0cc807b0eba16646808d15138a27245a4816d02565a4445c923902ae50a4ae6817519de0dec05797030d7a1cfca0d868f0d66375468b9661251a344c2008c4d26864a0c94591ef0e461c5457e831104760a9c14b40bb857a032c005807b02e616740cc80bb0eba399c2cc95fd1a2a2d2468c812b2d224de445e80631152041405080a708fe33bc1d1943d2666521416782d1133e4a2a23fd1d9269e1c5c311877d2bba116215ec0cb001601ec0b9859d03321d742cc8d1516923464689969111762224082944b1d75032e005807b02e616740cc80bb0eba399c2cc95fd0aa24e94b6980cb0b12168c45e832f057a15745a4935119dd0cbe2cc875d09ea16141d1943d0d7a387a15ec00b00f605cc2ce819901761664afe875d1cce4e94b6981511a25032e2cc875d09ea16147338b8302a2370c62680cb1ace0e8c39f943d1c3e50cc35b40cb82a2370c2ae855126a222f42d384ab0976032c6e440bb8eba399c2cc95fd064a5cec05d81dfadea2d2205dc3a30e7e5214927890480f7154403d80bb03be0af469d85890b4623144348d1106fe0efa15ec2bd031a077c05d807b0aa20cd41958d3b157633fc6888c630b1213240b6837f0b46559445d88bd2412220c4778d3b1a5e2ebc5de8d4a857b077c05d807b0aa234ec2c485a311724e7c91c89e683bf02ec03d83872b760cbc15e83bf25ba0cd40ef8589135e33b44778c5083bf4b740ef43918b0e34ca197c07b070e1f4439680bb0aa20cbc3a68717057a063428683910b12168c45c928127aa1d5450942bd92060af45a6432f80f60e1c3e8872d01761544197818d08fe39341c885892c26168c4d78ce3117622f46818d090aee48244418dc487233414ad2839088ff4b74094813b2a250cbe481845f057b575c5a340bb80f6002c2a8859d0ec60cbc05d818d057a1eec95e877b0e2e19bc2fc88a108fe142447085512bf20f8c44f85890b4622ec444847b098e2bfa44fc5511c262bc46c084d3027623e42d34509866a227a23fc5510b3a1eec95e871711421d8c3bd85f90cde1cb41c387d10e9a23842a895f907c6077c2c485a3117222ec940888908fe4f5215ec55101760634284832f1a7616242d188c50fe62aec26482bd01d25aa46a148f98a1a1c5c2a888bd118a22a43f9874d057a1ca475a8e08913f33fc4778c628a1301ec1c395bb077e154403d80bb031a0cbc44f85090b12168c45c9239070e4a049ea857702ee04a439687890d1e597c057931d064a0cd45ad80852419142628488f8913f0e1c3e892dd0e5a154428695f90e2e0f8c3a681df0b12168c45c88bb2502597c44493d50f1202bc2b9868f263a473423c84af15611f462a88d9683bf0cd467988ef18ad02ee3b1800b0b3a1f4444f807b02e6167400581990d260cbc2a881df1a7616242d188bd25821d8c7338b5919fe27b4095881b00c60e7c05d8369120b0b3c44741df8aa21cb41c395bb03be16242d188b9250224123e8c07b0b3a)))) (q (q (ReplayFast.packedGroup 6 0x557601f83fb24a649d20dac6eb036937fe6ff88d2aaaf1824a2a41bd807206f2aa7c03b28c5553693688c8aa7f105c044553b8d1a1d848e2552389fe00cc46c42cb8e620b2aa8ac1d90829544e035833709a218ac1df886311064b04218c431245923be1c388eeaa1359241fc4491902a2484408889701721a5424840bb9126203405d55038bde0fbca3381b0a9ff14540aa54ef866e599aa76c7b52a1153ae03584b901c953869dd8542a983157c0b3483786fe0cac41b9428a97f100c25c848ea9771d643c3538ba71651922b2c5510e5a15cc2b28ce2a947161c9b8549dadba0efa998c58d285a53fc292414fa662053a57ed50315f9526679385a48ccf199c237548da5825c12a44c7f110cd521e29e8456a90306a40d2831899cf178c67347698ed20ea41b552618c16196c930547f84d20994823547da4da496491e85b508313dcea3e8ff103de3dcaa3ec1ab03ea3dcaa2ac1c92afe18caa26c38702563e823c4c72d0f113cc686684271e6150fe3968844a87b109c820543780920132a1ac3b101b61e9c2c195310951508e3c982a0a83f0e0c1bf8d6286df06a40d3836ea83b04ccb3b540d97d60f945f853f189f20b72885cd1f1a2a44260268be88f1f16643c791c527e21612883d10722161b0c88453ff8b3257aa120c2410b094aee95d92ce9b6b17b46da53f9834a069c14d52d3826e4b4a6c7c5990f1e363a9f8c665092611ba90ec611243a193a8ead3f123aa45dc3619178a7e345ec8c086c9230d4fbe80594ed212d4f168a4903703ca41fa9dfc1f103d63faa105c20b2b8137c601585e1084e13fc1f78df10c6d058e0b1815b0a854eb69d690470bce41029d6c5ef0bd246a29d4c15725024a3428f8782a74b131c2d2539f874a48129cbc7591e7d4e2e6c088b8a6e315449e1961691c3217c470890f250214549f74c55875631529b7c12d0662054a79fc3291e7d3db639683371ed94da68c59037049a430a63ccc79147a22e29abccbb0f4d4d2619b9304a67b4854b23527da4fa1062730c4f709f215fc2c08e608e4317ac390532b8bea0ff298ec6592b354c2e239842107d94bae32785f327161c3c32494d70aba1c9a47dc2490d191c8627f929711f61c8226ac6c5090a135246cc709022a2362973c52f060e017a971c5f52d7922de12888b699d733ac93b52438bee490a02fc05f03c201742a152e1ab5206ca967c24d116d4b2e018824d2595003e00b800f01154b3600b800f010d4b2e2f492b1102e496432c841887870c1411083c3068d4ace36295b088a70594229808ea557113432752998bda00c40d95087805e421c039483981263c0405f87e710713aee2f281b285cb0b9475d528983ca06ca930c1c9000a08d291dc329298148de2b085aea45b155c9714c558286036c0c148c781723154b2c471f8e6e57b2091c11509fe1c2409188c70e3d48ae08a8120a3eb079c83351eda84a13c28eec023002a02b2009c021002602b28e6c035103221bc0d8867507d9467623484a8a2971a546c05087ab9606c27f7c72d13e121162a888449f0749ac93b85f708b53d262648cf51e4f48dc0744ee587524ffc7a485412a293aee93688092b3216dc1644eb58e5a51f274ed1230d8e4472691d6131a462aba749c70f05b139ce3ae87a90b71348e26484cf1a4539362ef860908521b2431a4e398bc6232470fc3ed10de209270dc21b02be021a6ffc5ef1bd320640d94dd5875214163b485990a0937169e88cba8863145c29084309b671da48fa92a89b4f166cafa4d9d9b2e4a14b0b4d978aa2169a6c0c157250212426b0c559066e1d32693c039037d105632684149a0f1d743d587789a0b0ed43a991d09a071cdc17b4cf785521a8c37e4cf58b1213242d24519aab60d22243c519090e21f23c5c73f0f4d1246247848d0a3e4fc20bdc8b92502585c45e872d025a0e14165417982f605e429085230aea15dc24892e70f15316e45c8c5a99d7004400682db0b920782673c42707d9338612788c2993b05b41bf81788a3b0e1c28e491186fe244263cc16d0eb24d5c2d3451da50248e428e4c6f98de0e341bf8dd898df36541c38db298d7367434a8d9898b705ec0bc85172ea131560ab923918d52fee408954f112e144c2474bbd870e2ebe25e8911819622e44884b99a5c257325c2d55d06912e06a5f8bfa872b151c1ca4b5b8e7650da281c5490a0515ae0779630881315ac2044807895a201a5a8c4d32c192bfe01b808895fb50743d2499f8a9e133c05c899e954b02c4a4c4a3d82da4a0491c87592c15284e1c3869511dd279e8ce919b0d864662196c1330659244605c84bd1222169c2b485650a2605e49fd8ac2913702e444d848c937f1af447c49bb817212f448885a506f622e43d3923902ae1a3c5cc49a9954a2312465d3e71195267e2018a3c931b12f4065451d82f205ec2bb851c922312f42d280cb1171241635d84a891f30e9ca2a48efa4724a043c387890aee581a470c38710be219c48892812542537c28e48cb91721692452c1d304552286547806b1909227e27d84f905b51dde19383be8d971e2428f953a8a13154c1949368891320040aa417580d205d223fd2a11196548c2b4934087d3012468f432f8aa604ac1c7873724c24b142b491ec865b1cdc8f642ada89a247a0bac32d02a9032e0ab9239017202ee0bd81790a42) (q (ReplayFast.packedGroup 6 0x24d21adc37d06561cc42a8858f07aa169c6ce88b9117a231442588a9258221a4b4d87510776178448e812d279a48ecaa582f705e600ac304835d06b6236438c84f30b0e119c42e411786360f7400a83df003a021c323855d08ae116c25586e91b3a045c4f6431b86561cc42a883dd002a00941ef8023003a13943cf886310ce22a4950875123a65ab4311831b145d1e7e27285510f3e5ab44e7479f86fa0cac1dd83710e620f7445c88bd250222a496096170ea2188c22c8063279a250ca7e895e87cf424405989c913a20f74afc96012be20f9c323c64710ce4a848e98d97097a2aca323c32b0ba30df41df43e787ba57e400a8025004600744fc898f1262161c25e85a5118a21a40c286a506fe25c21c9c3dd002a0f7c00e856107261384b3e415180c64fd209ac37d27b102ce4e489d1016604d44958151149a28ac2a783e72d9505462e89687139202cc09a85d102a202cc3238135144e57dc3cf493f930624e60268a3482a3274449585510976169c4e8892b11724a04b0b8151123b57dc4af4151866e054448e492b9452294452484b51b3a1f222e8c0b313ba04d405995f7147e139c4e883dd0ba2172c35f87bb237246ac34a8a46923b57dc51647c9abee294a3cfc5d10b9629244e88a4f0d7e1eec34a91bc87cf22e494096970f3d04d60c5859d016604d44c28a51009a28da09ac135139227441f38a2b14aa5a5c48e889724be28ea1f3c13513a20f9c4bd898b096e58844bf43e79392174405985cb026a1afc32389d10f921554315819512560cdc1f382b1127524ae31589d10046007406e819112be3ed449247c98b3a013451043e7a53e20443f784b900d602e407541358b2a0f8427b875d0b0902ce4e480b31396065409a81910b3a25444ab804d031624f209ac9d1031604d419b87c9095a0f9a3e4c935112a25fa1f3c59d07ce013449443e78806482c4b74135880628ec49c8989095a482a059c9cb13ae273c4e8854f2d5a22e49408589139202cc09a83e713fe4d6c3cfd5f714a90f9e1f3818713110f9e4d7941b14a904d60c3854f2d5a22e4940961702ae290434788c510d20634a1b898b127a0cdc3ae87a929fa1e8c4b3837b06e20eea08bc75d0f521dea059c9d7139e27442a796ad1172055c45e888308c612d420189c907ba005400e84e90166022c08b8135125618c4913842b00de0f9449295f9156504d62018ac3265e258c0018185132624fa08bc939133201b400140b38a9e5ab445c815714624a0405980af12722634afb8a5526b64e144ff40b38a9e5ab445c92812c2e02cc05bd5f7127502ce2a796ad11724a04b0b815714821a3c45e888308c612d420183dd07aa17540128ac30166262c1578da7223a1dc437f8623244e10ac0358a472bf2257a059c54f2d5a22e40ab8a31016e02cc25a840308c62b0c520868f118a21a445e858906a2163c3ae87a91dda46ac3d1879f26620f9c1bd82df227206849d1811707761f241958337026926365268989145612f41bf898cacfb021c22b5313875e4c4a1c9c3dd07be15842708392a41705b4095967c932701ac034899295c7151c90542ad855a4d6a288c4bd09762b8a05dc58908c612f42c7816d017202ecba7851110f95a5e1c087590d2a1e1a9ecc16d27b15a4e19983c0ad1f1654afa568d8ec6369a693c2191a4d5a1e1ee95f8acff16042be8542a44f153c9135673839e0b02b35cf270b4136fe1bf8dbe8d031a1c3405661916620eab2fc73f0f75594e2f08427252d47a63878e9323f65b1c01291e8a7ab118434794aca50b1d649ea92850685233e0ce860b119d4dfe34a93a899674dfc659564f89761a549c5548d8eb23db298fc12d263d4fb6b4386d085970b2c431531f80d6155c194948d02a948961c286cb263d10c6198812d0e620e14b33970686eb01ac31584d125be2424485922506ea10c29bfd37f0b3a32dc0268caca6ff062c5e9536d83ca43b297ece6727d949e62d6910491df23bc93c4d039b66060a427c133109e340a95ac38527ce0ca498f5273947a4db2248c4bf09211b2e94081570d2a12fc3654491870e05e634a8491017205e2916c337196d333e97e87868e374ad446447198e361c649bf4c5b8806513244ac0b90972100c095889524592a6e8e794e68043006c01080dd27f1105693984149533333c54d84c11531267e1b6870f2e99263605c899f131a316aa47c705291e1c0a7bccf7905391ce639c82d899cf00bc6735515a77e3c7a9b2c06f26c9201e1f28806aa03154c0bac12d02e948be264922ea4830c1c1849514908f1d74a8042cd809648f405e87e7105500260cf8237106a211c9208009059958fe32e86dd0d1958c62c2875d243158b62fa9414a8ab18240f69454ac4705340158074ac27150c18496baac1b181c31a954d11a1582e01f93eaac0f1bdc08382c0abfb067c04980450f79048e2f381228847092421155ed8abe4a8a71cc1ef1c71560601b80ff282138e63048427005e179c71c88c90cea5602af5c24924991c860198720a52f00cc94b55cf8492239a172c11505c9572e12481b8ab83092401c924caaab0924aaa55b180a2057404355a9843600dc0d28053295e05740b296bb05f60c24b21964f004d560e0f486090096560aad2c4452a120222a2ac04b28a9566e63a8bc0ab330454ae7557f800e0482ab9c2490e0d) (ReplayFast.packedGroup 6 0x3a2c2f484f909ea1c9c2f985ff1d1218cc74180351d1239dc0038e7d1896470410d8203102e38a4aa68e688c67001c73e81e303ea0d3c0af8e28800f001c73b45b78c6a1be418ec4291d09001e51d8e7f000e39a413b8e81076e16041b5853504f2060c72185310afe09ec2548e8d0a66592c27c84fb063a0b7c0e785b70c662f146108c2903e61a547448e910dea3092319cc6f071a121405c8e85021e2b6a2dbcd95181631ac05c82b515890c7674083b7064a14cc29a8e7b063a0d4c1718d58811b00dc2988527011a021c08084548b63105c213944b1d05001e27a85b7000e16c413e8e768b6339dc0f285b10c663a0c01a8e4325c23a3413f80068c672084458881f0fbe079427a803f14823a143198e892ad24cac7148417005a011c3e48e46948300fc27a96df1d125afc1fc86091d1e105c3a386368c6713d4aef8e8b007e182436486350c66105c3a394491d1d16c62d88a3f89ea16da003c4f5000e16de2f785e91d06577c7454007800e209440c85b1a5120b260188e46800f3a0417381e509ea001c404881705924e4c0e58e890b624a2401a802d1d0655a471442c983ca13d4000804725123aec71485ef1d1255a474140079d020b9c0f287fd1d020b9c0f285b7147e39ec1648007038928fe29983250a6a070c190889e94770f4474844f7806e13dc27d80951bf128de5188e63049e393a518c25104963a2a517ce49029a38ba516c5271fc528ae0f38a2889ab038423984d49453182cac68a27acda1a72510d58d10561f9c05f49118c0e00b40fa84291221280e37c84f093ff0ccc63044cf899e134c6f649fd8a924be24fcd4371b9527764ee84cb098e2b824eecadd09a637aa4e8c4c52d1112762cb8531093a16124e5c57f094120c61df88310f0d26e65f994371a9d26c626584c3155922767e38f37029a42ca438c5f30e4d13564a5842110e2227426a499b8e764a724ccc4271ee9265e21383ee91ab235495849938dca543a470c38711c1263e2a092e6931b0ea46d9497f8bde47324bdc37f18f125c62a8945886f3155c1bc479f806a1e7a4b1c55926dd17ae2f5952292bf16249174951806a540a4a5c5e72615250e0848e1a927b1624571493189f624c249dc1f11b69114e1108452925717ac94b49258ed624aa0a2c145124902762bf809c92730994af7491984d6554a04fc09f2dc110262c5891887b70f6c20449378aaa337a350d69b0d4124d6265964c8e3f04cc38f49318a6a58f2497c7af2ce924ae39d9432925358acb9d492580f24c6a1f5c38707d5248e0ed8320923b1dac5ad4911aa3a06b240dc2171ae91f260a680748f3f17bca8881b08f1b00fcaef952d28c51a9681181ef1fd1191e362915c8ba3191c2e8900903da404a323cfe720ba07cc83145d183d24db22d0c4af15e9163e2f49578891714d42c244878b824c8a203c6bd28690f9e1d886bd01b62bf4a1a878d26ad0f568da91b70d8646e21aec763296902ce05987632d1e0d74848893906ba012484843938e6204b4453435d92de5a340594179897e05e21adc4af0b12145428f85a128624a3218dc1f31e0d05c62c484632ac24ea43c188b90a2a1682059c0b31381054609580b9097a2fec9c740b38166424208bc75927ed02de1c58ce2816702cc05b8049127102ce0cb80b2816f25bc0c480b382e242444e480b313ae01340c8971112a102ce05b80b3212227240c58191127a0cdcb3393e5131502de0b889d6816705c408b9091016627244e880b702a2013451a8f7f126905464ee80b902da0dfc25f86aa816f42444e48015004a008c00e80b712e206144a583372cce0d7205bc11713ba27240599091022e05c405b837d0656274491283bf10c622a4960815103160d6a0a8c3dd07be260c2b08191127a4d3c0a893cc816f0c6c42f92812c2e02dc7bf835babee293a18dc37d2de224bc7bf80a9136105c60b890910aa2272408b89d100920c6c1ad8d972d5a12ec51b435b91724a04b0b891d06b60d76afb8a0286b70cdc46288690ba10c6e0c2896e82e3045c84880b3139227440b885632bfe06341ad8d9d12760614488898a82e342444e4811713a205c41ad8d9d123a42442a889c913a2045c1ad85a7117248e46ce929f06350d6e25e84bb126d0c6e08b87c912de050c848855113a212ec2d388c50fe60eac0c180af2bee03a449d4171a12201240c3896e822f424405989c913a213dc1ef811706360d6c0b8856327fe0f74afc835d1566528c49d435dac02154425e85a71b3a23144cd88690d4a06141bf898a82e327444e480b32122045c18d835b02e2249425e8d9d123905c64e889c90166424408b831b06b60e4c0a183370aa21b0420b858f07aa39cc6d3835d0eaa24ec4918d3b097a118c2c496ad117222ec45e815711524b041d58183015e123424585210a3e1014203848719b2206c5f187511ac205bc0b8802b0bc2527a1c9c9c921225c4418d89c921222744059811706b624a425e8d9d2836262a1add5f106ba506c2a8835b1a765ab445c9239253e061c4c5435d9b3a12bc4e7435b92a2257c2578d9c863702cc18d8117212202cc4e484f707be158c0c8960127fe265c52783352ccd045e84880b31392045c18d81912c0227f49fe8185283a260a18dc9d7032a0e4a08bd091016627244e883e713721b0420b831b022e078c1ad84bd095e))) (q (ReplayFast.packedGroup 6 0x49fa43dcb2d164d10560f48f1c862b0c5418b84148adb504c2b6887a8e27166c16d889f0e261612260c4c12acd3fa67b0903703ea46127f1c3a50d5e54ca7e8c92923a127fe4948b5713fe347a7e3c0b30b2e57d27dac55f26793dfe84d9011049643e23cec79d1eeb1c2c3a14ef5ad56539c3bf4eed9e76092c7954e9b8ec60db2748c119028d3a3e35182989d1b07948334e8ba206533480d4e8987be0f8425080b29d0b4fbc7429015049e3fe2742d3ef04a2427a741c0971d030dcc9ce877a9cff3f446028c150716310a73ec097048d27f62c589fc9cf72d9c9428b6c9cef00d4734c5ef25c1398e873909504964022684c7010c1e1c12483cd09120e3522351c6af01661a8a730c6892a79391e2c1956b26d5175e2eb873b1c8e009a727c2d30645391e16987149a97157c54d490797e2352c4838d449537239c54d92a29c874e341234e298d721cf447c4e1d80d62f1a70dc4d3292a472a6fcc4d31e4e472a6f5c4d30da937162c482ac9b6b0d9c95b836a9b6736cc54684c7150d36ce26984c919192cb659483e51659216e09c885a9b2b43b40f890129ab31cb42a888910ace3c9266fc4ab1b2d31961c294c6964331945908333064e2daa66cc5331b8931e69e8818298d31ca428f93b898cb31945928b21166131966348c65066231fa634c329164231a2637c5e503ea4702635c5bd2b910c0e1818542981702cc97a86be8f97011c464842900561f2a5fdce1d29b6151c2a68bb696b73d4c79683611e8d1d9e3b287672516549259cc60924f916de2db864e95c745a4571913495eb06940d3829895c70d848614a4f949e3c7a0ebc1d706410cf619e96c895870044045454ba51e152c5f34a4f949e41da528d2e52265293e0fa8fea947f00ac46c4a3189f64fc24a1d60f016521c622293c68f9f0b841a646339c963bd427f8ee68bdb14cc29a828705160c82164c2250ba2312a10bc4f50a62149caee83f7007611720dfc5ed256103de07b96cc821314d42938166800f13e40038e4f298a160427a94d10ef9023610b81be800f391c0468e43006204247448e77000e39a40f486090096546451840078592001c73e815f295d02363198e77000e39f4164815f009e042410d808c8c67001c73e82c9009e00ec4a145b1807657721e6c5e503d2182431a41098592042412480071cfa13d411095691d0600d42f78a3f1c8e18cc74784ff2562207c43a87cf1256105c0478149024d0c7620b808e859314c42938e29063a21c474283cd1c86038451f82c90be217d47458e8308ae11cc2108adc85930c7471482c903ce39a430a81a51cee042452782a50b61293e37586df1cc10b2651f88711d0a38a41e68e4301c20114298857f094639dc0038e7d063a0874164802d14622a24545881f096a495a51fc109054e39da1e6ce291cee09e473481e7005a0f32438ce771c5200b443882791cd2079c1e648719cee001c73e83cb1c52390c022831d1cee1bdc164802d10e216c4518881f0fbe28fc524c41709e128fe016857f0a6214d403a8149033213b40c1827f095121c60878e768b6338a40f38e691cee0b242c085332c961eec748431d9c523a242d88e891c5200b40fa8a31104222c42f28e7702120c7474686070c6a1b0c51f431d9d120c7406f8e29005a07d4518881f0fbe39dc16480071cfa14d44388e43008a01d40a483cb033209fc0c148719cee3a24714802d03ea0f36518881724da0f3218ece29005a39dc0fa8a31103e1f7c40b926d0b6201cc02283cd1c850b2673b8e29005a04240038e7d063a0b240f1821d040628c47448e69104222c44388e851c9a28fe1348e8a90e316b4748431d805a1b044388e8b0bd20c7474481f5146220844588e910dc61be47468e850c0e565a18ec5270dea1bdc2d742c9863a3a442d682c8946304241248a3e859338a4016810904920b245188a3f947e4702518ce850afe14c440b881f24da1f7c1e68e43094601140708a89151a12dc03943cd850209e4746959f1cd10c761538108859338a4298852703ea079c7448e690c9e18541e641098a62149c73b8a311d220c7416481e3021238a40fa81e71d1239a437a864f0c2a0b0427183cd9d36115a084c2c903c63a445188e77000e39f408482c10dea3a240f4815f295e39a2164c2c90799290641288191d7516de2fa8456879b0c747488a311cee001c73e87b302060b0410d8e29043a3a2418e8e910f6628c41e685ed1cee001c73e82c1040616dc73445b189ea16c218ec0071cfa39dc18e82031cd208747448a491c520f342f6802d149e16de38d81b2863b3a445278a491c5200b451883cd0bda39dc0d98817103e208493687df116229447348ac31d1209e45208e43008a0c7416086c10b6d0c7606f8107063a01ca561c5810a661bd4b2587ba94a3011c4648e890dea193c160841701be01ca524ca4f1d2228c41e685ed1cee001c73e821b01fe00dc16095810dc6390c7468a4905924b847344a4f949e078c7488a311cee160429986f50f760b04b258e6903ce03fc7144a4f9d1207a40fa8e691c5200dc524c0071cfa014c4a1c9431ced291e6f488d2948318243038e6904f63a3251dc1e725c128c673b8007079639f21e6ce8f079a1dd474848718a4e1bbc59c47c98e363aea1e6c3cd146239fa319c4f909ea21c21e6ce8f1cee001c73e8e91079a) (q (ReplayFast.packedGroup 6 0x132c8b483bd1026531c43085690aea19d4a674c3d82da4ea260bcc1316fa49cc5df4c13809a34ec3968c1302560cdcb3c4c13a4e62dca605c7a30256347c58cc04d1c2d2af65f48195157a30946238b19182e52346224abd957a29e458d8c37183231249b684cb0eb20ef466788650d2a1fbc61d80ed2e3a01ac6164abd957a0cdc2ac8bf90e5a4c145368375078250cc606885f0e2e5c74940877918221d549fb4abd96164bfc58e4a5f986e4c8c61e4987a65e304a41bcc2907662ff4ad09168869b28cc52589f9069a20dc52f898690672ae441994371591297e095875d0ef6341c2fc87171daa3b6488193e514be507c8b4881304fe05b494d925b1f8e282c9774a5f906650dc2ac94351ab9261e5198a4b106e27e41a68d070e2e4f944c391d12519261ea1b8d93157a359a41bc9f9069a1e8c9f2883716d62df40b6927e906f50dc5b9883716c11e8e5c1804d17151ae6531804d14bd0d369f193e5285e1d743bd8d070bf21c5c76a8ed922060d3494d87a30e520dec1de8863115235844c3898924b64bba1a6c65d284209fc35c86bd0546099c605834d278a2582a17cc2727ca2ff4198928ca7c71d743bd8d070bf21c5c76a8ed9161a2c6458d880b1606440c151868c93f327e49f194f31a9d4f8e58b8c23182a310c9a48c4093f34f8c9f88de31a9e20cc4fc53f1a85e2e729f1c75d27c6308c58b8c41066e4a361a491489497065c5254af1809a2bc2525d6111466292a848c27b20fd292e5f994f31c4236e4a30838d1fc528ce0c88a33031e28d651a8a4b286e372c70792731b51292e8488ddc946b308c60a8c4325fe3102519c1910eba3b5476c877b0ef217e4519868da4b61a32519c75d0ef61de42fc8bf3031a292ca1b8a33146a382c6df86bd2561292e3ae877b0ef217e45258a4d25624a343b34fe3a2d20e5c6c54de39b5201346dc4d999b3235f26dfcaeb09da380c25f917c9b330e241988fe298eb372c0268ddc96df0e04536489388c6224a591cb6f18ea2c8c1c08bd114f601a49f84b23981a2c8c5364c7595a22c325b7cb6f18ea36941c3806f27e12dbe5688b8d071a2dba612cc251b3236fc6f14dafa94637441bf8dae984b30946238381182d36661c3838d1b31531e1d9827104fe09f413b82e12186463c7d6907f2b723c02a5acaef07ca2b92a51c387071a364aa4fc16d2df14f1613d93c4937326e469a5495973a2c5ca17c04d176d44ee2ef95569127164c43e880d112650ba400c24923f21df49ce8e84872753ec20183931001248e3a089229fc744ec1e28fe2a27745241e4913a871f0e3c1964ad1a92a2a0c0378ad0a92b01ac0348c769fc70f3c8b4456da42e3f8a25bc4b70aae1cdc34a84030ad9051606b814483af1d040eb4d038a6a14cc681546ba3de51aa512c725144931e62cd8c78a9171cc419587508eaf1a248fc46778eae19da091c033024551c63a390fa9b031a546c0546386563c721ecc32b07b15166398832b2451233e467882ca8af074c74754498bce0fb2560c5ef0365202e19a880b158150d6398832b2867202c3a64fe3a9160daa165c12d05952c8e035806d164505c62578170909f0e3c42744139d12104a3cec6170f392c861da89fe932f036c7f14993876a2c8226ac02f09a9178e2f1899681f703ec4c954318d8e56ba4c7c535131d39360f78e4ca83b0a24a7845c387be170a637c02d18dd252e017894aa83700fcb6f409d8af60272a09c0a52a7524de26889369bff00c46ff53fd83de5832969c53b25a50b1e0a482c6872715641c9520b8966482a172c1eb05c90b3604982cca7f71794ac14f7380c63dca9fac337160d3de61958337161121ae435845c9b0b1a8c6c28f78a7e32dfc1bf8b1ca7df121451453d986562f929e5c3b10ecd0dbe9dd836ea78f3dcc00144078e7e101a9dcc5970e825c8a24cc4990a854a5e231929696771a3c38045c38b86175459d48478f52211a848ce211b7249cc62047a187be0f8484847678ece1e829d4c37f10253de63518f78a52f12b49e54c6798ce4a5a9d1c3b3170245a2596c38516594e560478f60a5ab134496a539390d25a4a0aac069066605521b7c3a506de510a9c7c4af2a1a50c42d2538d897634c29b7c4a30165319e194833318cd0a5e0d281a7052d4836192920ca6db0e041c38c18a67b0a248b25273870e49ca59dc6a307c22cec05953318c324862275d19d09d54cbe60683e5181d4caea068bec9e7f0ca479f532387ca30b298dcd8b06fa36e2382c2b90e094c2e2fd8458a5f301f411352f5a3ca0b6a973c21d040e4b9639f83af2bd14a8e95192a8a56f1d743d352b1a5361a0c9774cbb87621e9a3d2ccbb0f494a8e1d48cbaa487490c136529da4de09b294bcb67064e2cba946c27f22054a2e35e80b3251544b675f8ec30d923b22176d12d20d60bb489d527f870604cc40947058d0e1904382525f825659e292bc385263d24d67e785ad1f95220649a88812df948be3168be30a465972913c4690cd92a8675c93fb154148962628002a39b52b427651bd8b060da28dbc5830ef10e761c4839ca2731edca384f1d8aa23c7289aca3d117227ac28b8515272926a64d4946ea13f0cfc5f05091895202ca6bccbe30a4635e26c0c4bb1b01408e39883312d153fe61e791029e7f0e142a983bb1e7e159ca2b4f1da50e27aa596d27b0652) (ReplayFast.packedGroup 6 0x40dc7b0918b056a0934861832d03ce0f32196d18b206e0ad412690c304ea463c2f48f610b3a0cb420b844722fa041cb60803f1fb645d427491851bfe2ed2274c1072d8200fc8ba841704ea463c37b84ed09061954139826f1f5a41fc515958d12fe2092223c417049a430c13a918f005a09cc7d6804501c201cc3ed926d2b1a0f36137907e865b462c2f4859d065a45f408396c109e200fc7ed91751bfe111a196c275065a45d401f81032d810cb61e6918f23161b1425584731296320c6f688770df61f8458c8fda856b40dc2f48f610b3a0ad48be81070736163c19688171042506c01f88af11624614b6090c309d2105c5da918f01f63eb4a3e909089d345f42ce84f109d21b04372848323ce463a1cdd0371ec23b5476c81e31fd2079c0f886f720fe452427684f104f21854955898f0816150c1848487073609ec13b8afc865b45d41eb917d020e17a47b0802d0b3a06c440b881f10421f7c458844709e2105c4a8832d0156312c7ed8b19230a2ed48c780fb04ea3eb443d90c2976b1b0cac84b19840e087483f9149008e588a196d17522fa041c2ce8f610bd206c441088b1088e13c420b96c1065a430a43dc0452bfa01d408e8fda865b2544a3288c50fe606c440b887b065a421a43dd25910f641fc13c931d1f5921eea3e80e8888f1b0437b86e5230a463c2139590856b40dc7b08ed51db212ac5da9175007e21ec0f18fe903ce07c4b1685f5088e10dc83f91492c6a18544c7928306121924b5d82b50552578243dc03f0bd23d84016858f103e20843ef87d3116221ec60985f5230a10a43648e4d0c6a41fc3038b1898273d84a0a841700e60cb60228047065921ee06f84c909a65b0443d8678976b40dc2f48f61084211cc4a5879f10ea079c46d907f25662c6613d918e95b3084493542678bfa099c0de4ad181f609ec7d6907f03d22a86a3e881703612a1612496aa90f7196486147af8f5e131c5da410d821a13c241bc2af15091ebe57684cd15b90fde2fd9414879b10a421091852c5a45d2196cfad04f241fa160c417043e0814222918520fe45f436483cc81230b9cac54021865a0654196802101220b0488187af03224ba40478f610566580c37886eb27c245f40c5918507ee10a48ba883712323fa241bc87b190a2f1c643971718ed0b0641b81970582440a41bd10304720d4413490c30492462c46188352492099481b92cf1fb5024641b809094971d8c1b54a35812a3eb2048c02101220a8c881499385465012473d3f517ed1ab6b428d2c869b2b64587432d9372061c19689b9030a0624356883706991c0e4739174869b2c841a79148865b26e4010834d030e55c4196434d804226e40c38091065a0e9406d823923ca36d2048ced51db25012010c021031600840c38021069a024438183ab22d206140c486ad1aa20e0468546ad8d5a440a44bc03d25f11ab615782a90d591c0e010834d0e06440a3d2c24901591c0e15482af056606143568c6726cd1ab656a8c7d171201a47b092cd25ed1a1e01b96cc81230d34a508021069a0244356818507624d2c1f3852d0a7a45a43d280b30312034468d899326360abcb968af522924f2cb2b86fd0e061a1c2fd84e9273a116c1048298912b0924160434d8042062c1a64833aada37cc2618e02869b0d34196818700410d361a680208d73130c575434d83120f9c68d818518aa0d3435c8db91b164e5c71046b9ae5a4a321a6cb79176e2ee4b969304865b13b48be832d1c162bdc2598e18865b13b48be8af31b7d00861a6832d00410e6609583372e29008651a8021112a0e640ca8191112e20cc35c4897a5d22a845688a4b163234e444b8dc118b636c244bd29f1022225c75c8d40963338046f78da31bee5a0c28f944c949713748be8b19098a36bc5258dac96334ba46d18da5149705b45254ad18256013419b97151a752a86974819115a205b41bf8a4b15b22c645d48ba115422efa58cc04d1a7650645cd4ad9a88e2e5a525c4dd0d5e16bc29584a7015e54d21ccd2e9032a06443d1812b1632373c6cd8ad91b8e0e6426284dd22f9225697481950322292c44a439387262c3c0368b02949706540c88a4b032206549748b07182601ac7b08837011d292e52b8a4b14f1304e6178c2d26923032536cb11098a2c3a525ca6d269229ea44acb0d149620de1579102877b09249ed402180425bcc51a439380d23872010c02127460ef441b4021946a16ac05986ad25d206540c88393112a264c157802111d92b465be804d16e522563d188951d2a366c1cccdcf15b2371c1cc8dd69497023c5688f60912b292c0268ad31b8622546e44a4b95b2371c44a8dd6872706542d581911dae3b4c97483931496304c8a483370652301a609c1910691292e76b8ed30322065497485ab07262c6c7bc928c9327264c9b34393961a309c5378bfd18420e4c60e4a35949628d2605d65b19352af6707804d1c41292e5f98de302da528463a837f14664afc6a74a339afa01346c543998806482a196c19707322fcc6f1816d031e53cc710838d0eb20cb47f1439d94c201b45ca4399832e0d340c78a3327e2378c1cc8a4b073a362a525c04d1b3128ce0c78b1718820e6460283312ab645224fccaf91027013457543bd876656748b4434d9466292c4fc834d157a302c0ca8c13182e354c55c812b220630f46e08dad070e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x474c51f4f29a7864d6a76cd4611b1535ce91c8d7298531a8c37f48e1985201246f2456790be238491c92810ad2159cb044ed786724c9a075c4bd01d524de2c4966a885b134403588a911064b0421689369da716f4a744ed1874e551275cd3ed07813a569c492f4856b00ac15a48078a92201a726c0b9019659624fec71713f939260f48f28970301acb9043eb97020faa70fc7f101d9387669d8bf9009a355a70bc05100aa488a707d51103653806a4480ec9bef1af484584a09beb2c740268ba29be72abc0268a6a83bf077c8e84ded809a34ca244c12b2d0601a451e851509112c365868de498db16fca944adb978a568c63643eb87d656f46b84ac595b629be5628a6e87d70fac6f64de39bc62c6a669ccd328d537be13a8273254537b6ad08bfc9bcf13440358f4c9bc72efc1c68b7c9ba31cc47bb4b6f870e2dba6e3d437155d370e25f80ca9b7f4d6c5f34303860a0c0a403c58b100d2b161c68ac49b4b585c9798d609abb1c5c6b04b0d985201346e847a38f462c32037c06f00d201b45cb406f95ca01bc53148a191422cc2569c4c715a52b465688d5c9b37394c92d4307814a54aa160c307058136661968af68bc700bc2f14d9384c6326a6b3cdf51bfa382c2568e189abb45dc7ab842722d5339e9b5871523bd20ce6f38832999f0f7c1f0936e892b125404f4c9b812e4bda641c26b282121ee43d905e98ef1a2c958445188a24d1263ad0fb21ce07dc79d4c67a0163cec0fa90fa90ef21dc79d4c47acc250c22c7c24d0b1d21de43b90f8985b09f48b2458fa8fa205c2c74c1780a247da609c4532b62535a43dc87b20151e6633286170f321afa517ca2f1d612ce68559143049a407a4eec4d113b92ca6594951520d52ca659481e7277e407a594cf0b03ca3d2a58cd033049a42fa57eca87190601ac5944ad195a245b42148f5495a3107c2108f58945328a48bf4a999e163d6c1268f2c949f06a48f4495192a245e2520d0b5205209348b24a35a92e060a515c52d290d25fe4bf8a4e91ef23dc83c4a29a05e093485d497f92fe07a40f78f0a944f3e1c1268f9092ff40bc7ac81e720ed254685c824d205923de7f5824d20ad234e332824090f7079c79d487781c23e620b0c16102b2150a383c0a90e0d02b60d180ac906f166ca7047e1a776060a3e9cb3102a232523dfd26f0efd1e7e01c95d880b703743cf805a8f5f41f483984ff1f791e7e02b80dc8e0706040cc468d89b202cc31f46799da23af427f8e488b434964930444f80a600dc080844e888f181c305907687f7105c1fd43cd8c16289cacf439b834e485c9ce42b5829a48aa133c03701fe56c20b2c03502c908362f7803503ce011c2108e1f2b1105969248a42821b00d4970400180020722056c6010d4501ce029820d0cf900862219266801f008408680732206003c1339036801f3b6476a910304d201cc01b80ff015a0ad48c28099012a5b04861816522fa003c36e84e918d64f3cb18400f8bca45f47d6918f0d8e121432d91e711c61efc00781e303e64b340af9148801f181c514863520fe105c102800e856b1bac2f8941282cb440c1348073006e03fc05680951f5a0264b6090c30b3a3b5476c86f10e06059415a84ed230a5564a56917504f600d483f8609148248f2039ced51db2440c1348073007a246449c85fd03c607ec8c2963f231e0ad48be86c70206463c83f803d276602b486180950cb64fbc7d642b584d2041c3789413015901ce8818f61206e00b41cd917d056a46147f484290bca0f3406f80f31f5a0114ae98072879b40dc15a91850bca3fa41cd917d1ec2440c1348ed51db2477400983cd08b200fc2fd878d27d610349b543cd8852167427483f713ba1b748ba918f0c0e18d4469886f19ce132441b42b5856a440a1cdd0372206167408386f107363d8415a9185079a17e4aac919122ea3f6c21ed29928ce594a1e6c2691daa3b6434642b584d23b5476c925b0369043601082b52206500c01b80ff2d82430c8c5859d1daa3b6481b824d021a05948be83cd230a1b240f981e9229241fc13d86fb2b52029465a43cd8b3a40dc0b2917d03c600dc07f96c1218609342f486592a7245d401a8473079a105c1f6887511b619ea1e6d53922ea11cc01b80ff2d82430c32c84e90ad61b0436f8fad0cf248fc8c7416583c603fc01b8ed51db21c0c8c281f303d2452483f95b1295e014c0b2808b2d7610f4160c3090a8504368c5803701fe5b04861824d0b3a04348be8447079a0b0462582a91b650b06086917d006e03fcb6090c3049a105c2d091750bd20b04469881925290f368c2917d231600dc07f96c12186196454c84e905721bec2b5827b079a3eb2223c21f1b661b04223410d806e03fcb6090c3049a17a432c8703230a043420b844522ea2b440d8918f104222c45da410d8e06461401b80ff2d82430c08686e5231e181c3cf856b01163eb4029927d20fd1e7e01b80ff2d82430c10282b920fe02b493e8a348e071bdc228810c889f56c4045843d089e584a33ec0370202564a2d0c4730f3d044e089812089d31ebc267c4c9099d111e2f4953922ea06c423988210fa619f215ac2b5007a440c132844703c64932223cf610206462c49c918504ca00f4b6080ad2186025432c8fad088e23dc83f8e390e05111e62581fb079b2ce483f432d8b422bb215ac0212206) (ReplayFast.packedGroup 6 0x148e8e588b9250236fa0e1c177031229aa05bc18f06ba58440bb81c303122c5c5858b1d0eb202da0e1c18914ad05de0c781c302ee0d74b08819702e6357c6c685232d3e2d9a0bbc1c302e6063cb0882a506ba05dc0cb85228e9f2efca308b7c82ef065c0b98e7f0e9e5a942ac878302ee05b46dd478386621cc409980bb1aa2268ca30884f11524b04b508c708e9f2b2ca308afa838705cc0c7804903862dac2a98d7f0b1258441ae90871b21070e0c78173009258443a7835d0386518419791e68e9f298c1978b008e5f156476b46a78b122fb2267c4cf0d4d1c0665e807a8d4f27746fe84c51c151a7e05597008a9f063c2a7442d97d610b45fa468d809a2d8230ccaf11601047e08f811d0f89148e2918db88a9f012458345239612310228dcd4f030a47a2228c593293e57321e2c6c921f50e7603c96ae847f08fc16ad217004e0da416a856c872354c444c87e0871b3ce41e88f50857741448ac81f11f0102ee05480ba85632af462140bb831202ea0fcd0e506b2428a05dc1250175070e0fc8dc08177065c05d8bf3031e070c0cb80bb29da1ed4344877f0ebe56ac15d94fd064a0ac494e81a707221c945fb8717071a154c3aa839d0e5a1d34792890b0d1e4a8466f8700873b1c5c1c68553216a29ec4c58c3926d647248458741117a04a429188a90e9e188c31886fd185e186494143918efe1c5c4d687270b7a2d04a4786fd09561a3c5fc8d5917ed0e3658d8b11163a295c39684c90b12224205dc1c329da1ed415d94fd031e0d741e280bb071a27e46858d4f1aa2430c62e438d8d121dfc94e81a70b261c5c3af87610eaa53f41928bb916f22edc5308b9d12a60e340b683910e4a4dac6848cf7173a2cbc311868d08a258b45ca839d0aaa3da47188f63226e11d423888aa87232de40b689530d121dfc3938bad0b7a2d04279858b291e1bf425586af11262e9a05dc1c30f6a1a243bf82bb253a069ca7694fd031e0d7419283910e4a012405d812b0912146c2a79417247222e48e48d388a9f1cbc85a451b9b5a422c6394489a3ee2b3205dc75523ce02ec4ab8b311bc6298c5d0816d1c8e13649b584c90b122e5c03786a72aca153c46b86fd27ba22f21c8c1c30f6a1a243bf82bb253a069ca76875f0eaa53f40c7835d064a53444d687270b7a2d04a4786fd09561a3c357828700921f4c78d8063017604ac8e383578b120e4205dd1e71bc62ea453180bb17410ac60c7834a838704940e140b79622162405b41f9977e38544d58d908387065c1589611031e0d74192848906ae30546218c41187e2c5c6198bcd0eb21cb4316855900d2132c3a8935f120224241bd9281105e1fbc15293df03f21a3c0e1930f053d0d5e1929611056212240c7835d1782163419283b50d3e312460c8c37188a2c6c4898759098e162484585531a0622e428d85231cc202bc9408dd119c60d5c3c18c3b27aa217234fc69f05af0b5c61a469f89a618b48b48b11163a1624a1f448994ea29ec5338a7914ee29cc39693588563065c1589611031e0d74564869f1816063cb0882b106ba2b2434f832512b238842448bb692b3063cb0882b106ba2b248fa869f864a0ed434f8db312b2328c89a8c9e92b30c941da869f191a365c89a88bd19222ccc96085891ef11a7e34f872f226a2eec8488e108e5f2efc8488e148d3f1a7c5cf82d72d3e384a34fc55102da44d4269862d223627ac291872f0e5622e445f87d924724ca44ae8959174651dc923869f1bd52b2619283b5232231445648dbd23a22df2564cdab2236148c39687d916fd0ac60cb82b094b3013456442b1ac22063c1ae8325076a2be455491f723e20ac4548969f14b147de58095d715dd0ac62a8862d05612be64098af8a3e30b5c5764ed9a75e353a519ca331809204e4098a74935726ac8e447d380921f4c547417782562f8c8f8817696133b6471040b78aa22c745888b09297a132405b51f5a92a430c55e4df39be62ae28f4d3af17e5479e5be8049161536ee5658d5f1b764fa40ba51919b72464460a51d182561f662a980690fb2472a8c8c04d1b5134de16b8d3685630ac455d5169a396446c45e85232d3936ae16b8daaa26f1cb43a750cba19644da88dc5510c5a4d744f550c3a82e04acb514d79a3964b0c6bc4df59bea2efa85fcf4523ea406a11fc01f047d302e6058bcca16b2f440248ca2a1570e4c53350918256422a646c2d71919422e2c484c92c092e7e16b8b9e95e32bc453d4ac3a3f62b0c0b350878b4622e48438a3d27ce358a843cc191e52301a561c019158541fea2f85a2a04759fc3d350198d7a2ea27fcc64508b52b4e2698ad29fd3467c1aa90d69fc71b0c88d4fc7879e509a5dace4d03862ed27d6ce831d153de66aa8d571af2318a681c0691c3508fe11f8db487530ea46814937899224da730c3cb1ff1393609690229ba312c49bf4b6f89663932537cb6f14dd113e1bf96f0841308242274d6780765692682d01910e1320e6679536976b0cc46e841df9a0a077a2c7c1e70b1d20ce4198d6693bb037c4ee498f81ea320a3cfc4fb0b09177e2ef8bb48d0f0aa473041ff83fe1e7a2ecc0ef0d0d099e10d82668a7714ec4c745c38bb2170a6c2c2971b0933662cd8cd8867b0e5c19e4f778b124e3a2ebc5d50bad1f2e0f787ca9eaf036c05994408edb1db4a3c4567870e159a51fd543279a)) (q (ReplayFast.packedGroup 6 0x27d224fc25120350e5eb2a811c85df440c851824f225106861ab85a4823b04743548185166904761cb8cb9023a4c1c0d0811d02920bbc06f8cb30b3a4c640cc41a1823a068465493070db906861cb8cb905de329c0d08509023a127c35188c510d248b41df46a3823a32cc8e991cb19ea32c466a8e7312ca211a284d711196d127e059840712cd0bbe1778bd3030e2a4a177c6a3196506860d0837f194d06860d0818717a506861bd81a117a62a4c36e811d1ce60dec08e814303061cfca0e82ef196a1cfc1bd8cb30286060c057859b0aa627ac26988b9118a055c43483c106aa001c3ae92b70b0a1a3c230849f091a32ba177c2ef023906860d08bd685df0c94199942b25c9068608e8187152e32cc0a18183015e06846fc8cc883430e5c7398ccc823b0474659859d0d9205240cc86dd076206843b48ee504860bbc4c692a9030614d46c742ef87ce14cc6ea41a18dba1b246548ca5023a0ca46599361194e0df465b8a931e3a32d208ec11d194904d60ce81a105dd047636486fb030e2f4c65985531952474c45e92c124760474194812d26f200ac45c92390a1204d48eb961b06ee05ac022878310a51bee0c38bd30df632c23c1c99d13421ef237dccb30d9232a4194838300921b740a489b3136a335c423969119d222e42639239254a332c1d3810506924532364c6c9076a05240c9818912821beca398cc103262a8c6598cd7239222e491c942919951bee659804914d22f54a5b8bd90aba4d449e48bda8dbb0e5c65c46c9872e529c65c4397872e1aa22e5c7632c150e5e0c38189196e32a41cb8ca719664dc42c48cac872f1d8c2cd8397196213d41d2876d06d6090cb05850b0a5e060c06d85ca8d8f154c596817b29bd1a662a8904e872f0e5c0c286a88ca30e7c49192d8872f2cd41cb8cb30ca232a465285470b0e168c46288690d2f0e142a74397872e32cc2a385870b4622e494086511952329cb0b8cb6872f1aa40c38c55072e2cd49c480af1966151c2c385a3118a1fcc6578cab29d62a4a1cbcb35195e105c9c480af19660e5c25e8a92872f19446548cb32c9e151c2c385a3118a1fcc45e88a927161a5c34c89a1133a32dc549872d2cba35841cb81e30e311aa66598bd30d47012465b465189fa0ed473c45cb8ec6166c237975a8a9f0ca41df4397998a312a1b1c4390892150a1aed36906ba4154127900686bb092c12890de86830dac17c8e9a80ff01fc1a0833f02760f1c491434186ba0d04b12840d0b92172c2e385cd0c7e01fc3a085bd072e0d8c3729374872f1d0436e937486c71a8c37d435d8b9201fcb12840d0682172c2e385cd0c7e1d04371937486830d0403f826918d50d0627a855f027658949c18e3b0afa1dea18fcf8103ce424a164c6c70d8a413484781e71ef9031e74e912a80ff1d042e485c70276157c27a854f1a96031c0ed8321063e01fc9c194d705920d041b18e428683157c74283f70a1501fe3a0813b09ea157c0ed831f06424ee42ca85991cd60d0462582c9044618ec31e807f153a13bc77883970f750d067558e5306c60dca063c1db06820cfc2a78d4b0abe1944354835d018e56ccad6844b0a15031e2e485cb0b9a153c6a5833f0682194435485990b2a16f42918c4b1ca63abc1b980970f7623ac1cf8d85018e53221aeceaf07ee0d72354c57d0b321654755877b18961eec0af8e268a9f14342a780b70e8217342e485bd0a46194429b857d0ef638ec354878305f61b2405b8e3b0abe17342e585c90b8e148c31f96468f070d0494e813b0e82076c191811b0b9a025c2e580270a6e0a24b9980770a6e17342e580271f6a5cca354c74102761aa40ed831e8d53076c32880b70a9e15f43bd8e3b0e8217342e585c90b8e04ec2af83210d5218ec31f924306c62b0c07e81668d531d0432880b70a9e15f43bd8e3b0a6e1aa2364c6a30c4119462af84f50276148c32846b98d72445c88f86c522411ae635c86c90d8e449235ccfe32231153e34480b70a4604ec2af84f504c61ae4af6854f27a51ae6291813b0abe13d43ba8eaf0ca34e0cb2445d78e824dd22a7d3830afa38ec3bc45238abe549a087c10f0b5a280a274cd570ace2fda267cc1f0092373a244c24f1f0910ce2a884bb1b024b1a1c6c38d079e0f2c7a2432f9aae2fdc67e832f16ad10b64b5896f004d0d763ba95ec816f02a405b433d899e13a457086b915ed0a9674992d105b102ee2c0857d29ae4daa05bc0bb016e44e40c482a485af4dacaa042a5854a353c1528bf7017602dc1ae8be1054a4c1c16b84891a1e26bc89a85891c210b5e05b93071aad0a961528bf3016e063c1ae82a5292a0b5cb4f8d0a85af4c1c15842a5809202dc05d8be117ea153c05b82d7039e070c2a88049072e0d7415280bb17c227ac26988b9117a4a04441852317ce25bc3ac811727be2fbc347939b0532034c06c8bed067a19445f5806b085a5034219433d847a073c1cb80bb24c6520415291e3149e1e0c3be949b04c20cf4ba0807d0bad1e0e3af936b0e820cf2291d30717f10b5e0e1818f009202ec05b8be1076a2c1c29182d70e5a15444f588bd11521cbc5e04523816e4c1c0248bf88387012453541778abe49ac8e78d752bd902de0c480b702ee2f9205bc19702ee4e440c481c3016e0d74b08817717f22fcc05d83b50a460b5c98887b50d120dec3bf87d12699) (q (ReplayFast.packedGroup 6 0x3323e9c7d3023926dea54811c936b0924b2849b38492571a4d6c24924b926aead3811c9343571408e499d849252aa4cdc24928092636124924a9317092492248dd84922372445d20502391a26344811c8d071a0c08e426b84d604720e0c2490381097e12f811c84cb099408e426984d20472131c263023902ae055811c84c3098408e425d84ba047212dc25b023908f611e811c847708ec08e41bb849206ea15cc2b902390aa6154811c848f0924123468b8d1604720dbc1b70239201e8f1811c8147028c08e450382864e0a16bc2d7023903260648412895b59bc08e414b895a0f942c584f3100e481c443888b25e2228c0a5850293133a0cb0192bd18d6120433185f90bb5261615581b8930713e42e7875f048126065a1811c92f34e7c08e4975a56e1eea4b7c3711879223e1cf8967111d25ae2c2925b08dd259e1cf96c492cb0dc4939495d983a0dc46064959800e3a5c1258e509003200404b826c92af062c1f54953a0e23d4c8af91631c7245924a3cc5d18c201245e0494580de22824a1d1430e8e45fa49fc93f223d008e0118943049e4404a3890e69287428484a8747213925068d090c7049e458a49fc24f2139168693685a0925b05340f895d300e9194633485da802b0054328469f802a1a7a05dc01501750dbe00a836e924700549de42d7802a0b5a16ac01505a908fe00a823e9227005452e4391802a0e42487c01519a50c1e00a830692130054673439b802a0e6a41bc015106d1f8600a87e092030054512456d802a15b2477c0151b0923b600a8c7691d7005472348d7802a510a3b3c0150ecd22ae00a899a8d03005434048a7802a4d8a423c015108d032600a80c8913300549dd4893802a4b4a447c01525f918fe00a863e90bb0054447484f802a2c12417c01511d9202600a93328fa70054a4d47a1802a2f723c1c01523dd1d4e00a8a948d6f005435b46fb802a4daa36ec01525dd1b2600a8e348d33005490b4689802a477a2edc0150bb5009e00a80268047447c01190ee8c97192c826824b21b1192e128824f20090aee15d864b03e607d47a8464ba672409a2ead0fb2026094488f45c3849e42620dcc0b7037108e611c811c8a1f105c32545098b2e13b41968ef0891f1fc4073448d8062049a233ce5d1cbe1612196c467065a123425984bd1c1512366cc846795e6119c25d84bf15d5119e5798ae707b3134c701432d9c320cb42648e0487774e9c7ab42f78d1204720e4c1c9138a0f6417b848d12d50bde1dd818505ed0eee1ec82f5137a0eec4f48381077e56ec4f043dfa9c604721ddc2f5137a0f7c233848f12d60f740c289b7128a0df419483bb29fa0dc408e448f87b2123602489e088cf0bd44de848d12d60dfc233448da6c20f7a233c3d905ea26f40b6890f0b122732216c13b06450f7e1f0842d07be0f644f4806512d625ec26389cc885b0f841ef89e9030a2514a7789e087bf0f7c1f0c2f513790f7e4f0806507b20f7c4b583dd030a1d4c4db837d1e3a061c49643df80920f621eec73f034a06a41d7814306450f664ea818b07b10a8e151811c87b327844b5804d13990bde4f08337128909b61368e8502390bd63b18e668393064c05b801280cb07245fa806503163532052c0a50239072603283d882a3480c08e406587ba2fd40328187156d01966a980651aaa0f745fa83df1a3a10b45aa85530b3a0cdc36387bb19f6315469f84bd1b3a169c68688bd11524bb44d3406587c2119c55b83df1a3a10b45aa8d53066e154c2c683e71a7e12f42d388b9117a212c45492c102a233ec096896323b24f3439894b7269e540438b80651a5617849298d4709e6229c202863511a249b440481c905ea0bdc1be959882a30f9c69f83b108ce2adc216875d02a1119e6a98049030e2fd20a8c3df0e7e4adc3478d530b3234745aa855313b627640a884bd17ea169c0a188b9117a060c0ab88a9015e4c34a5f848f091a31a40f18d2b08021014233965d1ac24a0c38c8d46885b06141f0c3dd17e90f7e6a983b50b3a34da1eec0491aa50f66b938d52816700540d38bde815334c46a0804d17dd0096054811c803b04b41988a3e802b00540c983e1002b272400a89e5004a00744b74025802a062c4eb4015928627044f280250e2e005419b855126ee57dc4f64015802a0f74afc8946804b00541ee850e80471d1c8934015802a02cc2ce89e5003b01344e7401587b200540128023003a10b2059c5c307be0f64afb80b30dba14245a884ab1d121a3c3578a1b130a294c4778a448a130f6436e95f70a1227b41ab85c3128626bc5028a07034223bc45c868f0d921472284c5c312860f64afb897912ea262c1c085088b870f7c1f0450987b257dc4c4898112ea262c4c185870d310f8605b91dc87bf064c4a183d92bee06540c686dd17f60d5c2d188b907be2834024897487bf4a041ef898912f2585c4c543df809228f452a43d9830e062c8ee80b71b4e1d544a195f701660f841ef85c301b6061462a87bb0952333c5fd84ab09e214241ec80b307be0f8406d84a9030a170c1ee8015003a0a8c13f96b9010e28d21ecc68f0baa009416f83dd220644548728fcf0bd60f640fc8353051644321ecca0d141e0f6479246dd927e2932153c2a702391b2605787a08d53107c7b346a38ee21612284c0b3142a281450c8a1f0b0e26bc4bc82ad18aa) (ReplayFast.packedGroup 6 0x1374067972b14120c545d0872d071e2dcc46f80af15a50e3e3b1899f25790c5602684c52d122ec2098c59d0699023e3d982d30f664ba40c8859d1412023c6f68bb0811f1ecc0c88155011e5c345a6408f8b3a1ecc0c8808f072601bc0aa8387071e078c5a685af09564ba40c886c10b2a1674026858b07ca2ea477491970806032c2318fa1062a21fc44384770262422489d842a87271a345b5438fa5d206442a285170a2616bc26e8393071e15542a4819105a62ec21c9d2e90ab2155c2a682d31bf5023e3d9808f0a8a16bc26e815525d20644169851302660e1c95a838f0a9234cc7d08ba4871f2e3c7d08b90811f04cc04789a311461ecc974818b03221e042ce92b5069a100c1c7832b12290e3e974859d0322062c1a68ba90e9e2e84b9592bd13fa2ec2047c08f0ae215bc1c742d3a5d227ba0aac195101e371c55c408f8b221cdc29289a280df06540c8806f14b601bc0c88b1f00de1ecc9748191011e01b45a5408f82aa0e1c03787b303224ba40ca808f1ec23dac7a2827d1dfa02e45698b9b17221f3c15486f106e2580c5ba415580de1ecc0c892e9032a023c0c58a57160629b45878393156e4d1c7bd86f12c0620c4585406f83160b4c5e087b3032a06440c592e905a6203c55b839300de055404783b5159a1bdc61584b31ef61bc4b01895d05511bde3d981950316064497482d3101e0e4c04783331ea22b34037815509723dec2d486f70de23e040c892e9032a023c71f83b50b2a0d143df92411c923c5a418c3710551203e0ca85ab831629aa169c06f02aa06541698a7d02560e1c3d992e9032a0ccc2d5807b253e4d042b485750aee0efc418886110c6121444492c126ca2b7456396ff2c0516ae199812b101e4b049b28aac85a70e1c0378155017201ec91c885f05a60ccc1df42d380de05543d992e9032a062c0c8859d01720e1c2d591f3190a316c647406f8f6606449748195011e062c2ce84dd27c229c40378a730b563dec3c0971705a613146474a73870e1ecc0348acd1ed609f4569406f811e2acc5398a8f296a28240378f7094e74c24a1b8a8694e31ecc26e93e103224ba40ca808f03162b545398a711566299c5048b3c95ab1ecc26e85af0a56149c067819125d20654047818b07262adc35784a10b06270428acf370b2a092c964803d1e2d05563d992e9032a062c5f78c5902560e1c19983bf2606217c431857725024b043c293650a2a055456f4ab787264e52340c2a9039e2adc7478681036e09b2569c4dd0d5e4cea566c0691e892b2e7768f069593001c74b824f1d512b0e0f48f20957b0b3c1a44ab78b9216f4157945695473be41278ef6943f01840134967873e52044b38a1f06cd2a760f48d88946f2ce451b8ffb04a242c251bc24b049e4092471ce511d2e094475448a1946e001c764824d1cad213e1cd89d68f9f01b491240cf89ba1abc06787b326751ee6b92834904591a76a33892a8b6716cc88c4641963e318462b82c7178118fe7a187cf1e0d16ce12890108b570e4c57e804d1141033e13980cf0b550b4e6438bc7190a5c5c59340cf8d3a0b4c31f84dd0512026c0d386410d5e033c13982d313da120c3dc85b31e861f3e1288f3a8f7343fc12891248b67079c01686c12b3e0f3441285b31bd11a7635780cf04e62a7416989ed0c7e064424186c11e0e405c023860b20361ee437390150caa1a741e688e303c607ac3e390090f9e0732320c663056e1b9c2f893e1109e160c8de92350ef118fe1698a9d04e60a1431f90631fce417c12890650dce419a31fc2730c4616ae3d98b3685a716ac1698a9d04e60a1406780b703220d2411182250c8a02aca0045ab85a608f413986af09ba069c31f85ab0e7603641448285034e13743578273047a0b4c31f85ab0156026c0d380b30f06393a31fc41107d516ae34085db0c821bfa1f5c63b28150b4e11c823d04e6036c14480cf01b21abc1f583730322137437f80b70b56069c9b980ab023a02cc18382d30c7e27fc1a78f39069e2c8c919892921d10fae05b82390b56036c1f582730512064405b83471fa243a254ec0cf1f252a6e32d8093046d2a5e31d88a48ca3183c3284215842a5702333c4930ccd28860258a208d931b243d345038b36140a54acd9503ea402252eca5d053929d639f832294d329a453a8ad51527132c0324a758992131c56b4a699b962b4c6e64a6382c60662530c75d07624a4466c93a094bb0c0414d4a558e6e497a529c759165929362a98b98948b046c0134a3f8802042a51ad3611a41289601681ac943f0b3c0134a1b874a541250cc6d52abe169a50ac28b0fc1283e31085da872b38dc1ca498982f6474a124c249131128361248e808d3f092473e45cb8492172a08ec69f0239248e491811c85ab0b5408e423f847e0472503d507023902de05b811c940b0924a0849f984923eb2183c30702392426484811c93eb0924af149ed8492326a1cdc249073515b62b6811c8eaf1d5c08e48ed91da0472382c705023927ae1248ef48d0f1a1c08e49e984923a0a4f2c24918d527861248a9a856f092415b46818d0204724eec2492ce506d612481b493b70924a1041bd849206f24ecc2492c0d275e124960a93ab51fc08e49cf849249c24e6c24927392726a1d811c8027092400949c58492539a4e0cff5023912061248480937b0924a2d40cd8492)))) (q (q (ReplayFast.packedGroup 6 0x34bc00e837b06fa34448ff8d43097a169c45e88a925821d449e681750c46018c6318a4b055e3e4c3dc401d825a0efca2c885f10c6219c42588a925824a8417987510bc20072116c385077e217c43392812542537c93d41b78a2e052c15f8abb154e2ae41c2832b0a5105ee28b814b057e153c23f858702f606dc1168d3b06822fe467a96a7070604cc6b988b8845b06dc2c38517057e052c23f817b096a2fb42608576836f0bdc28b814b057e161c0c285710b4e22f4454847f02f622e442592812582231443486312916188c15485190bae072426f8d3b16b2257c9e6859f18c6018c1be80ab1c9a08b454b8d1103a206dc11f44df8a320ed40ef838509be453a318cd570d2e2d5a2ebc18506f60e943bb85d71a1e4d6c6ab45d78b3e4d6c3638b468b3f318c5da8b588b0f11fc2a7814b057e161c55c869314d647fc55884af155d161e0a58517099212f469d8d391a624b748ff8bec88ff052c15f8aa7296211fa2a7c54f02960afc6914577829633d445d888911724a04a27927a8a9f0bdc28b814b0b3a0afc23f817b0a9e145c0a582bf055211fc0bd8577070a12d42c38bf70aa2367419587d1134e2f9c38b87568b0f0ed40c281df0a3243ba0bdcabb15721a4c6cb817b14d6061452d45778b3a137c2a7cd3b1a5e355c2c48eb5065652dc4488b590e2e06148fc850d17f2344454f890689bf0e1425a84c1030a25e42b885a711722314940886926b6153c5a344c1870a1cdc5fb93d917da25b44b4855112e21624632867729b912d696e9549119511fe0a5851719fe33f46ce8ced12f210be0248be486df04b41bc434199fe2fe46a18383175d0cbe143826c83af075ca4981b70bb5052e197842f030a2d4c28b82bf156a35440a58d3d0682136462a8d2924ae33e20a5c32f057e353c28b8d51085e06145a98337156a599c68583a51496090c3b68a1b0ec6166c39683b50392120c69a94f5013e12cc1b787130b0a5d6c9c4814305a214cc6a2828504e65d34190814b1d420d3c69486f3112d0d06197842f030a0d045a9442f865e26e21a0c517065e353c6a883372aa20cbc76c899717e50cbe28b801b03163872183c09f2a5e09b215fc18d0aee061c28b82bf16ae2fdc6ab801b070e353c23f92c5065e247c69c87872d221a3c45c851d015e072408188092e8e21740ec96ec857f061c15f819513710afe0c681870a2e15440248bf9160e239c396858717e20afc5f58bed0b12168c45e88a90b3e358215fc187009206344738b070a2e2fe4183817b057e2f92183c4c117d90afe0c380490b0e2fc428b8bf90e5a063458385510aee072449282bf060e35843a887170c4618c495e91f917821b64a0588a6860f061c024890b2542365c26f84b517dd0afe0c380490b0e2fc42bb89250ec6230427a818d160e145c5fc8551039214ac29f8537085e57ec5e082bf068247e438b89a712164a846cb83070956535c61443418a6e14fc295892509ea072417b88a713c2535c208861f044a027c1a04587831a061c0248b070a2e2fe439685510aee072427e858723a6262445d88bd17ca22244548d610ea21c5c31192bd23f2247436c866f114e2fb42eb85310a6e103420895fb2656547ca074577831a061c28b85771c3a15dc28b81870b532fe42c8c0491aad15de0c3801b0aee16445a98bf32d3e353a2c8c577030e58dc2c88b07030e1d645fb8f6d06e200922c8c577009255244d74577830e2f9c28b8d110036342c0248d0e8ae3154c2a88b568adf0ca4943456d92b2531456445498cc623ea28bc1c9105d145611c89668a2716249d2414f829e0efa26ec8cf039913160958387077e4c0c42f88630aee4a0496094ff0f09052e2ab814a88570ca452a43418ec60d02201c6db2b290f7e05b89aa877b072437d4393806a290a1c7c1a70ca10c5601e898e860f0e7c98a869906d21db416885da85a706a438785da826302ac18340cf8d162422047c221182501be98a856c80ab0e7c47740438eba240200dc08f0f664ba40c58beb011e06440c58b07011e05543d992e9032a062c0c8859500d60b4c504801b13821de438b8043077a3d8471f85152bf6033c04f4043862a0ef47b8401b8f664ba4037815500d604c41698a09011e495c0ca818b03221d8c00d82f700863d847b88371130d010e1de82f680371d843b1875f0b061604504806b032216543bf8717062a45d47b891b115fe006c02181d500aa4224027838f0b52483c3a085db168218048d7904304a22a721c7d1ab094612e42628c30862b297c4c3872d1b4904c63d982d302aa1ecc0c5808f24ae2ffc0378c07066e01ac9748a0918060f947b8915104364452047c38f02620c540478155070e1ecc2ca971707261d8cb0186f10cfe3ab412043939b622dbc6d6438f811e0e1c03787b30eb25a7c51e941710be2054b78892113820bdc15c87870ebe1d8434786fd168218ec8ed4131862a023c0aa838700de1ecc974859d27c228241c781310eb228f4a0b885f102a5bc449082f705722cec3c3438f8b5e149c9f085952bf6027c1c74315811e04ac0aa806f0f664ba42ce84dd019e5cac504831512de04c43b192bd06da49441578e8a862b13744e082b90e0a0f7c0d188ea826304c46d1804d1b3d04c603581311b5a27446db413182560e1cb348b64811f05543d992e9031606442ce8131011e) (q (ReplayFast.packedGroup 6 0x6e2124c4b11a69042e08583cb021602dc12a81a7079e002c1244255a98a02dc08583cf1d15042ea6282550216579414ec29d05570624075429d9d1602da12ac3c70217042c05b800b13ca07240c4825507a21de437d81970206063ca6285f113ea0aac4a393730575095605b800b03120f4c0c9825501d617f401e89db053909560c780b70016065c085948317f6064c337822f2aee198c1b989ed11f601944dc85f106ae168c62f88bb117e251c41e93290ba20a141438255069655ec36a410b816e17e43ba87730566064c0cb818907a6579400589f513b623ec08584052b0e28142cb803d12b21612202c10b239a0d2c7508ea324b50ace3b98775016e040c00982b30492531408584050b0a3b54003824b1cc910162cb857b0b2a0cb473a8ec108ce092c743429d940a0a7218dc1f7063503ae05b83d1080a064c00583cf0f6e11fca528e6312b2394c1e880b70ee24b2401b8fc701d6251a23fc9591ca611be2f8844fa4b623ea187c30f0e8510161e8826c87d30254a5642af89da0aba1c6c457043e11521b7cf7d1eb2093c799434b89560cb4910833c8687305c043433fa08a09448d94321939a161215fc5350a6213ec50f40e381c629020a9cf8b144e09440a942af865a075e4a881d7049e094480141d7a1a6092c82341759e0a093c789415389123e2a0a5d0dd230e092c829410b8cc246dc2fc88fa803f192c5144011803e00443d240e5abd606ec00892ac80ab0d0c745400b80aa002c07282b3016e1ed474540ebaaf607dc7834055a98a0152071c0e3049e092c81e40e39ffe0944864405580aa002c07280b7056609b4ae581252621015600580e5056609b41e480e500160d0c05b400b81ca063c072800b024a02dc3da949113d1002e072800b016e1ed44f4834b2921002e072818901ca065c07580e500161ed45328be1213e0c944a3805500922d5c8488d3880ab002c07287b514ca0acc4a3909f17c24c1c0758b531aa2353c861806919b6342c4028cbf2d2a1fbc391872501c602bc02a40eb8016039405b80eb1782037c0858325067e2c1c03487b503720acc74589ed0719042e5f080e481d703940928be081cb052c68a814b01ca347c884814b0316346a072c00b029633d445c9281055e2fa40728cef01d634049ad8a3481d7061407581df02e903ae1d2876d0b361d8c525950529ea027c38940e582960abc5f481851692002c67a88c50fe622ec44488b902ae16242648c5507564e1468b80af01a24a5c0858d13080203ac3b6846f01ca481c662876300c60f8c6298a2d1ff103ae0a582af17d24e14057800b030a315468b8f770d1e33d445c81570216101428f852108024a5c68980d101aa0eac0a18b4901d6166c45e92c103920afc6298645039e347c14c809f02a614cc39d85850ec227340eb82ff0261054e0a58d130aa6002c67a88bd258222a445d88890b1213244e389c30d824a0c1908d19064a22443a881530e3213fc32a842e857f002c0a58be31a3d0abe0a583e882eb052c5a4800b18aa47fc677836f1a2503ae46287f3117a4b040a58b490aa6002c1578c5300d205d46778c55270a345c05780ea82f71e0c9aa802680170afc0bd814b032a061c0c68d1b17d2002c68f442f895e4df21a1d4c505dd0afe0c9817b82f629ac0a58189155506deab9835c82f705ec1a18ab482f7052c0cb8aaa8297052c15f81b702f60614535834380922ae20bdc2bf036e2abc0db82bf14b6113c55c83370a2e2aec396842f0296154c0bd81c90b120d0c9b888b9117a2aa40ab88a907424e2452595051ac21d4405782d10e2e188c8fc86ed0db20a1445389970e82188451f8ab0889f06dc15f8a5b0296145c55d8ab90e5a2abc2c4834326e222f455488a91aba4af2217c1b7057e296c0a58517157629ac4818ab8836f145c0db847f1aad06de2178387029606dc057851d1172113c8f58342889f052c21781b7015e147445c8cf51a7106de0a5842f0ace2ef41c381b708fe12f422783bf0982343c192817b0296167415f83b51a820e7c3b1836b04ea541416896a7033204ecb1296452e9a14f437c84a6898310bc0a58567177a11fc25e844f070e05ec687839f2a0a0b4402a8d410d0a1abc80697312b9512f60bd814b057e12b46a08d0f2d4e348c4bd447f82960124217c1b702f60ed415f814b0b3a145c5fc842f17da132467a8f49117a231405788a910d21fcc076806308fe1d8c1cf950506d6587c1688f930332148c01f8bf117ee5d342a3872d097a0abc37c86f504de3dcc5e044bd8276015434291f9201e1c5c995920d0e9911feb1b96f117cd10be0db851717f205ec0a584ad17ee58dc5f386a725090ede057938486f30edc88243419a820cdc5a741b782f631540db42a9815e03a20dbc17b270a02bc0a581850ae224dc0db84bd1a6106de79385a682f7145c0bd8cff05520dec1c3838117ca33b42cd81b72a0a292c3b1889f013e16120dbc17b0a2e33fc154838717ca06145a283b503be0dec0db814b23fe036c678818302520de2154c17b19fa145c67f83b5029656ec1df81df030a10ba0bdc17b036e145c0a582bf05520d041c2847f2b7613a223fc3b5070a0efcb78832b03be343c5fb94b3177a35246a084f52bf2165c2e543419aae1a4c5fc42a9836e0ed428b814b057e06140ef8571045a355c5ac8eb5296e) (ReplayFast.packedGroup 6 0x7ec8a08f59020606740918a051f4d06760a68fd4824745fc8b6810320ee011c01783d71d863b140ce88cd25920d947ea81232265067683b819d22fe42ec32c80930c0a09fc8c084472b1a209471987c1115a2a6c088870906a20b748994605a176024c8bf8659033a2504173958b104a38cc3e0823702220d4416e8a508bef108c87d45ed807a26d4257d57323f10e6e2f9839b05a60da2248c55f2a4e224a20ac6b1244d07b60f6841489172a543a744159e22122c20a8f08891707d435243b5895e0d6c44841bd806e02540de437581fe19e21a0cc471e010b3e167912285a3166c2458182859f44a4361912a84874f940c581910b3a090c0268b0711ce06541678df2848716740c58243032a37ca121c18b03222d5c3638243059f1904497839f0d8e090c0c580df0b3a38741ba84908487062c0a486c10b2a0c94590833711ce0ed41cf85ed1aae0d041c382431dc6264c8864243864a0524590839f24c60b3c168876d0392132c06f8a4b095a090c33a85ad0f42466c3568d9325a917b62fb8ce50c0a090c2f68d8e876b0cdc9f281910316239c6878d5707022d5c4ef89e30d8e132c1da81df05c22c840f181730fa24a7c51e9683068220543f488e90e6a1ccc0e782a3124252ec34786910cda1ff44128673115a1b543118629109234b2336d0610b5a419a22fc45f1a7119060cb81910b3a387433683bf10be1f5451e86408fab2fdcb338be68fa32594320cb472e2e343a1bac18b0b3a292c3b6950505a20b3c2568243032a37cc36383b503220dd41c383bf10be218491c88890c822d5c69c93410cea132c2b4947a8c8350dcb348b4c86eb1b1c5fb8bed0e5a19d40c88b0717ee15645f686c70392132c1ba932117d618b43d0864089231b1c0c5859d1be61654054869509222fdc5f684632cce2f9c5258763013e12b4bad88810b162fc21a0c6c711ce12441a0425dac06097452547cf8a5a514a3e1c251005a3e9451d907486971b1c0058aaf069626c4258920115611efe7e98fbd1faa38e47eb47b5807e03323d9c35d016d1e2e7dd8fc504963f62354d43d1e1d030e0618f652326109c8cc40c381863d8c21491948187108435440c18b061df2002c0c1000a030a392c7230e4a176a3c3d09b049e43e23bbc24f1f7d1a5e5fb91351a1d008e136803d138a108c01143c5878a43e224ad101224e093c85042ab8eee1dd405b83d111c6064c75582ab0d1a0d944eb8585048a065c1e487770e1e1a5c2f982d3071e185414f84950b661e1c41187b506791e1e3bb85f324691a5e3bb8197032602dc1e888e31d560aac346836513ae27b431f818f03120f3c38785d518be1a5c3c3882307a202dc31f8189032e0f3c39385f30baa1a5c4a34787928a302c02490aa8eef042c1e88801016d1d7e01c8a848933165c24c40098e1200223abc53109f2283a0f6cf1103e607b23a7cf4f2af63c223a6d33105351ce610d86788e330a3450a471389ea245a382c2a30e07002c16246fd8dea087444a46f78dba1e9a379c7a70f161ce236cc6f511191b1e00580648d5f0be4ac746a78dfe1a6635c80648d2f0c6c54a468d812e0c864c5832081cb0bec0fe80e488db11b4bad40f981f21c0a342c289051a4ada03fc7250e4601fc2ed43238f060c8a33cc00b112919de13496028cdb442cb1b8e1c8cd33b7477086c31dbd159e0d181a704d914a62b385288ca3387c47945b38b6643e2325c77d0ef2229c3dd463b8f5643d2319cfa908e63e8a318c913082517de1d396d68baf00f450245a794de56fc56245a38ec627322cfd25b048105d654c817504a2092c79a44cf899e372a2c3cfa71f1a2a8c71c8fa28aef07bc7f24571a166092c813456d8ada41640f38f328adb07d40f48f188acf159c84181e71ecd159e0fa8ac28a5314a481d454f93d20d72294cfed03de3c32291d02d0df240da0a5cb190295147eb018a0c8a3b0e141c18bd089d3132407687ef117e33d226fd0511fee07bc78b442d868e10b41a741ed83da07dc78144c191c2377a25ed009264a4172244c6690cba09b223fd09b06b2438a1e9c3e707621d742cc877d0cde52e434792b726ae14cc068896a837b013c013410984ca55541e9810904ca24e401e81a308fe06f4127800704de025c13982be837b24e4a6281bd07a613d407a92131dce3adc7798e3d1c96109c0a68b9288ff06f41e984f501ea484c75e8e2f145e3b0c2138b92837b53140de83d30b0213e427d85330a6a28c416d803d111d10163e18376837b068c2c0803d037a500c1b6836904de025c13e82be837b06f40038265007a13d407a9213080a2714319440584ca093c20241bd84ca00f40d1826f012e233413985bf037a0afa202c265007a13d407a9213138a19e21e9c20f0fa90f2e1eb80330bc657f443643c789ea577a172c4f5198d03d627a8cc701e90ace10089ac84ab029401340f58a62149c07a893904ca555422d40f58a62149c07a80b72b96210c2fb845b0106095207ad4c5007a068c2c0857f09f214c429382b308b6115c7c186450bee02343a9863d0402210c12f866d05ca03d405182be85cb042427c84fb0a660b9404a950f004e1acc14a806f249e255c0ef8eb285cb029415f42b38a62149c6938455020209540d194c5007a13ec05280272da249bc2c0877c84ab3e4c2b641b985ca1fd415a4125824a))) (q (ReplayFast.packedGroup 6 0x148c38275217a0a041518fa9018a057c1a740c5a062450c0f281ae80a306b48bc8005230e09d485e812920f2173c33c827f0e720a040f18211043e45948a18fa9206245fc173804b0126179430481cb105620b43f388b1036212fc26984d10996031431b8943231201440f986bd0c76360a028c03729020c6492a870f03e64a2c51193990bfe14fc0288455011107ce5258dae836345fc2f290bd012641e4025914322ca0b9c002918727f6515467d841f0972250ca40831922de03148c481730bfe1c3c9458a4b184906b60318005095603b43f988f50da20192094c00504f6461a04dc6e3231501c60a68070802b499c8b74005a1fa00540028129041e084410981fb22863d6c8bf9079008e026cacf882b0fbe06b48b784272c463f5a0d6d5cf000904a631480050b9e043633c8264813709940024015800a43f40f185cf0029023e0058648802b197c1324005a0620014047809b021a3d6c02781e31d923b3433e917f03d207cc00a9078821b079c0d6409b813643f205fc58506ca1a3204dd03101363d6c016808f000a173c13c90792b3e209440c80bf025202ce01f8a0481370014027808f013645fc10f867c813700142e7809b012a00dc3d2409ba06217940029295102e09e413990790b4242f2047c00520621a3c2e79179021a3d6c027809b016643f4314821b011e1ce47eb917f23aa00c42f28607275620844588635082e107c045803b22dd02ce87e81e32062023c8bf81e90165023e8188fd70062173c31487391d923b342fb916f0bde00dc2b5808f082e462c37a82c5231251a4495409b800a40c48a1809b03ca06b687e80b384f241e204dc005021a3d6c8a1804f2062173c7648ecd1fae00c40d8809b0412081494c81ad036646242ee85ef22de112cab4803b2812141c059813729ae213a102c005050a41e4818881724da0812104c68f041106c68188fd7006204347ad868f036208268ea86c6836309b431485cf0362087c40b8679035908160e3933c8363496493680050b9e42f4136862904f2087c83c867924c106b60d69030821b00148188063005a43f4086820504f206c483c9143165206b48188005102e49b40e38c2c840b45e4347917f23aa179448841b1821a43f48bc8005206209e483c81b104e642f20d8c1e7016e00b403881492e15043687e9179000a06c41399031000a09e483c81e7005a173c85e8071021a450c10e865e80e3567c41587df0cb6011c03a8071097213441e641b1a06200b48bc868f22fe47542f2860703ea10a4a904005800a43f2094cac122dd04360a68fd6817f31bc0d8917f283645ba00ac209228500167d490310b9e3b2476680051eb600dc00a825b217a3c0441a92490f8e02fc8bc810d040a04a483c80732c4e08248bf8445228617948b781f3006a4702102c1e3040a13aa094d58d03d24cd48bf410d8df2462a05fc0051eb6005412d90bd1f523c0441d88b3286245fc41a87c7249200dc81885cf231602fcb13844b090502fe7d4868f0b9e3b247669079054256340f2914304ce114c36c83c3087d005634780051eb618a47d490310b9e3b1c76583750e7202fc0f18205043e450c8bc91d520f245fc9f7804b0bca194c32d955727f642f412b85550e8a1d1c20f841d034e1a7c41e8879231245bc005812905d217fc00a8cfa817f00147ad8fa92062173c4d9837522fe078c10285e520f227d46b3810d22dd00160318fa90c5240c47ad800501c245e405f825b217a3c0441a924918de45fca0d8483872645ba05fcf5b1f5218a400280e122f240c401685cf0cf202fc0f18207283641e4734916e817f40c47d48f5b0c52173c33c81e31fae00b4022917f0bca02fc1019143029a06cc496881d082e109c3fd916f091a13f4a2540bfa06245fc2f281e31eb600b43028fa8800b40c40168fa9008a173c8c586610cfe19e40f180bf090601142e7826f20f2563441587df0fce01c4002814902e60662241c5cf0ce502fe7d490bd0126078c818802d008a120c51080bf20f21f9410392491d7645fa242c35123f5120e2e78483090a0abc37c91788cff173c12d90bd107219ce241848522f21be42764661808a173c330867904b642f441c84852cc519862e7819114b6598c7eb814d22860874101917f0f9641e232fc6790c530f448c54605a5c241e22fbc44b0db2462a2e9c4ff0795173e08190fc89d7563483c44e78be60b4a252d267198e1f3c941449d8016111e06488fa869707242ed43158a661d5a0e0ce571d7a39147678e771cd90326054810b0cc21a0c32e86630cfe197c2e785d30b8e16fc0828e7524b6001c06481c1239a16b4732824b1da907064ac853304fa1e9c38987790b5a192a064c5310cba0c5407a84ea815353140648195038203240c5865f0cba1984223859d0d0627d4ac380a90d8e12fc1a541c183821a0a064c6610d06197433f85bf01925144421866303820cb408189591b35070633086630cbe119c4e98acf24b50326a62849d0ba619fc32e865f0cc216fc341866303821e7c064844f08ce092c003449d8ba619fc32e865f0cc216fc341866303821e7c0648ebf0b09032606480a70679111e252849d0941032641980c9067907062ca859709ce20cc42195da833b412c8be824b21ad048e01e94c52ae657ac21181c12b9e078c8c185bf0b8217742fb820f2aaa) (q (ReplayFast.packedGroup 6 0xb241a6c45900390d262c1877a868b341c31d87ab0bf21d9a19ad45100390c860e48846803b00743634319814a02ac6fc822d815e1f8200ec01d030a0cd200ec33500aa0f3c190822d06321b040c581871a5200743b484f107ce349425d83491bde43aa00ec345031634a40c383cf003a08b46d18b71158e154426991cb117a22a4b9c83d2803b0cd400e818b1a510c861a2832b06410c1e0528306803b0d1419a834d079e0df40c2801d28c6134c5cb83658ade4eda00ec34514b62b9419485530e62007219ac33517d50d361b2833586320cd41a68abf07a2065469443d186320d340248d76869b0d141a686931a590d366968d29066a06540268adc866b05cc19a83d11a5206441a643d1868a0f3c1c194631a590f3e18c8cf0866b05cc1e780df06690f3e1a28319079e0f446d18d7702da0ca46c343d1868a0c64b8897091ab50f3e497822c86330c64116c22d1a5d0f261bf8a4c866b01540a48198863334b49f28d2900922fac3608187080e13bc19a9313075e1d74a8591050d82061c20384ef066a4c4c39f97430d0a0a0484d90f906aa0c621e1c33300d2131219acd290a223154692422d9a5a0cd41a2822d03222fac1a2971716950cd61a2818b06690dd62ca85ad133502de298857f1db602dc750434580aa344a19acd2d045b08b4694804917d508b60c2805506ea06641ba83451a521b1c1168b71158e472c21888b91ab64e1462a80af066908b61169389015e55c42198d24845b15441e18b5f065608b21e1c551066e08b467843759a5201241b2c18717d50d16a778b4a866b3604692432186522e5a12ac0ab04a90c660c38185262602bc4728da1158e37e45b8414580aa06641d580550332051430087130aba140c1de831904be49bc0d180550e46248c34087ba8633166ca0396152625051693781430b3618040d192510e4e04c40a2898285d31eac2d742cda1f23cec21090f685933dfca52842915950b1634f826c85570bec94981e0853b015468d423180aa33ec2698c4f19fa0cd43168d970aa23c7488d8a19117a22fc1bd87290cde22a499496eb248e1c5c34789750efd07de02a8344832f05347e4418f89fa3f24b1d811524a2438208fc26d007a001484b8093033e3cec02280751f9258ec08f8835138a56d20c4c9cf050e0394880909721c23f2408a85d282170e1c6a883870b2102de13e84a280ab02dc08582ab0792065ca8280548217063c0858188831f02dc0c7410b8216580a0d6d103093e44a20c9cc75046224fc0fb826681d703ac00241258a8a142c5fd40eba30a1b0c8c740b7816e065c02a40b7816e55cca6291f880ab0154075829d06e60a5405b405581d6015405b8125298a210c2df869f0046353a075c98507a202dc085854e80ab02dc07589e901d601540c7c10b0f6501564c280eb016e0154075818993d202da075c0b707a2062407581890326063c3d683c9079e0f4405b95cb0d8e16a40d682c50092365c5f388b90eb24a04a7c811727be2f945f7868f2736073c2cb80d312620c8414c42c58b521a5c55c40eb81d60dcc14ac26d11c63aac346425784ae3f22133cf43049e3caa12bc7771f9908c684a824f21dd086e7cd824f1f1d082679890d0840b0ccc1938b6283e745dc868824b208907be945805083cb094412790008397566c56d41b195562aec55c81910316296cb8b8a6a835b1b1c2d484d314b629ac5548129ad3e2ae2086c9d308cd031603f8346817b3c5416493c680a31b7495b40018c1249243e380012755005601386f3023500160029187017a0a2c85e829120f20a547d4837b00a203142ce80150b9e18ec8c587b703222aac52d810d0c3204a45778a790856090c5534129866e1564396878924be246c16688a90c121d4205ec0510c7645940288015000a461c2e780bd0316169c525827521f904360c58050818b031405b81e300a206442e7801514b604a4199810c8253173c00a80c5016e2aaa086c34f228503160f180510b9e43f40cb867880a3014405ed18b07a243f2028d0fd018a462c00a8005230e173c33c827f22ca09d40288173033205cc555810d27325b5cb144051800a461c2e782811f5209d485e809304f641e4025867903c6005416680bd0c121f948bf87c70dfa0142062c015000a461c2e780c502e643f413f828104f609d48b28fa920f242f40258093017a1f943f187c71c66106411885b5039a0df455540c5a31600148c380c50dc643f2062c5cf002a00148c380c521fa09fc13a9165021b292c2d340c5800a461c2e780c522f21af419640c5800a461c2e796c281231b84a8740518122450a00ad0fd0c5204a483c8005230e173c13a90bd00a23d6c023810d228607ac0628679035a084c01e917f0c1228147d4923d1fae20ac015814d0fbe01d420b8427002906b62e780511eb604340628679025241e48a181eb000a461c8188229005a09fc14091651f520b9c070958b22f22094a0d881922de17bc94440c5825241e48a181eb008e00148c38275217a099481880c522fe06b47d4827d22ca0b9c0e28825103228920d6caa101c245bca0d9178821b01447ad8005230e09d485e812920f2173c04d9031021a079c10e8679050206bc7d4410d80a23d6c2e7809b206200b4094907922fe07bc3e440c58e3631ba04dc20f021901460029187013604a483c805104ca) (ReplayFast.packedGroup 6 0x177a1c7c0a704da1ed41e2801d097618fc82f887b012200740358fc9201600b413680052e6e205c40e926d0ff6049c915963b21c217cc387838f2b3e43fa1e2c63f10f6001480585e9014e09b43da90f7082e0f141e6c6750d8d0f160168e0e859b029c048887721f2001416688e31d5618fc1368295051a402c32090ff050a195443d905f079a12cc10685cb21ed0b36ae783c4814f029c08282cd24ce0f162118338814f002c0328105001600140078567014e065432083c50c1e190c3c486b10df6136c21188e311a50b3600e863f0b660b34214962d0ba9065e0cb90e68fab38bc75e84271d851f2e8e6878f090512ee79d84bb21f51f2685d8427216d1eee1218c568c1318240f4951a8f6f1d3c09447a9899612fc64446fd89061d743be46ed82c20d0a237c6ed0b5a5094aef87752905029e07e810308de009405386fd04da394c4ac925b03921ea237ec98d020a0ce2053c10308de009405387b72bd61bf23dbc1a70cc61ea608283390f1a0fdcaef840d0e4a520a37ec02501420a5447187a888df00944d6846f0dfa0a543d6c025135a1bf447180a10f53065407881050f431ee4397c3a70a0a26fc6c792308dfb1b9c2a4c5f10a9111be1368e5312b21b9c2374641a1f21b1487f45c3a16e13547c845b9a1ce3cec0f8900a8b573f548b684ff2305131622380248977109c87b40a98bf6009405488fa880b3d748b8842723010ea678f9073084e41da19ed0f70b86444a19cc45915a2007217ac40519c1070e0c881b183be04a62ce86410ed9024655c809105ea04a43d081b08253070c0c28a5b0252131419b83390e2e2ad45578abb1fde1b1a19cc12901220b463dc92bc825302441f383a91ba902460488a5b030a04a215bd5730ef9091e15b82472a2e1df2094c5ab03862ae2048c2d10b5604a425d87a90b7202441f3832c812304a42dc85ab09761ea404883e709d902460488ab90292131419b83390a3244fa19cc0910b722ae40a48129098a0cdc5548519215e0d541d8914c81230ce42dc81290b5612ec3d48aa90eba0ebc0a19313280e31e4146809101ea0cf4302433985a216e455c81490b5604a425d87a9098a0cdc554875d0b320f9c1d8832d09da18142c2833922c245341b88685060d0ce609485990eba16e455482d1076216ac25d87a907ce0cb427686050b0a2ae40a484c5066e1bf419c872f05460c1a397c59f055d1bf61b88355215e426c342c2a3069d18160038edb06aa3afa168c5b902521d742cc83e70762027c16885850a661a122dccab90b5604a425d87a9098a2aa440985b914ee587457645b9955e16ac55c8813098a2aa426383c914d516ae55c81290b3a062c3d08927009a24ca25dcab90292131419b81290eba1de438b90f51552072425d8371156a1b1c4768aaf0d1e162426383b507922ac41f38a6a8977452428c85b9033104a655c8aa902522aec26293710b122aba094cab5157616ac55481910252296a1dcc07900390e66205801c86730e6419c81c383862ad21ccc39903921e821ccc19114b6002c19c84c500ca0e645338a7b0e5a1cbc9c9890c873313140c88a5b07322aea19cc18b0672002c3d94339830a0ee425d86fd0f6e1c5c3ae877d14b60ce40fb8eb107ce166c2cf44bb830a296c302833703162a2c3d683e71512002c54684bb276e4cb446246fd82865d0c9c2873f0df91eb60c28a5b0c0a062c5458a911e7e29fc9c28c55015e2a2402c800b15190ee60c28a5b07620e9426287ad07560ec4a6184c5030a1d5c1bd8a5b001601941dc872e8f73002c24147b7898a29f440586c68f67120c00747ad866e2a049828a908f431e841a247a38ac200723d0c3a7031629ac55c87a3075a1e823d1c59d14b11e860c88a5b2e1e341a3a5c63b0cde341c38b87ab24520efc394886310ca4a6c45493290d1e1d2c368862b095648dc00e40598976360445c93b6802f002caf3400d834a003400b80590fc103e62b0845480ab015407c40c580aa031204dc055013506c602a81b08d5f0154357478980aa51123bbc055190110b602a842c8c970154325476d80aa442a267c055099d130602a84c08ecf015455e475780aa3f423a7c05513fd1d1602a87b88e730154534473580aa298a0e5c0550395077e02a81de8e670154586472780aa1e8a38dc05518491bf602a930c8de7015493246e380aa597a36cc05513b91ac602a8e3a8d5b01544ec46a180aa1a82352c05512510b1e02a82c68d3f0154aea469780aa48421a3c055068d1a4e02a8c7c8d2301544bb468180aa287233fc055142d19e602a8678833301540cc467d80aa2532339c0551ae1198602a89f28cbf01546e4465380aa345231bc055183d18d602a8dce8c5301546e5461980aa2842302c055150517de02a8dd68bcb015468b45dd80aa37622e9c05518f5173e02a8c208b6b01546b445a980aa374a2d3c055170d164602a8d6a8adf01546ed456b80aa314a2aac0551789154602a8c7e8a9f01545c1454580aa2e2a288c0551711142e02a8b5c89fb01545c644ef80aa2c92275c0551a010d3e02a834e898b015455544b980aa2d2224fc0551a3d120e02a87ba88cf0154613445380aa308a21fc05517f910ce02a8be8876701541d9442b80aa379220ec0551a41106602a8d6e880f01546f043d380aa37721e8c0551bbd0f3e02a8d6c8593))))) (q (q (q (ReplayFast.packedGroup 6 0x17042f98a3701c60b9c0e28825103238cc1018ffd0cb2024c11b87c106a20d8408882dd2039080e126893b21810706053800904ea007c36f80f302ea062400280bf0842007408186790c8606ce053800904ea1b7c079817501220a040a980e103ae03cc45080130c1e1bec3bd878f029716b424140f38be2276a00fc0a7001209d43478189067225fc25581070dca0a040488679045209fc192801f0cde279432e89db1496004424085f901e61afc24987b323fa16740c8818b003a0ea40a5806b1e163d6477c8f531ebe561438d88250c5622d438e82bc8297019475c872681e71af468384ec803f0624053800904ea00140ba801f11ee38e405fd02b049a42da004c0bf01e60022089c52d03061cd2079c0a703120ce4083800b04e2003c0798483256e14b48f640f383120ce42d6800e817f00240c480a7017e19e40f1820701e63d547858f5d1e3e00d42f78273071d03ce05380bf0cf2081c10e81e300120624005827104e603cc0728113206645c47d591bf228a41ec8b3802d008a0b9c72081c4822719e40f1821d040e09cc07980e5000a09c41178655029640ac72a8e5904a63e1c80f8feb20520f5c01785e7107e0114305959f05ce2094414882b09ba1fdc42887df1f6e0534b11841b084a0cec39581130a49052e33c81e3040e09cc07980e5000a17a4016814b03824b8433c81e3043a03940029737103a1fec1038e6f1f7a41ac0a682b5091a41a43d7870f034e1a34122875306ea13c20a5c02d1f460b347c640f3812203cc2a4800481e719bc079902d275a1f0c8bd40f381c23e1c7d586331f4608347c6400981e6082c00480718be2111a004c189001245c47ae80f3041601c48c0840503ea111c2fc878b02964632004c0f3041601c40c480a704b23d5479685ef0cb606cc19c8f59020e181c33c80110902111c2fc8f5f06ba080c36c827704f23d2c7a98a4b1df20b7c0498f4716b60b8c004435d84b203cc053818900e206cc19c820b088e17e47af81070cf2078c2408f55006a17bc78f835d071f4b8477c435d8022029c0c48f5504fa292c77f85eb057b0b747a341b383123d5401a85ef014e02fc33c81e3043a081c7a58f1f25c206cc77c881704fa49b40e38f5284b303cc12c8189067217c4159c20b088d0966079820b00e20624053810701ca004424084470bf209648b68fd322e619e40f19299102e207493687fb119241cc10186d9227a0b6c15a913084b3062403880f3014e041c072867903c6082c22385f9005a0964159801d0296460c75d881724da232483e82030db20af40ef91468567029c10584472d6a17e4083809101ca062420b87d500d6109c27885ab0322341c1ba818b0b4e2ecc58a927316ed09660728259003a109c7ea42598416029c08380e51fb61dc42d6846f0a5a158c2418cbb0331052e34e929881e701c40c480a7000a05d40a5824d005a42dc07981070cf2078c12c82b321761f242ef8dff1f810ace0a981070cf2078c00285e90296081c97088f684b319e40f1802d000a17a413c82b311ed03ce002824d014e06240ba90b7217211cc2e18279041a23da038d033031240ac0388259014e3c2c07981d70d5a081c47b81e3008e562441587df043a28dc1ae8417206e043c053435dac463eda079c005129613544368f8724da03cc13c867911ee078cacf4259831240ac03880050bce3ff478580a70672007c2558107084e181c361867927fa078c7f585df11a249644578523020e196c36c827904ee33ec34d815301c60e2c54d4071831240ac78580a70cde082c12c8841107a4a844308071067240bc2558107084e181c33c8447003a078c2fc8c4d206a3edc6f884ff0e8e365c1e090370b5a15ba038c07101ca40b2038c02f06ba3e1c07982790cf2078c10e8071203d0d76070830982060242166d59f0bde3902159ce412b3d082e0c480a70de21bac19c41ef890e120c3d881ee832713440324189ab9e00fc05f87a5013228140668091031205d40a980e103ae002c0c985ad09da47340cbc6bd0905064e01f80bf019a06241ae418f8746339413a96d6817f040c05340719f6e3ff40388fea814f029c05f81898bf6127208fc45b003902fe05f8339014e17c408f80a71d323a5c227411f814e1b9c88140bf817e43dc00580a701ca43ec8058f3b18ce032447d85f9220210f47e440e58be21ba422340bfa98a029e05380bf023e3e4c072411f817e029c2eb40e5a12e3e640498f3b008a029c0cf82cd21ee02fc10582b321f627d412b818f01ca078c0c981bb031216f452e81e081cb3cec0229097059a43dc01783d7017e082c15984bb21f6047c03a83cb032e045407290e0831f3cec87b802f07ae43ec3ed87dd0f7a21bc0c785e2859b573c05f420b817e082cae790fb20be001479d8e3921ed082e21180bf8c7e3aac47182cd014e02441c783c50c2a082c05f81e30b7201b429d801d29b20c241a3420b871e0f14166844d1002185400591e0817f029c4718eab04da0e3c7e483c50c7e402c01682cd012212cc40e87fb100202fc870922b00d6007421d820a817f1854273866b017d082e805802d1d56238c7e484b3103a1fec26d89f50415136e002900b0bd200b487381972afe24b2105c2c1041512ce002973520150f16002826d071e0a1c87f80a70f6a402c2f4863f005a12ec2ea8c67148e) (ReplayFast.packedGroup 6 0x13b48f684830ac60f9c0cc40098022014404880091f26175c00580f304ce03f4564803d0f4a026403a85ad0f9503f607c80e1043503ce2fe844681cb002c37e40bf85d619b449a81b921c501d601e89ea80a301d402885f1017d01d6028810501fa01d41fb95df007e17ec3c682170a6e102c20681c90aba1bec8e2886b2a5e1e7a03ac0fd020a01d2054cf31083e10a479740a1a1a2433c2108f3280eb0044017c459003a00bc88b911108423d02017c459003a01d479e8429005d01d620f84270005014603a8051003a004408280fd014202a40d595cf01ca00bc78740e58022007405495cf0bda029a054c5b30c7e10a42ea407580a20074008810501fa58b421185b3029a18fa028c0510022108c05080f1020a0654471826d052a06b439787890f5901460ca8011020a03f407880a108b2573c47182950f4206b200bce5312b247143b88e8a80270f9c24140118206004c04b85a3002e1df428f80a90012004433c87a51f2600fc02880f30dea1ac4138827300ea09141cd81b3048239741288eea80eb2334346824918d9014600980970f4a00fc2d180170efa147c02888cd1316080cb0c951680a3004c04b80170a3e09cc138826f0df21e9401f8f930cf2168c3be80a9034e09141b4870f0b5a043c3a9820309da47b42059497045215fc2bd8112802f004c054801706e617e495e8075020e16b402840a981fe27b203ac01306e6005c2fc92bd04e217ec33181b50022000c04d8459003a040c048806b00a216740c887ab03161c9c6fa8387160d014600981a7012e0dcc00b85c10bf2168c13883690b7a192c0c7899c802700440098051001603fc07280c9036a131405485fd00e9039602880ff002600440eb819301ca093a03ac00903e6116403a40518cf2004c008805103ae064c127821101cb087400e92670051014633c801300220324028819d0eea1dc437794832bbe039401b87a50d3e026408692c881cb06d40f98009042601d6001801d084e3cc4125904080a303240da80110356084410e85fd1e1e007493384470dde46d421391aa8053048c004401380261bc408384470bf217ec2fe80e50cf2520c01484f109da102c280819907ce315424181df170a15c48a440298de2111c2fc859d1a0e06440c585ad257a04a470e876d0fa2239a009c0132b9e041c009803f0f4a02640db800b0b5a0abc0cb83e8802706dc2d68107021206dc0058a0309060abc2058597082e004c450867903c60244008875d082a1af41f392c900524d0c03e800902ea06640a485010c46190c02880650b0a09f44dc846102a60d5c0d08045117622fc03a888926521f74b7e86d510de51240f24109820e042401e814b0b321d74964414b8016052c0dbc1b70efd093e86891b3049e45da0c9c93903ad00460058011003a09640c9809084b3002c008801d032a019426184cd1a6902fe00584c4814f0024053836f017e108412790ce8493149c298838c80230044184421d9272573c22c421391f606d498540e381c61b1c10e824881c7087469e401181be12ac0058011065a1584174818b01be0cb40c880650167132c25f8e07173634ec61897170cbd004606f84ab00220ad4255825901be084c205800b05662814059828104fa036c01b8a2b1496038c95b871a8023002c0088678856b12ac12c80df001619e415a8011937a102c00884470be217ec22c807d037a33443d242b589a6132c25580df0426102c0088013056602cc0de827d001259c439c8a4b06e236a2159c8a10b2e037c25584a302a6160c07092c9006e05d212cc27304ea4882109c40b0b2e19e412c8211042612942978f2284b319e4108821308b1080e37c84ed04e609d4a5640f98f0e446207ac4d70039022693c910c809f08f41014039809e00e40438219011255f4b8e84d7081603e466392530ede013c01c808704320844abe808909ae531400580f50b2a4f4434c42538dba0d8a126d2b70906031a11bcc0b17920124647421d8d8e131c9c6420d8ac60072105c29905360e94ac34207a62a0b52101c0c904d907ee84a8f9721da43c41a090ea8383122c18d8d951e8106ce309860f094d062624181ac829b108480741239e62093c06140f388b2007419f80c304a21aa2061c999235102fe7be84212359029e214841f1ede093c797409b81860d32049c37d07121552023c2cf0d8d00be8878427222d007e06380648013002c0538189001224e419c8107003e00f450287a50132473401785ad01d60192017c0090bfa0aca00fc189014e002449c83390dca007c2fe89da803f029c0c4800912720ce4083827f050209d433c81fb03c6026c0028587003e3d547968f4b1e3e3d6432c8093009656144128e3310de08dc1a88b5b11ba3d7c77f874707e219d489d401f8012007c421402b8132199a00fc0a704ea00240c489390672041c33c81fb050200142c3804504fe254c04d85c10c02048c0178047003e00aa023d13d1c7241aa017d0b71c72415a00fc093003d00ae00480a7031224e419c81070cf2048c0fd81e3104a1f7446483a92c463ef200fc0050cb2048c3fb8e3310de08dc1a88361003e44c416e87bf022200ac0a68120803f38e43d785e28013029c004827b014e002413a8189243e007c36f80f3000a05d447b8047017e0f5c01781c103ae041c35682810366078c10e815304fe)) (q (ReplayFast.packedGroup 6 0x68c44c8541198e499c2ae8665244e0a6c383805a80ef0054301926703460024935863d0df609ac3be40178d8a43c200ac603198e068c0048015124601d400888a524d500560d18cc70082499c2ae8075005e0b940088009002e49ac391876f04560054957845d0e4a14fc29b825f238a21ac03b80790236073c00482d914960a3c0fd40798a6e199203bc1cf03bd00560088075002e49ac1158cc70346180c0209267005e0b9421a801500ee186c37087250d62199203bc76f034616b403b85990f4e4a0c383817f033101de2ae800909061394052883703310056115861d0e4a14e42a0876f08da00547ba81d50626291200ac53908da18742a080090f261e540e882d5002901d6020860324ee01be00482a2805f00241328011198e499c2ae81a3001200bc0b3885b007704dc12a402f802201041728cc724ce180c0ad817703fa328440d94c50aba2da40d1800904be00bc078819100de1664190875d21ea585403a872500761054276839c80eb103439e862080df064407880090016120c03289230a120b3c206861702c500be004825f02b605dc0fe8ca110365314391855d16d2068cb1c802f077a248c01dc1a30e4a002412f87230aba1c1c0c8813105b2292c01d8321082a1e5c276869880771d0c2418885015a082a017c55d00121034957802f020a064409882d92c06120ca3a86e1041500be2cc873d0a85007e3588ef08023004400f8cc724ce02140bb401f802200ec0e48191003e00bc97d96bf01c900be00480110076542403b81c904aa13ec0ac8131087211240428081032214346268723005e171c16b800b09061ac49ff86ed05b21a5c037402f80221434391803b2a1231340e4801f001201dc12a84fb02b204c40c8807f05b2580c343802e80e308dc2648c0a803f0024008803b2a1201dc12a84fb02b204c421c8449088a021404081912a721a0c17b85b1290609a4131807f0e461dd416c850914961bb43ce801e805f1ac41298482802300bc01d801124ea17fc3be858100e247e41fc84390892170497d81c90012029403a8079004e025c0cc93a7106e0b6400586e2812f00243be80a50eba15f42c091f90b82025c08c82d92cfe014418982a3100d025e0c581c90236020e3c181c280eb00bc01d801124ea17fc3be875d0b061d542be858100e247e41fc8439089216fc2de88712a72018c00496cd270e0d0c25180530e52002c36386bf0d72096c150837b00ea062c3db407581220cb407687e90fde4a0445f878503423542008c1c9005e0044a9c803b001213d403880750bfe4ed42838d050872020cb669387069e1d3c029809700160194011921b0686096c04c892322b6455c30b86468133120c34b9422812f006439184f50012165431d93e11c2e1dbc04b91fb25721d04186806e812f062c3a7812904720db2041c009014a072403c80270046020c31d933727c2062c3b7809702361e0c28c81df00ca04a490d825b06d9025e31d84f5001204642a180992e8e1d9c7ba864d012d026639184f500120b640288313012f0a8c11240838046072401384f50012066409e93a7106e020cb01892327060a92041c1c900121dbc04184830dc61a5c39e823f1d25020e15c86ff04da0a2c66c4075805e1dfc2dd80e480e30024012405185fe0bf201cd02120da42bc0d78f9e805f553c21c8445007600242d88683002254e40e4802f0eea1c9401c805103be09a48794051a7c207242ae84f500121f4c28180510106243c3a780e322ad01469f0819880731dd49f080090d060724392855d09ea0d3c28c80830a060662017c039005e020c1a7402f839200240178518807300e402880910d8e00242ae81df00e201d413490ea80eb132c2698b4d1a7233cc69a843105d234ea038c009093e194c2659153204244fc8aa85e10c5a532a01cc03900a3002417b868b098900e60e48009005f1f4c0119283014a1e0a008c00904d6499c301803b00222b6493384390076180caba8cc705ca068ca9c8009002e49ac03c802f0ec61dbc9f08199028a095474993a6805f008c39181ff0012097c0d1877b238a0954017818b00720a6c33288d30d76176a017c25f0aba068c0cc8145106e4e9c749836b0ed2120c3ce86fe8047166c2ca8198802f32846634011810649da004c011001201444f640118016005c008826d00461d7415b4023802e00441368009042a00bc2418017002209b425780510122008c03885ad01f21344ab980170022095c13684950e42573c19e40719c46101c6de896503163112011c0170022008a017c011002e1dec3b189e905dd005e00480511b26014400480370f4a004400b875f00130044005807100ea002422385f10bf616b4017400980120044136809700ea20043b788e300e216540058051019a00fcb0c95171da6091c1ba8241005e59c48f04075801200440d68009002227e4005807480e30024005801100e23a2c4f481ad00eb1d8c3bc85f9088d01c60058051002201c403a84470be217ec01784ed23da14b44df848280eb01c4004801111c609b475580750cd657ea03ac009002209b404b8eab11c601c48fc87630016014403a95fb13ae00bc33391ed0a5a23e40c44075890638a41d384e7290901c6004801100e21d843b882c480e300240058011052a01c4004800b00a200441b98e5312b24b2401f82c909e2) (q (ReplayFast.packedGroup 6 0x9768ad91590d864572109c213003509660328a93097e0f6212bc093003505963d1855b02c9005e877801721d5094e106855f02c909463ab81f729ca0ecc8a6424f8f460e640ff424b872e006a109c3a5140d082611c801a83130a2c13641398312006a01dc1390075047e2348724814f002413487ab0dfa072403283090de6029c10481f903d21e3c24b8527023d0826004825b04d20c24104824a814f1d742cc81c90bfe5afc38980a684130d3404d84d104260822125c75d0b320ce489685ff2d7e029e46987230d6d00a60538029049d0336066801c8493002c123c0651526134c69a424586f608fe1aa82339496006a109c37b06aa5b5c00d420f86aa006a0ebc26104321a9a0e2cd8f090505e61b683590035028e01b813b0f06021c051416985f633ac2e085bd0555053e28a801a82570d9c00d407b83ca0e6407b8087094615fc60b40219a061b1a00dc16909d6008400d814f0b3a002c032807b042502de0c380ab014a08b4a4c40218042006e00d8cec804313ac0a7818b17cd006e687801b041e006c9f2801b0eba002427586c102d20cdc2ac80211a1602dc60787ff0b12131c45c88bf02ae4ca41d697430fae1a3c60892471eee075ca16835b178602bc38b8521108a0a8cb5b877d238e188c83780632e4902de0248d0a8043002c00d818b1a164c4c0578169030e37e4032401b89d604ac68580210466062c5058d0b02d2082c00d806518324db40bc83c300f636c46398d631b5a132c1e18009039e0a8c3369665016e01ac38080b506ee21540e240b780120a8c05285950f4603d41cc80b7220a0534a6980fd08d222ac2a180ab0f0508ce0b480212e2e08cc5f3414d829a004400e42338256062c68540218256342c0b4814903160082095c23302d237040958c1b1a7605a42a987ff118a21a411f8169030e154c3ff88c50fe613242ce814f1aca050c1bd82a9030508fe574816882570cdc2a9859d0256042c306423382d208cc0c38d0f12062f9a119cd0f02d2240c5f38169066e00243638f1d06f605a40e4831880b30164363422b873203d46fb417b8e7e16640bd4229854607da112c21d0fda33140579312843b22a4960922e8437145c1bd874b00c9022e029808a82d32d1c0b481911a1505a65a3818502d105de2af813b16d2059c2868177009e031210bc40127020e620a7c14f0415083e28b806482d7518c363414f829e342c17086c7030a152ca318d0e829f2d1c0a78d0a82d3343c0248be6829f002c10740e193521b1a03dc32907060efc1658db907060ca41df885f247201ec05a884b026a21943f788632582218444482cb1b0e05ac0b485750ad24c7c0048217267e053c2a6806701c236b423e84790bce0f5c66e42179b5a132c23e847901da179c33883d7006601a43e287cd106a215c40f823323820ddcb32825b04ca3ff210ac399094d084e0aa820f1a15084644c802701c650e2107c2030417002404b4203801216740a4819900ca134c1b2837d239623143f9837b025a0ca43ec831901d2264405782a3052d0806004831883ff0074b19814a83fb0e6425141fb874e200c76885330a09037e06f953e8117037c04541f981be2922043c0df010d07ce06f87a483d3037c27640dd81be03720f2c0df0639066606f819881230a9c0484101820202420c6c18d012103be07780908147028c0484187830e02420ebc589076907560d387188373117c32941b783f2440a067c009019d00060f48000836b002412e41ad8b1210ba0d5c0091245068e00488ec833b1a947f94197801226da0cac0091115064e0048688831300244bc417580121a2a045c4170115059620b83fc82b3105c1fc4153882e193a00ec45d0039053622a801c8297115c00e414587ea007209bc4d90039048e221801c8227111400e410f88720072086c4370039042621a801c820f191400e407d80fa0072082c63d0039040e31c801c81ff0fcc00e40fd8c86007207cc44b003903ce220801c81e3157400e40e3881e0072066c40d003900960128198817f104448240ad801212b204bc0250121023600488ed21e902160b288348103137c18f81f51c9101fe2c1809f06d501e609f974680ef14c4b6d4075803a138c048405b89c20072020c2c103ed00be3dd856a8047002437d8074802b0024135805b002a00240178519198e0104301808d24ce15740d18011004601e403b92af0df61df4012814480f3331c933855d0c060b940d18009124604749c14077a4ce10d4011805b002a00240178519198e068c03b86e3023a4a0a03bd267086a016c00a8009005e1464301926b0346139437083eb0df605143be402380820054663808d005e499c2ae80110a6e15f422e877b0d62139401140758d121df202dc0110c06331c9338041005e0054046926b03fa083c03a800904d618ec12f9681266e165428c855d05ca068c08e8025014a062c2a1805b0e9901d6004851903461f3c3a085ad124500862ce8d3b1bea306c1638dc0802b00440d19267002a01dc9358645040218f40048cc70e461a2430185db077a248c12f802f00ea10dc03c855d05ca1ac42a1807f238a19949138299198e499c2ae843705ca1ac42a180210082068c3ca8697061e046c0139639030203c4048812900ca02cc05f407f9d3623f41b540798c060ef412f81a30bb60b9435891c50082) (ReplayFast.packedGroup 6 0x11c00d405d82320d9c1534007800e06ec00984fb0a6a014402d8065024604240898015031601742b382cf04da0954146828700c101762c084f50a6614d402881bb0026016c03281230212044c07982a300ba00fc05296bd04b6171415f827d050219a41b59023039501762c085332c9609dc137827b0cd20dac0e5400780a216040dd801300b601940918113002a07d402e827704de09ec334836b000e083c075405d837600540898123010101460dd8013078e03d42ca80f300a1015602e83111d210146aef859f0ee64a9a023c2df04cd01160c88012805b00eca60402b906e0112009c097017e06ec09b8013007e49d42ff95dd0dfa5562009c02b04b606ec0898123002a01541138097001607a403280f3002600ac11d823901fe0514016801b034e042413180470512036c06c91070396024c0bd8c4e808f06ec09180f3012e00ac11d80ff028a00b41318047034e002c02a84f502120a7c02881990d2e20da028c0150376044c091805501e6025c015823b01fe00b40d3800b03d2042411384a90b06165c27a96410922059c0988051068d01560dd8097001607a42cb80f3005608f411d80ff028a00b427a81a702120a1414184a90722160c02a8198808b00ec0cc402d834e199c00581e90d760912015c045012e002c0f486bb0d6a06ec079802b03921c94953402b802a025c0228099005606ec09181130152002c13d827f03d21af407d8483210a00b48d28fb11ed6163c81f40fb802a09a4054d5df04d9026605080fb0db609b2022c02b0026025c25583e3008a0a8c0058099015e0abc05480e90fd61fbc44488bf0342322c5e68c990d56162c9f940a9812e011400581e90132036415781bb021225cc151811301e613d40a281c9004e066401d96430932059c17f8346813307240dd8109012e011400581e90952160c03b89730546048c08980f301520a840a096bd028a09a404c9641092204c40b382f9068d02660328199270a20dc04c81f70eae09720a0c1bb0212025c00581e9028212a2054c1bb0212025c00581e9095202a40a0c5fb0bfe0302062d1a3234e1b0c8d240a98376042404b8045001607a4254858304ee01dc8ce859701e65af40a280550566066202ac50d092219342a1870b0bb5011602293f90536005401f826d2bbe17ec02781bb0246044c07980a500aa5b3c0e980270bb64a9c38796430e89015600a826d0bf6557400a80a504da19bc027802b002612ac1f180550b3616642cb81ac80ab577c27a803f012e06ec07987730e4a076c32681dd0152224c0cc4045839200540dd80f30226013c13695df024600ac022828f044e015205fc00b03d1015602a92a7007603140b3404584da4a9c3ba910c805700540dd80f3017e00ac13695df254e1dd4007402b80160a8c009837b0056025c525801b008a0abc0e580932e86313a022c37b0056025c00581e900ca0a8c1508077034a095a015c0bf06f600540098097008a09b436d95df005607a400784f50b2e1a8a05fc37b002a025c11f814104da17ec36d84032bbe00ac0f48297017e09162cb86fb2eb5050611f837b0026025c022c2a300160a040f486bd0392292c0e591e50306050412a402da00e3cdc86d8f9520b600b40228608847f091411f81c9012e002c0f4806505460dec0038257807e0acc04b8013037604244b9803f0b2e044c07984ab033200ec2a18167055603fc12b80af01b203a452287ef05fe22fc62781a10d260e0c5e642578b2e0dec15084a90582160c627815104ad0aae00980970376042408980f32d7a0aacaae42b380160abc1c842ab8e2e165c0cc803b0a8653043948325181608dc4f88f490aa22f3c057810b11e21b7211fc015037603cc13695df254e1dd485141ed989e14743bb40138376048c089801505563c6c4bf801304ea09fc0f6823f0a51004e0dd81130556048c00a8f1b002609f4294897f04e607b41aa8195832a006a0f6c56d1e0a15dc8024013802606ec0918113002a0aac78d809701021be471281ed021206640f4807702c6096c04c4013802a025c0dd812302260aac78d80810df2004c0f442af81b607a2155c1a5055e09e413b82ab23ca003412a42ab85660abc0dd80f30226042404b827b04f2002c0d281e303d2165c2548583007e066444982ab02cd0ace157809704f609e4005807703d10abe00a81bb01e604240f18113024638b40e081f505570b041a341f59d4a39440fa8e2a837706ec04b41ad981608dc2c485a5117622240d68477192a159464b41bb801606ec0fc4295807e0fea148c03f02b106ee01f816982b2156c0a7c3fb027b17fc953411b8bfe0fea054c13d023647941d28e928143126c0f4409b8b360282014c029215900f63ab90e8805308bc1b3801b06b20d548974019a4d60d3448c86a700320a1c01440198376170448c86a7007a49ac0d2825f014a006408e809b052202a2050c5950331026e155834d01420ce40b4830b01360d540a74019ab860a4400c82db015106ee48c86a70c3649ac0d281bb04be0a4437d829485570c5c18980a8852b0d34050833901360dac10740a986ce0a5400d40a181520282154c053010d0a9e00d826795c604ae133812a852b0d3404d833906aa0d4c05490a684cf099c86542618352069c98a801b15c60984133c35506a642a2130c1a9034e4c5400d90cb15c5)))) (q (q (ReplayFast.packedGroup 6 0x854295814f02b100e60c58013001a00e412d82a08073011c006800b00ca0a8c048837b007201142e980510aa9011601c800d04e2011c2ca8013001601941518091000e005402790491f123fc4801860b00963c0441a87c7039a0b8402290450c5a119c05c85f6808b39742fa864902a6487407c800303d640840ad81f680730034138804700260a8c00380150072013c8248f891fe2400c305804b1e0220d43e381cd05c20c9c0229020809f011c2ca8013007e003400582a3000e013c2fa864902a604340b2861101f2000c0f381f11ce241b4181816303ed013e00a80070026011c00893c68073003404882a303220dec023800b00ca013c01c8051160500e6006809105460644138837b008e004c0058065000e0054028805310be1b2c5e883ad03ee1d5c01c405386f60efc19b8bce80a3370c05c9658809f06445e58b2b192a5c44b8b801b074e325a023c013001a002c03282a30122001c26884cb097e08540c8802d05420dec0c5804700360e9c1cf865f009e2f2c5958c97256a313a027c205077e217c0278b1317564f9c5b1404f9af630c495a8e08808f019425f85e5097e1ea40238b1316f62ea2023c333077e217c4319239043a4a7c61d402d84b60032009c00d04f2001c00580650122004c268821500ca12fc2658d30802700341378277034a00fc0058065054602440038269002652bc029808b041a03e4087802f003626841b3836b0b0200b4adb80a307fd00b6a5781a500761932009c00d04d209bc13b800b00ca0a8c0038013003600bc2fa86150a1e001c006800b00ca09dc13782690026006c0178279054600b4324402fa3aa279c1aa90d321a21b0c86a402d8c3a076c017852f041a060c95b82508027003413782771495003601f8007005a1a9c0068013008e187c008878c808f00540088f1a808b06440fb4013800e00b400681e30026005402780452b5a3c6c2e8804700a207dc129815d00aa072418a40558a860fec0874051802a01140038013009e0d2c27c8015005a00342e88f1b2b5a001c35380132bbe098c1fd829901e2043c181404780260d1c182873b15ea176a022c007005a1a9c00681e30026005402781a50bb6011429e873b2b6e1e32022c015000e0034016800b008a0194009804f034a176c27c86a703c6011c0b2805f018e1bec3ba80110e2a0bec0e0404780ca1a9c126828301521c8ca41404580ca078c2ca853905e209341808346805b00340f180070026023c01f8007002649d427a83fb2a7200b400681e3002a173430a81032b6642fc241921d03de1e44b81849103ee1d5c25e402d802a003401695390c2a078c0c8874f069e12f2016c00d03c6001c009808e8057046c020400d801a00ac14c8007005a098c353402d802a013c003801300562bd497182952aba00b4020c1050e4900b600380132aba0054027802b15ea4b8c14a9539001a0a64131803f0082176c308810300ca0a6411d89c915ea00b416c8a4f02ee0d3a016c323085a313c016819d002d01060058486805700340038013002a013c015859b014a010427a803f052a03c40c093f90536085444c8263048202ec353402b8056010600380132d7900ae00884f5001a001c00980150056025c14a80f100820114353856704da043401d802d0512129cb20809f02621e6c357404583220f8c3378237181601c423d95f319e901060038013052a557404b84f5002a013c0cc809b27c201043ba826c80830a2410a876f048100ae27a800700260054027822704460a540788105021a041c0e481ab0e4a1ac428683030a31009e08c94d705a500360088015000e00fc00682830152004c1fd80f1009e009c052955d005600be30a80cc805713d40d285db00560b4c38581d907be017a015c1a504aa078409f830b1489009e1478007002a00fc009828307f6085405484f5034a013c0e781d30bb60c1caae870d05a60f7c2c2400d800e004c93a84f5052a03c404b8015014a00340d2804f2aba00bc0e781d303a2176c02082d3004e081c522870b2c8614fc0d8802a805f001c009955d24ea13d414a80f1012e00340d28015009e01142ed804105a61c341b48947005e070a022c61f0c3a185406686a70552098c7538160801b06940038013002a013c0c38045030a011c00685db0c2a074c01f8295010e49d407880cc808b0054052859b000e004c027828f050609b41e38295042a01141204047834a029401f955d0fc21c3c1dd40458b3606942c0955d007e0a54b5f870d113203c432685da80831b7436440138bf617d43534007802616b4003403d84fe0622014c27b065d001e02281bb0026048c084811301e6005400380290102078c2ca8041057500a60038051008a06ec009805b00ca03d42ca81230212044c0798015031600a40278567059e09b4120823905160a1c3cc801b044e59fc08e8c4f012607dc01e4029837603cc009818b000e0144022805b00ca16540918109054600a413b826f04f6011c0fd836700aa03142a1831303d9011e31d87b68053011402882a30376004c02d8123005201941a7874f04b900a615181bb0026062c03a80f509561a3c13f8275005225844638994805306ec08480f30026165407a800711a6016c3cc967f0316011408e8c4f008e0e5c3b281f70eae006c16c82ed012600a2023c7992cfe48642e4805d1b6a) (q (ReplayFast.packedGroup 6 0x482017c02f0d8d028605086c6817b02f436340b981721b1a054c0a90d8d024604886c6826f144c363412b9af21b1a094d07f0d8d048e6e886c6823b452c36341199bce1b1a08bc4b70d8d044e78e86c6821f44d4363410d9bf21b1a038c0710d8d042608b86c6820f1b2c3634105aa261b1a081d2470d8d03f650986c680af015c36340fb967e1b1a07cd5630d8d03de96f86c681e751bc36340cf8c4e1b1a059c6250d8d02b68e586c6814f1a54363409d8ce21b1a04ac4b10d8d01fe26386c680f7132c36340758d9e1b1a037c6d10d8d019631786c680c318ac363405d8da61b1a01cc6d50d8d005e69c80170316005c01c805329de4f9469d403997fe5c5cb88804f1a75005e00b814900ba00e40cc405d829206643638c550159008e10086c6802f1b1c0a4800b002e34ec011819900720ebc1ee805d0402383202ec6c70292066411286c702920664ba19313013a0ebc1ee81430e7e026c3ae937b04021e7c63c8c8b1d4206f497380a680731b1c4fb8d7d1afe0cdc78e837b0401008e36380171a764f944fb8d7f068a0cdc2ac837b0e95005e00b80231a7253bc02940239afe062cb8b8bfe802f002c0a48199002e35f46bf8d9d0271005e363800b0f0200e488e81490332005c034802329de007c0ca402380de323a00bc01701e6383200bc6c7076e386a005c0090d8e134c265800b002e008c0c28191186618a46be81331c1a0cac015d6770495008e363800b004601fc1f3819880471b1c00584d109561e8c17440178d8e002c26880170316064411586c7097e132c32f8c311736381cb88824a802f002c36384ab09a201fc35e87d70b060cd2005c6c709a2132c124818b032234ec02e8399001618644a7897d2e2e28e2005c6c7049212ac26887a30b5e06442ca84cb029a002c08280fd0df600ac10f822100c213dc9e880230eea06e400b40618d8e134425582490f460534005810501fa062c0c8805d03fa11a410a802b044208642d780230eea0b4c01e805524c60252015c6c70956134412487a3029a002c07e818b03220174006806103fa11a405592e300565572030c6c709a212ac124800d002a1e8c0a6800b01fa041437d818b032201742ca8061066a0194037848880cb4b6c2ed40618d8e13442558249001a0274000400b8d8e12ac26887a3029a062c0c8805d0b2a002c006806500e9002e05586c709a212ac03d80f7001607f42f985f10181017605986c680471b1c25584d104921e8c0a68623099634ec0c8818b097e008c69880610702017405781fd042a0304347866f0d9a52ea030c54f0c6e5a7c31a405d8372599c9808c3680471b1c25584d10f4605340c8818b0b2a01740ba80610046183c067857f066a02ca067d4d700aa55bc0ca40618b9213e403080cf0e220152067c6c700ba05d426887a30322062c2ca84ab019e150c08c8147182e557400640f3a9de04e203cc07904a903c606d85a881d7036422940e38b9e01242fb40d981b218a206ec18d0a21036602683d2819b119c06683d281a743cc746901a819b05cc26795d70981031e140800080eb01d400040c584ea0002005c6c10015028636080a0817b1b040e240b98d8207e2056c6c103d102a61a886c1040501fe3608258803701fc00d40a78d82029a051c18f00350266168801a812b0d440e1409386a204a2048c6c10461023e0da801a811719dc00d407980f2006a043ce950035020e4c0801a81030d4415240758d8249a2038c6c10de5019636085b680c3247400d405f9baa006a02ed1f90035016eb01801a80af1b04a6a4055832e006a029c0ad003501460a8801a809f24bc00d404ba712006a023c76b003501163b1801a807f0d4416c40398d82120a018c39f003500b61d2801a803f0e8400d401d86a20eca009cf57042100363d1814a801718443244003982e037a000c001007e05a40008595001a000c01f800b0546024400387a3002606440c580f7005a00740ff84f5003e17d402b921d0c9100b6071801f812a0372009c00d000609f40038399094209cc2c1836b00021e8c234857f01b200fc15180910322021c00e85f50002000c06d80d30b2a003413e803f00160a8ca7b86490dee020c90e4001801a0004005824701210006006800304fa002c1518001003e004ca7b81ee8027001c006800304e609f400983970036002c0328269005d007e009800d000609cc13e800b00ca001c2fd85f5005e092a009c00b09060006006800304e609f4009800b0546001c00a8eef1de2412c8be908d2372467c09590d7238620d492487c70002071c8da915725d646ec0df80311fc1000e0088039002600fc006800b0546000c022802d0542007c1d8859b0bea001c0bf864909063bbc90e401f812206640e4800b000e007cb1984f500160a8c01d850d243a1c12022c039001a002c0328091000e134426584bf09a608547014003801a09a401c8013001a002c03282a30122001c00a80bd008a000c25f84d31925000e00682a30026001c0058065007e011c001803901220f5412d82a124ea03c400e853f09060ec41d68199068e059a023c00d000e002c0328045007202442ff82590dfa0f52001c00d0546004c00a80070016019405e803901221344001806b04b60a5414882a10bfe0dec286874f09de52745974045807e001c0224039807e001c01c8045894e) (ReplayFast.packedGroup 6 0x12a001c00f0316005c007819102aa179400186910cfa0b1c34040038b3a000c399863b019205d4027875d0f56023436e868f0866009600b846300f605b444d852128b9003e10580250006003c33f80eb07a2166c00481390762260c05580a50fc200fc1dd400f802e003c05f807b004a000c0c28047085613f43dc8673066214648ab4047802e003c1d885e5026e22ec444818508c6162403d80252cf611f41f1866f024a43d407280470a8a1a0401140478762011c28586610045011e00b8717026e22f445486a0804b005c00180250bba16a403f804701c5009600b8095006e00940758047830e01840294025806e00940298017012a01940c3800f801e127a01bc003083900960128037002e025400181850982114c2338137117e4ca49cc97430aaa1a3c0814037830a173a012c01701b216240b98003031a1304071873f0eba26ea009c0170712269409b4003800606440c280250f02004a016c0170b12118c07c4003800612e2012c003027200942ce81910e4d009600b878100a606541bd8139000603ac01287b90b1204dc016805b117619bca67402d802e04dc45c92810b1215d42b98cc30f0a1cdc21f4025802e01ec03f80dc804304e400480248007000c1054013819a03ac007c0490865000e00b878101ae01ec00780b9005a000c00980a70bc9000e00b80d702920664001800f017201ec3c083ab270a0a343dc917d1fd20082016c0d70292066462a800280271ee48dc4003802e035c00780b900d6155c0a4809b033201ec0168759008e00dc00985892a8e3ca445e888325ae036c02b868f00ee129c295853d042e000c90a859080af005c0078557005a1d6400985891e5201ecaa388b925024f7c20c4047802e035c0538171022e0f3a01bc01701ae16a42da85891e5100b606b81490021008600b80d700f6003c05c800900d605240cc8f7b005a01441098047010e00dc06a80de802304e40cc400f802e035c0a4819900f6003c00880130b12008462782ad0271008600b80130b1200444af812b0831004e06b829c8023005c00780d70292066403d938518aa02bc00886930b5201a408e97188023008402c85d2801f005c3c080d70f7201ec00482a3001e02fc88e400f81ae05240cc813900ae00443c087b9001e00241518623262e01cc03e891b109a1cb462a80a5079e5acc055812d07160bcc00982c3274d01f69ad8109079e31542d44073802e1624942837b0045015e00b875901ae05240cc807b07a616242a995471e5222e420c812318aa17da007c01701ae05240cc8139001e01ec14e80170e5a156400485892a8e4ec442288bd06aa0c944548749113a1c5c131877e80230ee403180d7029206643c0801100e601f41bd802d00ae005c06b8149033201ec06893d701a5034648d891f25824a849db83cf279a0f4a02bc009054606641dc807d005a05fc02b87b9010204c203ec00923ca072412a4073802e035c0a4819900f602bc0be818101c21fa43f7811d117e4edc0784011802e0044004807d01ae05240cc807b0f024e1409c8c5507560a8c06887b9017e45f48d58fe11fd200cc03981d503ae412a070c01700f64c3c0c140d7831616743b640178ca6005c10540d398aa0f9c20c935b085501ce8be85ef11a9001e136866f2146406c0318009223a001c08091150726205c92c80731f3a3c04328806e80e7406c8818009223a001c88a8393102e496485180d704da19bc851901b00c6002483380d3035e3e74077800b223a039c03987f328da23d440b85a100dd01ce8919539222a018c80d800909560404039803920ce034c4798aa1091d035e149828f2256470c88640cf81ea093a054c7a301ea02a2059d0eb06f243e2054c3990299028687a808d0cde1a3c0374079801602ac052822d01d1010e09c837d00560b84004800b0086062c050818507ce0ec45db80bf065201e2050c02b0272010c0c5837d05c20024005832b030a0f9c1d880bf00f34414114914c80cf1cc443188a901ee217c4258135258221849048889001604b42ac89631c024d3c8ec82f30bd6019c05980cf0e1223641ed84088087010c195966703163542021c18503162edc5298e208057005c015804306fa04e2021c5890012002c1b2816b030a255409c82ad177e0ec405b402b802e04dc45f9329117248e42c4859d0012002c02187b900f205ac070802b06ee016c429866f24b201bc04582092ba2428a03cc00906f60df4022805080870024021837d0495010e00b8137117248e4004816b049600ae9528bf6802f005c0158009008601e469d824b06fa05ac69c4079801612d41c2816b186d010e09c837d015205ac0c28ba0805734d403c802b002e0644021818b12fa2c4461b83450ab2086a03cc02b002e34ec0c8818b162210c461b402b832200ac00b8d3b27824ad45d0402b802e06440218009026600aa021c32906562e8200bc01700862d340c88d34808733cc00b8b4d0086014a032c19900c31d740a1974326260ebc63c828d01421812025c0090096035c03c4043808606145f6810f1a75010e005875d008614343be81a10cde22fc994974500dd010e0e487170086002c6998357034213cc2a388ff072a22ec45f93292e8a00cc0048017001601bc09485e7027e0fb403080652732323a09fc58d10e621d43fd88db0cf61d6c32b887d02de))) (q (ReplayFast.packedGroup 6 0x4c583401f80ea007200cc18b001200640c3800b002604e400f83e7004200d401480b706f6010c73d8b6a8053004c4a4804112b500860098b52803f061c00f802b001204e400c801312922d8c01f802d07622db200fc1870032004c0218b668033062c62a80190f72007c0a18187017e0eac0c3800b22fa44740c182731fd1007e0c3800b07c2012c00f80bf011e447200cc1870016004c0c580610041004e00380130322146a009c0130276014c0e4820b006a03cc0c288bf265200540c8803b0b321d743eb93992e060eb4050873f017e1a3c359805d00de53d4311866f01ca12144138a7502be592c00c802880770054012cbf900b22fda009c20b030a00ac5f24007804a013c0098009008e22fc99488c510d2005401d83e1008a082c125808300aa082404c802b0f7201ec03b870f000a016c0458193064a19bc135800703a603ea01dc20b0392011c01388c510d22ebc00283250092083401d4049817200040348d408077002401d808500c6059a009c009009a01a402780471172055c01a80151752015c5df875d0496009c0b680132aca2dac9a98048809b0024034804f009a1d743eb824b00262daa026c04d00d22efa026c00900d2013c00a804d096a01140418b6a809f3b64012c0090b3a064401c80870f5618ec4aa81750192068c36e804f012e1a3c3ae80252031013e02780878b3a00e40c881731bea021c029805516d60b0c0ef871e812303d4000408780ea06445a2946116b1019e03a81de800702cc00140438086000a00bc067002d00ae0158002810b13a400b407f8792000a03ed4ef000501ee085800280ef024400140758006090c00b407391ce000a038c113000501b6596800280d350dc00b40599b3a000a02bc0fd000501364bd8002809350b400b403d858e005a01cc04d002d00de9478002806b162400b4033866e000a013c37f0005005603f8016801b0e040014005877e000a000c0170416015c024800503320024055839900f602a43118001042a07f401e868f0b0611a402e88f305461fc40768063001a033c01a80328003005c024820b000a015c0cc80a90c4601ec05780e90fe623d402e80390d1e19bc19a80c10392005c024820b00f6001402b81990c4602bc07487f311ea0174347833508d2160c00a80090f460e642cb802700020032013c017000617cc03d85d9037a088410f802701660a2401b405781b6015c00480aa80af082c02481fd08d607cc10a818b0392320c038801700f644741348348800b001410580490732083402b814b030a005c0c8806309d22fca02bc049041a0e6402b92e30299015e004804901fe143427a820d0732165c0a681c90076535c05d811f2eb5012602480090156015c148811b0a19015e00b820b00920614004819100f60014afc8bf317e20f9449e91ab221e1c5c13480e48093082c002804903160014105804900ae005c0018b530b1200240e4807b016e0deca4e8c5503bd015e105800500923154001820b000a012409c81c900b20dec1be805680b3000c105931f020a33f202bc02319f101461bd80b68093066400b80030486005c00188e7001201ec28c90eb00923d3408c806d05462c0a024c0170006239c03d851921d6002415181e48083371400b403d83661b5c38180c0800b001410540338ace01043be40158a62272a002c049000a00540048264802b005c03d90f91d3e44647e583cd002a443c1eb847108ea00cc12f909b05ea005c001819f079a164c0b6835f007a21f405a80b1101a56d477d8835025e1f12024d4c5000900f6001859302da32741af96f8806f005c03d909b21f205e48714005806e00241348017000601ec02480370012001400080c704f600f402b858300a20dfc840919b218a3ebc81c92cb1fb9015e0fe84a3052a0a44295813c809300dc00480c5000900de00b8003000a01ec87c9011001200d488c8fcb116e207442c837706fe441401e8000806b005c2fd807b2aba1dd488e40058006005c03d8593000a43e4887901100120f5c2f7819b006a00dc024909b1f960e4c40b881d103e49643fd885910ea0ddc1bf816d06be1aac0588aa5046a04bc2328efb101a2044b1787ef07de2e0409340498012098a01bc017000601ec002910f202200d40cd83d7001243e488c856701563f2c45b8817103a21641bb837f02da4414355803d154a044431840058012015c134801700f6002401b916b205a3e9400280b1013a096c85c8085046900de00b807b001200dc8208fb3235202c400b809d04b63f7c95d90cc806f002401b837710ae214c92492590726012201bc003002e01ec1bf816d0d56016400b800300f6411c01a819b07ae00241c98817154a04bc77d881126521fbc92c80ed04b6018c03480371e0201d202cc00306fe01641388017000611d423880b102da0dfc03d80090b2601a4ada835f106a49243fc83931cb63ee42bc845100662054090812f1df501a600b800300f60024055837f00b20f5c8018fc3033600d41c98817154a044408a90a5035200f42094059802e01ec0048faf2072466c0588393102e496412d95b52189015e001801700f602bc02b837f02da1aaa02bc27d0329012600b807b13aa096c4619002808f04dc00b403f802e01fc2c480b6806f188c061834c8007005c24f94370866000c1f38036801f005c0c3807b00c2) (q (ReplayFast.packedGroup 4 0x1eac046828b2145000e3d580a08003002400780110016000c022823304c6096c02d85ad00023a8400d85848007003c001802300320034013802504c20d145fc4025801e0c943d580928047000c00980090d09008603a80808007003c0e4834500060054049800e80070024007800b0466098c12d805b0b5a000a00cc00f0016022200ac01300ce003a008c595001f001c00a820b00220064007807d0eb201b46c5400f8032082c00a800f0562010c6c64019800e00241058011001600540078035005601fc00c803300fa01c4500805118110066105802b002a33f2008c0130021005600c801502860eac0038187030602bc0864019802a04e4003800f1aa201f46a740159372001c00a805300fe0094007c0130416002c00780070416008405688c510d2008c0148033000a00dc00c4029800e002401580230016301c03f824a80470ec400381c90045008600380090416002c3ae8599005200b401080431b1627ec019855904960f9c53080ab014a01e46c180bf1132235c3f087e90fda13ec3cf80af02ae22a405e859f013e31a43a88623005d00860168021146500b6009820b0016003e03280130416002c1f08199001e017c05180bf1d4100a61d680211b16008401c83b118090086105804313710066004824a80270524003c0070032) (ReplayFast.packedGroup 3 0x10316003a000c009012e004c0088073001e001c008800d07c200041bd800b000a217c4328e01265201ac0488003002a003c003800b001a0f84000837b000a219499480031c0201ac048885f0022011400b80190062302200cc37b020e00c460040159876041c62440038006003a008c00f000e00041bd800b007a0054002885f1c02032c03580911a81003600780010022003400081c9003201d40074019803a09fc046400d801e0034010800f000200463d5801e801b003c0e48001002208bc006801e8023003c0059665036e16b423f400d801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37707 : (runProg 6 (evenMask 217) (s37707,get4 s37707 0) p37707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h26 h64 h70 h78 h80 h87 h90 h94 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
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
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s37707 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,Z7416,(R u1 Z3 1)⟩,⟨Z1019,Z4510,Z1019,Z1019⟩,⟨Z1784,Z5251,Z1784,Z1784⟩,⟨(R u113 Z2557 113),(R Z5815 u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,Z3653,Z7540,Z185⟩,⟨(R u87 Z1184 87),Z4788,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z1969 u6 6),Z5381,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2764,Z6418,Z2764,Z2764⟩⟩,⟨⟨(R u70 Z392 70),Z3858,(R (R Z7658 u24 24) u94 94),(R u70 Z392 70)⟩,⟨Z1391,(R Z4902 u124 124),Z1391,Z1391⟩,⟨Z2176,(R (R Z5598 u26 26) u90 90),Z2176,Z2176⟩,⟨Z2890,(R Z6758 u74 74),Z2890,Z2890⟩⟩,⟨⟨(R u80 Z758 80),Z4232,(R Z7788 u94 94),(R u80 Z758 80)⟩,⟨Z1576,Z5012,Z1576,Z1576⟩,⟨(R u109 Z2323 109),(R Z5686 u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3211,(R Z6877 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,Z7447,(R u65 Z29 65)⟩,⟨Z1035,(R Z4592 u102 102),Z1035,Z1035⟩,⟨Z1850,Z5270,Z1850,Z1850⟩,⟨Z2626,(R Z5867 u124 124),Z2626,Z2626⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3708,(R Z7576 u24 24),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1200 87),Z4808,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2043,Z5414,Z2043,Z2043⟩,⟨Z2815,(R Z6470 u24 24),Z2815,Z2815⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3886,(R Z7679 u24 24),(R (R Z480 u14 14) u26 26)⟩,⟨Z1411,Z4940,Z1411,Z1411⟩,⟨(R u43 Z2223 43),(R (R Z5616 u26 26) u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2972 u26 26) u62 62),Z6798,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4319 u26 26) u90 90),Z7808,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1610,(R (R Z5033 u102 102) u124 124),Z1610,Z1610⟩,⟨(R Z2457 u16 16),Z5720,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3260,(R Z7136 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3533,Z7468,(R u65 Z71 65)⟩,⟨Z1077,Z4674,Z1077,Z1077⟩,⟨Z1874,(R Z5304 u124 124),Z1874,Z1874⟩,⟨Z2667,(R Z6028 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R Z324 u23 23),Z3762,(R Z7603 u94 94),(R Z324 u23 23)⟩,⟨Z1253,Z4845,Z1253,Z1253⟩,⟨Z2060,(R Z5451 u124 124),Z2060,Z2060⟩,⟨Z2840,(R Z6580 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z556 107),Z4062,(R Z7736 u94 94),(R u107 Z556 107)⟩,⟨Z1447,(R Z4963 u124 124),Z1447,Z1447⟩,⟨(R u107 Z2240 107),(R (R (R Z5635 u26 26) u90 90) u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3045 107),(R Z6824 u24 24),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4428 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R Z5195 u26 26) u90 90),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R Z5751 u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,(R (R Z7218 u74 74) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3615,(R Z7506 u24 24),Z139⟩,⟨Z1128,Z4746,Z1128,Z1128⟩,⟨Z1890,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1890,Z1890⟩,⟨(R u113 Z2713 113),Z6332,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z360,Z3820,(R (R Z7634 u24 24) u94 94),Z360⟩,⟨Z1360,Z4871,Z1360,Z1360⟩,⟨Z2092,Z5498,Z2092,Z2092⟩,⟨Z2874,Z6618,Z2874,Z2874⟩⟩,⟨⟨(R u80 Z609 80),Z4190,(R Z7770 u94 94),(R u80 Z609 80)⟩,⟨Z1477,(R Z4994 u102 102),Z1477,Z1477⟩,⟨(R u107 Z2273 107),Z5659,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z6855 u64 64) u94 94),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z986,(R (R (R Z4458 u26 26) u90 90) u124 124),Z986,Z986⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5218,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),(R Z5783 u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R (R Z7282 u64 64) u74 74),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3439,(R Z7424 u24 24),(R u1 Z16 1)⟩,⟨Z1023,Z4536,Z1023,Z1023⟩,⟨Z1807,Z5257,Z1807,Z1807⟩,⟨(R u49 Z2579 49),(R Z5822 u102 102),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z189,Z3672,(R Z7551 u64 64),Z189⟩,⟨(R u87 Z1188 87),Z4792,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2017,(R Z5390 u102 102),Z2017,Z2017⟩,⟨(R u126 Z2775 126),Z6430,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u80 Z396 80),Z3862,(R Z7663 u24 24),(R u80 Z396 80)⟩,⟨Z1395,Z4925,Z1395,Z1395⟩,⟨(R Z2202 u110 110),(R (R Z5602 u26 26) u90 90),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u49 Z2902 49),Z6783,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4244 u124 124),(R Z7792 u94 94),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1584,Z5016,Z1584,Z1584⟩,⟨(R u45 Z2331 45),Z5698,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3236 u64 64),Z7076,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3503,(R Z7453 u94 94),Z35⟩,⟨Z1039,Z4608,Z1039,Z1039⟩,⟨Z1856,Z5276,Z1856,Z1856⟩,⟨Z2640,Z5978,Z2640,Z2640⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3718,(R Z7587 u64 64),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1231 87),(R (R Z4827 u26 26) u90 90),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2048,(R (R Z5433 u26 26) u90 90),Z2048,Z2048⟩,⟨(R u87 Z2820 87),(R Z6478 u24 24),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z512,Z3984,(R (R Z7684 u24 24) u64 64),Z512⟩,⟨Z1419,(R Z4944 u102 102),Z1419,Z1419⟩,⟨(R u107 Z2227 107),(R (R Z5620 u26 26) u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2999,(R Z6805 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4325,Z7819,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1614,(R Z5039 u124 124),Z1614,Z1614⟩,⟨(R u80 Z2479 80),(R Z5727 u102 102),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u126 Z3292 126),(R Z7141 u94 94),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3559,Z7476,(R u1 Z92 1)⟩,⟨Z1095,Z4696,Z1095,Z1095⟩,⟨Z1878,(R Z5311 u124 124),Z1878,Z1878⟩,⟨(R Z2676 u124 124),(R (R Z6198 u74 74) u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z330,Z3767,Z7608,Z330⟩,⟨(R Z1278 u26 26),(R Z4851 u102 102),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2064,Z5460,Z2064,Z2064⟩,⟨Z2852,(R Z6586 u94 94),Z2852,Z2852⟩⟩,⟨⟨Z565,Z4074,(R (R Z7740 u64 64) u94 94),Z565⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z4981 u26 26) u90 90),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2244 43),(R (R (R Z5640 u26 26) u90 90) u124 124),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3073 u64 64),Z6833,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4432 u26 26) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u80 Z1661 80),(R Z5200 u102 102),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2512 113),(R Z5761 u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3323,(R (R (R Z7229 u24 24) u74 74) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z158,Z3619,(R Z7513 u94 94),Z158⟩,⟨(R u70 Z1137 70),Z4769,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u109 Z1930 109),(R Z5360 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),Z6350,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u16 16) u24 24),Z3826,(R Z7644 u24 24),(R (R (R Z377 u6 6) u16 16) u24 24)⟩,⟨Z1368,(R Z4877 u102 102),Z1368,Z1368⟩,⟨(R Z2097 u102 102),(R Z5503 u124 124),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2878,(R Z6650 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4201 u26 26) u90 90),(R (R Z7775 u64 64) u94 94),(R u45 Z631 45)⟩,⟨(R (R Z1515 u77 77) u94 94),Z4998,(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u45 Z2301 45),Z5665,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3147 109),Z6859,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z993,(R (R Z4466 u26 26) u90 90),Z993,Z993⟩,⟨Z1748,(R (R Z5237 u26 26) u90 90),Z1748,Z1748⟩,⟨(R u49 Z2529 49),(R Z5790 u102 102),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3392,Z7401,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R Z7428 u24 24),(R u65 Z21 65)⟩,⟨Z1027,(R Z4558 u102 102),Z1027,Z1027⟩,⟨(R u107 Z1827 107),Z5261,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),(R (R Z5832 u102 102) u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z193,Z3680,Z7558,Z193⟩,⟨(R u87 Z1192 87),Z4798,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2022,(R Z5396 u102 102),Z2022,Z2022⟩,⟨Z2789,(R Z6446 u64 64),Z2789,Z2789⟩⟩,⟨⟨Z406,Z3868,(R Z7668 u24 24),Z406⟩,⟨Z1400,(R Z4929 u102 102),Z1400,Z1400⟩,⟨(R u43 Z2210 43),(R (R Z5607 u26 26) u90 90),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u113 Z2934 113),Z6788,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4270,(R (R Z7796 u64 64) u94 94),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1599,Z5022,Z1599,Z1599⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5706 u124 124),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3241,(R Z7098 u94 94),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,(R Z7457 u94 94),(R u1 Z43 1)⟩,⟨(R Z1063 u23 23),(R Z4628 u102 102),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1862,(R Z5285 u102 102),Z1862,Z1862⟩,⟨Z2648,Z5997,Z2648,Z2648⟩⟩,⟨⟨Z302,Z3735,Z7593,Z302⟩,⟨(R u87 Z1235 87),(R (R Z4831 u26 26) u90 90),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2052,(R (R Z5437 u26 26) u90 90),Z2052,Z2052⟩,⟨Z2827,(R Z6534 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u43 Z530 43),Z4004,(R Z7698 u94 94),(R u43 Z530 43)⟩,⟨Z1423,(R Z4949 u124 124),Z1423,Z1423⟩,⟨(R u107 Z2232 107),(R (R (R Z5625 u26 26) u90 90) u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3009 43),Z6812,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z906,Z4352,(R Z7829 u64 64),Z906⟩,⟨(R u87 Z1618 87),(R Z5044 u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2490 49),(R Z5735 u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3299,(R Z7151 u64 64),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,(R Z7482 u64 64),(R u65 Z116 65)⟩,⟨Z1113,(R Z4712 u124 124),Z1113,Z1113⟩,⟨Z1882,(R (R Z5341 u26 26) u90 90),Z1882,Z1882⟩,⟨(R Z2680 u124 124),(R Z6302 u24 24),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u87 Z340 87),Z3793,Z7618,(R u87 Z340 87)⟩,⟨Z1293,Z4859,Z1293,Z1293⟩,⟨Z2068,Z5474,Z2068,Z2068⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6594 u94 94),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4092 u102 102),(R Z7753 u64 64),(R Z587 u16 16)⟩,⟨Z1466,(R (R Z4985 u26 26) u90 90),Z1466,Z1466⟩,⟨(R u43 Z2248 43),(R (R Z5646 u26 26) u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3077 u64 64),(R Z6847 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z4444 u26 26) u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u80 Z1671 80),Z5207,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2516 113),(R Z5767 u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3327,(R (R Z7256 u64 64) u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z162,Z3635,(R Z7531 u94 94),Z162⟩,⟨(R u87 Z1176 87),Z4775,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1949,Z5368,Z1949,Z1949⟩,⟨Z2737,Z6378,Z2737,Z2737⟩⟩,⟨⟨(R u80 (R u70 Z381 70) 80),Z3830,(R Z7649 u24 24),(R u80 (R u70 Z381 70) 80)⟩,⟨Z1382,(R Z4882 u102 102),Z1382,Z1382⟩,⟨(R Z2101 u102 102),(R (R Z5589 u26 26) u90 90),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2882,(R Z6672 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u45 Z638 45),Z4206,(R Z7779 u94 94),(R u45 Z638 45)⟩,⟨Z1521,Z5003,Z1521,Z1521⟩,⟨(R u45 Z2308 45),Z5671,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 Z3186 126),(R Z6868 u64 64),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z1003,Z4472,Z1003,Z1003⟩,⟨Z1756,(R (R Z5241 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R Z5795 u102 102),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3397,Z7405,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R Z7432 u24 24),(R u65 Z25 65)⟩,⟨Z1031,Z4572,Z1031,Z1031⟩,⟨Z1840,(R Z5265 u124 124),Z1840,Z1840⟩,⟨(R u113 Z2613 113),Z5843,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3686,(R Z7571 u24 24),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1196 87),Z4804,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2029,Z5403,Z2029,Z2029⟩,⟨Z2804,(R (R Z6460 u24 24) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R Z7674 u24 24),(R u65 Z446 65)⟩,⟨Z1407,Z4933,Z1407,Z1407⟩,⟨(R u43 Z2216 43),(R (R Z5611 u26 26) u90 90),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2949,Z6793,Z2949,Z2949⟩⟩,⟨⟨(R u80 Z828 80),(R Z4304 u124 124),Z7803,(R u80 Z828 80)⟩,⟨Z1605,Z5028,Z1605,Z1605⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5713,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3248,(R (R Z7109 u24 24) u94 94),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3524,Z7462,(R u65 Z64 65)⟩,⟨(R u87 Z1070 87),(R (R Z4638 u102 102) u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1867,(R Z5291 u102 102),Z1867,Z1867⟩,⟨Z2660,Z6008,Z2660,Z2660⟩⟩,⟨⟨Z309,Z3758,(R Z7599 u94 94),Z309⟩,⟨Z1240,(R (R (R Z4835 u26 26) u90 90) u124 124),Z1240,Z1240⟩,⟨Z2056,(R (R Z5442 u26 26) u90 90),Z2056,Z2056⟩,⟨(R u87 Z2831 87),(R Z6566 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4040 u124 124),(R Z7722 u64 64),(R u107 Z547 107)⟩,⟨Z1433,Z4955,Z1433,Z1433⟩,⟨(R u107 Z2236 107),(R (R (R (R Z5629 u26 26) u90 90) u102 102) u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3037 107),(R Z6819 u24 24),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4424 u26 26) u90 90),(R Z7841 u64 64),(R Z930 u90 90)⟩,⟨(R (R Z1647 u24 24) u64 64),Z5050,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u49 Z2499 49),(R Z5744 u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3310,(R Z7196 u74 74),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3602,Z7496,(R u65 Z126 65)⟩,⟨(R (R Z1121 u6 6) u24 24),Z4735,(R (R Z1121 u6 6) u24 24),(R (R Z1121 u6 6) u24 24)⟩,⟨Z1886,(R (R Z5345 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u49 Z2688 49),(R Z6315 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3810,Z7623,(R u87 Z345 87)⟩,⟨(R Z1302 u90 90),(R Z4865 u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2081,Z5489,Z2081,Z2081⟩,⟨Z2868,(R (R Z6600 u64 64) u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u80 Z596 80),Z4117,(R Z7762 u64 64),(R u80 Z596 80)⟩,⟨Z1471,(R (R Z4990 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u43 Z2252 43),Z5653,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u45 Z3121 45),(R Z6851 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z4453 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5213,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2520 113),Z5773,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3339,(R (R Z7262 u74 74) u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z177,Z3644,(R Z7535 u94 94),Z177⟩,⟨(R u87 Z1180 87),(R Z4781 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z1965 u6 6),(R Z5374 u102 102),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2757,(R Z6404 u24 24),Z2757,Z2757⟩⟩,⟨⟨(R u80 Z388 80),Z3843,(R (R Z7654 u24 24) u94 94),(R u80 Z388 80)⟩,⟨Z1387,(R Z4895 u124 124),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5593 u26 26) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2886,(R Z6739 u94 94),Z2886,Z2886⟩⟩,⟨⟨(R Z748 u16 16),Z4216,(R Z7783 u94 94),(R Z748 u16 16)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),Z5007,(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u45 Z2312 45),Z5679,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z6872,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z1014 u24 24),Z4492,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1779 u102 102),(R (R Z5246 u26 26) u90 90),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2553 113),Z5802,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3415,(R Z7411 u24 24),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,Z7417,(R u1 Z5 1)⟩,⟨Z1020,Z4512,Z1020,Z1020⟩,⟨(R u43 Z1789 43),Z5252,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),(R Z5818 u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z186,Z3654,Z7541,Z186⟩,⟨(R u87 Z1185 87),Z4789,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1996,(R Z5382 u102 102),Z1996,Z1996⟩,⟨(R u126 Z2769 126),Z6422,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u80 (R u70 Z393 70) 80),Z3859,(R (R (R Z7659 u24 24) u64 64) u94 94),(R u80 (R u70 Z393 70) 80)⟩,⟨Z1392,Z4921,Z1392,Z1392⟩,⟨Z2177,(R (R Z5599 u26 26) u90 90),Z2177,Z2177⟩,⟨Z2891,Z6779,Z2891,Z2891⟩⟩,⟨⟨(R Z776 u77 77),Z4236,(R Z7789 u94 94),(R Z776 u77 77)⟩,⟨Z1578,(R Z5013 u102 102),Z1578,Z1578⟩,⟨(R u109 Z2325 109),Z5688,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3232 u64 64),(R Z6880 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,Z7448,(R u65 Z30 65)⟩,⟨Z1036,Z4601,Z1036,Z1036⟩,⟨Z1851,Z5272,Z1851,Z1851⟩,⟨Z2628,(R Z5870 u124 124),Z2628,Z2628⟩⟩,⟨⟨(R u70 Z276 70),Z3710,(R (R Z7577 u24 24) u64 64),(R u70 Z276 70)⟩,⟨(R u87 Z1228 87),(R Z4810 u124 124),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2044,(R Z5416 u124 124),Z2044,Z2044⟩,⟨(R u87 Z2817 87),(R Z6472 u24 24),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z483 u26 26),Z3970,(R (R Z7681 u24 24) u64 64),(R Z483 u26 26)⟩,⟨Z1412,Z4941,Z1412,Z1412⟩,⟨(R u43 Z2224 43),(R (R (R Z5617 u26 26) u90 90) u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 Z2978 126),Z6800,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4320 u26 26) u90 90),(R Z7811 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1611,(R Z5035 u102 102),Z1611,Z1611⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5722 u124 124),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3261,(R Z7138 u94 94),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z88,Z3553,(R Z7473 u64 64),Z88⟩,⟨(R u87 Z1082 87),Z4676,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1875,Z5306,Z1875,Z1875⟩,⟨Z2670,Z6118,Z2670,Z2670⟩⟩,⟨⟨(R Z325 u23 23),Z3763,(R (R Z7604 u64 64) u94 94),(R Z325 u23 23)⟩,⟨Z1254,Z4848,Z1254,Z1254⟩,⟨Z2061,Z5454,Z2061,Z2061⟩,⟨Z2841,(R Z6582 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z557 107),Z4064,(R Z7737 u94 94),(R u107 Z557 107)⟩,⟨Z1456,Z4965,Z1456,Z1456⟩,⟨(R u107 Z2241 107),(R (R Z5637 u26 26) u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3047 u124 124),(R Z6825 u24 24),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z936,(R (R Z4429 u26 26) u90 90),Z936,Z936⟩,⟨Z1656,Z5197,Z1656,Z1656⟩,⟨(R u113 Z2509 113),(R Z5753 u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3320,(R Z7221 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R Z7507 u24 24),Z141⟩,⟨(R u70 Z1131 70),(R Z4748 u124 124),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u45 Z1892 45),(R (R Z5351 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),Z6334,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z374 u6 6) u16 16) u24 24),Z3821,(R Z7637 u24 24),(R (R (R Z374 u6 6) u16 16) u24 24)⟩,⟨Z1361,Z4872,Z1361,Z1361⟩,⟨Z2093,Z5499,Z2093,Z2093⟩,⟨Z2875,(R Z6626 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u80 Z610 80),Z4192,(R Z7771 u94 94),(R u80 Z610 80)⟩,⟨Z1503,Z4995,Z1503,Z1503⟩,⟨(R u107 Z2277 107),(R Z5660 u124 124),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z6856,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z989,(R (R (R Z4459 u26 26) u90 90) u124 124),Z989,Z989⟩,⟨Z1731,(R Z5219 u124 124),Z1731,Z1731⟩,⟨(R u49 Z2525 49),Z5785,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3384,(R (R Z7289 u64 64) u74 74),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R (R Z7425 u24 24) u94 94),(R u1 Z18 1)⟩,⟨Z1024,(R Z4542 u124 124),Z1024,Z1024⟩,⟨(R u107 Z1815 107),Z5258,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),(R Z5828 u102 102),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z190,Z3674,Z7552,Z190⟩,⟨(R u87 Z1189 87),Z4794,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2018,(R Z5392 u102 102),Z2018,Z2018⟩,⟨(R u126 Z2778 126),Z6434,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u80 Z397 80),Z3863,(R Z7664 u24 24),(R u80 Z397 80)⟩,⟨Z1397,Z4926,Z1397,Z1397⟩,⟨(R (R Z2203 u74 74) u110 110),(R (R Z5603 u26 26) u90 90),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R u113 Z2921 113),(R Z6784 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4252,(R (R Z7793 u64 64) u94 94),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1585,(R Z5018 u124 124),Z1585,Z1585⟩,⟨(R u45 Z2334 45),(R Z5699 u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3237,Z7078,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R Z7454 u94 94),(R u1 Z37 1)⟩,⟨Z1040,(R Z4612 u124 124),Z1040,Z1040⟩,⟨Z1858,(R Z5277 u102 102),Z1858,Z1858⟩,⟨Z2645,(R Z5982 u24 24),Z2645,Z2645⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3719,(R Z7588 u94 94),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1232 87),(R (R Z4828 u26 26) u90 90),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2049,(R (R Z5434 u26 26) u90 90),Z2049,Z2049⟩,⟨Z2821,(R Z6480 u24 24),Z2821,Z2821⟩⟩,⟨⟨(R u43 Z519 43),Z3988,(R (R Z7686 u24 24) u64 64),(R u43 Z519 43)⟩,⟨Z1420,Z4945,Z1420,Z1420⟩,⟨(R u107 Z2228 107),(R (R Z5621 u26 26) u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3002 43),(R Z6806 u24 24),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z883,Z4346,(R Z7822 u64 64),Z883⟩,⟨(R u87 Z1615 87),Z5041,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u80 Z2480 80),(R Z5728 u102 102),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R u126 Z3293 126),(R Z7142 u94 94),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,(R Z7478 u64 64),(R u1 Z100 1)⟩,⟨Z1100,(R Z4698 u124 124),Z1100,Z1100⟩,⟨Z1879,(R (R Z5314 u26 26) u90 90),Z1879,Z1879⟩,⟨Z2677,(R Z6218 u74 74),Z2677,Z2677⟩⟩,⟨⟨(R u87 Z332 87),Z3769,(R Z7611 u64 64),(R u87 Z332 87)⟩,⟨(R Z1279 u26 26),Z4854,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2065,(R Z5461 u124 124),Z2065,Z2065⟩,⟨(R Z2861 u64 64),(R Z6587 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z567,Z4076,Z7741,Z567⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z4982 u26 26) u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2245 43),(R (R Z5642 u26 26) u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3074 u64 64),(R Z6839 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z960,(R (R Z4436 u26 26) u90 90),Z960,Z960⟩,⟨(R u80 Z1668 80),Z5201,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2513 113),(R Z5763 u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3324,(R (R Z7232 u24 24) u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z159,Z3620,(R Z7522 u94 94),Z159⟩,⟨(R u70 Z1140 70),(R (R Z4771 u26 26) u90 90),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 Z1931 109),Z5362,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R Z6356 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3827,(R Z7646 u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1369,(R Z4878 u102 102),Z1369,Z1369⟩,⟨(R Z2098 u102 102),Z5505,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2879,Z6658,Z2879,Z2879⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4202 u26 26) u90 90),(R Z7776 u94 94),(R u45 Z633 45)⟩,⟨(R (R Z1516 u77 77) u94 94),(R Z4999 u124 124),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u45 Z2303 45),Z5666,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 Z3150 109),(R Z6862 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z997,(R (R Z4467 u26 26) u90 90),Z997,Z997⟩,⟨Z1749,(R (R Z5238 u26 26) u90 90),Z1749,Z1749⟩,⟨(R u49 Z2530 49),(R Z5791 u102 102),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3393,(R Z7402 u94 94),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R Z7429 u24 24),(R u65 Z22 65)⟩,⟨Z1028,(R Z4560 u102 102),Z1028,Z1028⟩,⟨(R u107 Z1828 107),Z5262,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),(R Z5834 u102 102),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3682,(R Z7560 u64 64),(R u1 Z206 1)⟩,⟨(R u87 Z1193 87),(R (R Z4800 u26 26) u90 90),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2025,Z5398,Z2025,Z2025⟩,⟨Z2792,(R Z6454 u24 24),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R Z7669 u24 24),(R u1 Z408 1)⟩,⟨Z1401,Z4930,Z1401,Z1401⟩,⟨(R u43 Z2212 43),(R (R Z5608 u26 26) u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2937 113),Z6789,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4280,Z7797,(R u80 (R u78 Z817 78) 80)⟩,⟨(R u87 Z1600 87),Z5023,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5709 u102 102),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3242,Z7103,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3519,(R Z7458 u94 94),(R u1 Z44 1)⟩,⟨(R Z1064 u23 23),(R Z4630 u102 102),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1863,(R Z5287 u102 102),Z1863,Z1863⟩,⟨Z2650,Z6005,Z2650,Z2650⟩⟩,⟨⟨Z304,Z3739,(R Z7596 u64 64),Z304⟩,⟨(R u87 Z1236 87),(R (R Z4832 u26 26) u90 90),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2053,(R (R Z5438 u26 26) u90 90),Z2053,Z2053⟩,⟨(R u87 Z2828 87),Z6538,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4018 u102 102),(R Z7700 u94 94),(R u43 Z531 43)⟩,⟨Z1430,Z4951,Z1430,Z1430⟩,⟨(R u107 Z2233 107),(R (R (R Z5626 u26 26) u90 90) u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3011 43),Z6813,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4358 u124 124),Z7833,(R Z907 u26 26)⟩,⟨Z1621,Z5046,Z1621,Z1621⟩,⟨(R u49 Z2491 49),Z5737,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u126 Z3304 126),Z7152,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3598,Z7483,(R u65 Z117 65)⟩,⟨(R (R Z1116 u6 6) u24 24),Z4720,(R (R Z1116 u6 6) u24 24),(R (R Z1116 u6 6) u24 24)⟩,⟨Z1883,(R (R Z5342 u26 26) u90 90),Z1883,Z1883⟩,⟨Z2681,(R Z6304 u24 24),Z2681,Z2681⟩⟩,⟨⟨(R u87 Z342 87),Z3794,Z7619,(R u87 Z342 87)⟩,⟨Z1296,(R Z4860 u102 102),Z1296,Z1296⟩,⟨Z2069,Z5476,Z2069,Z2069⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6597 u64 64) u94 94),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4104,Z7754,(R Z588 u16 16)⟩,⟨Z1467,(R (R Z4986 u26 26) u90 90),Z1467,Z1467⟩,⟨(R u43 Z2249 43),(R (R (R Z5647 u26 26) u90 90) u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3078 u64 64),(R Z6848 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z4448 u26 26) u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1673 u94 94),(R (R Z5209 u26 26) u90 90),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2517 113),Z5769,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3328,(R (R Z7258 u74 74) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z164,Z3637,(R Z7532 u94 94),Z164⟩,⟨(R u87 Z1177 87),(R Z4776 u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1955,(R Z5370 u124 124),Z1955,Z1955⟩,⟨Z2746,Z6384,Z2746,Z2746⟩⟩,⟨⟨(R u70 Z382 70),Z3831,(R (R Z7651 u24 24) u64 64),(R u70 Z382 70)⟩,⟨Z1383,Z4884,Z1383,Z1383⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5590 u26 26) u90 90) u102 102),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2883,Z6674,Z2883,Z2883⟩⟩,⟨⟨Z724,Z4208,(R Z7780 u94 94),Z724⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5004 u102 102),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2309 45),Z5675,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 Z3189 126),Z6869,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z1004,Z4474,Z1004,Z1004⟩,⟨Z1771,(R (R Z5242 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u113 Z2550 113),Z5797,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3399,Z7406,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R (R Z7433 u24 24) u64 64),(R u65 Z26 65)⟩,⟨Z1032,Z4576,Z1032,Z1032⟩,⟨Z1841,Z5267,Z1841,Z1841⟩,⟨(R u113 Z2614 113),Z5853,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3688,(R Z7572 u24 24),(R u65 Z232 65)⟩,⟨(R u87 Z1197 87),(R Z4805 u102 102),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2032,(R Z5409 u124 124),Z2032,Z2032⟩,⟨(R Z2809 u23 23),(R Z6462 u24 24),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z3883,(R Z7675 u24 24),(R (R Z455 u74 74) u77 77)⟩,⟨Z1408,(R Z4934 u124 124),Z1408,Z1408⟩,⟨(R u43 Z2218 43),(R (R Z5612 u26 26) u90 90),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2960,(R Z6794 u24 24),Z2960,Z2960⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4312,Z7804,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1606 87),(R Z5029 u102 102),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5714 u124 124),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3250,(R Z7114 u24 24),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3525,Z7463,(R u65 Z65 65)⟩,⟨(R u87 Z1071 87),(R (R Z4640 u102 102) u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1869,(R Z5295 u124 124),Z1869,Z1869⟩,⟨Z2661,Z6012,Z2661,Z2661⟩⟩,⟨⟨Z315,Z3759,(R Z7600 u94 94),Z315⟩,⟨Z1242,(R (R Z4837 u26 26) u90 90),Z1242,Z1242⟩,⟨Z2057,Z5448,Z2057,Z2057⟩,⟨(R u87 Z2832 87),(R Z6568 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u107 Z548 107),Z4048,(R Z7733 u94 94),(R u107 Z548 107)⟩,⟨(R Z1437 u26 26),Z4960,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2237 107),(R (R (R Z5631 u26 26) u90 90) u102 102),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3041 107),(R (R Z6820 u24 24) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4425 u26 26) u90 90),(R Z7842 u64 64),(R Z931 u90 90)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5051 u124 124),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z5746,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3315 u124 124),(R Z7199 u74 74),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3603,(R Z7500 u64 64),(R u65 Z127 65)⟩,⟨(R u70 Z1124 70),(R (R Z4738 u26 26) u90 90),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1887,(R (R Z5346 u26 26) u90 90),Z1887,Z1887⟩,⟨(R u49 Z2694 49),Z6325,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3816,(R Z7626 u64 64),(R u87 Z346 87)⟩,⟨(R Z1304 u90 90),Z4867,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2082,Z5494,Z2082,Z2082⟩,⟨Z2869,Z6606,Z2869,Z2869⟩⟩,⟨⟨(R u80 Z597 80),Z4118,(R Z7765 u64 64),(R u80 Z597 80)⟩,⟨Z1472,Z4991,Z1472,Z1472⟩,⟨(R u107 Z2269 107),Z5654,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 Z3125 45),(R Z6852 u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z4455 u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5214 u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2521 113),Z5774,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3351,(R (R (R Z7264 u64 64) u74 74) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z182,Z3649,(R Z7536 u94 94),Z182⟩,⟨(R u87 Z1181 87),Z4783,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1966 u6 6),Z5375,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R Z2759 u62 62),Z6406,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z389,Z3847,(R (R Z7655 u24 24) u94 94),Z389⟩,⟨Z1388,Z4897,Z1388,Z1388⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5594 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2887,Z6742,Z2887,Z2887⟩⟩,⟨⟨(R Z749 u16 16),Z4220,(R Z7784 u94 94),(R Z749 u16 16)⟩,⟨Z1572,Z5008,Z1572,Z1572⟩,⟨(R u109 Z2319 109),(R Z5680 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z6873 u64 64),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1016,Z4494,Z1016,Z1016⟩,⟨(R Z1780 u102 102),Z5247,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2554 113),(R Z5804 u124 124),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3417,Z7413,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3436,Z7418,(R u1 Z8 1)⟩,⟨Z1021,Z4516,Z1021,Z1021⟩,⟨(R u43 Z1801 43),Z5253,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2575,(R Z5819 u102 102),Z2575,Z2575⟩⟩,⟨⟨Z187,Z3656,(R Z7545 u64 64),Z187⟩,⟨(R u87 Z1186 87),Z4790,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2006,(R Z5387 u124 124),Z2006,Z2006⟩,⟨(R u126 Z2771 126),Z6426,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u80 (R u70 Z394 70) 80),Z3860,(R Z7661 u24 24),(R u80 (R u70 Z394 70) 80)⟩,⟨Z1393,Z4922,Z1393,Z1393⟩,⟨Z2178,(R (R (R Z5600 u26 26) u90 90) u102 102),Z2178,Z2178⟩,⟨Z2892,Z6780,Z2892,Z2892⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4240,(R (R Z7790 u64 64) u94 94),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1579,Z5014,Z1579,Z1579⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z5692,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R Z3234 u64 64),Z7069,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,Z7449,(R u65 Z32 65)⟩,⟨Z1037,Z4603,Z1037,Z1037⟩,⟨Z1852,Z5273,Z1852,Z1852⟩,⟨Z2633,Z5972,Z2633,Z2633⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3712,Z7582,(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1229 87),Z4812,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2046,(R (R Z5431 u26 26) u90 90),Z2046,Z2046⟩,⟨Z2818,(R Z6474 u24 24),Z2818,Z2818⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3976,(R Z7682 u24 24),(R (R Z484 u14 14) u26 26)⟩,⟨Z1413,Z4942,Z1413,Z1413⟩,⟨(R u43 Z2225 43),(R (R Z5618 u26 26) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z2989 126),Z6801,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4322,(R Z7814 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1612 87),Z5036,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5724,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3262,(R Z7139 u94 94),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3555,Z7474,(R u1 Z89 1)⟩,⟨(R u87 Z1083 87),Z4680,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1876,(R Z5307 u124 124),Z1876,Z1876⟩,⟨Z2673,(R Z6134 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R Z326 u23 23),Z3764,Z7606,(R Z326 u23 23)⟩,⟨(R Z1275 u26 26),Z4849,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2062,Z5458,Z2062,Z2062⟩,⟨Z2843,(R Z6584 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4070 u26 26) u90 90),(R Z7738 u94 94),(R u107 Z558 107)⟩,⟨(R Z1460 u90 90),(R (R Z4979 u26 26) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2242,(R (R Z5638 u26 26) u90 90),Z2242,Z2242⟩,⟨Z3061,(R (R Z6828 u24 24) u64 64),Z3061,Z3061⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4430 u26 26) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u80 Z1657 80),Z5198,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2510 113),Z5757,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3321,(R Z7224 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z146,Z3617,(R Z7508 u24 24),Z146⟩,⟨(R u70 Z1133 70),Z4750,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u45 Z1898 45),Z5353,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2718 113),(R Z6346 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3823,(R (R Z7642 u24 24) u64 64),(R (R Z375 u6 6) u16 16)⟩,⟨Z1362,(R Z4873 u124 124),Z1362,Z1362⟩,⟨Z2094,(R Z5500 u124 124),Z2094,Z2094⟩,⟨Z2876,Z6630,Z2876,Z2876⟩⟩,⟨⟨Z611,Z4194,(R Z7772 u94 94),Z611⟩,⟨Z1510,Z4996,Z1510,Z1510⟩,⟨(R u45 Z2299 45),Z5662,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3143 109),Z6857,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z991,(R (R (R Z4460 u26 26) u90 90) u124 124),Z991,Z991⟩,⟨Z1742,(R (R Z5235 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u49 Z2526 49),(R Z5787 u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3385,Z7398,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R Z7426 u24 24),(R u65 Z19 65)⟩,⟨Z1025,(R Z4544 u124 124),Z1025,Z1025⟩,⟨(R u107 Z1818 107),Z5259,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2591 49),(R (R Z5829 u102 102) u124 124),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z191,Z3675,(R Z7556 u64 64),Z191⟩,⟨(R u87 Z1190 87),Z4795,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2020,(R Z5393 u102 102),Z2020,Z2020⟩,⟨(R Z2783 u102 102),Z6438,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z398,Z3864,(R (R Z7666 u24 24) u64 64),Z398⟩,⟨Z1398,Z4927,Z1398,Z1398⟩,⟨(R (R Z2204 u74 74) u110 110),(R (R Z5604 u26 26) u90 90),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R u113 Z2924 113),Z6785,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R (R Z4261 u26 26) u90 90),(R Z7794 u94 94),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1588,Z5020,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5701,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3238,(R Z7086 u94 94),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R Z7455 u94 94),(R u1 Z38 1)⟩,⟨Z1041,Z4620,Z1041,Z1041⟩,⟨Z1859,(R Z5282 u124 124),Z1859,Z1859⟩,⟨Z2646,(R Z5984 u24 24),Z2646,Z2646⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z3722,Z7589,(R (R u70 Z296 70) u102 102)⟩,⟨(R u87 Z1233 87),(R (R Z4829 u26 26) u90 90),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2050,(R (R (R Z5435 u26 26) u90 90) u102 102),Z2050,Z2050⟩,⟨(R u87 Z2822 87),(R (R Z6490 u24 24) u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z3998 u26 26) u90 90),(R Z7688 u94 94),(R u43 Z522 43)⟩,⟨Z1421,Z4946,Z1421,Z1421⟩,⟨(R u107 Z2229 107),(R (R (R Z5622 u26 26) u90 90) u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3005 43),(R Z6809 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z904 u26 26),Z4348,Z7823,(R Z904 u26 26)⟩,⟨(R u87 Z1616 87),Z5042,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u80 Z2481 80),(R (R Z5729 u102 102) u124 124),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u126 Z3294 126),(R (R Z7144 u64 64) u94 94),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,Z7479,(R u1 Z104 1)⟩,⟨Z1102,(R Z4700 u124 124),Z1102,Z1102⟩,⟨Z1880,Z5317,Z1880,Z1880⟩,⟨(R Z2678 u124 124),Z6296,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z333,Z3773,Z7612,Z333⟩,⟨Z1280,(R Z4856 u124 124),Z1280,Z1280⟩,⟨Z2066,Z5463,Z2066,Z2066⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6588 u94 94),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z579,Z4082,Z7742,Z579⟩,⟨(R Z1464 u124 124),(R (R (R Z4983 u26 26) u90 90) u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2246 43),(R (R Z5643 u26 26) u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3075 u64 64),Z6842,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z962 u23 23),(R (R (R Z4438 u26 26) u90 90) u102 102),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1669,Z5203,Z1669,Z1669⟩,⟨(R u113 Z2514 113),(R Z5764 u102 102),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3325,(R (R Z7234 u24 24) u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z160,Z3632,Z7525,Z160⟩,⟨(R Z1143 u94 94),Z4773,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1936 109),Z5363,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2731,(R Z6366 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z379 u6 6) u16 16) u24 24),Z3828,(R Z7647 u24 24),(R (R (R Z379 u6 6) u16 16) u24 24)⟩,⟨Z1371,(R Z4879 u102 102),Z1371,Z1371⟩,⟨(R Z2099 u102 102),(R (R Z5587 u26 26) u90 90),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2880,(R Z6669 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4203 u26 26) u90 90),(R Z7777 u94 94),(R u45 Z634 45)⟩,⟨(R (R Z1517 u77 77) u94 94),Z5001,(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u45 Z2306 45),Z5667,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3151 109),Z6863,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z998,(R (R Z4468 u26 26) u90 90),Z998,Z998⟩,⟨Z1754,(R (R (R Z5239 u26 26) u90 90) u102 102),Z1754,Z1754⟩,⟨(R u49 Z2531 49),(R Z5792 u102 102),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3394,Z7403,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R Z7430 u24 24),(R u65 Z23 65)⟩,⟨Z1029,Z4568,Z1029,Z1029⟩,⟨Z1833,Z5263,Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R (R Z5836 u102 102) u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3683,(R Z7568 u24 24),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1194 87),Z4801,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2026,(R Z5400 u124 124),Z2026,Z2026⟩,⟨Z2795,(R Z6456 u24 24),Z2795,Z2795⟩⟩,⟨⟨(R u1 Z414 1),Z3880,(R (R Z7672 u24 24) u64 64),(R u1 Z414 1)⟩,⟨Z1403,Z4931,Z1403,Z1403⟩,⟨(R u43 Z2213 43),(R (R (R Z5609 u26 26) u90 90) u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2942,Z6790,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4286,Z7798,(R u80 (R u78 Z818 78) 80)⟩,⟨Z1602,Z5024,Z1602,Z1602⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5710,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3244,(R Z7106 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,(R Z7459 u94 94),(R u1 Z45 1)⟩,⟨(R Z1065 u23 23),(R Z4632 u102 102),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1864,(R Z5288 u102 102),Z1864,Z1864⟩,⟨Z2651,Z6006,Z2651,Z2651⟩⟩,⟨⟨Z305,Z3741,(R Z7597 u94 94),Z305⟩,⟨(R u87 Z1237 87),(R (R Z4833 u26 26) u90 90),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2054,(R (R Z5439 u26 26) u90 90),Z2054,Z2054⟩,⟨(R u87 Z2829 87),Z6548,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z533,(R Z4020 u102 102),(R (R Z7704 u64 64) u94 94),Z533⟩,⟨Z1431,(R (R Z4953 u26 26) u90 90),Z1431,Z1431⟩,⟨(R u107 Z2234 107),(R (R (R Z5627 u26 26) u90 90) u102 102),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3016 43),Z6814,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z908 u26 26),(R Z4360 u124 124),(R Z7836 u64 64),(R Z908 u26 26)⟩,⟨Z1625,Z5047,Z1625,Z1625⟩,⟨(R u49 Z2495 49),Z5738,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u126 Z3305 126),Z7164,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3599,(R Z7485 u64 64),(R u65 Z118 65)⟩,⟨(R (R Z1118 u6 6) u24 24),(R Z4728 u124 124),(R (R Z1118 u6 6) u24 24),(R (R Z1118 u6 6) u24 24)⟩,⟨Z1884,(R (R Z5343 u26 26) u90 90),Z1884,Z1884⟩,⟨(R u49 Z2682 49),(R Z6313 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3795,Z7620,(R u87 Z343 87)⟩,⟨Z1299,Z4863,Z1299,Z1299⟩,⟨Z2072,(R Z5484 u102 102),Z2072,Z2072⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6598 u64 64) u94 94),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4110 u124 124),Z7757,(R Z590 u16 16)⟩,⟨Z1468,(R (R Z4987 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u43 Z2250 43),(R (R Z5649 u26 26) u90 90),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3105,(R Z6849 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z970,(R (R Z4450 u26 26) u90 90),Z970,Z970⟩,⟨Z1678,Z5210,Z1678,Z1678⟩,⟨(R u113 Z2518 113),Z5770,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3333,(R (R Z7260 u74 74) u94 94),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z165,Z3639,(R Z7533 u94 94),Z165⟩,⟨(R u87 Z1178 87),Z4779,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1960,Z5372,Z1960,Z1960⟩,⟨Z2750,(R Z6400 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u70 Z383 70),Z3832,(R (R Z7652 u24 24) u94 94),(R u70 Z383 70)⟩,⟨Z1384,Z4885,Z1384,Z1384⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5591 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2884,Z6694,Z2884,Z2884⟩⟩,⟨⟨(R Z746 u16 16),Z4212,(R (R Z7781 u64 64) u94 94),(R Z746 u16 16)⟩,⟨(R (R Z1541 u26 26) u62 62),Z5005,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u45 Z2310 45),Z5676,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 Z3195 126),Z6870,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z1005,Z4476,Z1005,Z1005⟩,⟨Z1772,(R (R Z5243 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u113 Z2551 113),Z5798,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3412,Z7408,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,(R Z7435 u94 94),(R u65 Z27 65)⟩,⟨Z1033,(R Z4578 u124 124),Z1033,Z1033⟩,⟨Z1843,Z5268,Z1843,Z1843⟩,⟨(R u113 Z2616 113),(R Z5854 u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3691,(R Z7573 u24 24),(R u65 Z233 65)⟩,⟨(R u87 Z1198 87),Z4806,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2035,Z5411,Z2035,Z2035⟩,⟨(R Z2810 u23 23),(R Z6464 u24 24),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z463,Z3884,(R (R Z7677 u24 24) u64 64),Z463⟩,⟨Z1409,Z4936,Z1409,Z1409⟩,⟨(R u43 Z2221 43),(R (R Z5613 u26 26) u90 90),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z2968 u26 26) u62 62),Z6796,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4317 u26 26) u90 90),Z7805,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1607 87),(R Z5031 u102 102),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2435,Z5716,Z2435,Z2435⟩,⟨Z3255,(R (R Z7117 u24 24) u64 64),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3528,Z7464,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u87 Z1072 87),(R Z4648 u102 102),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1870,(R Z5300 u124 124),Z1870,Z1870⟩,⟨Z2664,Z6014,Z2664,Z2664⟩⟩,⟨⟨(R Z321 u23 23),Z3760,(R Z7601 u94 94),(R Z321 u23 23)⟩,⟨Z1245,Z4838,Z1245,Z1245⟩,⟨Z2058,Z5449,Z2058,Z2058⟩,⟨(R u87 Z2833 87),(R Z6574 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 Z551 107),Z4056,(R Z7734 u94 94),(R u107 Z551 107)⟩,⟨Z1444,Z4961,Z1444,Z1444⟩,⟨(R u107 Z2238 107),(R (R Z5633 u26 26) u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3042 107),(R Z6822 u24 24),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z932,(R (R Z4426 u26 26) u90 90),(R Z7847 u64 64),Z932⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5053,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),(R Z5747 u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,(R (R Z7206 u74 74) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R Z7502 u24 24),(R u65 Z128 65)⟩,⟨Z1125,Z4739,Z1125,Z1125⟩,⟨Z1888,(R (R Z5347 u26 26) u90 90),Z1888,Z1888⟩,⟨(R u113 Z2708 113),Z6326,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z348,Z3817,Z7627,Z348⟩,⟨(R Z1305 u90 90),(R Z4868 u102 102),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2083,Z5495,Z2083,Z2083⟩,⟨Z2870,Z6610,Z2870,Z2870⟩⟩,⟨⟨Z599,Z4119,(R Z7767 u64 64),Z599⟩,⟨Z1473,Z4992,Z1473,Z1473⟩,⟨(R u107 Z2270 107),(R Z5655 u102 102),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z6853 u94 94),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z4456 u26 26) u90 90),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5216,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,(R Z5780 u124 124),Z2522,Z2522⟩,⟨Z3352,(R Z7266 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z183,Z3651,(R Z7537 u94 94),Z183⟩,⟨(R u87 Z1182 87),(R (R Z4786 u26 26) u90 90),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z1967 u6 6),Z5377,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2760 u62 62),Z6410,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u80 (R u70 Z390 70) 80),Z3848,(R (R Z7656 u24 24) u94 94),(R u80 (R u70 Z390 70) 80)⟩,⟨Z1389,(R Z4898 u124 124),Z1389,Z1389⟩,⟨Z2155,(R (R (R Z5595 u26 26) u90 90) u124 124),Z2155,Z2155⟩,⟨Z2888,(R Z6747 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u80 Z755 80),(R Z4222 u102 102),(R (R Z7786 u64 64) u94 94),(R u80 Z755 80)⟩,⟨Z1573,(R Z5009 u124 124),Z1573,Z1573⟩,⟨(R u109 Z2320 109),(R Z5682 u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),Z6874,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1017,Z4496,Z1017,Z1017⟩,⟨Z1781,Z5248,Z1781,Z1781⟩,⟨(R u113 Z2555 113),Z5807,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3418,(R Z7414 u94 94),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3437,(R Z7422 u64 64),(R u1 Z9 1)⟩,⟨Z1022,Z4532,Z1022,Z1022⟩,⟨(R u43 Z1802 43),(R Z5255 u124 124),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2576 49),(R (R Z5820 u102 102) u124 124),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z188,Z3671,Z7546,Z188⟩,⟨(R u87 Z1187 87),(R Z4791 u102 102),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2008,Z5389,Z2008,Z2008⟩,⟨Z2773,Z6428,Z2773,Z2773⟩⟩,⟨⟨(R u70 Z395 70),Z3861,(R Z7662 u24 24),(R u70 Z395 70)⟩,⟨Z1394,(R (R Z4924 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2195,(R (R Z5601 u26 26) u90 90),Z2195,Z2195⟩,⟨(R u49 Z2898 49),(R Z6781 u24 24),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z4242 u124 124),(R Z7791 u94 94),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1582,Z5015,Z1582,Z1582⟩,⟨(R u45 Z2330 45),Z5693,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3235 u64 64),(R Z7073 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,(R Z7452 u64 64),(R u65 Z34 65)⟩,⟨Z1038,Z4604,Z1038,Z1038⟩,⟨Z1853,(R Z5274 u124 124),Z1853,Z1853⟩,⟨Z2639,Z5976,Z2639,Z2639⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3716,Z7583,(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1230 87),(R (R Z4826 u26 26) u90 90),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2047,(R (R Z5432 u26 26) u90 90),Z2047,Z2047⟩,⟨Z2819,(R Z6476 u24 24),Z2819,Z2819⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3982,(R Z7683 u24 24),(R (R Z485 u14 14) u26 26)⟩,⟨Z1418,Z4943,Z1418,Z1418⟩,⟨(R u107 Z2226 107),(R (R Z5619 u26 26) u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2996 u90 90) u124 124),Z6803,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4324,(R Z7816 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1613 87),Z5037,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5726 u102 102),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3263,(R Z7140 u94 94),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3557,Z7475,(R u1 Z91 1)⟩,⟨Z1093,Z4692,Z1093,Z1093⟩,⟨Z1877,Z5309,Z1877,Z1877⟩,⟨(R Z2675 u124 124),(R Z6182 u74 74),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u87 Z329 87),Z3765,Z7607,(R u87 Z329 87)⟩,⟨(R Z1276 u26 26),Z4850,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2063,Z5459,Z2063,Z2063⟩,⟨Z2846,(R Z6585 u94 94),Z2846,Z2846⟩⟩,⟨⟨Z559,(R (R Z4072 u26 26) u90 90),(R Z7739 u94 94),Z559⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z4980 u26 26) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2243 43),(R (R Z5639 u26 26) u90 90),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3067,(R Z6830 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4431 u26 26) u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u80 Z1659 80),Z5199,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2511 113),(R Z5758 u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3322,(R (R Z7226 u64 64) u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z152,Z3618,(R (R Z7511 u24 24) u64 64),Z152⟩,⟨Z1134,Z4768,Z1134,Z1134⟩,⟨(R u45 Z1904 45),Z5358,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2719 113),(R Z6348 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),Z3825,(R (R Z7643 u24 24) u94 94),(R (R Z376 u6 6) u24 24)⟩,⟨Z1365,(R Z4876 u102 102),Z1365,Z1365⟩,⟨(R Z2096 u102 102),Z5502,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2877,Z6638,Z2877,Z2877⟩⟩,⟨⟨(R Z615 u74 74),Z4196,(R Z7773 u94 94),(R Z615 u74 74)⟩,⟨(R (R Z1513 u77 77) u94 94),Z4997,(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u45 Z2300 45),(R Z5664 u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3145 109),Z6858,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z992,(R (R Z4465 u26 26) u90 90),Z992,Z992⟩,⟨Z1744,(R (R Z5236 u26 26) u90 90),Z1744,Z1744⟩,⟨(R u49 Z2528 49),(R Z5789 u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3388,(R Z7399 u24 24),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R Z7427 u24 24),(R u65 Z20 65)⟩,⟨Z1026,Z4552,Z1026,Z1026⟩,⟨(R u107 Z1819 107),(R Z5260 u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),(R Z5831 u102 102),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z192,Z3677,Z7557,Z192⟩,⟨(R u87 Z1191 87),(R Z4796 u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2021,(R (R Z5394 u102 102) u124 124),Z2021,Z2021⟩,⟨Z2787,Z6442,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z399 80),Z3866,(R Z7667 u24 24),(R u80 Z399 80)⟩,⟨Z1399,Z4928,Z1399,Z1399⟩,⟨(R (R Z2206 u74 74) u110 110),(R (R (R Z5605 u26 26) u90 90) u124 124),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨(R u113 Z2928 113),Z6787,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4268,(R (R Z7795 u64 64) u94 94),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1591,(R Z5021 u102 102),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5704,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3239,(R Z7095 u24 24),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3512,(R Z7456 u94 94),(R u1 Z39 1)⟩,⟨Z1042,(R Z4626 u102 102),Z1042,Z1042⟩,⟨Z1861,Z5284,Z1861,Z1861⟩,⟨Z2647,(R Z5994 u94 94),Z2647,Z2647⟩⟩,⟨⟨Z300,Z3733,Z7591,Z300⟩,⟨(R u87 Z1234 87),(R (R (R Z4830 u26 26) u90 90) u102 102),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2051,(R (R Z5436 u26 26) u90 90),Z2051,Z2051⟩,⟨(R u87 Z2823 87),(R (R Z6492 u24 24) u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4000 u26 26) u90 90),Z7689,(R u43 Z525 43)⟩,⟨Z1422,Z4947,Z1422,Z1422⟩,⟨(R u107 Z2230 107),(R (R Z5624 u26 26) u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3007 43),Z6811,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z905 u26 26),Z4350,(R Z7826 u64 64),(R Z905 u26 26)⟩,⟨Z1617,Z5043,Z1617,Z1617⟩,⟨(R Z2482 u110 110),(R Z5731 u102 102),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3298,Z7146,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,Z7480,(R u65 Z115 65)⟩,⟨Z1104,Z4708,Z1104,Z1104⟩,⟨Z1881,(R (R Z5340 u26 26) u90 90),Z1881,Z1881⟩,⟨(R Z2679 u124 124),Z6298,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u87 Z336 87),Z3774,Z7613,(R u87 Z336 87)⟩,⟨Z1292,Z4858,Z1292,Z1292⟩,⟨Z2067,(R Z5473 u102 102),Z2067,Z2067⟩,⟨(R Z2863 u24 24),(R Z6590 u94 94),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4090 u102 102),Z7744,(R Z586 u16 16)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z4984 u26 26) u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2247 43),(R (R (R Z5644 u26 26) u90 90) u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3076,Z6843,Z3076,Z3076⟩⟩,⟨⟨(R u87 Z967 87),(R (R (R Z4440 u26 26) u90 90) u102 102),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u80 Z1670 80),(R Z5205 u124 124),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u113 Z2515 113),(R (R Z5765 u102 102) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3326,(R (R (R Z7237 u24 24) u64 64) u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z161,Z3633,Z7526,Z161⟩,⟨(R u87 Z1175 87),Z4774,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1939 u102 102),(R Z5365 u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2734,(R Z6368 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u70 Z380 70),Z3829,(R Z7648 u24 24),(R u70 Z380 70)⟩,⟨Z1381,(R (R Z4880 u102 102) u124 124),Z1381,Z1381⟩,⟨Z2100,(R (R Z5588 u26 26) u90 90),Z2100,Z2100⟩,⟨Z2881,(R Z6670 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u45 Z637 45),(R (R Z4204 u26 26) u90 90),(R Z7778 u94 94),(R u45 Z637 45)⟩,⟨(R Z1518 u77 77),Z5002,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u45 Z2307 45),(R Z5669 u124 124),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u126 Z3185 126),Z6865,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z999,Z4470,Z999,Z999⟩,⟨Z1755,(R (R Z5240 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R (R Z5793 u102 102) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3395,Z7404,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R Z7431 u24 24),(R u65 Z24 65)⟩,⟨Z1030,Z4570,Z1030,Z1030⟩,⟨Z1837,Z5264,Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z5838,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3684,(R (R Z7569 u24 24) u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1195 87),Z4802,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2028,Z5402,Z2028,Z2028⟩,⟨Z2801,(R (R Z6458 u24 24) u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u1 Z420 1),Z3881,(R Z7673 u24 24),(R u1 Z420 1)⟩,⟨Z1404,Z4932,Z1404,Z1404⟩,⟨(R u43 Z2214 43),(R (R Z5610 u26 26) u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2946,(R Z6792 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4296,(R Z7802 u64 64),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u87 Z1603 87),(R Z5026 u124 124),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5712,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3246,(R Z7108 u24 24),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3522,(R (R Z7460 u64 64) u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1068 u23 23),(R Z4636 u102 102),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1866,(R (R Z5289 u102 102) u124 124),Z1866,Z1866⟩,⟨Z2652,Z6007,Z2652,Z2652⟩⟩,⟨⟨Z307,Z3756,(R Z7598 u94 94),Z307⟩,⟨Z1238,(R (R Z4834 u26 26) u90 90),Z1238,Z1238⟩,⟨Z2055,(R (R (R Z5440 u26 26) u90 90) u124 124),Z2055,Z2055⟩,⟨Z2830,Z6554,Z2830,Z2830⟩⟩,⟨⟨(R u107 Z542 107),Z4036,(R Z7711 u64 64),(R u107 Z542 107)⟩,⟨Z1432,Z4954,Z1432,Z1432⟩,⟨(R u107 Z2235 107),(R (R (R Z5628 u26 26) u90 90) u102 102),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3018 43),(R Z6817 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z922,(R (R Z4422 u26 26) u90 90),(R Z7839 u64 64),Z922⟩,⟨Z1626,(R Z5048 u124 124),Z1626,Z1626⟩,⟨(R u49 Z2496 49),(R Z5740 u124 124),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u126 Z3306 126),(R (R Z7193 u74 74) u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3601,(R Z7492 u94 94),(R u65 Z125 65)⟩,⟨(R (R Z1119 u6 6) u24 24),Z4734,(R (R Z1119 u6 6) u24 24),(R (R Z1119 u6 6) u24 24)⟩,⟨Z1885,(R (R (R Z5344 u26 26) u90 90) u102 102),Z1885,Z1885⟩,⟨(R u49 Z2687 49),(R Z6314 u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z344,Z3800,(R Z7622 u64 64),Z344⟩,⟨(R Z1301 u90 90),Z4864,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2080,(R (R Z5485 u102 102) u124 124),Z2080,Z2080⟩,⟨Z2867,(R (R Z6599 u64 64) u94 94),Z2867,Z2867⟩⟩,⟨⟨(R Z591 u16 16),(R Z4112 u124 124),(R Z7758 u64 64),(R Z591 u16 16)⟩,⟨Z1469,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1469,Z1469⟩,⟨(R u43 Z2251 43),(R (R (R Z5651 u26 26) u90 90) u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3117 45),(R Z6850 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z971,(R (R Z4452 u26 26) u90 90),Z971,Z971⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5211,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),(R Z5771 u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3337,(R (R Z7261 u74 74) u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z176,Z3641,(R Z7534 u94 94),Z176⟩,⟨(R u87 Z1179 87),Z4780,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1964,Z5373,Z1964,Z1964⟩,⟨(R Z2756 u62 62),(R Z6402 u24 24),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u80 Z384 80),Z3842,(R (R Z7653 u24 24) u94 94),(R u80 Z384 80)⟩,⟨Z1385,Z4894,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5592 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2885,Z6735,Z2885,Z2885⟩⟩,⟨⟨(R Z747 u16 16),Z4214,(R Z7782 u94 94),(R Z747 u16 16)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),Z5006,(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u45 Z2311 45),(R Z5677 u124 124),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 (R Z3205 u110 110) 126),Z6871,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z1009,(R Z4482 u102 102),Z1009,Z1009⟩,⟨(R Z1778 u102 102),(R (R (R Z5244 u26 26) u90 90) u124 124),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2552 113),(R Z5799 u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3413,(R Z7410 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,(R Z7444 u94 94),(R u65 Z28 65)⟩,⟨Z1034,Z4588,Z1034,Z1034⟩,⟨Z1849,(R Z5269 u102 102),Z1849,Z1849⟩,⟨(R u113 Z2617 113),Z5865,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3707,(R Z7574 u24 24),(R u65 Z239 65)⟩,⟨(R u87 Z1199 87),Z4807,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2038,(R Z5412 u124 124),Z2038,Z2038⟩,⟨(R Z2813 u23 23),(R Z6469 u24 24),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z474,Z3885,(R Z7678 u24 24),Z474⟩,⟨Z1410,(R (R Z4939 u26 26) u90 90),Z1410,Z1410⟩,⟨(R u43 Z2222 43),(R (R (R Z5614 u26 26) u90 90) u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z6797 u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4318 u26 26) u90 90),(R Z7807 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1609 87),(R Z5032 u102 102),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R Z2456 u64 64),(R Z5717 u102 102),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3258,Z7131,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3530,(R Z7467 u64 64),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1076,Z4656,Z1076,Z1076⟩,⟨Z1873,Z5303,Z1873,Z1873⟩,⟨Z2666,(R Z6026 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R Z323 u23 23),Z3761,(R Z7602 u94 94),(R Z323 u23 23)⟩,⟨Z1246,Z4840,Z1246,Z1246⟩,⟨Z2059,Z5450,Z2059,Z2059⟩,⟨Z2834,(R Z6578 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u107 Z554 107),Z4060,(R Z7735 u94 94),(R u107 Z554 107)⟩,⟨Z1445,Z4962,Z1445,Z1445⟩,⟨(R u107 Z2239 107),(R (R Z5634 u26 26) u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3044 107),(R Z6823 u24 24),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4427 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5055 u124 124),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z5749,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,(R (R Z7215 u24 24) u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R (R Z7503 u24 24) u94 94),(R u65 Z130 65)⟩,⟨(R u70 Z1127 70),(R Z4743 u102 102),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1889,(R (R Z5348 u26 26) u90 90),Z1889,Z1889⟩,⟨(R u113 Z2712 113),Z6328,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z353,Z3818,(R Z7629 u64 64),Z353⟩,⟨Z1306,Z4869,Z1306,Z1306⟩,⟨Z2085,(R Z5496 u124 124),Z2085,Z2085⟩,⟨Z2873,Z6614,Z2873,Z2873⟩⟩,⟨⟨(R u80 Z608 80),Z4120,(R Z7769 u94 94),(R u80 Z608 80)⟩,⟨Z1475,Z4993,Z1475,Z1475⟩,⟨(R u107 Z2272 107),Z5658,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z6854 u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z982,(R (R (R Z4457 u26 26) u90 90) u124 124),Z982,Z982⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5217,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),Z5782,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3357,(R Z7272 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z184,Z3652,(R (R Z7538 u64 64) u94 94),Z184⟩,⟨(R u87 Z1183 87),Z4787,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R Z1968 u6 6),(R Z5379 u124 124),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u126 Z2762 126),(R Z6414 u94 94),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u70 Z391 70),Z3854,(R (R Z7657 u24 24) u94 94),(R u70 Z391 70)⟩,⟨Z1390,Z4900,Z1390,Z1390⟩,⟨Z2175,(R (R Z5597 u26 26) u90 90),Z2175,Z2175⟩,⟨Z2889,(R (R Z6755 u74 74) u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u80 Z756 80),(R Z4224 u102 102),(R Z7787 u94 94),(R u80 Z756 80)⟩,⟨Z1575,Z5011,Z1575,Z1575⟩,⟨(R u109 Z2322 109),(R (R Z5684 u102 102) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z6875,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1018,(R Z4504 u124 124),Z1018,Z1018⟩,⟨(R Z1782 u102 102),(R Z5250 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2556 113),Z5813,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3427,Z7415,Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37707 ok37707)
