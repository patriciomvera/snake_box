import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s25879 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 13086752784) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350157) (lf 9371846801737359360040) (lf 33538393350157) (lf 33538393350157)) (node (lf 123159128408264) (lf 738678308946083848) (lf 123159128408264) (lf 123159128408264)) (node (lf 16175177961) (lf 134156257230956) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624254603) (lf 136352529055808) (lf 13624254603) (lf 13624254603)) (node (lf 62125695639569) (lf 1117002670965456968) (lf 62125695639569) (lf 62125695639569)) (node (lf 761883) (lf 8707691942095406694412) (lf 761883) (lf 761883)) (lf 1121531563521933528)) (node (node (lf 12282224791) (lf 109963377180688) (lf 12282224791) (lf 12282224791)) (node (lf 16845889707) (lf 7822338331533634011208) (lf 16845889707) (lf 16845889707)) (node (lf 8929278100447367282850) (lf 747687708834709540) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375385)) (node (node (lf 819747502366670982) (lf 1008906382693105694) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1646665) (lf 950356287794053132) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 130852890460196) (lf 15906726091) (lf 15906726091)) (lf 3490133))) (node (node (node (lf 2483101701) (lf 954870333990141982) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 1135007173199233068) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704470204565) (lf 8781505937789120135176) (lf 134704470204565) (lf 134704470204565)) (lf 68727597867109)) (node (node (lf 112159649513604) (lf 1008919579315667022) (lf 112159649513604) (lf 112159649513604)) (node (lf 7852154917) (lf 1135023666544738388) (lf 7852154917) (lf 7852154917)) (node (lf 6510321749) (lf 765699907113009166) (lf 6510321749) (lf 6510321749)) (lf 2056435)) (node (node (lf 1269907) (lf 138546787123216) (lf 1269907) (lf 1269907)) (node (lf 1024061) (lf 9150512914241415659596) (lf 1024061) (lf 1024061)) (node (lf 15906676901) (lf 1044928582776586282) (lf 15906676901) (lf 15906676901)) (lf 3490079)) (node (node (lf 31338833158153) (lf 9371846796239801221150) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302214667) (lf 1826964) (lf 5302214667) (lf 5302214667)) (node (lf 139104127639757) (lf 8707655929791062081578) (lf 139104127639757) (lf 139104127639757)) (lf 3260771))) (node (node (node (lf 2617319431) (lf 12215148608) (lf 2617319431) (lf 2617319431)) (node (lf 3288686631) (lf 9371846803936382615596) (lf 3288686631) (lf 3288686631)) (node (lf 1777875) (lf 747685508469276684) (lf 1777875) (lf 1777875)) (lf 1135043461982863588)) (node (node (lf 927828394254614662) (lf 1144050653250650147) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9076653869361651925158) (lf 1080973869248479296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232471756) (lf 101165808386104) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 1139548160517701820)) (node (node (lf 105014031999119) (lf 1135023662652096528) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806208975238779568176) (lf 9372026966613175435342) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577781927) (lf 12349341752) (lf 16577781927) (lf 16577781927)) (lf 3375425)) (node (node (lf 128104984289445) (lf 9372026940224896368670) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906480325) (lf 1004403883113906214) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007367613317292) (lf 103365904662576) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3539313))) (node (node (node (lf 4899086345) (lf 138551552819324) (lf 4899086345) (lf 4899086345)) (node (lf 11142328842870677880846) (lf 9372026947921477763116) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 8120901717) (lf 7231871351402665394188) (lf 8120901717) (lf 8120901717)) (lf 17114783975)) (node (node (lf 7748434236364146507923) (lf 100066832744464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416630952) (lf 1144027563506122816) (lf 12416630952) (lf 12416630952)) (node (lf 1013431976714764448) (lf 11812372528) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227907)) (node (node (lf 1368227) (lf 9371702681051725103134) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 9298276037806919712880) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835899593) (lf 6936741473815424745508) (lf 136904835899593) (lf 136904835899593)) (lf 3539273)) (node (node (lf 15772000427) (lf 918834390816620584) (lf 15772000427) (lf 15772000427)) (node (lf 13893165199) (lf 15973736558) (lf 13893165199) (lf 13893165199)) (node (lf 1144046262788374734) (lf 129754720993336) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 123151745310736) (lf 1335429) (lf 1335429)) (node (lf 59927477723173) (lf 9298113868637915480104) (lf 59927477723173) (lf 59927477723173)) (node (lf 679955) (lf 10738532360) (lf 679955) (lf 679955)) (lf 1990771)) (node (node (lf 13624500363) (lf 139651063988288) (lf 13624500363) (lf 13624500363)) (node (lf 16107577516) (lf 1080976072969683020) (lf 16107577516) (lf 16107577516)) (node (lf 1007643) (lf 8707709956493916209164) (lf 1007643) (lf 1007643)) (lf 1121531562716496056)) (node (node (lf 153935386165256) (lf 123157516910608) (lf 153935386165256) (lf 153935386165256)) (node (lf 1126004373065187482) (lf 9298086864632337252424) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 7047258149) (lf 11007164452) (lf 7047258149) (lf 7047258149)) (lf 3490073)) (node (node (lf 1035927981061849222) (lf 1144014371514466334) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12101532535098123534404) (lf 14966423564) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040943787) (lf 96768163708966) (lf 16040943787) (lf 16040943787)) (lf 3359067))) (node (node (node (lf 4630814725) (lf 1134996726899245086) (lf 4630814725) (lf 4630814725)) (node (lf 130304812916909) (lf 927836086473326636) (lf 130304812916909) (lf 130304812916909)) (node (lf 9002984002601856041108) (lf 130851011411976) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727329300565)) (node (node (lf 112161729912964) (lf 1008922877850550356) (lf 112161729912964) (lf 112161729912964)) (node (lf 1387141674337452068) (lf 1135030263614505056) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 6241820749) (lf 91268994875406) (lf 6241820749) (lf 6241820749)) (lf 14020088513050675347548)) (node (node (lf 156136825651226) (lf 1117002666804314128) (lf 156136825651226) (lf 156136825651226)) (node (lf 1564735) (lf 9298113888429124780108) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 801737501433020464) (lf 1892455) (lf 1892455)) (lf 3227941)) (node (node (lf 57728186064937) (lf 9371864810638310735902) (lf 57728186064937) (lf 57728186064937)) (node (lf 8634004080183119200394) (lf 134155385176180) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057823917) (lf 101166478721066) (lf 132507057823917) (lf 132507057823917)) (lf 3211625))) (node (node (node (lf 13355786375) (lf 112163273752652) (lf 13355786375) (lf 13355786375)) (node (lf 4228259879) (lf 9298077842039919706156) (lf 4228259879) (lf 4228259879)) (node (lf 1728711) (lf 846764700271607820) (lf 1728711) (lf 1728711)) (lf 1135043461982748884)) (node (node (lf 26939175837705) (lf 774706000279355408) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653868811560468630) (lf 927853678659469376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778271) (lf 129753110708332) (lf 778271) (lf 778271)) (lf 14093884496544902529118)) (node (node (lf 8191210140077751713934) (lf 1135030259721961488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047669808) (lf 9150593983432754987092) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 66528037642281) (lf 13154648132) (lf 66528037642281) (lf 66528037642281)) (lf 3506497)) (node (node (lf 101716705222793) (lf 819749701456068648) (lf 101716705222793) (lf 101716705222793)) (node (lf 130306960629957) (lf 950362887279837232) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211023) (lf 129754184122416) (lf 7584211023) (lf 7584211023)) (lf 3408249))) (node (node (node (lf 110512261111943) (lf 109962102112320) (lf 110512261111943) (lf 110512261111943)) (node (lf 7583703085) (lf 109963377180736) (lf 7583703085) (lf 7583703085)) (node (lf 794713) (lf 6936741460621285212172) (lf 794713) (lf 794713)) (lf 2039929)) (node (node (lf 116558232961156) (lf 1134999473395925008) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644513960) (lf 1135023662652096576) (lf 16644513960) (lf 16644513960)) (node (lf 1925349) (lf 846777894948012088) (lf 1925349) (lf 1925349)) (lf 3514795)) (node (node (lf 3020234789) (lf 7527046288075924013086) (lf 3020234789) (lf 3020234789)) (node (lf 7822338331541218279556) (lf 1004392885984198664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132506789159081) (lf 6936768495413189017636) (lf 132506789159081) (lf 132506789159081)) (lf 3457357)) (node (node (lf 33538393350187) (lf 1144014372185554984) (lf 33538393350187) (lf 33538393350187)) (node (lf 131405532684431) (lf 6789032397843495747592) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 8707746011679214305340) (lf 62129856946281) (lf 62129856946281)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 139648916504592) (lf 1597575) (lf 1597575)) (node (lf 103915728511147) (lf 100067101376556) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728659) (lf 8781415865796572561416) (lf 1728659) (lf 1728659)) (lf 16443662515)) (node (node (lf 1140957189) (lf 1144024267454660680) (lf 1140957189) (lf 1140957189)) (node (lf 12282388627) (lf 954876382914707534) (lf 12282388627) (lf 12282388627)) (node (lf 1810587) (lf 127552744914956) (lf 1810587) (lf 1810587)) (lf 8389615723)) (node (node (lf 153937533927432) (lf 139650191573008) (lf 153937533927432) (lf 153937533927432)) (node (lf 1548349) (lf 9371900862525073948744) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 828753601639153702) (lf 7852564549) (lf 7852564549)) (lf 3440925)) (node (node (lf 22542605918217) (lf 954849988058808350) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532535098123517960) (lf 116010423320626) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 68727060930637) (lf 9002839861568947552294) (lf 68727060930637) (lf 68727060930637)) (lf 3408225))) (node (node (node (lf 13221568645) (lf 107213658521640) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 1116987273641459756) (lf 130303739076749) (lf 130303739076749)) (node (lf 729111) (lf 87970863480844) (lf 729111) (lf 729111)) (lf 139104933028083)) (node (node (lf 43432789811215) (lf 1117009263874179139) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015777091763) (lf 1144046258962284656) (lf 105015777091763) (lf 105015777091763)) (node (lf 761933) (lf 103363622961166) (lf 761933) (lf 761933)) (lf 139105067180221)) (node (node (lf 10551960965571011592206) (lf 1117004865827602448) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 9298239989218691383372) (lf 8523341855) (lf 8523341855)) (node (lf 7449927719) (lf 1062946279820984368) (lf 7449927719) (lf 7449927719)) (lf 3211559)) (node (node (lf 92919941079177) (lf 9298113863140357341214) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249124504285601153092) (lf 1004393987374891044) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104127590605) (lf 107763548586026) (lf 139104127590605) (lf 139104127590605)) (lf 3244397))) (node (node (node (lf 11208417415) (lf 116561320263764) (lf 11208417415) (lf 11208417415)) (node (lf 7449600049) (lf 8855392013067104190508) (lf 7449600049) (lf 7449600049)) (node (lf 2023647) (lf 10738565132) (lf 2023647) (lf 2023647)) (lf 8523800679)) (node (node (lf 1225005488064806920) (lf 927828389891653648) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 8120705081) (lf 1117004865827602496) (lf 8120705081) (lf 8120705081)) (node (lf 1826975) (lf 846766899831734308) (lf 1826975) (lf 1826975)) (lf 115457101795695841518534718)) (node (node (lf 15033704606) (lf 1144046255204073488) (lf 15033704606) (lf 15033704606)) (node (lf 1614019) (lf 9372026969911710318676) (lf 1614019) (lf 1614019)) (node (lf 108807456308923179341512744) (lf 1099008062188847212) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195205)) (node (node (lf 6789194545579406164104) (lf 7822194198753371848744) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12322920488879339946054) (lf 14966734898) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 140203907735787) (lf 104465550524466) (lf 140203907735787) (lf 140203907735787)) (lf 3506553))) (node (node (node (lf 900812293645844612) (lf 112155286855744) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362477585) (lf 123157516910656) (lf 4362477585) (lf 4362477585)) (node (lf 15101272277) (lf 6789194529629104635916) (lf 15101272277) (lf 15101272277)) (lf 13872496543863466033208)) (node (node (lf 188435) (lf 900814488306286608) (lf 188435) (lf 188435)) (node (lf 16845889725) (lf 1135030259721961536) (lf 16845889725) (lf 16845889725)) (node (lf 1925351) (lf 12349243448) (lf 1925351) (lf 1925351)) (lf 3375377)) (node (node (lf 1026915284316102818) (lf 9150359766565317345310) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1630279) (lf 1004403881100640264) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 97867541135396) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440975)) (node (node (lf 24741897609229) (lf 954855485616947240) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174932173) (lf 720654014831771656) (lf 16174932173) (lf 16174932173)) (node (lf 1657386792662171752) (lf 130854501072956) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3506559)))) (node (node (node (node (lf 1597587) (lf 107212987432990) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 954863188104085548) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308438262711230546) (lf 8781442887394336833544) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 2007157)) (node (node (lf 5167489029) (lf 954875284275494988) (lf 5167489029) (lf 5167489029)) (node (lf 3825623077) (lf 1144027567264612430) (lf 3825623077) (lf 3825623077)) (node (lf 1728667) (lf 87970863497230) (lf 1728667) (lf 1728667)) (lf 2072827)) (node (node (lf 221195) (lf 116553870213136) (lf 221195) (lf 221195)) (node (lf 4362575917) (lf 9298276015816687157320) (lf 4362575917) (lf 4362575917)) (node (lf 15638241477) (lf 792727003643379754) (lf 15638241477) (lf 15638241477)) (lf 3359007)) (node (node (lf 57727112241161) (lf 1134993975837982750) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638012101) (lf 129757338566764) (lf 15638012101) (lf 15638012101)) (node (lf 110016824881924623630630988) (lf 129753513033766) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 107213926957100) (lf 11074183301) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 8265042159511796252716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 974919) (lf 882786900220870668) (lf 974919) (lf 974919)) (lf 139104933028053)) (node (node (lf 927828394254614662) (lf 1144037463741677664) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101717107859607) (lf 918844280247222336) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980386013) (lf 91270203736102) (lf 16980386013) (lf 16980386013)) (lf 139104127525053)) (node (node (lf 105014166282395) (lf 1144027563506122768) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200551833759) (lf 9150539936938691559502) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638257831) (lf 11946688562) (lf 15638257831) (lf 15638257831)) (lf 3424565)) (node (node (lf 101716168335497) (lf 9298167906335885885470) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906480331) (lf 950362886474530852) (lf 15906480331) (lf 15906480331)) (node (lf 9298240007368016167116) (lf 97868346441776) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3441009))) (node (node (node (lf 2751537159) (lf 131953610063939) (lf 2751537159) (lf 2751537159)) (node (lf 7449436199) (lf 9150593961442522431532) (lf 7449436199) (lf 7449436199)) (node (lf 9076798002143725928598) (lf 6936714439023520940044) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16712130791)) (node (node (lf 10134659219) (lf 1116979577059786768) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023593) (lf 1008919572671742016) (lf 66524816023593) (lf 66524816023593)) (node (lf 1585320401457348696) (lf 1062942980480794666) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148553160883421374)) (node (node (lf 319523) (lf 6346436652957855711262) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 9150666047623862812768) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803303) (lf 6789149506826970382372) (lf 136905372803303) (lf 136905372803303)) (lf 3375433)) (node (node (lf 8560118009301034123400) (lf 9297933724652820332584) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100949364644899552838074382) (lf 14161510460) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773452495) (lf 103366441533496) (lf 140203773452495) (lf 140203773452495)) (lf 3375485))) (node (node (node (lf 2885804043) (lf 123156241842240) (lf 2885804043) (lf 2885804043)) (node (lf 62126769446957) (lf 139650191573056) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711950553) (lf 8707655913298387664908) (lf 16711950553) (lf 16711950553)) (lf 136905775554745)) (node (node (lf 2080563207) (lf 1116987273641295888) (lf 2080563207) (lf 2080563207)) (node (lf 12684976283) (lf 1144046255204073536) (lf 12684976283) (lf 12684976283)) (node (lf 1925315) (lf 12751896638) (lf 1925315) (lf 1925315)) (lf 3490065)) (node (node (lf 10847144904496058220550) (lf 900819991636017182) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503794375) (lf 122606285062156) (lf 15503794375) (lf 15503794375)) (node (lf 7315742763) (lf 8707709969688055742500) (lf 7315742763) (lf 7315742763)) (lf 3375445)) (node (node (lf 59926403964941) (lf 1134999473396121640) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101173961) (lf 882786899952435208) (lf 15101173961) (lf 15101173961)) (node (lf 16175194349) (lf 129755526299716) (lf 16175194349) (lf 16175194349)) (lf 12214099984))))) (node (node (node (node (node (lf 1106053) (lf 109964249595920) (lf 1106053) (lf 1106053)) (node (lf 59927477755949) (lf 7822338313941447966760) (lf 59927477755949) (lf 59927477755949)) (node (lf 131955221430472) (lf 747685508200841224) (lf 131955221430472) (lf 131955221430472)) (node (lf 16175177905) (lf 134156391448686) (lf 16175177905) (lf 16175177905))) (node (node (lf 11476787339) (lf 138549404860480) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446929) (lf 1135017069474971720) (lf 62126769446929) (lf 62126769446929)) (node (lf 1007699) (lf 101164465455116) (lf 1007699) (lf 1007699)) (lf 1121531563521933496)) (node (node (lf 12282159239) (lf 112162400469008) (lf 12282159239) (lf 12282159239)) (node (lf 16845791403) (lf 9150503904843137646664) (lf 16845791403) (lf 16845791403)) (node (lf 1876069) (lf 765702107344224292) (lf 1876069) (lf 1876069)) (lf 3408153)) (node (node (lf 1035927981128999074) (lf 1080963976731164702) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 40136939708425) (lf 950362884863918092) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 134151425392676) (lf 15906726059) (lf 15906726059)) (lf 3539285))) (node (node (node (lf 4630585349) (lf 1008913529518686238) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511141) (lf 1144014372453990444) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002018649834406084) (lf 104462731952136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727597867093)) (node (node (lf 918828891447050372) (lf 1117005970372755534) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4094107685) (lf 1144030865799495764) (lf 4094107685) (lf 4094107685)) (node (lf 6510321741) (lf 792721504877281294) (lf 6510321741) (lf 6510321741)) (lf 2056427)) (node (node (lf 1269899) (lf 139646432968720) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 8265096220299510841420) (lf 8389107757) (lf 8389107757)) (node (lf 16443547845) (lf 1062942981286101034) (lf 16443547845) (lf 16443547845)) (lf 3522847)) (node (node (lf 57728185999397) (lf 7822338308443889827870) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893214411) (lf 122606553661476) (lf 13893214411) (lf 13893214411)) (node (lf 139104127639725) (lf 96768432144426) (lf 139104127639725) (lf 139104127639725)) (lf 3309923))) (node (node (node (lf 9597689991) (lf 12214362176) (lf 9597689991) (lf 9597689991)) (node (lf 4228259883) (lf 7600977387255553949740) (lf 4228259883) (lf 4228259883)) (node (lf 1827033) (lf 765699906978791436) (lf 1827033) (lf 1827033)) (lf 1135043461982863572)) (node (node (lf 9346855575561) (lf 1144050657881211000) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925142) (lf 1117002666804314176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 103364831641660) (lf 794719) (lf 794719)) (lf 9335178535360133824700)) (node (node (lf 8191075032088930599054) (lf 1144030862041055248) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11806208975238779568176) (lf 9298276019115222040654) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15503777959) (lf 12617777212) (lf 15503777959) (lf 15503777959)) (lf 3408193)) (node (node (lf 101716168319113) (lf 9298275992726942973982) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758931085) (lf 14161362986) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 104465416306736) (lf 1957999) (lf 1957999)) (lf 3252619))) (node (node (node (lf 40134926016521) (lf 139650191573027) (lf 40134926016521) (lf 40134926016521)) (node (lf 1450033) (lf 9298276000423524368428) (lf 1450033) (lf 1450033)) (node (lf 729173) (lf 91268860657676) (lf 729173) (lf 729173)) (lf 17114783927)) (node (node (lf 10000416900) (lf 92363272028176) (lf 10000416900) (lf 10000416900)) (node (lf 136351858475176) (lf 1008922871206674496) (lf 136351858475176) (lf 136351858475176)) (node (lf 843877) (lf 828760197903614002) (lf 843877) (lf 843877)) (lf 3293443)) (node (node (lf 1400995) (lf 819749700784979998) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 9372063014101892137072) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835899561) (lf 8707628904894762926116) (lf 136904835899561) (lf 136904835899561)) (lf 3375437)) (node (node (lf 1053936882281627786) (lf 1008906383364194344) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16040714383) (lf 720652915320127496) (lf 16040714383) (lf 16040714383)) (node (lf 1144046262788341966) (lf 130854232637496) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 131952334995472) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 9371900844932887904296) (lf 59926403915789) (lf 59926403915789)) (node (lf 1745107) (lf 90169080578056) (lf 1745107) (lf 1745107)) (lf 7852679219)) (node (node (lf 7453250302387237781643) (lf 954873085252239432) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16107577512) (lf 1117004869988712524) (lf 16107577512) (lf 16107577512)) (node (lf 104576584825608356753915930) (lf 103363488743436) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1121530463204868280)) (node (node (lf 153937533648904) (lf 131953610063888) (lf 153937533648904) (lf 153937533648904)) (node (lf 1126004373065121946) (lf 8855392028460266979400) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 7852630117) (lf 765703206855852070) (lf 7852630117) (lf 7852630117)) (lf 3522841)) (node (node (lf 1384489) (lf 900806791725056030) (lf 1384489) (lf 1384489)) (node (lf 12101460469257547055112) (lf 14161281172) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16846250155) (lf 6789203551122010554406) (lf 16846250155) (lf 16846250155)) (lf 3391835))) (node (node (node (lf 9463472261) (lf 1135014319085289502) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 954857684640202796) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002017000365523092) (lf 720654015100207116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389566565)) (node (node (lf 1171471) (lf 1080980466318344227) (lf 1171471) (lf 1171471)) (node (lf 1387172460931514418) (lf 1144037462869262432) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 8389369941) (lf 93468018163726) (lf 8389369941) (lf 8389369941)) (lf 14020088513050675216444)) (node (node (lf 1279072875734843404) (lf 1135017065582231568) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 4362592287) (lf 9371900864724097204300) (lf 4362592287) (lf 4362592287)) (node (lf 7449944167) (lf 828759099197292592) (lf 7449944167) (lf 7449944167)) (lf 3309861)) (node (node (lf 57727649128457) (lf 8265096195010743402526) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 1310803) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 8707709972986590625834) (lf 139104396091597) (lf 139104396091597)) (lf 3309929))) (node (node (node (lf 10134610055) (lf 113262785380430) (lf 10134610055) (lf 10134610055)) (node (lf 3288653839) (lf 9371864818334892130348) (lf 3288653839) (lf 3288653839)) (node (lf 2023635) (lf 1044923083876270092) (lf 2023635) (lf 2023635)) (lf 2023543)) (node (node (lf 10035244958226898321416) (lf 100066161573904) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1515577) (lf 954875276826345536) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 1310868) (lf 1843423) (lf 1843423)) (lf 14093884496544902398014)) (node (node (lf 1319070) (lf 1144037459110920208) (lf 1319070) (lf 1319070)) (node (lf 1441187618913452080) (lf 9371954912317672259668) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 62129453998121) (lf 1062977066146562152) (lf 62129453998121) (lf 62129453998121)) (lf 3522881)) (node (node (lf 128105521225897) (lf 774711499179786280) (lf 128105521225897) (lf 128105521225897)) (node (lf 8707854107422429315212) (lf 1044957720908464176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324303) (lf 130853695766576) (lf 69826438324303) (lf 69826438324303)) (lf 3424633))) (node (node (node (lf 92368171745412) (lf 109964249595968) (lf 92368171745412) (lf 92368171745412)) (node (lf 4362477609) (lf 112162400469056) (lf 4362477609) (lf 4362477609)) (node (lf 8120901705) (lf 7231889365801174908940) (lf 8120901705) (lf 8120901705)) (lf 66528306077753)) (node (node (lf 116558232961156) (lf 1144006672784883728) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819341491) (lf 1144030862041055296) (lf 12819341491) (lf 12819341491)) (node (lf 1990885) (lf 855785094202769464) (lf 1990885) (lf 1990885)) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 7600833264370896437278) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 950356287525617672) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835670185) (lf 8560081973902582349860) (lf 136904835670185) (lf 136904835670185)) (lf 3490125)) (node (node (lf 26941055131661) (lf 900812289283194920) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092016033906830) (lf 6936606350433440595976) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946225) (lf 107764756545596) (lf 62129856946225) (lf 62129856946225)) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 100066498166814) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 900819992575541292) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 93467615510536) (lf 1744981) (lf 1744981)) (lf 16577880243)) (node (node (lf 3020038157) (lf 1144024269602144328) (lf 3020038157) (lf 3020038157)) (node (lf 16308953267) (lf 1080977172481310798) (lf 16308953267) (lf 16308953267)) (node (lf 2056415) (lf 129751768203276) (lf 2056415) (lf 2056415)) (lf 17114833147)) (node (node (lf 1269787) (lf 109955995140112) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 9371954905720602493000) (lf 4362575917) (lf 4362575917)) (node (lf 6778560549) (lf 1062940782262845478) (lf 6778560549) (lf 6778560549)) (lf 3473693)) (node (node (lf 57727112241189) (lf 1008893184392560670) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012103) (lf 116010825973816) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930605) (lf 101166210285606) (lf 68727060930605) (lf 68727060930605)) (lf 3440993))) (node (node (node (lf 10000375941) (lf 100067102187564) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884109) (lf 1135001672419377196) (lf 130304812884109) (lf 130304812884109)) (node (lf 680007) (lf 765693309909024780) (lf 680007) (lf 680007)) (lf 136905641320661)) (node (node (lf 5301739535) (lf 1144030866671910996) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669491) (lf 1135043457754038392) (lf 135802102669491) (lf 135802102669491)) (node (lf 1024093) (lf 129751902421006) (lf 1024093) (lf 1024093)) (lf 139104664527069)) (node (node (lf 10551960982613777399830) (lf 1135019264605519888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 9372026965513663807564) (lf 12819292319) (lf 12819292319)) (node (lf 16040927463) (lf 1098975076840013872) (lf 16040927463) (lf 16040927463)) (lf 3244331)) (node (node (lf 101716705222823) (lf 9371900839435329765406) (lf 101716705222823) (lf 101716705222823)) (node (lf 12249052438445024641036) (lf 950356289404665892) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104127590573) (lf 127554758180906) (lf 139104127590573) (lf 139104127590573)) (lf 3285391))) (node (node (node (lf 13356032135) (lf 123158390030432) (lf 13356032135) (lf 13356032135)) (node (lf 7449485327) (lf 9150539918246993887276) (lf 7449485327) (lf 7449485327)) (node (lf 1826967) (lf 6272631652368769122316) (lf 1826967) (lf 1826967)) (lf 13798732086666477846630)) (node (node (lf 1225005488064790536) (lf 954849988058529808) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 466985) (lf 1135019264605519936) (lf 466985) (lf 466985)) (node (lf 1843297) (lf 11007066148) (lf 1843297) (lf 1843297)) (lf 1148555360443678942)) (node (node (lf 15033704606) (lf 1135043453861691408) (lf 15033704606) (lf 15033704606)) (node (lf 1630403) (lf 9298276022413756923988) (lf 1630403) (lf 1630403)) (node (lf 108807751456828358694338600) (lf 15839002732) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227973)) (node (node (lf 8560118009301034123428) (lf 8264916056523206393896) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12322848423038629232654) (lf 1044957721445335096) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 140203907735783) (lf 129754318340146) (lf 140203907735783) (lf 140203907735783)) (lf 3539321))) (node (node (node (lf 109962438189190) (lf 112163272884288) (lf 109962438189190) (lf 109962438189190)) (node (lf 7583834161) (lf 131953610063936) (lf 7583834161) (lf 7583834161)) (node (lf 14564368585) (lf 6936768482219049484300) (lf 14564368585) (lf 14564368585)) (lf 13872496543862660726840)) (node (node (lf 253975) (lf 918828887084204048) (lf 253975) (lf 253975)) (node (lf 12685041835) (lf 1144037459110920256) (lf 12685041835) (lf 12685041835)) (node (lf 1990887) (lf 1062952876085444668) (lf 1990887) (lf 1990887)) (lf 3408145)) (node (node (lf 8412490009117514285188) (lf 9297933719155262193694) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302198343) (lf 1044957718224109576) (lf 5302198343) (lf 5302198343)) (node (lf 9150634525732254580904) (lf 8707691955289546227748) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457359)) (node (node (lf 59926403964965) (lf 1008898681950699560) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101190345) (lf 87970863448072) (lf 15101190345) (lf 15101190345)) (node (lf 1657386792662171696) (lf 134153036005436) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3539327)))) (node (node (node (node (lf 7158066364012550996100) (lf 900827138461597726) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 1008906383632629804) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704738771093) (lf 96766150443016) (lf 134704738771093) (lf 134704738771093)) (lf 68727597867123)) (node (node (lf 5167751181) (lf 1117004870861127756) (lf 5167751181) (lf 5167751181)) (node (lf 7852204083) (lf 1008922876978135124) (lf 7852204083) (lf 7852204083)) (node (lf 2056347) (lf 9933275150) (lf 2056347) (lf 2056347)) (lf 17114816755)) (node (node (lf 10671579283) (lf 123151745286160) (lf 10671579283) (lf 10671579283)) (node (lf 8389140541) (lf 9372062992111659581512) (lf 8389140541) (lf 8389140541)) (node (lf 15638241445) (lf 828755800662409258) (lf 15638241445) (lf 15638241445)) (lf 3408159)) (node (node (lf 31339370061861) (lf 1144001175226941470) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262138234951729288) (lf 130856044888174) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110016382146554406048989228) (lf 134151559610406) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3539297))) (node (node (node (lf 13221666949) (lf 918841537910636588) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 8855337969871575646252) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 581655) (lf 1062930885316018188) (lf 581655) (lf 581655)) (lf 136905641205973)) (node (node (lf 113259295359110) (lf 1117024662070427760) (lf 113259295359110) (lf 113259295359110)) (node (lf 135802102669479) (lf 927851479636181056) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804045) (lf 93469226991658) (lf 14832804045) (lf 14832804045)) (lf 1139548161054703836)) (node (node (lf 88521357582479) (lf 1008922871206674448) (lf 88521357582479) (lf 88521357582479)) (node (lf 139650796011678) (lf 9371900865823608832078) (lf 139650796011678) (lf 139650796011678)) (node (lf 16577847527) (lf 1044936279357980728) (lf 16577847527) (lf 16577847527)) (lf 3506485)) (node (node (lf 128104447402121) (lf 9371954882630858309662) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758980237) (lf 1044957720103157796) (lf 13758980237) (lf 13758980237)) (node (lf 9298240007368016167084) (lf 101166881374256) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3457393))) (node (node (node (lf 4899020807) (lf 131954483052656) (lf 4899020807) (lf 4899020807)) (node (lf 7449600043) (lf 9298167914032467279916) (lf 7449600043) (lf 7449600043)) (node (lf 1777753) (lf 8560027917512914272268) (lf 1777753) (lf 1777753)) (lf 16712130743)) (node (node (lf 10403094675) (lf 1134993975837704208) (lf 10403094675) (lf 10403094675)) (node (lf 8120705081) (lf 1080977167783411776) (lf 8120705081) (lf 8120705081)) (node (lf 193520556818520) (lf 11409719338) (lf 193520556818520) (lf 193520556818520)) (lf 9408965512754617893054)) (node (node (lf 352291) (lf 756691603112132638) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 9372026976508780085344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915977) (lf 91270471270436) (lf 136904835915977) (lf 136904835915977)) (lf 3408201)) (node (node (lf 8560118009301034107016) (lf 9371720700947792756776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16040714443) (lf 14161526846) (lf 16040714443) (lf 16040714443)) (node (lf 9372026984762366017742) (lf 104465953177656) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3391869))) (node (node (node (lf 9597722763) (lf 123158389325888) (lf 9597722763) (lf 9597722763)) (node (lf 62125695672337) (lf 918844287360794696) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711885001) (lf 8781442889593360089100) (lf 16711885001) (lf 16711885001)) (lf 136905641238745)) (node (node (lf 10671546515) (lf 1135001672419213328) (lf 10671546515) (lf 10671546515)) (node (lf 16845873323) (lf 1135043453861691456) (lf 16845873323) (lf 16845873323)) (node (lf 1925283) (lf 15838904428) (lf 1925283) (lf 1925283)) (lf 3522833)) (node (node (lf 100616656707719) (lf 918834390145531934) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490512007) (lf 950349690724188172) (lf 13490512007) (lf 13490512007)) (node (lf 7449960491) (lf 103365099356196) (lf 7449960491) (lf 7449960491)) (lf 3391829)) (node (node (lf 33538393350181) (lf 1144006672785080360) (lf 33538393350181) (lf 33538393350181)) (node (lf 16174915785) (lf 1062930885047582728) (lf 16174915785) (lf 16174915785)) (node (lf 16175194345) (lf 130855037943876) (lf 16175194345) (lf 16175194345)) (lf 12214362128))))) (node (node (node (node (node (lf 1138821) (lf 112163272884240) (lf 1138821) (lf 1138821)) (node (lf 59926672416781) (lf 9371864816135868874792) (lf 59926672416781) (lf 59926672416781)) (node (lf 131956429406412) (lf 765699906710355976) (lf 131956429406412) (lf 131956429406412)) (lf 16175145137)) (node (node (lf 13624270987) (lf 138551552344128) (lf 13624270987) (lf 13624270987)) (node (lf 132503030833321) (lf 1144024268729729096) (lf 132503030833321) (lf 132503030833321)) (node (lf 1007691) (lf 7231970430594467725324) (lf 1007691) (lf 1007691)) (lf 1121531563521802424)) (node (node (lf 819742003734659206) (lf 113261912113168) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855787295240175770) (lf 9371864833728054919240) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 7315726437) (lf 792723705108496420) (lf 7315726437) (lf 7315726437)) (lf 3424537)) (node (node (lf 1035920284480454790) (lf 1116992773750194206) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259986953) (lf 950363984375562252) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846282987) (lf 6789167522324991524902) (lf 16846282987) (lf 16846282987)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 1080971123556745246) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 900814488306450476) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117540287063797563540) (lf 127552476479496) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8389599349)) (node (node (lf 112161729912970) (lf 1135020368882270286) (lf 112161729912970) (lf 112161729912970)) (node (lf 7852236857) (lf 1080987068085960800) (lf 7852236857) (lf 7852236857)) (node (lf 8389402717) (lf 10738581518) (lf 8389402717) (lf 8389402717)) (lf 2072701)) (node (node (lf 156134677889036) (lf 918844280247222288) (lf 156134677889036) (lf 156134677889036)) (node (lf 16980091053) (lf 8855392030659290234956) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 1098971778305130538) (lf 16443547813) (lf 16443547813)) (lf 3178789)) (node (node (lf 57727112224777) (lf 8265060166213724373022) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 122607358967856) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 97867943788586) (lf 130307900154029) (lf 130307900154029)) (lf 3342691))) (node (node (node (lf 10134560903) (lf 13087719488) (lf 10134560903) (lf 10134560903)) (node (lf 3288686607) (lf 8265060173910305767468) (lf 3288686607) (lf 3288686607)) (node (lf 2023641) (lf 792721504743063564) (lf 2023641) (lf 2023641)) (lf 1117027414004498644)) (node (node (lf 26939175854093) (lf 1144052856904466556) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076626847213796245654) (lf 1135017065582231616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778319) (lf 107762878152772) (lf 778319) (lf 778319)) (lf 1139544861982818492)) (node (node (lf 8191210140627843104918) (lf 1080987063388209168) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441187619047702584) (lf 9372062995410194464846) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1908841) (lf 12751994942) (lf 1908841) (lf 1908841)) (lf 3440961)) (node (node (lf 128105521160357) (lf 9372062969021915398174) (lf 128105521160357) (lf 128105521160357)) (node (lf 15906611405) (lf 14966669354) (lf 15906611405) (lf 15906611405)) (node (lf 69826572574799) (lf 107763951239216) (lf 69826572574799) (lf 69826572574799)) (lf 3277175))) (node (node (node (lf 4899282953) (lf 139650191573059) (lf 4899282953) (lf 4899282953)) (node (lf 4362477613) (lf 9372062976718496792620) (lf 4362477613) (lf 4362477613)) (node (lf 6510288969) (lf 6494019602851450667020) (lf 6510288969) (lf 6510288969)) (lf 16577781943)) (node (node (lf 116558232961156) (lf 918826688060915728) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644513974) (lf 1080980466318344256) (lf 16644513974) (lf 16644513974)) (node (lf 106994141370981130044981282) (lf 846774596413128754) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326211)) (node (node (lf 1466531) (lf 774706001621647390) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 9372081028500401651824) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803273) (lf 93469494558756) (lf 136905372803273) (lf 136905372803273)) (lf 3391821)) (node (node (lf 1417261) (lf 1080963977402253352) (lf 1417261) (lf 1417261)) (node (lf 113813078204559) (lf 6493884492663606050824) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144045712696983758) (lf 134152767569976) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 136352529055760) (lf 1138823) (lf 1138823)) (node (lf 59927477723149) (lf 8855446054063609479208) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728707) (lf 6494019600652427411464) (lf 1728707) (lf 1728707)) (lf 16577896691)) (node (node (lf 1155085) (lf 1117002671837872200) (lf 1155085) (lf 1155085)) (node (lf 131953275011240) (lf 1135019268498227276) (lf 131953275011240) (lf 131953275011240)) (node (lf 1810643) (lf 104463000387596) (lf 1810643) (lf 1810643)) (lf 2056315)) (node (node (lf 153937533927446) (lf 136351656640528) (lf 153937533927446) (lf 153937533927446)) (node (lf 1126003272882405530) (lf 9150539933640156676168) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 7315693637) (lf 792724804620124198) (lf 7315693637) (lf 7315693637)) (lf 3375389)) (node (node (lf 26940786663461) (lf 918821190502973470) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527523827993837576) (lf 116009483796516) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15772246187) (lf 97867675353126) (lf 15772246187) (lf 15772246187)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 1144021518340046878) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 1008900880973955116) (lf 103915460010125) (lf 103915460010125)) (node (lf 729159) (lf 6493893502061884063756) (lf 729159) (lf 729159)) (lf 8389566549)) (node (node (lf 43431850270731) (lf 1080980466318344259) (lf 43431850270731) (lf 43431850270731)) (node (lf 1387172460663029796) (lf 1117024661198012528) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 761941) (lf 8781442890692871716878) (lf 761941) (lf 761941)) (lf 14020088513050138345532)) (node (node (lf 156136825651212) (lf 1144024264971190288) (lf 156136825651212) (lf 156136825651212)) (node (lf 8523358271) (lf 9371954907919625748556) (lf 8523358271) (lf 8523358271)) (node (lf 7047274535) (lf 846773497706807344) (lf 7047274535) (lf 7047274535)) (lf 3326245)) (node (node (lf 97318121824421) (lf 8855392005370522796062) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551710733) (lf 1728672) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091565) (lf 103365502009386) (lf 139104396091565) (lf 139104396091565)) (lf 3342697))) (node (node (node (lf 11208351879) (lf 116560447045667) (lf 11208351879) (lf 11208351879)) (node (lf 7449485351) (lf 9371873825534146887724) (lf 7449485351) (lf 7449485351)) (node (lf 1728663) (lf 1062937482385784844) (lf 1728663) (lf 1728663)) (lf 8523817079)) (node (node (lf 1224988445433233416) (lf 86865713807376) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362543145) (lf 1008918473160097856) (lf 4362543145) (lf 4362543145)) (node (lf 1827023) (lf 801730903557947428) (lf 1827023) (lf 1827023)) (lf 14093884496544365527102)) (node (node (lf 15033704606) (lf 1117024657037197328) (lf 15033704606) (lf 15033704606)) (node (lf 1597507) (lf 9150666041026793046100) (lf 1597507) (lf 1597507)) (node (lf 66527500509225) (lf 1099005863165591656) (lf 66527500509225) (lf 66527500509225)) (lf 3547567)) (node (node (lf 128104984289417) (lf 7379472340983537303592) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695823) (lf 14161412144) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 134152230699056) (lf 69826438291535) (lf 69826438291535)) (lf 3449251))) (node (node (node (lf 109960357789828) (lf 112155286831139) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288670225) (lf 113261912113216) (lf 3288670225) (lf 3288670225)) (node (lf 729161) (lf 8707628891700623392780) (lf 729161) (lf 729161)) (lf 13872496543863466164312)) (node (node (lf 14228299908) (lf 100067101212688) (lf 14228299908) (lf 14228299908)) (node (lf 12819341483) (lf 1080987063388209216) (lf 12819341483) (lf 12819341483)) (node (lf 1876163) (lf 882806691967041592) (lf 1876163) (lf 1876163)) (lf 3293449)) (node (node (lf 125905692598437) (lf 8264916051025648255006) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 792708307583631368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9150666052579048063176) (lf 8707655926492527198244) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359055)) (node (node (lf 59926672416811) (lf 918826688061112360) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893214409) (lf 9002641686692668473352) (lf 13893214409) (lf 13893214409)) (node (lf 62129856913457) (lf 127555966140476) (lf 62129856913457) (lf 62129856913457)) (lf 3441023)))) (node (node (node (node (lf 1597579) (lf 107214598815774) (lf 1597579) (lf 1597579)) (node (lf 130304007577771) (lf 918834391085056044) (lf 130304007577771) (lf 130304007577771)) (node (lf 102762974726248130400632900) (lf 6789194527430081380360) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846315699)) (node (node (lf 5167521805) (lf 954875276826345507) (lf 5167521805) (lf 5167521805)) (node (lf 1089971177395601554) (lf 1117005969500340302) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1826971) (lf 130851279847436) (lf 1826971) (lf 1826971)) (lf 16980599027)) (node (node (lf 253979) (lf 112155286831120) (lf 253979) (lf 253979)) (node (lf 532541) (lf 9298239987019668127816) (lf 532541) (lf 532541)) (node (lf 15906709733) (lf 1098969579281874982) (lf 15906709733) (lf 15906709733)) (lf 3490077)) (node (node (lf 31339370061863) (lf 1080950779504230430) (lf 31339370061863) (lf 31339370061863)) (node (lf 13490512009) (lf 116011094409276) (lf 13490512009) (lf 13490512009)) (node (lf 62129722466349) (lf 103365233573926) (lf 62129722466349) (lf 62129722466349)) (lf 3473761))) (node (node (node (lf 11074117765) (lf 107214598930476) (lf 11074117765) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 1144008871808335916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 974931) (lf 792714907673296908) (lf 974931) (lf 974931)) (lf 139104664576213)) (node (node (lf 5301854223) (lf 1117015865977405536) (lf 5301854223) (lf 5301854223)) (node (lf 105015777091751) (lf 1144050657008795768) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305045) (lf 130851414065166) (lf 15101305045) (lf 15101305045)) (lf 139104664527037)) (node (node (lf 10551960982613777399822) (lf 1144026463994478608) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325175) (lf 9372062994310682837068) (lf 17114325175) (lf 17114325175)) (node (lf 16577798375) (lf 11812470832) (lf 16577798375) (lf 16577798375)) (lf 3359023)) (node (node (lf 97318121824393) (lf 8855446048566051340318) (lf 97318121824393) (lf 97318121824393)) (node (lf 12249124504285601153036) (lf 1004399484933111844) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 130307497500845) (lf 129753781469226) (lf 130307497500845) (lf 130307497500845)) (lf 3375473))) (node (node (node (lf 1122313) (lf 131953610063907) (lf 1122313) (lf 1122313)) (node (lf 4228210727) (lf 9371900847131911159852) (lf 4228210727) (lf 4228210727)) (node (lf 2023623) (lf 6493992581253686394892) (lf 2023623) (lf 2023623)) (lf 16712130803)) (node (node (lf 1204243) (lf 1008893184392282128) (lf 1204243) (lf 1204243)) (node (lf 991289) (lf 1144026463994478656) (lf 991289) (lf 991289)) (node (lf 1585320401457348696) (lf 1044926382948024358) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148555360443547838)) (node (node (lf 1835169) (lf 1144050653250650128) (lf 1835169) (lf 1835169)) (node (lf 1663171) (lf 9372062998708729348180) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487591464) (lf 15973220462) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3293509)) (node (node (lf 8560081976655523119240) (lf 8855211866882985787432) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12322920488879339945998) (lf 1098994319904112696) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 140203907735759) (lf 130853829984306) (lf 140203907735759) (lf 140203907735759)) (lf 3187075))) (node (node (node (lf 109962438189188) (lf 113262784528448) (lf 109962438189188) (lf 109962438189188)) (node (lf 7583703057) (lf 136351656640576) (lf 7583703057) (lf 7583703057)) (node (lf 16711885013) (lf 7231916387398939181068) (lf 16711885013) (lf 16711885013)) (lf 13872496542763149099064)) (node (node (lf 188423) (lf 927836086473162768) (lf 188423) (lf 188423)) (node (lf 12685041819) (lf 1117024657037197376) (lf 12685041819) (lf 12685041819)) (node (lf 1892547) (lf 1098981673104474172) (lf 1892547) (lf 1892547)) (lf 3440913)) (node (node (lf 1026913085091496068) (lf 9371720695450234617886) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6912860231) (lf 14161084424) (lf 6912860231) (lf 6912860231)) (node (lf 7449976939) (lf 101166076067876) (lf 7449976939) (lf 7449976939)) (lf 3490127)) (node (node (lf 33538124898317) (lf 1080956277062369320) (lf 33538124898317) (lf 33538124898317)) (node (lf 16174932169) (lf 738671711876317192) (lf 16174932169) (lf 16174932169)) (node (lf 1657386792662138928) (lf 129755123646526) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 13087719459)))) (node (node (node (node (lf 1089541) (lf 918841536971112478) (lf 1089541) (lf 1089541)) (node (lf 103915460059277) (lf 1080963977670688812) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510330671253) (lf 101164197019656) (lf 121510330671253) (lf 121510330671253)) (lf 68727329415253)) (node (node (lf 81000834017446539126980612) (lf 1144026468625399884) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4094058533) (lf 1080980471016194132) (lf 4094058533) (lf 4094058533)) (node (lf 9224371956932425629850) (lf 738678309348737038) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114816747)) (node (node (lf 10671579275) (lf 131948912050192) (lf 10671579275) (lf 10671579275)) (node (lf 499757) (lf 9372081006510169096264) (lf 499757) (lf 499757)) (node (lf 16443613413) (lf 846770199171924010) (lf 16443613413) (lf 16443613413)) (lf 3440927)) (node (node (lf 26940786647049) (lf 8265042151815214858270) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 134154579771508) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 6789194546121779052586) (lf 139104396091627) (lf 139104396091627)) (lf 3162467))) (node (node (node (lf 13221798021) (lf 1135001675037114412) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 9150485875051465343020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 974871) (lf 9933258764) (lf 974871) (lf 974871)) (lf 139104664461525)) (node (node (lf 113260302033034) (lf 1144046257687216240) (lf 113260302033034) (lf 113260302033034)) (node (lf 105015642841239) (lf 954873077803057216) (lf 105015642841239) (lf 105015642841239)) (node (lf 16980353237) (lf 96767761874992) (lf 16980353237) (lf 16980353237)) (lf 1139548161054703804)) (node (node (lf 105014166282391) (lf 1080980466318344208) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356260921) (lf 9150666037728258162766) (lf 35738356260921) (lf 35738356260921)) (node (lf 16040911047) (lf 1062950677867495480) (lf 16040911047) (lf 16040911047)) (lf 3522869)) (node (node (lf 101716705222821) (lf 9150666011339979096094) (lf 101716705222821) (lf 101716705222821)) (node (lf 130305886871749) (lf 14966620196) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 8560136023695180660784) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3482023))) (node (node (node (lf 1140924421) (lf 136351656992888) (lf 1140924421) (lf 1140924421)) (node (lf 7449600039) (lf 9371954890327439704108) (lf 7449600039) (lf 7449600039)) (node (lf 6510288981) (lf 8707601870102859120652) (lf 6510288981) (lf 6510288981)) (lf 17114783987)) (node (node (lf 12013707411) (lf 1144001175226662928) (lf 12013707411) (lf 12013707411)) (node (lf 8120639529) (lf 1117005965339246656) (lf 8120639529) (lf 8120639529)) (node (lf 15101304993) (lf 846773496901500976) (lf 15101304993) (lf 15101304993)) (lf 3162371)) (node (node (lf 417827) (lf 7822176178857304195102) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 9372063005305799114848) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835915945) (lf 6494019616045590200356) (lf 136904835915945) (lf 136904835915945)) (lf 3424585)) (node (node (lf 10994736873683535806474) (lf 100066832941096) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893197967) (lf 14966882372) (lf 13893197967) (lf 13893197967)) (node (lf 1144046262788374758) (lf 107764488110136) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3416479))) (node (node (node (lf 10403029131) (lf 131952334995520) (lf 10403029131) (lf 10403029131)) (node (lf 35737416572945) (lf 954873084379824200) (lf 35737416572945) (lf 35737416572945)) (node (lf 761931) (lf 96766418878476) (lf 761931) (lf 761931)) (lf 136905641238713)) (node (node (lf 12282159251) (lf 1144008871808172048) (lf 12282159251) (lf 12282159251)) (node (lf 12819259563) (lf 1144050653250650176) (lf 12819259563) (lf 12819259563)) (node (lf 1990851) (lf 15973122158) (lf 1990851) (lf 1990851)) (lf 3358995)) (node (node (lf 127005875314855) (lf 927841589400289310) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503843527) (lf 950350790235832332) (lf 15503843527) (lf 15503843527)) (node (lf 16040960235) (lf 104464611000356) (lf 16040960235) (lf 16040960235)) (lf 3424597)) (node (node (lf 26941055082509) (lf 7527172394363048755240) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079629) (lf 1071938084302340104) (lf 16175079629) (lf 16175079629)) (node (lf 132507192074417) (lf 129757942218856) (lf 132507192074417) (lf 132507192074417)) (lf 13087719440))))) (node (node (node (node (node (lf 1204357) (lf 123151745048592) (lf 1204357) (lf 1204357)) (node (lf 33538124849165) (lf 8855392010868080934952) (lf 33538124849165) (lf 33538124849165)) (node (lf 696403) (lf 792721504474628104) (lf 696403) (lf 696403)) (lf 1085498367919587504)) (node (node (lf 11476885643) (lf 139648916504640) (lf 11476885643) (lf 11476885643)) (node (lf 11879678120) (lf 954875283403079756) (lf 11879678120) (lf 11879678120)) (node (lf 614427) (lf 8560136003903971360780) (lf 614427) (lf 614427)) (lf 9187586568371679461560)) (node (node (lf 3825393673) (lf 116560447045648) (lf 3825393673) (lf 3825393673)) (node (lf 1126004373065187498) (lf 9150512912042392404040) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 7047258181) (lf 1062939682751217700) (lf 7047258181) (lf 7047258181)) (lf 3473689)) (node (node (lf 8486322021408760414342) (lf 1135007172259708958) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 1004407179904008204) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 93469628776486) (lf 16040943819) (lf 16040943819)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 1116999920575774750) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511117) (lf 918828887084367916) (lf 103915728511117) (lf 103915728511117)) (node (lf 9003002018649834406036) (lf 129751499767816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8121131093)) (node (node (lf 918828891447050372) (lf 1144027568137027662) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7852204069) (lf 1117015865104990304) (lf 7852204069) (lf 7852204069)) (node (lf 794717) (lf 90169483231246) (lf 794717) (lf 794717)) (lf 68727329366077)) (node (node (lf 156136825372684) (lf 954873077803057168) (lf 156136825372684) (lf 156136825372684)) (node (lf 16912982188) (lf 9150539935839179931724) (lf 16912982188) (lf 16912982188)) (node (lf 15369543845) (lf 11409817642) (lf 15369543845) (lf 15369543845)) (lf 3195173)) (node (node (lf 31339370061833) (lf 9298077834343338311710) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772278987) (lf 122607895838776) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091621) (lf 8707691958588081111082) (lf 139104396091621) (lf 139104396091621)) (lf 3178857))) (node (node (node (lf 11208302727) (lf 109964250497096) (lf 11208302727) (lf 11208302727)) (node (lf 7449485355) (lf 9150503889449974857772) (lf 7449485355) (lf 7449485355)) (node (lf 1777815) (lf 828750301762093068) (lf 1777815) (lf 1777815)) (lf 1135041812513980628)) (node (node (lf 26939175854089) (lf 756691601501437968) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651826838) (lf 1144024264971190336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1040479) (lf 127554087452776) (lf 1040479) (lf 1040479)) (lf 2089087)) (node (node (lf 8191210140627843104910) (lf 1117015860944044048) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1441187619047702576) (lf 8855446078252865290324) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66528037642313) (lf 1062957274937262148) (lf 66528037642313) (lf 66528037642313)) (lf 3473729)) (node (node (lf 128104447385737) (lf 9372080983420424912926) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906480269) (lf 1004403883784994864) (lf 15906480269) (lf 15906480269)) (node (lf 8523751535) (lf 127555160834096) (lf 8523751535) (lf 8523751535)) (lf 3375481))) (node (node (node (lf 79791760605864921497911300) (lf 139651064447102) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288702993) (lf 9372080991117006307372) (lf 3288702993) (lf 3288702993)) (node (lf 8120967257) (lf 6789167508031340363788) (lf 8120967257) (lf 8120967257)) (lf 9372063017957968363702)) (node (node (lf 14228299922) (lf 954855485616750608) (lf 14228299922) (lf 14228299922)) (node (lf 136351858475176) (lf 1117009263874179136) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892581) (lf 11946590258) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 1351717) (lf 7379472335485979164702) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 9372081032898448162936) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136905372803241) (lf 6789194542823244169252) (lf 136905372803241) (lf 136905372803241)) (lf 3440973)) (node (node (lf 26941055131685) (lf 1135007172930797608) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405532717199) (lf 6567671468958578475016) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 104466221613116) (lf 1974385) (lf 1974385)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 138551552344080) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 9298239969427482083368) (lf 97318390292645) (lf 97318390292645)) (node (lf 1990867) (lf 7010528434717234380808) (lf 1990867) (lf 1990867)) (lf 16846332147)) (node (node (lf 1140957195) (lf 1135017070347386952) (lf 1140957195) (lf 1140957195)) (node (lf 1466419) (lf 1144026467752984652) (lf 1466419) (lf 1466419)) (node (lf 2056413) (lf 107761535320076) (lf 2056413) (lf 2056413)) (lf 8523849851)) (node (node (lf 1261056277933637640) (lf 138550679928848) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1126004372394033306) (lf 9298113886230101524552) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 7315693605) (lf 801732003874881574) (lf 7315693605) (lf 7315693605)) (lf 3391773)) (node (node (lf 31338833174565) (lf 927828389891932190) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101532535098123534344) (lf 116010289102896) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1941613) (lf 6936804525309719674918) (lf 1941613) (lf 1941613)) (lf 3375457))) (node (node (node (lf 11074084997) (lf 92369916002344) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884133) (lf 1080958476085624876) (lf 130304812884133) (lf 130304812884133)) (node (lf 974937) (lf 78074720927756) (lf 974937) (lf 974937)) (lf 7852564565)) (node (node (lf 2080514063) (lf 1117009263874179107) (lf 2080514063) (lf 2080514063)) (node (lf 1387172460931514404) (lf 1135039059707527280) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 8389369933) (lf 96766553096206) (lf 8389369933) (lf 8389369933)) (lf 139105067245757)) (node (node (lf 1302559) (lf 1008918473160097808) (lf 1302559) (lf 1302559)) (node (lf 69823350956063) (lf 9150666036628746534988) (lf 69823350956063) (lf 69823350956063)) (node (lf 7986864231) (lf 1044931881311469616) (lf 7986864231) (lf 7986864231)) (lf 3162407)) (node (node (lf 101716168335525) (lf 9150539910550412492830) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551661581) (lf 1826976) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 104465013653546) (lf 132507057627309) (lf 132507057627309)) (lf 3178861))) (node (node (node (lf 13355835527) (lf 116560447045699) (lf 13355835527) (lf 13355835527)) (node (lf 4228259855) (lf 8265096202707324796972) (lf 4228259855) (lf 4228259855)) (node (lf 1827015) (lf 1071944681640542220) (lf 1827015) (lf 1827015)) (lf 8523800691)) (node (node (lf 1225005488064806924) (lf 900806791724777488) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 532537) (lf 1080976068271767616) (lf 532537) (lf 532537)) (node (lf 2089183) (lf 828752501322219556) (lf 2089183) (lf 2089183)) (lf 14093884494345342271550)) (node (node (lf 15033704606) (lf 1135039055815114768) (lf 15033704606) (lf 15033704606)) (node (lf 565315) (lf 9298239993616737894484) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820840) (lf 15570567272) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3178821)) (node (node (lf 128105521160329) (lf 7527046293573482151976) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028197556295) (lf 14966718512) (lf 61028197556295) (lf 61028197556295)) (node (lf 8523735119) (lf 101167015591986) (lf 8523735119) (lf 8523735119)) (lf 3473785))) (node (node (node (lf 900812293645844612) (lf 112161125400640) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583703081) (lf 116560447045696) (lf 7583703081) (lf 7583703081)) (node (lf 991321) (lf 93467883945996) (lf 991321) (lf 991321)) (lf 13872496543863466164280)) (node (node (lf 1237015) (lf 94562295316496) (lf 1237015) (lf 1237015)) (node (lf 12819341467) (lf 1117015860944044096) (lf 12819341467) (lf 12819341467)) (node (lf 1876131) (lf 1098979474081218616) (lf 1876131) (lf 1876131)) (lf 3244301)) (node (node (lf 774711505958748292) (lf 8855211861385427648542) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412670172895966150788) (lf 1004399483054063624) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9150666052579048063144) (lf 96768029491236) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3408207)) (node (node (lf 33538124898341) (lf 927833887450071080) (lf 33538124898341) (lf 33538124898341)) (node (lf 15101190349) (lf 76974940848136) (lf 15101190349) (lf 15101190349)) (node (lf 62129722695729) (lf 129754989428796) (lf 62129722695729) (lf 62129722695729)) (lf 3473791)))) (node (node (node (node (lf 1335443) (lf 89620801388574) (lf 1335443) (lf 1335443)) (node (lf 103915460059301) (lf 927841590339813420) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544200349672429731908) (lf 7010555456314998652936) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 9224480056519836713138)) (node (node (lf 42334217707533) (lf 954875276826345539) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094107699) (lf 1135020368009855054) (lf 4094107699) (lf 4094107699)) (node (lf 2056403) (lf 134149814779916) (lf 2056403) (lf 2056403)) (lf 16980599019)) (node (node (lf 221203) (lf 113254932676624) (lf 221203) (lf 221203)) (node (lf 8389140541) (lf 9372026963314640552008) (lf 8389140541) (lf 8389140541)) (node (lf 16443580645) (lf 11141382182) (lf 16443580645) (lf 16443580645)) (lf 3522845)) (node (node (lf 26940786663433) (lf 1116979577060065310) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 129756533260396) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 104464745218086) (lf 68726792233005) (lf 68726792233005)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 94568939257900) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 7527172396562072010796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 778263) (lf 846758103201841164) (lf 778263) (lf 778263)) (lf 139104933028069)) (node (node (lf 86871016292486) (lf 1135030264486920288) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802505339063) (lf 1144052856032051324) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305037) (lf 90170692108324) (lf 15101305037) (lf 15101305037)) (lf 139104664395965)) (node (node (lf 10551960982613777367054) (lf 1117005965339246608) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325151) (lf 9372081008709192351820) (lf 17114325151) (lf 17114325151)) (node (lf 15638257863) (lf 1044932980823097394) (lf 15638257863) (lf 15638257863)) (lf 3391797)) (node (node (lf 128104984289447) (lf 9150593953745941037086) (lf 128104984289447) (lf 128104984289447)) (node (lf 12249124504285601103884) (lf 1004403882979688484) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104127393965) (lf 134151828045866) (lf 139104127393965) (lf 139104127393965)) (lf 3408241))) (node (node (node (lf 1140924423) (lf 131953610481776) (lf 1140924423) (lf 1140924423)) (node (lf 2886000655) (lf 8855446056262632734764) (lf 2886000655) (lf 2886000655)) (node (lf 2023575) (lf 6789140486433576091660) (lf 2023575) (lf 2023575)) (lf 17114800375)) (node (node (lf 10109185075051814371347) (lf 1080950779503951888) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 4362543145) (lf 954876376337989696) (lf 4362543145) (lf 4362543145)) (node (lf 1585320401457348696) (lf 792727002838073386) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148555359906676926)) (node (node (lf 303139) (lf 1144052852273938448) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 9372081013107238862932) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205353373736) (lf 16375873652) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3342661)) (node (node (lf 8560118005452542083208) (lf 9150359772062875484200) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12322920488879339913230) (lf 14966784056) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 140203773485263) (lf 134152364916786) (lf 140203773485263) (lf 140203773485263)) (lf 3219847))) (node (node (node (lf 2885787659) (lf 116561319460928) (lf 2885787659) (lf 2885787659)) (node (lf 35737416605713) (lf 138550679928896) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101272265) (lf 8560081960708442816524) (lf 15101272265) (lf 15101272265)) (lf 136905775554793)) (node (node (lf 2080563219) (lf 1080958476085461008) (lf 2080563219) (lf 2080563219)) (node (lf 16845873331) (lf 1135039055815114816) (lf 16845873331) (lf 16845873331)) (node (lf 1990891) (lf 12617678908) (lf 1990891) (lf 1990891)) (lf 3457297)) (node (node (lf 1026915284114751620) (lf 100066161852446) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893181639) (lf 116008409989132) (lf 13893181639) (lf 13893181639)) (node (lf 7315742795) (lf 8560136017098110894116) (lf 7315742795) (lf 7315742795)) (lf 3539279)) (node (node (lf 59927477723179) (lf 1116985074618204200) (lf 59927477723179) (lf 59927477723179)) (node (lf 16175079631) (lf 792714907404861448) (lf 16175079631) (lf 16175079631)) (node (lf 132507192107241) (lf 130854635290686) (lf 132507192107241) (lf 132507192107241)) (lf 107212987154448)))) (node (node (node (node (lf 872488965) (lf 927848736225869854) (lf 872488965) (lf 872488965)) (node (lf 130304812884139) (lf 1116992774689718316) (lf 130304812884139) (lf 130304812884139)) (node (lf 134705007206549) (lf 103363220307976) (lf 134705007206549) (lf 134705007206549)) (lf 8389566579)) (node (node (lf 94567463469188) (lf 954876383787122766) (lf 94567463469188) (lf 94567463469188)) (node (lf 7852236851) (lf 1117009268035223636) (lf 7852236851) (lf 7852236851)) (node (lf 1810525) (lf 747685508603494414) (lf 1810525) (lf 1810525)) (lf 2089211)) (node (node (lf 1302683) (lf 136347495432208) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 7822347340931912024140) (lf 8389107757) (lf 8389107757)) (node (lf 15906676933) (lf 882798996190953514) (lf 15906676933) (lf 15906676933)) (lf 3473695)) (node (node (lf 57727649128485) (lf 9298059819944828796958) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302231115) (lf 1728660) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873069) (lf 6936768498711723900970) (lf 132507057873069) (lf 132507057873069)) (lf 3195235))) (node (node (node (lf 1006706695) (lf 12214337571) (lf 1006706695) (lf 1006706695)) (node (lf 8707709976289488437388) (lf 9298059827641410191404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038938879508502) (lf 738678309214519308) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9298276040563618513108)) (node (node (lf 113260302033030) (lf 1135043458626453624) (lf 113260302033030) (lf 113260302033030)) (node (lf 7010591510958326464662) (lf 1008916274136809536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353229) (lf 97867273502770) (lf 16980353229) (lf 16980353229)) (lf 1139548161054572732)) (node (node (lf 105014166282383) (lf 1117009263874179088) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356228145) (lf 9298239990318203011150) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040911015) (lf 1098979474886524984) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 97318121808009) (lf 9298239963929923944478) (lf 97318121808009) (lf 97318121808009)) (node (lf 130305886871693) (lf 1004399485067329574) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368015970476) (lf 8707709976285125509168) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3506545))) (node (node (node (lf 2751602697) (lf 136352529563768) (lf 2751602697) (lf 2751602697)) (node (lf 7449403407) (lf 9298239971626505338924) (lf 7449403407) (lf 7449403407)) (node (lf 5973385289) (lf 90169349013516) (lf 5973385289) (lf 5973385289)) (lf 16577880247)) (node (node (lf 12013723795) (lf 774711497837576208) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297257) (lf 1135020364117164096) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101272225) (lf 1062946279015678000) (lf 15101272225) (lf 15101272225)) (lf 3195139)) (node (node (lf 1351843) (lf 9297915704756752678942) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 9372081019704308629600) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803301) (lf 6789167521225479897124) (lf 136905372803301) (lf 136905372803301)) (lf 3457353)) (node (node (lf 11611234443) (lf 900819992307105832) (lf 11611234443) (lf 11611234443)) (node (lf 16040714439) (lf 15839518828) (lf 16040714439) (lf 16040714439)) (node (lf 1080995317913796814) (lf 127555697705016) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3441021))) (node (node (node (lf 11476770955) (lf 131954482479168) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446953) (lf 1080973873946427464) (lf 62126769446953) (lf 62126769446953)) (node (lf 1007709) (lf 97865930522636) (lf 1007709) (lf 1007709)) (lf 136905641107641)) (node (node (lf 10671546503) (lf 12214337552) (lf 10671546503) (lf 10671546503)) (node (lf 12819194011) (lf 1144052852273938496) (lf 12819194011) (lf 12819194011)) (node (lf 1990819) (lf 16375775348) (lf 1990819) (lf 1990819)) (lf 3424531)) (node (node (lf 127004935774343) (lf 954863187164561438) (lf 127004935774343) (lf 127004935774343)) (node (lf 8486430125394151096454) (lf 1004393985764278284) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 129753378816036) (lf 16846266603) (lf 16846266603)) (lf 3473749)) (node (node (lf 59926672416805) (lf 7822320299542938452008) (lf 59926672416805) (lf 59926672416805)) (node (lf 16175079625) (lf 9933225992) (lf 16175079625) (lf 16175079625)) (node (lf 16175194289) (lf 130857453863016) (lf 16175194289) (lf 16175194289)) (lf 10939269136))))))
set_option maxRecDepth 524288 in
private def p25879 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe3c21d810a9e6701840854f318b3a1a5c35d4f2f8a3605c2744c1291d121f9a26bc46509ad109e25e84269def1d043a487e90f321c643cb8ef702653cb619784c70b8e09cc1a387410fd21c643f38133087a1b3a795c5c70be939ee2058e7a9e531354079879b02661c8e3a687229e4f274c23c8f229e4b0c6c1938d429e471a1432d89c89e43129c23484d5021a3c7e3c98f1d8f9a1c1278dc5911c013a5632c86550a0101d64e582cb1d66276c263807512b20cbc08a80f3062a2dd674a813280eb0b2c2688f1b13a6272432d810100e91d7e3ee87db0d5901d646f8479139e1a042a280750aca2734039846d00c22dd408884590e0e0dc41c9c7bd0ebe0e3a03ac8df13962754146828300ea2f341c984589e37272c1658eb313b63c6618a8ee9865a3ba2748ce910fcd3c5e1388d349dd3131c2538ee89ddf3bbc38c469b8d3a1a6c2804f15881e1a6c30b4f138e423b941a34f11899e1a7c19b86da9e1f102c213436186c2108a786c7491d3e04d2785c27306953c2620584229e0f1e643cb4ee988d23ba426c4f05821a3c0e0948f019d361c0a77fc11501e63a2c0994e2d9c5a043203ac8df139a018460d807380e6000c03a4efd89721afa77dc271068d3a962af8ea49df3132405781369def10c426c4ef580c20e2a4e7c9cf1d66276a779c657099e18c431b86931de53ab62038eac9de71b4c778c5d10ba6140275ac4c71d693bbe3f4878e9d6b13643c787e90e321f9c75a4ebd898e3af275bc4b31d6d3aee23184071d753bb675c84189dd7386c774c3451dcf1e5c772c7990e913b8e3c78ee18fd21f9a75fc0c3024d276625684070c323afa4e7c9cf1395274625f85ab0d81273e4ec89d10c320c544e74edf86363a3276dc78f1c35276631c89d90c323b6c4e54edd8666040470e4edb864212cc74687db0fba1d0c76d4eb7865e3ada76dc2cf1db30cb41a24ed78d961f9c3f4874106893b562e386cc9d7b12947468ebd0fb610bc3ee879109b13b4e2658eae9da309cc1a34ecf8fba1f6a766c55508313b2e3ef877d08313b263c087990fc61aaa763c09500c22f8a755c4ad080e0454755846308313b161c8877b1d871f743ad477d8f9a1df2760c4ad1d81273e25684071d82274c46f82cf08c610643bd877d0fba1f343818711022204b40308095139a0fe44e74ec1880e3afe22e84190aaa386a75ec4c70d1e3a3436587db0fba1faa75dc419021a3ae63bd87dd0e053ade263868f1d1a1f6c3ee871b0fd63ad6099843d0d953ace34f8657099e1b5419a89c89d631dec3ee871a9d5f11e474c4ead88323aae3be87cd1d531c440944ea78a661b4a752c657099e1564280869d0ba21b4a751c6190d553a8631886370a013a7e3cc87209d3b38dc0944e9b8fba1c3a74cc4b909c13a5e22b86849d2b0d14749c7191d231fa43a04e8f899e195c36a4e8d8d1e1aaa745c1290e323a263f4870c9d0f11d43424e8586e60e2a0b5c02902d5150e16d846f021d15062a1854108b139de34f8e638cc61b52345c1610a86398a171c16105c60aec22c85431ced0b8e0b0818305c619643454e838066029a740c7d11cff1e643844e7d8a461084324456f8a2a15ba72fc5170add02a629c8e5e814b029400280a88f5f148c32041b78a7206dc3d74e7b896a109a73cc65b08f615ac3434e7780a6061273ac08303c539ce1a783af06bd39c60b2861105291d563c687549cdf1cbc3924e6d8d6a0c9a735c0dd1cd300cc0714e6788e61162732c03b084203aa731c053030d1a2e2a184588b0b00ec2c246838d0611143454e618246048400d4e5f809a062272ec4f70bb91b7636e80009c17048418446df8dbe00020a0c141016d1ec629585ed0a9d1bae3e187b08793057c70543bd87920ef424e46c58dd61c2a35ec6bd091e1b121b7c35106dd396e02984588ae314cc2b84e5982be00d4116816e8f5f01340c2472f8faa1cba3d2c15f007a149c0ba459b8f5e166a373c4e50dce1e9272bc353009e0fa429e837e9cab16e4729c57f0b021272728c6110c8130862c181e298330d4401e852706d5305e22382c698231f0c3a947298f861ca2607c0830b8316240f145bf8b7e13a42e04c0d8de202fe3f48718817b02f400680be84b730346078c1704b63062607c24704863082606cc0d182209446074e4f811212721dfc57d06aa0efc28085d9075139363de875e9c9709d41338a2e9c93132c205847108b1391e265847909c1391603f8213013d390e2c485de8b17162c0f14e418aae176a71fc6a30d4214022c2c3510842148c1b745578b0e161424e45558f22138e3ee877a823b155c2718554811704740454e3d895a105c0938e3b8efa1f343884e39894e049c26b8e378e1e1f743c84e35862a0b441a04e33873e0eca3bac6590caa1a5c28046e98dd21dd221bc43d086e1b2a718c69f0dad178e34c86c28bc3178c27885e09c5f043c716c7190fd21c02715c6cb1c531c843cc87f09c4f11643328500860f163424e4305860e126c1824e2581f6046c0a445b18a2e15b22d0c5a10b621402711c2831c4302540674e1f8b4616cc2804e1d823e051270dc4c308ba128426c4e19828a046c0714e17859e29d270ac4c31c2711a426d4e118946383e26184d588d2135203ec07d01021272706c4fb09d2382e01c81769c13037414a4e0782ae05aa702c0330141) (q (ReplayFast.packedGroup 6 0x13240998a1b065e272452e442788ea109a7bac07502221c142348315059a129c7b4c1151e9f03cc7824eaf895a3ab252cc749069517de2fb86808edb195c34245f78bee0bac35e47058222132403a8a2d094e03cc23484d50f261f3438282d302190a7e14f812885b33abc16c84cf1ed2286a16cc07502221db47578a5905b229741978115062a03cc4ac46e380021e343714eaf9d5e3d3c53284cf1ed2287a7a7c4a702221db408a84c900ea0cbc77b8f4e9e53129c08a84c91e513d3e1668f748b83058c2e04f438c7a1402776c0f302193abe088876d00ea0b641958f989cef23b404a8a149c2712f435f8c21862204a25f2ca3516db133c7b48a108edb1db4516479781e60b74086476d9462044423384c900ea03cc16e8e1282231e5c26581110eda25b60a58eae92d312c404a80d3025a259e74d86f291eb393438348f389623e523b6c797022225c44b284b9099601d40a588c909c209f402f84770eda01cc1468c068f031e643c04839812a31f23b6c3ff07ee0ff44b3896b12d2018c7d080950ec2034c37dc74d0df5044603a8111059a12e44b684cb08f2044408f869910720ccc7bf81010cb639dc479876d051a01d413e84cb11e92dae03a807300be306a521c1091e3a1bd247acbcd07bb127422c83dd010a013c05d476d80ea12e423c84cb0cb623cc13e80ab07fe0fdc1fe807300be029406886f10dee1fa43de876d0e8e23d43018f430d8123d65b68b6b17ca127422c8095073a0dc41e98a4291e702ac265807511fa131c18a88f3051a23dc13f8bcd0696127422c8741073a0f741b887e911ea1db41e948f387fe0fdc1fe88f111ea23cc0328373073e04241e9870113af1fa43b6483985c220e4088496d822201d4166896c939b00b4035496d92da044403a89cd05d20a1c4eb826b099639dc7c588fc93af01d413e8dba939b0b9c41cc83900e925b603a811106660b9c41cc26b050e36ea41bc02b013d15360b18c20822301d416984cb0a9a28c403a88ef00be12e423c88371072047c34c896d0d762734170865b0d021804517828102120ccc7bf870501561f3437a80d0821304442188108939b1a14341844b0cb2195428a849d0b0214024b6c6190c7228ac20384ad08c63bb4088454d899601d44e6854d1f2e28d2385c70b098a0f543a687768a9b153416e846f0c9a19cc3e887990e12044402f88ee8a9b15242a68a2f07fe28924b1c64d09723d3a3dacee10f691e5e03a89630622275c4b2896d0986129c16684d50f2e1e643a4834b04fa2322752c6811e2a3a924ebc96313ae3d1c50d4f85891211fc09449d780ea3e14166831113ad3e9e0868fa59e3a1d12213c40b084d3e8e20384610c4e12b420c436188160d827d0c54d08d6018c1b9838e9f3f13441998e769f3b0b344ebc4c3094e275c26a4f9b8f361d2c1a54f7989863de24ebc7970f321d244eb4f9984d627527cbce7714211eee3de87ba9f2b02540964e97888e3a5a7c9c4bf0b561aea7a8c6590ab21a02511c4bf0d75258e51184cf1ea23da44b149d5898627527c8c36308453d467a88699066e047c1848165181e3e4434c8e8f143d3e4634c83371d1e0b9c03a82d91f0f05546a04f518d32047c19b830902ca303c5084e13821a1c143e687931c25303e3318c0f1e21288e7a889751e8e288a7a8c075098e3e1c7a8896d094e0b5c26a87970f321d247c7c26b065a0d22213c639084d3e3618a8d429ea33d1c50d807505ae3d427c5c32d1b853d4603a84c704d60cb47a84f8988c604327a8cf511c253e1e4b28f8594223d1e0aa8edc96eb12fc36049d784d60d2a4eacf511e7927361998a10939703cc195895989922dd246fc64d0d1e0cb476b42c18ce20b043ed407580ea0ba44e5807513ae256416d88df139a0ffc4ea828d050636ea4e6c8df139a01cc7a34f0d899209c40578f0d068d3e0e7678742981f1a7c19a811f181e3dfa715c4c71c553dce2378f729f033d743384ed7898e3b5a7bfc4d10202047c0a44f7d8a8e0e3a7bdc095024d274e1d1849c9393133c7b449599392274c26789591ced276e31a850093a7276c4e5832d00ea275c4e984c313963de679e87970f321d247bbc2d11eeb0c541a249599392256419a89da92b30ca44e4833312b13cee26184a50d1e3cea4acc95900ea275c32689d31396130c2538f3d022a3bdc3c787e90e321f9c09a86cf04a638d27b9c10d1d0219c27b8c4ad0c4e3ab2160c7dd0f910afe15f845705813dbe38a87990fc5273e4e7866c9c5738ac0994f6d8cc63d2e2678f4a9ed7101c31184189ed30cd473b4f67896611bc3118eac9ecb04cc749ce9306913d8e1f180bc9ec33a441a34edd89a23b727afc31502513d7627187c89eb7189c3384f5986b238ca7abc7c90ce13b3620384a11c36189c7664f559dc21f1a3c2c7e90f0a10fa7a9c65d0cc214027a8cee706913d3e35f86190ce11d2e3a6874a9e9b1fbc3b9c7bd0ee53d2e34986d49e9301840874f4780c230727a2c09500c22fa27a1c31106953d060528f3f812a314279ec467094e136279dc6cb1dc61362607cc0f06153ce626883371c393c9e23585470ce53ace26383311da9273e21c838e80eb01d44e78eb31e4d3cde2af8f310a013c8e19081289d67273c03a86830a8a129c75989db098e13543c987cd0eba1c1479188df08d211ec4e680611e6b) (ReplayFast.packedGroup 6 0x1e7a41cc4550d0d1fa623a86831e123c3c2b1838c8fab15ac34147cd851a1bbe16f8a10871b00ec1b5409d871a0272329c3b9093913963478eb2872b194c272438d8dc21bba16ec65b0d0d0a363e6807511de017c0888a3309660e3420582dd08ea0a341ca80730faa289c052809517c51f561fe87e8872b23bc02f83ff0aca0fec5168a27014a383c04a879b14222f8c6258b790df6196c1ca80d30faa1162146c7cd00ea23bc02f8111146612cc517828d0502301c0398fad0fd11f360aa807511de017c0888a33096620e41fe8a27012a29143e6483990722daa70cc4b509c129163818e9b064204b23f4c7cd145a3c743c98e0e8fbb00b401884248093012422c47d786ca3c223eac1a901de13523e6c2d302111f2e07e801a8f8b13147de44238816108a3e1c2cf1489130e2618f208f7b132477f43bf89863bda040c081077d1ece2038e3c8f5b130c71c47a389a238623d0c31b1d6d1e7e2598f2282d7144c0b5479d89663b7a3ccc4c31e791e362868e728e9b09c47254135899204d226dc4c309b507760ad81dc86b70d3c1ad435d869e0d721afc34f06bd0f4e26283d28833101c20c4415880e1052365c4c70d9504c62648130826f132409b46cd898e1b32364c4c70d911b4626386d087b313141ec43d7898a0f5a1e8c4c507a10f5626283d48e7b1d3439e46f98f321be238ac7990e291b863e186e08dff1f5c37f46df8fae1b7a3a8c7d70ea11c9e3eb87268ed31ef43b446f78f7a1bda21fc7cd087d035e3e680d68f171f343e547398f9a1ce237ec7dd0df91d963ee87648e6f1f7439b448b8fd2122a372c7e90dc91cd63f487348e7f1cfc3d647578e7e1d5a376c78d0dd9194e3d986528f131f543c446dd8faa1b72329c7c50ca513963d084e48f131e7427247878f46139237fc79f09c9122e3c4848a8dfb1e2c245443f8f0e10fa06bc6ff01ad1b9637e80d680031b9400046e18dc200020bcc15902f1135e26184d682671324099436188e612ec1b046cf898e1b3a7c8c4bd1f213a9e2678ea69d33133c74c40a982c202a273ac1631ce939e616f8e788b17058c2c54e31899e38c20bbc15f02ed05d60af817486cf0d441b3436d86a20db230bc40f0c2d038620880e082e3057c0b8417382be05ca0b7c15f02dd061e0b08186831305840c444e1899613820c2c1610309060e0b08182830305840c0442b881610aa212c40b084910a6205842887530d541d4436986a20da21b5c35106d50dfe1a9837e83c7058c0f143eb899a0faa36dc4cf0db51b4e26786d28daf133c36b429582ca0a52704c1651c11050e26881429c3b134470e414589a205120a3c4d1028d1b5626786d48db3133c36c4f7f86663dfa7e0c6931d1d3c5632e8f14836f05840db4e2589a2389279bc6850d063d4432a8f36829313440a44fbf86f211627dec131090e0f4a7ddc00f01d1135623484c3021e3c7c26a4fb988f615943404fb79eaa19c27c8c40b0c7a3e42753c6611d4d3ed631e86351de13ece3268a3514223b2e3498e128b3b16747a94be5899a0ddc22c477b8666040416147538c5a3b2a26cc5c507e628a21c6c38d107204445158a2d08ba28cc25984c309b21e443ee877b080e2f9420c46eb8dd61d4a3edc4070fb50e36515840705ba044451984b3144a117c1c68479145a130c26a87910fba1dec3edc62d08310e365158a2505ba044451984b300ea1f6c1c68b6b945e01d4477828d05022daa79ac75b0e063cd220bc43b071d0e361fe838d06b2289a1c6c06508be101c20b877b0fba1d6c381810902160b2c21d8a11071a196c2a286889d5b18b47564fb18fc61dae3cc876a9d97101c25983211d953ebe30c86829d870dcc719838b1d861d925f2c62d14651f6e5f281111466289431687da9f33196c50847db822228cc3478a2d08be12cc26184d90f221f743ed8f989d973b2c3554fad945e044403a83f911de0a341408fac9ed711bc2598f6a9f5b23bc5178a33144e16fc0528591012a31e2756c4b306423ab25b6c4c309b10b765b682dc9f573c0c0844fa9866238aa16ec075146211bc16e811114663e5c51a4f9986421aaa7cbc64d0d1e12cc190862505821aaa610c4c918413cbe0af8f2e9c5f11b40328e2e9f2b1d041a34f7b8d2e1a54280475d8f9a1d72772c5a71ef51c863908ee506811c5e3a687169f1712e451c4f7b8b3a14023f3c7e9098e1f9c3654f7589963a627b2c7111e3a042276ac4c71da93ad675a84311cc710bc715470f80c61c3a709c4d10672398a4b6c9d70eb11c26203841685b302540954111822204bc16c84cb12da1c22211c42306c20d8c2de4a45862a1c667d3834a8e1301d4384811105b212e40978a3908e209ac1958a45022a132471a87410fd21c64610c0f30265293e3138eba948b0c542648a53095a3bfa4b1c4c91ec91e5e74d87428e1f3e84068875d0f9a1bd2384c2d909960444097869900ea1c244b68a308e1303cc08a84c9025e11bc3cb87010e061c243f487dd0f321c6438787d102660ca416e846f0972132c51c844508e21b545158a35095a30844b14a398996052c2704a1b93ae1bc241cc8ef00ea0ffc1fc8a2f051a289c052828110711c162588f7a85b3044408a869900ea0b643828f7505ae03cc50d87190fd21c04386810d08b611b42318a39149e18e425e8361148a12c47094a1b822a))) (q (q (ReplayFast.packedGroup 6 0x19ac69e459b8f12166a245c577091528c63498a2f8cae1b4a515c58f0d7511562688455089228aa516c2930c2d28ae36d8139093928a62b185008c930dcc3244a278a4e0dba512c7730f2923be21d83d28727121c098428d8afa16f2018c8ef006228b41c9828d146640a425c83ff144a1384030847107fa0fdc5158a27145212b404a8a1186b23b0a146ca2d00620a34515876788e23862146c4b311de00c45088a2500c20a345188fbd1ded0a361c98a2d11de00c414685671c8e12dc1fb8faf144e28a43b380951eb128461c983ff145925961ab86191e1113662388f7487270e4c26c8a25205223bc0308a11145e042c4b28700945f00c47de44d9806228b41c98a2f11de0fe423b8a27014a3a6404a8a3507e613642f08c4e872728bc51680311466409c25b8393145611c42704393945a0fe4512846d11de018481b8a311ed6151c77b877f08760e4a81bc031145a12dc7234a2d945a3854508878f12cb02fc47780311dba259280ac095202925964b2902f81e604543e6502b8ace1a0a814c03108d211bc5168ed314611c2e07980b10e160432762c35909523b143844f819f02106280fc5c30d91401680287ee9fef0f447a686c89fe703cc058810b1e6b3c747fb4edf9dbe10623edc75d07151f1625587da806323bc01887c5144a01842368f3502aa137426f83fd07ee289c514809509623b0c1ab835914563c2431c8a3105aa042438386f70ddd3cd6519815509ba12cc47787c5144a0184236803107ee28a41fe8a27012a3b0c1ab84df06b228ac0528425146623bc5128061064e0c8481b8bea8f8b00c41ff81548e9b11cc31d83631e111bbe05980cc806323bc51781550996137426f80310f8a289c3778a3108de1d34515840b0962025480f87110e263a6c3c58f1d0ed23fcc51483f3144a01842a38f349fe711bc71983571e12186480d47cd815e04c23a6c6ef146211bc3e28a270062055426e84cb11de12a43a6844b012a407c388877d083218643e28a2711de025405286ef0f9a28c27d9c3b5185b1da4389474d8dde28c423787c5144e28bc47780950e9a289403083590a8e3fca3a6c155029623bc3e28a27012a02943778a3100623ecc254846f145e0fcc514874d146a17143e6861908321de43c18ee10e2e1b2424481268e9b23bc34986d5027e0a243a680b318591f363138c968ddf1f14018815509be137414686ef1456109c31c8f0900763ffc3e686829fff15ac2b1836a8ddf23bc3e28a2702aa0254258803109be13742658fff0dde112c7d78711203f04b4093831102261a6480f4faf88c61df43e68faf08313ffe23188ef0f8a289c04a828d0a8a15ac512806106b23fce80a8f348ddf0a3437786888f8b055451788ef07f20fbc5128a2900c211b41b987c51462151c1c787610d8a3e6616a81088f8b00c40aa84df09ba1f1451586391e120f04659c6990d751f167cc8155095a0fe451288ef00c2137c3e68ffe8063055426f84dd145e23bc1468a3320522894030902f1462151c3e28a2907de289c2df85911bfa309c0e68ff3006237246498a2b018a1f74659804300d91f164779029144a0184236902f146228bc519854714220dcc1c78759017e275c77087c512ca40ec51a8663205540ee34790178c9a405a3e2c0f301621f12817ca33145e23bc8178a270b7e0294812c591204940e619b902ca05f40a40aa84df09ba40bc51588ef144a018451983270642307c67b90378fba40d60369033801e038a817d029144a05541f78a29146611b48178a3520631a3c3a94fff88da1a1434486190a8a3ffc20c502f8296195c815d02b205b1a7c36a502b91de04fc144874d016632ba018c41306b200c46fc502982aa0fe4813ca27146628bc2c885bf11de0294812c0951925408e3b9871ea0431a6424e501f8d821afc24e851d0b0216f2766c4691d99407634786c8a0370b540869019887a19c280bc5c50d9140562588e9b0eca049c809c48707654046019809ea01f3e8c75cceb90211402e4eb8ee1201540367d186271f01402e1e89009890a1b22803c2d50c4e3dca7cbc46f05aa3e5a802c77307a9400e34790018c9a1b227ffc4e31e693ff6016806c9ff7004c0714ff9810617027fbc71d0ee21f127fac43b07153fce01580a3001a01b27f8c64d0d953fbe2e786ce9fdb155c1f383a89fd73d447bd86be9e77193479d4fe986e60f4a37fc54f0dfe1ea2018c03106d1273e2a389ce9fcf09d406847cb874a1272081c1030f953f961988f289fc703cc08a81309fc3047c0a445558aaa10527efc6b109393f762538b6d022a3f6e3c780bf02613f663b4877e9faf0f5c7a686cc9fab1c24271879116d93f4e1e885f10dd31ba43df4f7d86e63df27e8c0fb00353f3e3268fcd8d1e1b2a7e5c11f02853f267c286aa9f8f16442f94fbd81e63ef44b2483988f615ac41c839a9f8b1f7c3554fc38a460daa7decedd14213ed61b983d68c9317241eb46438c9213ac3214f5788c6188c25584191d76138c21e8f569f5b0e7c1e94fa9890e0f4a070c0fb01c13cf62ab85de9e47163c35e47878d261b5a371c6e30f0d3a7e6108e9f0fe23c862e386ce9dff1e442718fa29def11bc7b58edf9d72042a71ece3d0cd93ade3478fa89ce712243cf4e4b807a149c0bb4e3d88720e2271cc6930da52de67da86d296d70e7c1e84a459d36) (ReplayFast.packedGroup 6 0x2da65b48b6e978f43a42a74bc186923a443674bbf84ca01d25ddc53903052ede0cf81fd00e92ed61058bde96e7146c0e38b71805e05ca0ddc1bb16e12da65b48b73033a2eea5b4c19f16d12dbe5da8b6f034a2f2a5d8c99106b2262a5b8c539008e061a5b4c1ab16d106a60d48bb116e22f1c0c781a1177d2ec60d4818b176a2edc0ca81a71762453c5b44b71831606340cd819d1782453c5b84bbf831606a45df914f16dd454e0238184a2a3011c0c0514f808e14e40c2514d88ca2af28a5c68f1d692e1e29f818496ff2dfc1248b86a29301040bc500b8c9a402a8a3c5ed228b14ac2a851438b4a14025e9c115094e049a0d4c1a917a62f1c0cf8bb6835306a45e581a3176906a60cd81a9177545060cf81a5182939d623d807099c7160c10a8e74804b00947034ccf99c60a74667513f85a6130a15ec5cf0d99037e06f82bd052944f62be85b8a27711d425e86391e110ede22f83b6a273145428e8680a26f119426d500b88ca0dcc2e784db20161e3a89ac04d0db544b6216843b16da3bbc09947f18fde1fc43b98f0707a210b45b64dbd98e635a41058dbe9aef160c290821b0b79029e10c8035014d19c632686709ad71eec3ca4c878a3e148c35e4c7798ee37046b7820718f931de63b8d7b03fa322a63bc1fb0402317a62dcc5b1aee321c0fe8dbc98b735ac63b81fb18b535ae10382011ad507be0f78d6518de081c6d641efa25a07d40f78c5ea25b44b46bd5129a26a44a463481f318b144a60fc9128a26b32246bc81f11b5544ce89981f5040e358a899cc6d03de317288bc005222d44c637d879aa25f0254069512d991607c46d6512b8a4a05c2894c20b1ac1449e03e9010a24b36e46dd829b0532373467090b51add448e74d8124a2431e0c39e82aea23f0a8467f511d9ade317c1028d7ea2370a646845119837e05ba88bc01301d5445603e8b79013d3dc62308f70a22714840b8412d806603aa092c125090204b2888c46716d9443e25e85a70c7a1aea886c3d508fa2db2885c4a316d9442630c8360a20f0184876400180020d7227fc039007a1092277c4ef001213fc07186411e1d441627485de8db70624330853f0db51676360859d0d7d440e1948f28a2030c8c09548f5894a2db2182c16502c60c121c8c46f0a8e018408788f5072143fe237810ca1fb12141e850f588e212d487986111c1243d287dc61121f314743204f559e123d5478750f79c3e1b0287ac6410a461092879cf0f1e1203747aac03b01c519c63388f550d9143c600180a0a1df15040c450ed812a03325bcc033006e10922cec6930b3a2de2855c035215543ae03d80baa1d31cfc3964147823e051a873c6271aad439627b8644a183430465f50e3823603ec0a250e18c5a3b0286fd05706b5038608d80e0a1bb03cc26150db897e16dc3604f2388ba12b404a8b6d0f5a1e44243876509c60ed47918418a117024484550d98aa2019c37687aaa1af00ac05050d5873e0f52869cfa309c61f243c186c50c4e4346237901a987302541ac8c38a01b118480650cf8b5a1b02866c6990611432e0578275019d3f4607f8fd0a13b427415550c981ce332a863c5471a9d431608a8c20a1870d646a443b789520d641db50c199860a7465b4ff386e63fca764cec9083142fe34e86da8f0310643c082aaa17342e486090bf1b3e081c63250c183ce07f40fd8c68a17f07bc0f88c72a17342e46b48c5503ea357285cd0b918a608046b050bd83ce07fc0fd8daaa17707bc0f98dbea17307ac0f48c58a16f03640824fbb80063eea85ac039216714940bb4e2d81e638b46104ff380c23fca771cee316d942c625484188a6f14dc29a8458a15f11a45a450878a2e421a856c1ef03f6368a855c521046205da854c62709523e02853c3590e113ede3478fb70d954296237878b1e3a19cc21e810ca147184c70450a18c223822827c359209d0886110854ca13f0784280509d8e7a1f4a3c0c7810e75426e23b84e0985730ac5f880c91945426678e8f8881db017c08440e781da001c073509782123c743c98b6ca12b28941eb50938c4619c2848c06117fd423e3268e9f86623a7a76fc0f3022a118c2568edf08321de43c180bf0e2e3afe75f81309e4718647914eb182663ac420c508d85aa130a845c095011e1d5e1ad80018eae0002844c035013d41ae05f906a9e5709d479550878a2a1af2842c6e700ae0002841c52b0f11420670a8a450f2141fe78e810aa0fb01fc0f1507b86aa127283cc0b502613be61988ef8a0ef02fc3c784d6a0eb09d405780d0a0e714cc34d507188ae0522837c58d03c541b62c6808903c541ae1988c20a0d300d40bb50678c9a19c2832c51d20c715f428050618d3e0c221c9c0b107260f5282fc4870769417605880cca0b702c40985059833a36ea82bc7570e5941562ec85d70a01414e28f836aa0a304540994fd986fe11621dbc4151fb20eda827c4a91c663f6420a504d9eba19b2825c70d017e275c477c8ef0261412671085eb0769411e0578134a08b013c1bf50438a2e16c4820c4f30c8140fe2918366a07b1644649503b8652387281bcec3205338dc5b650279e0e2db2307c60f0c813f2603d809e9f7b3dec35d4faf8f223d6674d8ecf1f913bde24283b49d870454094459d8b4e167270cc6550c2d0da601b8368989f0dcc5b54a35894211741ac8fd49467)) (q (ReplayFast.packedGroup 6 0x17243744eaf84f20d2a354cb7901410ec61d891d30d5104ce78981329d271644259809502561c4c38b87690fca3bda4e5c31b022a272a616c32b016a09cc7f64b15873e30b41d9410f85a2043c58a901901e646042618b5e9a7f031c1a54b15821e1d9c80c91811d5e2d5a584c2db1c59258e1df8ed09267094c1a4436586ca45b23edc7db0f25043e80c810f139247a4554470b89022db2374c5f50dd20f5a087cb1520320b443348933021e190c38582e51a7e189c550470b962a406449983f9021e0cd433186d90b861c2a495c32b04e6258a385c46f05a20fbc385854712560a0c2fa919f0f7d24ae8c589408e1711bc4958b09161e03cc3138ebb08fa1c2a087c4b707f20b447498a83121e03cc0874e9388e20b4419a86630db2170c74985471e693a4e168843f125524ce80c82d121ce03cc7498932a317189c8d9866e9e6b0e243dc82730be92c5680c90e723160fe41fe83ef129e2c5459f80f31e69462e4e48a8ca0330cac18bc3170c4a0b441a287450f163c3c8c5848112b13c3e218901887bf0f7c22c47af884a1ebc78751cb9a6a30240ce8d08a09702c41cf904b0255439e873832b062e189416891cb068a1d1421891daa1cf439c8f4c32b1ef1439e873876723d147c63cb834a8713151c235878b071210e479351ef822a3c328f4caa9139247a45af46e3822a0cac099405b80b61b8a8f6c27f069547a625891ec9d5f11843138eae9f6702547d982d8a1cf47a487384b1154247b44e48b56a3db0c5408a82d1065e0d143a191eb9d3604a2873c6690c86439a757c115062a3aba8f4c6690c8618946ab51e78baa478a8f2c6fb0f05105625483590a8e10528ebc39f23ad3efe3328fbea3c7198c19a86d8882b11ac20a4e3d8c3219ba1a1c2650685105620a877f09c639343e48e3ca3c30c2c8efc58d07514776141834aa3b71e2c80c4e7b88e239ea8ecc43916d510fe0798e92870b0e1421f51b78de203424b2c47116f23f0a33ac103236e2f921c4c78b0eba19d44b2838891d323a45074f3580c202c41b98f350a85475e04b85950769475660680ce872301845f7410f8722043c8e9c3571d0318648b6410f88de01842a3810f1d0219ba8e8c1e71af515b628a856ca39f0cbc5554a5784e6099452b4a0d84d609cc50651cd8c7a3c3a749c2711d25472e257918aa39318f42d986c2a38f275c1ec51c58a8e17d28e1c693219d410601a91a099d3139c8204ccf999e33a28e0c4ed09fa19021bdc4e706f5199e27a84fd0cce45da0e8c4ed09ea15b2054c1d10152076a8b5c4f506a613e41aa916a9f0311847c04a2780f6010c05b403d807a289a8dfc5f90da530960328c24a37b321c1b351bb807205d28dcc039234946de332865f1c3d06060c0818300a215027e1c4711cf63f0c8ac51b583f635fa8d9d19f0fa146c6290817486f713c42dc406986f601a41cd51af81620f4a8c7d1ab21f1148e021806a86df074c8c781da806f148c01b836e9bbf198c36c45ed9b76378c2f68ddea35b110c24e51ab89d613dc2dc51a9873e173c3f886cea34f173c05990d4a037189480d51a58a4205da8d1c1df061546862928174a33f39fc776519d9b5a368c0fd8d64a3371a4c3605199899a0ddc733519780c22a128caca8300c2243a8c9c59f0a01305e2228c16a32302bc13380cea037119c5b687930f163c7480d455586b215545b650bf8a3a44f485f85b8949f0b54527518f808e0622872c4e921c9108e2398422a31b122409a48e984fe0a0c474518b862e0d144ac874309123b3c854c3170c4a1aaa527d0a9087a293a8c4c2730c9a171c1968bc0a30f17248c386e91f8d461e2e490d49d2702bc1958e93026d461681183d2a30303cc8c08ff1817e3b847f84ef78d5a11fc77b4a4f8952293a8c1c66506fa39228c0c70122b945fe326832f0692258c3a084890fcd3fc61978ff1091230828becd6d215e36828bdc64d14f145e6312862715d145de1a9840d08b145d66e386011b91448664b82a118fd42c66ee8de1075e320a7add121216105c688981710a4a1aea40ac4611eb519be337842f0ce9204e4098815003520a6414882b00354506331865d052942a623790a8a14f12a485342d989620b62762c45f1d893c361958f0c8b7b160c2de50bb83464502857c1e721753b0e23790ae8813129c76140d78812035a372c4090dc91e8608a87a086db148c1b640a780fe029a88cc02f223145ce23c876c8f8b118c3e2416b82ae05aa3c6c0270f193f5622e84a189423f528acc47122b13e462398f909caf39241f08e570a7a0ffc2ef51718b8a43f43664eb58d1e0cbc75a4fed9e2604d2778c6610cba1a6c77886d69ccf102c7334ead893a02147f647539d5a12243a9516f823e134434c84bf09393f9e0308fe6a06f128422e90369d9318b4764516d88e212d4784516b8bba0faa8b4c1bf02e5459e21e8132a2cb059c894820922650bfe17f849ca2c71a643604eb1895a3ac28b0c47508490ac615882949d63045475845bd842a16f28afc87306b221da449c89d11260d64459515d85b643fa8add13d0b7215fc3695159896a10921b6c42106d9455e00180e294531574514515588c63aba8a5c11522953bbe7078eef02693fbe39187f31fdd2da65dd8b68a29f2bf42e78adc9d2305940b1830c844301fc1104bcb8c2e14025b7c04700d5) (ReplayFast.packedGroup 6 0x3c2a18bc3171392250a18bc31712760cb40aa8f291dba234a49ec4671e7519ce3398346924f10bc81348e7865a12942348b6d0f361d2c92a47dd865604ca1c2c0b502a2329218bc38512824a244a1929311a61e843f38619120e0c5c49f865b08f209cc135893d11ce159c3404317865e0c5a099c115063604ca1c2c3852512250a1c2c385127a09cc1c2893d2526234c19787dd250e1d023eec315068d0e1694988d307fe249c94489430fba3b4c49f811507091f7694987dd11a54a4e9498906a52b1f2c28052939392250c947c333251d4a4616d9188a51f0cb40738cf8a51b014c0c251bf8cae40e2779c6930cae46fc77986baa517195c93052899392241a8f6c2cd23d94a1e2e3924aa50b1afc34186850a6a3dea941c64d05b63b5a8c2c2cf1dcf11a47738344a26712e47cac5ad13ff1a6419286c08fbb04bc0a544d7865e492c7ca446588ca0dcc26b46d9896a1f747e1468b8a2a1a0a2bcc6570db10b8e4ff806500be249a0eec2b905c501de03b857903b9061e345818700a21162037c00d000a01ba894d129226608340fb8c529e930cbc3de414388da3d22021c04321d5046e08d81429d733ae4853512d9d721f12477c9d7017e04544774b15896245b41ab8b15024904d605a832b026a44b48c2528199e20a64673527f99ee334c14e8ce69bd7307c1c38dea8cef145c33b8640a4fb003c00980baa4f717149344cf58c5a33d293cce9b0f22383a5b4cb6903013bbe08a8eeea4ef384493ad131019d49ce19b811f205a38c422b8ff902913cd60af8f3502e949c60178fdf8a3605d235cc6b91fbd49be1238db29b8f371c3358dcc93b712f488789db0d7549b67d1878320e31c5c0924dbd808601b400280ba98b336f462c46db9d5a41c220bc431082d03fe36d913501fe0522935c46d0876041c1c747e78d1e0cbc08a831b02660d1c21e87e6a4d3275c77090088bab175451852679dc2275c2e791d9a3b21b222bfc5830afe0c2a6ded2671b7a07ec0fe8c889b7b499c63c82071b79499e104820b03fe31ca62cd26718b231541068dbc98b3080c62c52679ada31741008d789fb315047ec52658d263bf2931c2d11c2d494e1cf80b307aa388650d8e20a47712f434986baa3e7036c07144338816103c32343cf88660f3c37e500987ae0f5421c90089783173c1968271178111f61c9878f24a611f27a6c137026a10ec21e848709120f647a686d08e1748ec216878f0e1541261cf80b10962025408a813123e61c6c38f87650dee4122930c69f0da5497e00f8505075e49761c3835aa4b7086c8d25259863a30da92bc2831f36383a92ac2cf068910de19784368fb715842ad869a886f3b8405f84368e1704dc09a84310e150e4e4eb80bf072510b638f87db0ee610b41eb447d9c1e136c23e9254890348ec3c784808faf18ec23a87d6945b197c51650a788be429a88ac40b222913be00b84ee9d6b129475a52518ab61a028d7c63906c146362b5839aa03f18443234ef986623be21f5c3710872407c1f54ef9817e463477c5023865e2a8a240c0b124a2136c240847d085a04d481191aea4ab10c48f9518d815e4632929c4811c1d47ce05891f307a910de09a8137091210da928ce0f24761e3a927c2cf14ed49362b386888fcf1f9c3a0524b817e3b8436686cf0912459a91ec5250c8d1a1e16f8686863f0c7c91e4ef99dc202fc19884371df131661028c58a493196434449ff91ce01844ff4f1f9e3e042a923c51d0c8d491635086a3145238fc32c8686a4870d541a883caa4831a3c356523f8822103c14a51718d9e10e48b8476d8cae1db4340856705c148f62c986ac857b0cc415e523b93ae02fc0588137026a10ec7d4523981e604da91bc46911e948d6138890a9dcf3b9c26d523384da0342495c0f3125541ee206907aa46307d46d1522f9aca35fc0fc8c5ea45b13b427e8644a45716dc361522981e64572913c28304ee2872912c27704fa01d24e9c4cd13a544361dd849ca0531d443d4439381620e4a4e7c061139d0e4e1c9843b07ad3d7603080d091df0e7c05888ee8fb71c7c05f87730f1e4432337c6271f463d7433744d78fb6135a5e9c4a720522f4a826d04d083110563138414a4470df422c5221864a00c28d4c4a32351487e71b840893a31a4c4e8521d8012005c071521b8d26443c778508d81e64232778cef10da94866684818d1a2d485e76b9215a40a0d12909c0dd242300e4075520f9d4e15b42d886ba86db00ec1b64ff1a14a1d12715c3bf068d1f1e3c791368ce7409c3a44483807205ba1c2c2db01e611ac264864d1fe20cbc71587c70e02308424186730a860e1438e520d8b421b0a905c2571a4d48266048d090322345a515c6191455481e3a58f8e82c305940b082c8a40b1d0c901ce9b1f0935ae6b585f4a4030b946a051ff9d3211147a551fd822a38b28fdc63514593abe08a892a86270c4c757518b8632462a371c0f30dc547e624786d4a3ef272453751f5866204d228fc51f0a3a3c228f9c7770e4604c28f4cf011dd93dbe7b786aca3b7045484051d589e216ea764c4ab1d91424e2309092a3a7188c20a51b3868e1e5c09547b3812a0d643d9519f84e209cc4a743c387860da28c5c4b1013604aa873c33b1a8940668ea81349fdb09c40684f3589da006a789c32b1e513bde08a831b1e193aee05e8ca48dd3)))) (q (q (ReplayFast.packedGroup 6 0x242c1d583f914fe13541f78a93020e0e2c556438f86360d2a1c5c2db06e60184236831502121c0c3838e9b0e6e393409282af07160e3c7d08091012614240b5905706bd041e09583f914fe135454e83ef15260dcc485806108da0fac53980d70ec2042438187071d9e39341c5835722762abc3ce810689ab242c09583f914fe01842368a7301ae12b420c87830d8a0b3c08443eb8256035c485898302963b7c3b38a9c867b025447786f120b904ae0958aa5121629cc0aa8e150f361d2c3c98f1d0f223a6c2348315024a0b3c0868109019203bc81d834082572a9470a878f017e242c8178982805700ac036800d0141035e48580d7130603cc08a812b067a2a942538e150f1e1e4405f8e9b1d7d0cf6485812b00c229fc06b89830c320cf41fc8a88867b045404a833d153a049c38683f311de2a4a19ec11522da0d5c3828ec507e62a4a095c0d713060454079861912160fac54e86a7151204ac8b68357202a1c143818ec502162a4c23686d08257242c3538a89012a12c406b8983022a03cc5528e1509aa1e3c3c880bf1d363084095833d14e51a9e48580d713060fac54e80f30c320d8453f846d0216242c06b89830a2304540798701017e1f321f5c11501e6118c08587010e063c7405f8e9b0f26416c3828e1515262a241f78aa4824f12b40934107a37e2ac206bc759153a0fac05586191216035c552810714e60c543168511155e12e434c83250d7d144650e9227012603441d0c96702490a7e7dd8ffc820f29cc485806114fe015c06b8aa50eb22a7423184ad07d602ac30c885910aa0a7c08386f10de61bd44eb84e31e3a1c243538511087603c41f9908b15263ea4093429f80c229fc02b805d08c612b430c885910aa1c3438889d71e3a1df43538709087603c41d041079216015c0308759153a118c25683eb0156186442c8855020e1a9c38087031d36138c3d687090a22422c08b829f0dc9041e485806114fe015c02e80d7154a1d6454e8463095a0fac055885910aa10ec07881070faa1ddc3c18709074314441f98a9307a60e7c1d087568fab242c3a587ad01920c541a547ad921648d406746a780be27940308a7f22ba3e2455682cb0fa9035e3ac8a9d08c612b41f580ab1216216442a8e1b1faa1e443c9879b0a223a6c78e86fb0d4e1eb45398fed00c2015c845811701e2035c09482971f111eb606687ad00ba018402b811702321d5a353c90b0eb22a7470d87910eca3a6c23184ad012a417c09283110d4e3c8c55747598eb20c5453947598eb2049474d874314e60b3c9554761859e29ca3acca731216186404a8a8906c229fc167890b00c2042478e874525550fae30c8fcb07d6215a368c3f314fd0fae8b68357096a242c53983eb062a04947c2809515120d841f78a7f152611b4030837307161d643ad87611dc21b14962810b1fc210f419483371562173c36843eb823e45b41ab84b508161344485870d0e221c4c770875d0ed23b1454983ef1512025425883b3090a0e7424e83f30d3e29fc558846d00c20fac1c54ef588da3bd2762c7130ed21c443ae885b15120d8453f846d00c23a1242dc4b1012a38ca42bcfcb0c32242c54e8a7310ae12e45578623155a46fc25b8a8909722abc18d8095024a1c443be90a714fe0fcc5498ab125920b2c16b87d513c9215e7e58a9d14e6186448592c7155a11e4268885710b64b3416582d70d0a1a0c4f2844b0caa15142b58563145229fc0308ec515120e9408f924509394b368df8ab1259a29fc03081091d721c1c54486f707de2a4c0598feca59b0fe41f98a891526025496492cb862a0492964c70d0e22275c78e8f890876173c5b552c78c4e2a72935c109021619ac9354fcb9f9629ca933c68f24cd4b1607784471e120d5c085901500c22a241b08a7ea58712f424e4fcb954a11a40aa8fcb01de48d43e14eb5822a3ad2960c42f16d94afe25f85b713fd4af60599268a5770454197831b02561c3405f8ee120a210f47e6504f88d6188c82752b9815e47d295bc2d1069549d693a8e0ea097045404a904aa56b23bc386510181264402959c26501394ac604980d2a08f0cac82352af81920d2a8d4c32d23514ab603080d2819702ac065517f81e60b6c8bf52aba46a0d2a2c3c58707514aa637c8748a54f146434052a589ce14cc3238680a5470c5481b52a187c617828ddc525237547e632b91f91c8d4976283925ca53f047c34f8337061538861cf8e2107a54a766148dff070e37ea94dc64d0d9d4a6628a85b8a0bf025482f87ac9d670cc47598e2920a14a5e16b80651d713e0631382d51f014a4e0b28163061d1ba605986e8a513247c13a8af4a4ab09c44a651d9810a02ea8eacc450186301a8d1c1f91ab942be27391d4a053189c18b4d79a2f22bec3168ae69ad30cbc08a868f06363b5c21e89589ac3358485e90af1b3d35866b48d7903da3582758c46301e604543de8e2d054a3ac2813c0a5097e01f26f9cdf30cd637b2802c1c11e5d3cee00d8e6123453bce81485529cdf00848a48e6f1c0d07761119118830307740c0450f8a1e082c0124ed58b9e02cc80286c89d3b12e47794a51863612cc04a92410fc61c543b5905f0255250e4eb8ee123b125062cb859114a124fe7838e0e863f12cc18f491981ce33da18bc317123124ee74e8e14920f1a3c76a4317862e241a469c79b0e96) (q (ReplayFast.packedGroup 6 0xc843de455389e615ca2a8c33123f90d6e1ff8a3d11f2018418a81090e063a6c092809507fa291a0dac4ad0f79056e258904a81ab052c3b340a3897a1a4c2ce407981660dcc710406f84e2019e2e79252809b394c35d401d9992342400e824b1a91007603381f903da33240f28a33003a0134684806f188a351c697406f837a401472c8c4a809b3324684801d00ce07e40f2806f189634ec01a90b31a9a331c026829b1a6d01be03381f90b1e07940379005151101be0f28d46803b28cc03381f903da33240f2801d07020e1c03c80a31a0a30fc6008033013e3f240378c9d04ae06d2051c039014631146898c06814700e40ee8be31ff6027a03cc01d070e28cc03381ed199232dc5f981dd19790076519806703f207b4664801d00f2341472c8c4480f3007401fc1e5050d007603381f91992079401f801d004601e40da80a3187e3f2412b8c9c814701e40da81f9037e095c602407983f207b46828c070362310c12b8d0c807f019c0fc81ed19920794051852d007e34146228d0d006a06bc8598d2b1a660a6c65e804d1a5100fe051852d00ce07e40f2803f037a06b46888c41006a42cc68a829b1972343c026c0dd01c500fe664806703da07e4051804d0a5a06d401f80790a1a056c0f28c3f01aa0d6c1d580a481ab0d3c3a786dd01aa39a465b404d809a342429681e5035a31043d38c9e809b14b40f28d05188a328c686815f006a01ec02681af216634ac699829b20d232f469484ed01ba006a051c18b0a1a019c0fc81ed199207946508551014634146228c431a1a00d460281af216634ac699866b0aa634c465e40a3994215440c5850d00ce07e40f28cbb035a300c6208c9f0aa600d403d87a901461d443754cbb99923422650c50d00ce07e40f68cc903ca095c65087a90ea20d6c1d58cbb1a0206b40528c3e9a0302946204cbb80ce07b469a4ca1831614340f28553194234146228d0d006a06bc8598d2b0cd634ca650cd09180706f40d68d11188219ac01a90b31a2906d60da8c03035a30020dac1b5037e3402621c1e51a0a3114651802f1f9115460c5806703f207b466482570aa2301469a81bf1a1130160f28c0117c62fc43d3c0351f9115462a8872f8e5e1e9a2a8c50d0aa2165492e872f0e9d28ce03381f71a851eae1b080e68497079472540679992340c0f280671c96347a033c58f1992340c12587ab1942062c0de81c11a4214140d68d0b0a5a30141c383571a3607945198d25197619ac01c80670aa6310c698c7a90ea238d2650ccc91a0607942418cba82f30104296819902f11eae6648d030b1e07945568a89006a05bc0f28cc91a06163c5568a89006a34648598d250a16092c602818b19760f2428d85271a42347c1c385ef1c6a1d543d58ca11a62047271ac023070e0d7492e8413075638ae07580131d05351e28d90689943062c0d781c51a16348429683870bde1542125ccc91a06163c0f2802f1a8e2ab468c8a891a9606c4685824b1f9232826a5c1e5005e05ba6a3ccc91a0634fe0f291189a2701b4006809e8dd70eac1ad45998dd61662664c1f31a4d28ce0f290b50a4a41a46188a3319911cbe3979148946707e465d46ed83920ba2281c02f22d1025e27b864680cf079485a83c90a0614840f29005003e00e4519816f031606b471581f91a96351c69f8d130a5a01042a987a90f561d44376835b012e019a715cd231a42347c685925f070e14b47794d51837a1a0a69fcd4b070e351a519c1e51a7e00e41e4851b0a4205bc0de8a329a7f00e40f281f91a4a0f2428d816f1a4206f4698c66b1a3528ce6a88a331a9534760f58d1c956331240f48c42955f07940524aad955a08140fc8d18955b348c0f58d309513311462681ed1885292e0498c82902b11bc40a89a9022a0cac5844815902a2cb45448798902b24d440a8a4b154b0c5416d8277012647c40924815855e2cdc25c8aa5062a0ca423782db0d32047c19289350612433c1388b33015a1f0c21e8f0f1e4e205430c8b05165611dc8794aa5926a09c41578b371c6a2a3c3a18e9b06660c54092809314960c946f34417882e050a157c4b306360abc74d8ecf1f0a42a254ec27d14090abe38187c905a21894157468d8d1a3a8a549c1150636129c7154a8995aa134c0aa87931e3a2a2491489a895133b745474a7f865e492a539c7230fe61c7c3b980b10b8a402250ec51306ba279682b816a80bb0174842498380c20332485cfd108b121662e78fd690af195c75248558c4619347db47d584ce4ac21a1c31906851f3625e840b084e18e489d86bb00760ef482947ad859e3c623b0c32f1e511d6619487578cae40b2383cfb10d591b96259901a8da30c6c47346a7823e127226ac6810d0a28a41704419895a10621f5c2db055f3c3c8ae412b8efa12247e241078696035e7d28108815b1f243e887d31d3639fc3a582cf024a4abc084400194e604ac4858107151202540008aad08f20c5416781250e1a1c443898e9b13ae3c743b4874302120154030805f14fe27942b583f315260e7c42d835707360dc469f83d28003242c1f5806114fe015c02e8a7305b6041c54480950256035c42c8855062a49b4092870d0e221c4c4eb87391e3a1da41f982af21fe2a4c21d80f1073e216c1e98513015a00021f5ca7305b6242c0838a89012a0c541c5cf650249041e539812b01ae) (ReplayFast.packedGroup 6 0x7cc5e24bc19b5a37040f68dee94ff4aa41a44a67a2b242d48b64a6380c2298c23d886a94c70d441a9805500c246344354a55816648ca2aac45d0aa922de2e7813691534594894482986a2002c00c80150022208489d8828914b129c25984ad103d228e25c88a188f228e244fc351116644ec462481f86a2207a43ac8b910ce0404453481f916e44ec45444ab86723f0209bca6710ea12ac38088a1103e04dc91488a2826f228440f8137114a21d41a8913b113e0c542568f489143228409b88a5126712e442548a78cb6298a255c8a1026e229425c84ab103e212e34c8bda895702fc43a80f3065e414209bc8a110ea2f045f1889f09561f643ef87e5017e1e2c3a588a71096228c32d847914c62954077881f065e29fc4998136895721d418d8be3113e12ac5e088a110ea3a3431188a308f235a44258a61103d2f8e52f88a097830b3c43a48a785b6193484948a19782229c43a87ad11412f066078bc11d96212a5e0c8a1114a2f8c5e04c0f97c6228c450908d103d2f8e45091bf103e2f8c45291031f812f8e8ed881e97b7134408f907a97831b944514a67909627244534a65895a0cc47584a63899611e48bb41c7838e49c2530c65b14a9297e1a8800b0032296e071915894ab13440809176949f0cc48a54a4d892e124c22c4a4198ae319c0f98c80947f17245704a19a3d2049250ac4bd1e11284e1958f7f138925ce04d8093126925b62d4919291db11e4340483586423ebc70a48338a4a407a3f4c1c323411f360628be28eeb4684340407b80f643c4875459d98e2315c0f38c6687a70dcc1ac839f1d0a25b41e943b38ed20eca1ccc39906a244ea298c8f5085e3f321ccc4750b3905660ac85310dcd0a7e0cd8d88836709cc68241118d321f3203ac075107a12e401888ed022206cc50f847912e6284c3ba8399053d1dd65098061106620d489d86390eea0d5c3f48a15202a285e165870302110a7e4768a1300c211b450c84ad053e489c1fe83f7142a39dc5088a16853f338414f8c1a87330e641fe82888eeb44ec31c87d70eea0f042ae8fbc8eeb44ec31c87d707821a043ba86ba8733098c4768061142a39dc0528c4b17de28640e4839892e700c447683ff07f2489c73b8972836700c4088818b11da0b6c51f8a1307fe489c1fc8e77014a31f464181bd036607240e58c5f18c62fbc6858c90947f00c416d866911da0e0403082e5183a301c678435b82960d6a510c6390d7d050e1a48fa5028525ce05283eb851231f203ac83d00ea27241f548fd8d26483a1f5c03112e60b6c47e827107d60ffc5208061020f0c5408343eb806223f4138897314c2288452083f907e620541f58a4c94430b6c2378417087a1f0a495c115125525ce4b989c914ca11e44ba865b0062044418a82df0d0a186431c8eab14a925ce7658a650cb600c408888fd059e0b7c51f8271051236ea4b8c70d0e22275c78e83d3087645721f5c315015a293c04a8a55162a049430c87111e3a0faa3e8c0e719e11f3e1b985c521fa400220bc0610a8e3c9c3e787d11c9a39fc20b496b895a3e0247cc0ab1c4523de0308cbc91e319341688972919338a495c43e7822a0c547964075907a00c403a814b00ea23c476988c911f209c41f348c980ea23dc78b9181119123de16d864d04c60a248bf83f711922f044b543e792e223e40578ef900c246da1adc767219101d60188a21065a01d447b828904e20ccc6e14075865a1b1c25c84cb0d320ccc7bf811f17b61274042906f061636bc188835b04d6090412380751b2e37dc0be83e70aae17921adc32d1b860d1c14387411dc229241ad82db2536376c12c81b31b2d0d6e167835a949311e42b3c65b0ace0b7c3444a219efe171c2f386c700620cb41398d0d027e23ee9508df6907b00c441e8a5b11f6298c16d8a5f14ce19341968973862a485a41ec83d12e63ca41958030907b28840188a4914c620f41938f79181e0cb45334a49944220f40188327181e2922689c0951c2238dc0924d1184e244ba681ca7f1db5297e4e48a209493299c47d8a5b0ec23d1c4b94a3f88f2493247dc031059e0c5451f87031e3a23ec74d8745024a477404a8a5f07fa292251fc10911f6018451f8d03062a0d143a18e9b024a02541fc8a489a1f3b844eb85c522e1340e194875714ce0cb40184a7381620a0c824843b1c4128ee2e28a7301623d3251bc59114a123c668188f1146e28ea478cd03006223c414185e71a1b0a2469a4d0b8a5a14247374d059ec21b32681d09b0972340c6824033806638aa682c3f91492029479f88fa9a0700c425c8f249a030b6c7ab4cc98c9a2f02375c32f0dd528de47883fd1e8228da663c115211d0e6631c913b0d060e643f44cbd859e3ae265dc115256a1c1265cc46d1e65328e19586ea99430ce46ef4c9f89fe42ca64ece5b1fb1312e03090a723ca44ba600c115015e3002621c009243a3f0a183c307061d31066c88d590542362a2acc6590ab21a2261fc28f0e6e0aaa026c4bd081644ec31c84270d063a1c1a885190076487422886590caa47cc2808f7b0099301e0169034980b12f423a86391e6d300e7808f88980309d404a901897e711d43444a4780c20dcc05980d114360f5a51ec43116d928ce32b857920e61b523d3c02d01d11d4602f838a8dd7045436ec4631c59167689d8639097a321c7f545738966))) (q (q (ReplayFast.packedGroup 6 0x440608137025e0e121e7c4451c710dd64e488448173272400040b18126033a02ec0b100ba0dd405c40b1817200540088bf101622112066c00b002201b400a80a110e62004763886a816302c405c83cf023e100406643cf81720f3c214c45720710336430886705b611bc1a88d01019a3a0442843cf8172005400883cf066e02ec7f043cf908a02c433480b909a2199c26f80b10cd202e4268866708e2116c08f84011c3a0ca4430885110ce0b6c42a4375802a00445f88852869b1dc43f687ce826b0d44005801901c64704214405d817202c409b813509ea017444486ef1c2a1e3c77085cf08f901762698135016213d4377813700ba231418d87990f361d2c16d834506520d3422381551c390d363cc86ef118a0c6c16d87911d9e1294346889d073e120202ec4f50dde04d405881370c0e11cc02e878f0f310176770864d09a619a423384d1098a055476e8bab0cce03bc3c2886106ea119c262834d094a1a3c47a90030f221e4c2e587fd0fea3b3c1e78f1d0f3a150c08b81190c36188402e460789ea1bbc05886d70c0e223a377c4bd10951b5e09b900b0161181e196893c89eb04d405881370dae181c27a864d0f321e3c77086cf8b9e0cb436744f5826e02c409a86d70c0e13f433484ed0c7e13e427a8877110a188c2f285cf1c051b5e058846706aa10348b786ef10e61b5c43b46ef86aa10348b7813501621bbc3858ecd11311c2e058864d235204da377c355081a45bc23388b3113a1b5e77f910a8c0f22244598d01118911f632690030d9e0cb44424135939211f434f8bdb093e02c42338b6d026a04dc42884bb108a212416d839f10c212063cd874b0f1e275c18d8ee7071e094412783d488fb1a7c5ed849f0162119c5b6879109c604d44e48f6b10c104d634f8bdb093e0cdc08f80b108ce04dc81c86d708ae170c0a480ab16da1e3c4eb90d506aa10348b789c9109102e605880b91046119c09b800b003200540088135105612945b6878f1dc2204c16089c910590b062e79002826b002c00c8015002204d400580190582206c21280e50727053466542c1a016208a09ac2c1105902e605c882b016219a409a8a5f24590b064e48812826b1004089869909720d448b686bf10420c447b840b986a2002c00c8a5b0171033632682c10f3902e605888191a022082058c3930172033409b84f909ea11f405885db105a11f441285c50016006452f813488fb0ff440e83ff00160054050814b100502e606680110726005405c81370016006452f80e5016a326a200c4cb06aa103425c9020816302c427c84f50cae0cd62ef9260819b033420088b908fa0cd4429447d819a02c420087571171100606683931046100409b80b501e604540988405948a1c6a200c0cd072602c440f8823114a3ac41988822872703341c98f4710a50e4e058839308f229843fe800b0032297c0728351002a000442883fd07fe02844248c39108d0e4e0588a5f019a04dc27c84f50bce46fc2ed88750b8a002c00c8134867b42643a2413581ca33f2066c7c5016204dc09a86ef019a02cc1c985c3026e0cf432b902d06521c2c40e882b21aa289491b433d8b8604dc23e881d105620b4347833c87270e4c415928b0fee23121c9c39308024a2c4164401a5162224195848087271fdc347881d0b9e0cf6251839f0fe2250c364878f25810336202813509a604dc1a88353080211ec2b2839b00aa02cc352833d103a20a4251845d16da02543cd86fb01990cf61a8913b0eca386c19e878f0f360e4c37d85c3019a034404982630c0e20ea3b2c33d1131101626984048ddf02c43e2880f026e04d4269835106a6224c4398885094644ec43b845d012a2db43c8879b0eca1bec42d915f10d611ec20285650736015437748938f8a134c20280b10f8a230c1a8913b026a46fc407813706a622dc44f889d1c361e443cd87650df6216c449847b0aca0e6c02a8d10916f1f142538135026e383c3c788b72579230e05887c5101e303c43048bf84e2494a45dcf23012a0c44092480f826e46fc6078849101e219a446c47b0735203e2528e0f24ce1e3a402c093187904d609a88048fef02d42e78331085a3d3209ac1371002203c3fb84a3073e045409a480f89a63d1c3fe47c5816222ec00880150f8a02e43fb84d3070a04da3e2c355081a45bc407846911ea1e4427187c5111a0c5a346c35109763c243468bda917702c426981550016006444680e5002a004405d81370166326244dc0b523e922361a8800b0032038c445c4bb22c1209e18d9240901b03cc08a9078816304dc40680b11102315c45d88bf1116226c53988c3104d222e45f813701622034005801500220fe4446806d00c2230c41380b91115230e76e885e917f04dc0588c5711760d4400584f909ea00440a588bf096e2f6c34f83f91186176c446806d03a2171494e48bf829620340588c571176002c27c801509da226c050809509ba212c45f85b92079315e406800b002a00441fe83ff11360284446806d012a0e42058c015002202ec05888271efe217a058c80d116a04dc0588c4b81e630c608a8fdb1c29303e00a801117e302ec7bf488b81622fc2212c473097a0d44005801901c61092401c00b002201b400c876701ca200c18b8ec71115200e1a88cc518620d6404a88028c0f16b43034be39afe324c0f88db4978b) (ReplayFast.packedGroup 6 0x196c23c80e719822c941ff8a4907ee2c041b38a0300e60b8c58f827d17ee2fe44f285ff0c06009c5fe8bfb0b9611f2660c2cf050633c408382df00be280a619cc3325222c92619c3ff1602018416d86a5226601d413b8106981b045418a8f0c8a632cac29883168fcf09cc3f34531859e09c419683490e821d247708f070a622c8c0a1c3170d1e0c6c543832d04e230cc6828347164e171c2e78741164a2c7c7708a4907e63f345018b01087a0b5c0a1494380be041a3eccc0d1fc512be3f082fe8763171434784af0b220e7c4a187630fb20ec265ec00511da3f0a521c2f90fc212724f2c061059e290c0694615809e112424e83e523b10d7e4f2835e852b134414a923f0c2a1a9a64fc0351fbd326e19688f0993301940834c1d859e27725f9c2eb18e52fc6234909694832fc46d38a4103e235ca5ddc2d51c2d20964128dcf1ae20a9c6eb455389d6154a412cbf31aea0a846f2429f8b4e16ac89d8e9500763ee482941bba34a42cc35e4041808214b486c41a79b8e36ea0d0c6990619066e0cd8dc1246231f20cdc8251b5a080463741959776063c6d18d8904aa370a0c7c18f1b2e090c6c3418f848209246d7418d832a066c0dd818f1b7606346c9418f831e0a7a0cacd751ade069c0ca8c0b0376356a0cdc1a1183a066c60d41a183424162636d19d18da47446e04c6da15a07a46b74c699ac231a463681e90406358a636cd6d03ee3572634cd61217a08248be4695897a1a5431a86be980704540798c03024d20960f581e9191520864108c6918da07ac4124c6d98d236ac1008c6c98d3080c10281ed18d1322620592c29903486469a481f803a34f204ec81f013931e625e8e4b193e2852632cc6503d607e466f4c65986a07b461d4c5d993e3c220f3c1e703fa31ba62acc5d1add027604e8c550416468a62acc5503e63192639d28119a531c619887bc98cf03cc89f4c5d9b4607c463e4c579b92082c63e4c5398be35bc0f58d64987300b40714bd399fe33c41538cd294331494834486185aa11bc50c485984c644740ff81fd19250f3e1e78f748dfb1724929465189e63972327c6990b3712fc9154577897611d478444c781e638547ee8bd30f26030c83f4435816621621d6c32f1f9a193c32884350d1e131c25981150f421f9c43092bb0e363b3c37e87f50aee142c10283ad0b35218608a88608e0f1a7c77846918b221c1a338c47f0ce1122e348848b0d5922ee70d87911d3622ea51ece1101e63f6a3b5c6f10dee02fc3ca8a3d0261027640f8d6d1b4207c463c4059824a04a4084801f0232045c02f805901390b6604a87150ed6404c16c4c3384e20cb47b08fce981f12cc04a85910e0e0b625f9c2990536360a556c1e320da048c24e4a89955a2a225f8ca4103f2082c6af46db88961b6a5e5c4bd2399155e22585571d292eae2598f5896df45b41c68e7a961338ec8534803866e200a539c509034a381a530c6310c2d296e0b182fd179528b600e8c4d1a4607c46834a258976274a50ec47508b105061678cc0809711640258140939f129c93c81248e0f121c2448707076925962318ec2927f3d54073493d9afa0a646e8492788e23d52483c003206523d60be82c691db00147fd48c58a820b221c5c0610715230e23a85190c761a0245cc4631d9122de16a862719dd146628c85171e1122ce16a90fe89bf137c77d489f829e350a44ec65708f245cc28b86889133189485487e30fbe39fc3c590d08f5f11c43d748938a7a0dfa447c4b323d521d601c8fde907b08d485c883c90cf32741634861865e459c7e6485b868a3b5c493874890ab0a94760413f827e0542429c40f081a4192428c5250fd21a24322484b838a3f7a424c40b08224842423c1b916dd20b6299882c9077103c20585170cfa1912416c40f081a1454831482b8afa177a40dc6b5103520a620584110f4d04b620584110259209e22091ac904b07a4644482383ca07b41e48c32904320844118c6503ee31ca411c20d03f2367a410cc791b4207d46df481f903e07f410281eb1ac5207e40e8c5d03ce31b240ec1ed03fe314a409c81315a9206e28e84328bbb139c27485dc816f004400a80b687cb133422483e50939204e40a8b34901f04fc0a54301896e12e489e42ff86020bfa2cec59d101e359c0f58d5e901f07f40f88d9c9007047c830436786ce40fc95347fda0aa28c213dcee3200502c613d80b086bb0e1c1ae4667895a3ac2252c2750ccd00a601484a48feb12cc413470988da3fca36cc0291439155623187088a2711c436c44a3894615521afc51306bd1fc632b88ec8833118c20c46778c1a19da310c6a10c41043e352810e8fdb45ac02e47e9805e1fa23f0c08923bd1f5e25d87d68f9f0fbc02e47c587e201723b2c27104ce00c2385c46b139d1b5e1a7908a8d1b11bc584446188c24132333c0b3230d188632f91fa8c3712e48674607896a25922ccc03901c50d7e014835e8a87139c27986590aba2fcc323450d8962143424384851ede0b62286c4b1012a0ed47d9876909121f8435644f5812a448a26fc93f0e9113163508a2c894b144c86f816a812f13a404b4481a23e334a23ec50d0b320d7a126cd351a2e09346aa4473894e3bba223cf3908ae3c42200c32b12fd0e16196890686b709dc18c8346826f129c41a40c188d63fca02ec05d025e0d6c00a805d025e)) (q (ReplayFast.packedGroup 6 0x1b2e8df814b0d951d860aa86ca8d9b13dc2ef46cb8826432222dc2cf069510063a989b886cf0454256831502522594386435b882605321a4c34901971b341a487d5019626bc37187230fe60cac45788b10286179c5aa8761075a2d4c25c8a3908b62c8a1a4c34901961f541b389c912fd0d263ea80cb06920d9c4d9832d13560b6c4ea8271062d0d263ea80cb02860d241fb82db139210041ad86cb068622663528765a26601d2365c2db06b62a1c1a2435b964a1d021a4c2db06921a948998075063209941a58741017e1b8c64d89b286930b6c64d89b313962d5a065c34902861f540658f47153d032e0658b55066e0fdc71888991671032e19686cb16a644cc1ff831714a61d94586809306b601843a38a9f0dee032c7bf46cb865a0c6c347831704e20d1c3a08ee10d9610f421787c29133170c1fe8317117e009a1a4c89902861f541a4842982aa10a244cc1430faa0d240aa8edd19362a8a1a4c349066e0fdc4e48e310b860ff418b802704e2494c548434986920c5c3529133154a01d21a4c31704e20b6c1a4832d16ae22641c74349862e0d244788b5686930b6c138834911331d0c74d8e7311312d260598f5c8fab2b9c3ea91f7132203cc5758331218a1c7478e88b28fab47dc3ea8f4714dd1f56573814316920ffc8998abd062e01843ea86f51e3a3e623eac7d500612d265758ae71f2e2ba2591c2cf23f9234e1678106913312cc44c4761969226bc3b08b54919302cc7da46cd93922a7a13dc115066223220a1c27b0d9a2d340a18c9b16a1050e59181431256234a591c27b0d9a2d3459189ac97fb052c84d4b23800227248c08b509257047c34c84b909960cdc7a586db1c62112c33083ef1e791b3613d892b153e27245aa831705060b3c18a834b0e821d0c7708e9b0b8e0cb47c286cc934703cc1678eae925709ec0a188d305b624ac4d18b2325222a8a591c699097240e436d864b07f20c5c20b8a7c93473b2c7bf831701564a4414182db1596041c3a380610dee2c447118cc0925709ec16d892b134609ea3cbc3130f2e462a4d1c9c925220b6c61948d384f6234c0008b471e263d1c4d64965817e1b8a469c27b11a62a7c5a48e150f1e02fc0aa8edd0dc626ba495c92b12fd234e13d88d31c2a1e6c3a588e784e62b2a469c27b05b62a6c0aa8edd125626aa37ec2750df909ee5378ae515ce09ec4e48aeb0c9a0c5c16a8417157a234c1f98ad691a72b944e48aeb079a171407387f58bc233f23f3c3ef15ad136e38087031dc23a6c7c2901684f72b8c0aa8edd1345050e0a1827b153d0e1618d91dd0f2e303a13dc1430002050c550827b02860e1418b831b05b647743a18e9b181e009c23e83f914f90e160a1827b06360b6c54d88d31c2909ee5378143870a09ec0a18b4f16a627249488b5682870e142698965003e09ec26d87911d9e050c5a685910fea27245aa4143870a09ec18d81431392239c5a8414389a6259426d879b0e960b6c0a1427b894e09ea1c2cbfd164633145a98b4d16921f9c4d78f7f01560c5c51b8283004e0fe4586806101a21bc47708384998b2ff45918cc525222d3a662cbfd16460c6c347832d25052c8e5738ae515d22b8c326868f0b8e40043f786f70f762c8c4c88f7f01560c5c13a8fe71f8e2af4660c3f9004d2fee1a6875d17f52ff65fe831713922d2c5a88b5716aa0b6c638c28306360e3c3a18e9b181e009c1fc847d162130ce49589b28fbb03cc13987dc97fb27245754bfb88de01847be4b25817e2c925fbc33118011f6605787d921952cae32b913922b52ca616980ec964f09d404a9276829b0534864450d8b221432592c97f101a2a42591c1151d3d259e29986889193232479040d3824a259c0694b018a8e1ba61b982750dd1281e13e8a0688cb01842324649816a1922233d077257109ee4e48ae515ce2ba457584670b8e09ea565c315256d193e192864e952718645d543bf86560efa543c31b1541293e7968b56909f31dc110c22118d9007e00f84d31e8e213a4d1c469132203cc7ee80af062d213e4d1884f003d225e16783151e15213e4e48897109e2d524d1c01f09a63d1c4d14a03865a0b3c67549a389a6053c4e480e71406225c0a08aea912f225c7f283151321225e25389a3059e225a501c9c908d2129c16582df14062bac4d980f3022a0c547824a03859638547f2879b1322481c4ae49a3894e3ba444bcc7113210166169805884c309d4130484fa11a26ca426c32b04e62a4a18fc4a7149d03d68808489063d007e70a879b0e961e4474d84a708d2213c537884d059e0c54261834b212e049409480f101ea007c0648119256514c60498124898f11a4263443f86624a1a013cacb062a0b3c0138b231dce10fc1968b2a880b099c63e414384e60e3a013c02716522b2c29884051346050c214c4291e71050e0138b29080a268c26e8acb02862cac44ac69f0db511f618d91dd0e8a3c740308108880b0c5c0138b29022a02bc2028fe2804f11f45958acb004e2a1a23ec69309722b2c23e89a30db7047c268833720721b6c71844d78b8e09cc26b447d88fa2c8c21f876116550efe1df83151da111f6501847d112a225c1978b011652431458fce2907592c061b38b2708f204bc7c5447d88fa280e21f8b2a88fb2a1c01387e7165110fe4e48a8686cf0b6c21f8316804f0c5c3528c33164e) (ReplayFast.packedGroup 6 0x3a5471f87ca8d23121c44745578aae390429e84588ce7274c3518e3f1d2a488a317d1bf1e8e2a8a316c0950d223a4a30ec52f0001159630c832d1d79094e32d84750816094c16145558cb60b7c74342798dde09e2200c65b08ea102c16f8e7910cd0f4e18a834686b71e743f2874b1db10d1e1678345865a0cf690a8ed7068a10f42178fa68593102c28f8e5484f3109c088d21d084e18e425e840b09a2047c34c81110d7e1aec1928e53053e108a129c2c905be0602088c4d1023e0442128c4a7156e2a1454c8e1506360dcc167878f0f221e6c8c289d71d361d2c094834b090e09441e8415984f20cfc2618b5a81e3117c1e940d382b21cb202bc33d062a034c36588c104a6255402b8b6307fe2c6c1fe88f71025015e1678463095a0a0c8ee81070f861d0c030805701e23a6c27181250832155431786d684a70c541a384011c361e6c3a5878f065a0d6c22e80d3095a19cc77d825311b110061ad834701a61b2c95189c486b70c541a3835b065a0b3c775435b8d96034c7a38ab4868f034c365833d16b9094e1298d028283196432a896c81a7034c1ad81410596034c1a386cb0aca1bac0a0834701a610041fe861d05be18b44d3895f252e0ffc4cf462d88c640c230ec46301a640c44c3440188c6050416580d3062a3ba420045658596328c23182cb0826271c18d86cf099611e41fe8a39135212344c482df01ce258430e912d0c5a3d6c2b28191034a060466a46cfa1c226ea1adc8a306b518764b089a9252e26820a0c0d30296104c07381408abf02542af43b5813624ba143c325050d0e8e18a8367865a3bea076cf610d9d034e1a3836701da12e41ff86a507fa134420986992266047c18c807501ce0ed4524807302e2034c04d83a281a71874912809301a6018402f89fc8c3b2494472816900ca2fd21dac6a500ea029418c8699097212b430e87d5024a2ddc3888713093a1df43b4839d083228ac1da461d9206024c13b80d300c229ea2afcb0902490b6616c8a5881db0d1c1b386cb082603b4073855f08264a3a2afc65b02020ccc0b08a49114e047c1fe855f0c3210643c1871707fe1e0430e892d252e23aa3c0ca0505ae1f7a2afca490cb6118c1fe8479098a3d441ff86810d0a157c16585011c7e1f7c41c83150f0120e64ab88f716391e06256862d19ea1e04193828f03c20c3a3efcb37140a2c1449a8063225903b61a3836707fa1b2c076861908321e0c3be87170fbe09f43ce890f151a187604a92ca84fb2adc5478911063623ca076c34706ce0ff436583ff0c3a0c541a383fd07fe118c076902b059609f441c9031150520e62318eb9232a1a3c764427da0622a32076c27d1072025409287111e3a1df485389df05ae03b241cc901252e23823eac09b1ced09f654689e104fa240a30ecab706362a3c4888095024a1c443be90a715090d0e04d81251d361d0c1a143678d960d1c1b3833d1e8e18a430e88bb122118763148699151e27647c943678d960d9c19ec32d06790d9e21b8f47156d0d1e1a38367114618741a383670826039c25c847909961a64000811f0cb604047bf8615173e116230ec34704e618723c2c33311f63dfa30ec41301ce18723b0c095186d1d4e1dd80a48c3b33841448325062a33da1eec3dd1efd0d9e1b386cb068e1d4c30e8e1b0f223a6c22e832d095a104c0008f47029e039c18a867319861024132832512dd0d9e3a9876106ce26d23b0c7531e8e000219ec2cf062a485c1a2843d0679187630e82cf062a2d6c77584c3023e0ca4077815502891d4e3a986cb0a5e09cc3b089651c351d861b389ba8ea71b2c29786291c361e6c3a588968c533d1c555461d96b64a8c4e0448b8162171493486f0874730f45cf910d014909f613e861c870b11642a0928c868f1b2c2098347086e0e145b280e706ce26fc19983a305be280a1d1c2cf08c6253c50787d512850e163658761068e10dc297895709163dfc055831507422cdc1678283020e01841fc8b1c825712b4095434780020d1c365852f156d035e16b805f01ae47721c1c3190a6201d21a3c001063606cc18d87610d9612b4488828307060d1c3a187471d36138c76786f7181e2a3c2aa84b71f0a04941ab86ad011a163c1e583a307f22a645a48a8487070e0c18d86cb095a0ca41c282cb05ae27a431486190257455409584188c533a5c3418fe10a8a15ac0558a8507421ba454783ef15310e16141838f070a1d145478f1d07f2465c08443838d960e0c4c4461d85ae017c2fac0d7071d14be18a84c984e60cb45919205068d122e1b389c6886f118c3a9439586360e52203c68f06362c8a1cac68f164600021c1c11509920c6c36584ad080e118c75581b501e604a430c861d0c522194431870d0e221c4c38b8f1d0efa1eec3f28eed0216155424582cb067e0b5c02a835713d220e45428383070e1e142fa852f0729094e12984368367171c196868f03652c8e2e3832d03652c664e48aa6961b0dcc552c9d71f590e8604a83a11c452a4618d8ab294a70fbc1fc8b430c922c623d9c45f0f6516d62da914286330c6418d8074943709cc92a49cb9f6a286c7ae46cb93921b2c172926308261f424d7c9b716da259616783151f3523c6195898491d30c9483648bf866e38c2458d039066e115c7f048af866e047c18746cd89e61b3234dc69b145d1f5613e875311d1))))) (q (q (q (ReplayFast.packedGroup 6 0x26cc1968ed0829b2d1c4e48b4b07ce26aa08bc02b020e015c08b82511e2618740a68988859b0c5418987430e923a6c7838125226e026c4d091af135109460a6861d1555053689d8351084e18e425e84750cae3f0451886932476230c34086bf0afa3a9c1758a61243a140208bca9b060625fa083c02b04a20b3408b8c0d005609441668117020e0c540a684a708d20b3c84b8d1300c2269c1fd899e829b00ac12882cd022e041c18a84a70c51045e0838f13020e05344e484a7062a237446d868f06b6045c463435b91b6155446e41078bce0d6c4e48c0d062a252c4038809020e25221adc9c913721e044dd42cd84a200ac1d689c906b60c5408a84a7077e47bc16643bfa3de3ad4426895086b727242538315077e271c1ad88da877f27241eb83be87bb062c1af43d7862a129c2348e15059e1e6c84b89cf0e964aba1dfc31511ba06cc46b42cd859a253a1d6c02b00ae0c541eb83ad23de252c26b8944875b0eb418a89b511aa0efc4dc43d7939209421dfc4b30c5a269414182cf071e11f43a1899d22122eaa1d6c315062e47bc4d5425180ae00ac128435b865a137a128c251075a0d6c8818756875b3034484425184a226042538987106a18641d64251862a0efc08a8251094e0b34000425184a20efe4c084a70dd6232a1d6c97f1302129c465856512f60d842bb83f112f20d5c232897c872b0cbc1c5c0f3059e25621c1c315068e26ea1adcf13239e15cc5544303860600021a1c5f11fa61edc242875e867b13244dd4303822a129c1df42cd8656258a128caa904571f7400041198056053208bc2cd065a216a083c4b3022a3a241d6402b80ae094401581070223109c52f8110821b0cb42e38784820f0c5c35291bf020e0ff489983ff004e01d404a8277021a0cb403a8319059e0d0a083c3d301ce0c5c25c86a516a2041c1418315064a4afc4ff8cdd004e08ac3b0410d93ca2c42083c31700ea024c13b8b5113ca0e0c588871307f20fcc3b48027167612c48eb402b80ae00ac128405b8e860d9a027c619162900ae083802b00b6045c1fe83ff07ee043432d81011efe39240278cbd01750436086890e822f297c25a840b08f2134430e865b02020ccc7bf816107463924129830305ee013c879863b1c7e460c2a080bb21d60b1c00282df02ea0a2c41e410d951a01bc54b405b820e12d4205802b08f2134418d838b07fa0ffc1fb805b0cb6040419988c3193a2dbc163861905960d6a02dc3f707fe0ff402d831b096a11e4317879d0c32249c5b780990a320ca434182cb0679026693e8e2480b70c6c4818901120a1fe43fd82cf08da0e7c1b9833d065204340558fe904fe1dbc3b885cb0b9a3a6c5d58f1d0f3e0494315861f0212046408b809900b50e2e0158107072a3dfc32d81011c92013c19981610636297c25a840b08f213441d1825305ee43cc31d8e3f06fa02ec4768cf6821b12d47f08e2501de249c086861905c72eac381427f8d1e0f5c934876f0e021a44086843d1fed041e18b802b020e0ff4013809504fe2a84524831514120b3c3a8427f84fe0ccc52483ff00e60b8c1968c2284ff0c6c18b83fd004e025407382cf024a30f467b87110e26029411383ff1e3a1bdc6708a7d0212031c4c14107862e00ac083802704fe025418d8a37000229444a080e7059e30f467b8cf1044e0b7c5038ce0820f00ac083827f8a5e2d3a083c02b07f20c5c2038b0b04e2035e03088d2805700ac13f91bf01ae0ff41ff8107166e2c7418a837f859e0e2a083c3ff04fa0b3c083810884fb017c0308a0114922a12083c31b07fa1c0c78e8e9b0e8a049413e838f012a292454e40d7a37e035c5b28283062a0b3c1a581070e86018474d8b1d024a0fe404a8b3681af46fc268831b06fe0b3c1ee80d71666000404a865b02023dfc0928e67233202ac3868371154a2d0206bc4b306360a0c06b862d071e28145478743152639e21eec31b07ba2ccc200cb17071702541c543dd89660c6c141862d0bea0184582437fa37e12d452f847907f2102c3eb82cf09660c6c08f84d106fe000445e8b1702023dfc0308673015604247d58b410e02121c4eb8fe886ff1f5c18d840b023e134414180d7071e17d43a1806117562a144488a010c3204041998673080109fe8df8957063612d413f83fd07fe24d41fb892d12720e7c488865b1efe230c0558b6f07ba3fa213fd1bf12ae204425a8a5f0816047c23c84d112a20dfc49a82c90b222444080827f125a1d347df8e3f07450f76549876e84ff0b3c6f082df11d609fc64c437fa37e204425a8a5f0816047c23c84d10fae1b2c1fc892d122204041998f7f0ce6116464e804f06fe0b1c29b82df11d601cc2a58c24805746fc5ab82cf01ce0c5c6388b5107fa009c04a83ff187a2c44015909084f30b3c19e425184a2015c13c86d08747047c26883dc84f309e40aa8edd062e0e8c54d45658636344a2aac5650aa91b4612887cb02aa3b74368890f07470e8c70a46d184a21b443e5c1551dba2aa43c0c31b068d0e8e3cd874b074518be3f2874b06cd18a62348e15059e1e6c4e790970e9603241c7425180ae18bc13c825087bb196c1ee4251862a18a412891bf02aa3b74689891084a3129c8df81551dba244454782510dd7000416792568c5346fc31446d788161f5c25d86cf9c7e4a52128d1bf07e20fec12846cb8cb2) (q (ReplayFast.packedGroup 6 0x15c3348315021a204a06bc05707de016c06b8b3f16ca0b6c664427787120d3206bc05700b60fe4948828301ae2c720d9c14b096a015c33481b31129045e02b811700b6253c948895684e7392c5334117829612d4265840b00ae19a40d98117023e1a7c7bf8ead23c506ce0a583370d3e047c26584b5081612744e983a50132249c67485df117d045e02d890e81db0b6c2a48ff123d9016e157805780b6015c01580ed153d01e62ce8603148101be1fe892b0655016e02d8273022e00ac0d9827706320ffc1fb806f00f22cd218cc02b04e6286c13b81b301da2a2c55a80010962025418a832d164612248d94277862a045c02d83fd03661a6413984b5081603b40158ab5000209dc1968367023e1d044e98d0f152906ce02d869904e6045c25a81b30db60cfa13bc0ed005647bc4c241b3822e1a6435284b508e2132c1fe92bf00ea445413b809307d5016e18a81b3063209cc076802b1516016c55a431983660c6408b833d896a22520d9c0ed00562a44076802b15660c641398117023e0ff400084b50816132c0d98ab50d3e12744e9839d152a02cc2e483d50eee1bec7f383f915010c6613980ed0056261477b8ab284e703b4015890c821b02541a091dc81db00ac02b8349022e0c6408084b504e6132c015833d01da047c7bf810d0cc61a7c19cc6151c9104365b0810d16cd03b608b8319020212d426580ed0cc6392408f8f7f0d3e1852076c31b0056045c18c833d06720fe41f785e11efe02ac6de834501da2d8c58d8b4500c2172461440ed836603b459e4345929a06cc4aa40ed8b9e0cb4138836701da34143a08439090a471a18cc27300560c644e18115067a2d8419c811712a6411c38f877314a50c6618d833d0672045c0158319022a47bc4a68c2d07de24da18cc31b067a00ac4de81b306310cf619c83fd022d0ce61e9827300560ce418d89c916cd0ce61a283d3022e00ac19c833d16690ce608086630672384c650849b0d3a0d1a03cc27100562d1403c8b1a868f395c0a4433d80560cf404a8271024a3a6c3a1845a868b0f4c015834523de0c621a2c02b06790d06891874284e700ac02b827306910cae0a58e9884e7045c13980d4863327244e24273863200ac765831504e62cd44aa802b022e0ff45b182cf23ba1d1478e810900c20fe458d427386323b2c01582cf06562d8c1398341142602ac1d08954868300ac1a087471efe1bdc47c89548657045c01583ff16360dfc4aa4319822e0cac1a392bf06310cfe06a811686570cac037802b0a5e2532195c06f062a00ac2648b2f00b7025402d812480df0cac08b83f707fe1a94015806f126224dc49485cf189e1dbc74d812501361d92195c32b022d01be08b83f707fe00ac138806f160e2c84030896880df09c4015806f0b9e02cc4e58b02867b27244aa432b86220c6434c861a80b73a6c02d43138b9e2322181c3cd01663aea16bc615074a18f4713427996f213fc11c4215823e1a7c19b92930dde486a08bc1170f5a09e208bc117042a00ac4e28f1316b909e610a802b07a62d72128c31504f108564e482510056085447882d6842b085401583371c2e0b946ed421584a20854015832900ae0d2442f885d24362acc70a879b0e960c0c70b838e860700ac19480570692217c42e921b15660c6c34f811f01fe129c1328249067e090c50f82e5106a363c6c2861905e6085c62042d780563ca44c242cd890e1e7a14fc69f115e23a4401426b853236e2128c02b1631085608b8251094e11a410a8f13005609cc4d74251822e00ac5ac89a3136d08560158f131379045e01581551dba385c90041078c72045a081c619055500ae02b802b0206041c23c80d5114609ac10a865b0ace09441ff86850c320b34197829e859b26c44ae879d05ae3e0c7c742518596068210ac26b08f2035410a88a312fe2a1c363825084d711e406a82cd062a0c4c2b3830314160cac371826b05ae1c82181c31506050c4e06a8aa306070b3423c821506031d643de42cd88f228e424780d5114626c44d9831b0cae1b5419482cf059a1d0c4bf83410ace09ac4ae42cd87fa009c74d8125012a0c5a14fc7a114122c3c07990c505ae38ba128d0230f7908ae08a831506560e2a0a6c4b11e9d04ce71f83070a01041e083810300560352083c1030056228c02b802b020e0c540a6811513920cac0998a4f169d04ce0998115115a22ac5a88b1f184104ce13980f3026505364d689b1063627240d989b2820f015c0a68106842b127c51c414d84562a8208cc65708f244e418041078056015c4bf4103820e040c0a6811882b344ec31c8351022f11d47a884bd1e62045c213414da2760d4423a86391ea212f47988427243a045e14f869913b5040e083802b00ae045c0a681031e2627240ac83d31381068618a834482b3109c89d803b23e618e425e847521e6272418a84c90d320c5416782cd1dce25d419483250611040e0a68251022a27240818b5b065e0c541c54103884e487489d8351007623b408191f30c7212f423a90f3029e09444e48159084e44ec01d8639097a11d420586210341056608a8315072a0c5408a8a5d01e60b3c1c581590f861e5c2368b2d235e2c4a0d0c3510c9e0c942f181a120a6387c10a8e791f7e28345d24251862a26d44e4833c829b0944789814c84a3053425389ad062a383c3cd874b1392) (ReplayFast.packedGroup 6 0x43457a891f0c5a2b441f783f915ba2b0c2e283730bc202cc21a8cfd196a0ca404c410d8056247c57d84b508e213bc09a840b0202132c08f8f7f066602ac0f087af01320fc456884f5012a1bcc09287170fca043430c916d21e60a0c1b19107158501e60d5802b0c9a0b547cb821515ee248420b8ac507e60fe456f807915a5085625a8101023e3dfc19981e10f5e0fdc04c41e1896a132c32f86a10671076632f82930ef506ae0158aff15fa059e3128bab0f921c0c868414981da00ac53a8f9714ed045e30a830b061239240f090f30cca3d0a086c4b31d1903fe0158a7081db00ac53c40a9805625da037c09513d900ae115802a80b7199447a4057a0da3222015c02b00ae03b4054805b00de053c086405b8d3e0b643cd874b0f26015c253805b05b600ac18c825115960ca45f890a5022601542a281ab1c26098c17280ff03b22efa054c0ed01520b643cd874b00ae016c18c8acb04ca0cb44ba40a9823e0b643cd874b0f221cdc74d879300ae129c16d802b09863b3418a8319159603bc1a4832917e24294092814900aa045c1318315023e134402d805705b600ac172833d0d323224836830f051e0aa40b380a9176d03b613889c904e201bc10a80ed1301085601582e500ae0b6c3e840ed8d3e0cdc08f80ff0656133c02d806f042a322452b829f051e0c5402b82db06961d0c39b874500560b94037800111a603b485282a900aa278c2a2816703ad09c60378383022e09c202dc05b066a01bc192814f1f19094616c87911d36129c7af405b84a2016c168833505b21e3c05f89c907a60c6a19ac11704a10c6e37189c685a30d6c02dc25100de016c4e483d316bd094618a802b05ca094402b82db05a109c603783d31555094618a832b05b21e3c05f82510dc61a7c01582e50f361d2c3c98f1d00ae0b6c773834b0652098c7ce82710986016c0778987021242947f080550a8a44d40ec427180b6279a128c05705b60cf418d8251156e0cb419a8271121d0cf602b82db067a3b9c1ad832d156d0d6e3728056867b01bc02b82db1556237c554432b80de016c55442d7a1f631ca168c3251bb109de0a88d4084a30c6c0378aa8829b024c1da4133814a12ec88a411780de3d1a086c9c905a24802081c4ad0962009a05ccee50d7501be02b806f0056434c1a440ad8d32322c62f86b5192607cc5218c6e810b427c185406f810a12d40378bfc80f319341cf85c509b643fc21d8b6b1fee480c3b7406f80ae01e4042806f14be4a4425a840b099602b434c811f093a0e7444a805705a20c547c886a508e220540868811122204047df83331efe188405585010b1a0e9c1858939064a25c403a8973024901e602b846f096a02141688315015a3e44037807914be11c420584cb023e1a6444a80b904a20ca4000929302023efc3108133051e43cc30c909d20cd02e608f805705a20c547c8840b117a20544a88095024a1c4439c8f1d21fe00040778fbf06661884099828f020643ca042c05705b602e48c480570172021418a82db00de015c0568471096a052c74c88150962043446e892d022a0e2475440b9810a0c54037807901720f4c08b40b980f202e208bc05708de0b6c4e08815022a0532042c05705b6045c03782772312021213bc06f0679021602b831505b6205408680851259045e0378079067a0f4c18a805705b62054200895080df0fe402b82d100dd02162a390a50e8a239a037c471015a01bc195808500f212d402b83ef022e0b5c8c088cf04ee234216bc079010a01bc23880ad0656045c52f80571022237449681150d1a48a42a3832912221b1409087d31c79045e46b811712a101be02b82d105ae11c403780ac85af015c04282d706b64a44496435b862a015c16b8547214a1d1478542d7862a015c237808500f202b452f8471096a102c2658951101609441948001023e188409081010c3218f48338283187e1f22042c471010a052c7ba80ac810b021408080ad14be11c425a840b0996047c34c8f7f066618848b7929305ae0482042c08502961364056408580560b9402b82d1015a1a94205916f257e0eec525807480f3015c16880ad01aa01e41fe83ff14be310c1a3810107ee11c41fe84b507fe1a9420584cb023e1a648998f7f0666188424e910f00ea31e404282830fc20ea4278858114820acc822845880f3015c16880ad005601e21a6cc070a250d1e23884b516f20284476860680f311c425a83f701aa0ff4352840b0996047c34c9133093a0b94052807518f21f8403c434594364a220c8c1911cdd0d06102881c867f141c1ae433593aa015a197c69f115d00860108a7286333de402b42d98f32015a015c66900550abe51885d10ba6175402e8ea0836711ac93540ad815a1d9a0d0cc2b23aa031c3e640cf80fa1aa2056c05700b60b4406781b3015a18648b683570342015c334831512ae204c258827105b102b602d81b300ae0b4423780ad20ce1f4c3a5832d055d02b602b846f062a255c05682711e1e1c62056c31501590abe7bb8056819f0ff40674121896a11c4265840b21e6249c2628365024203f4141409991da02648ab80ba850704cc33288c48367033c34f83fd096a1b6c06a4117865e094206bc65d0669033e02b8117029606cc06b805b05062cc45b282db012a00047bf80ab233e033c1968a7e8507035c02b82db2522))) (q (q (ReplayFast.packedGroup 6 0x416c65c8add07e62b0a02cc0ad03ca0c9c015811701aa0d2402c827f180502b60f2832709721a640158bdb1efe0ccc08f810101564a4c14082cb05a60b540ec89f7123e016c04981250e221c4c3be86f7015a0d2420c8619016202e457a40ad823e1a64199929309722f6c26581e5081611c41398133191209f431e86cf0a020e9c05642819efe02ac01582810692016448f8093024a1c4478e810900c22b0c1f983ff15ba122c57a4281823e1a641999293020212e45ed84cb03ca00ac20584710c42322413e86190c7a0a0c14782ab0e761cdc38a8e7f0f920494868827f8126247a13ec471023e0ccc879906d061d09c60f2832700562bf449182d50056222444384b90996024c430812524da266c3888aeb0666047c080878b1e3a102c238862121a2042430c806121e62b1c7c8828280af013c015805714e1099601589dc80af079419384b909961a6401580571da6052c08f811101ce2e7c24e8753187a024c47f405797760b9407682650fa2079413983270d3211c426581330b3a0be402b426585ca2eec0158a7500b20d240f2832708e21a64265813305120ff404d8c8284a70cc47f7889a84a309442c9859515a5094657b8597159d026e01580930136245210ac7130dee4642027c04f02b700ac01841299d163f8a027c04f025e00ac0948215029e056c578825101ce0c946614251809e04a410a802b02b62bc4129822b805621ec43c83310456094457682cb1809094e0158aef05aa0cc41284215842a07840ad812f114600ac5328ae884a303cc08a87bd23fa11fc731422b81e60cc4759847f0f7908560f08a650691078609780d48253013c097802b15e604a457e81e111462bfa0f0c02b025e10dc06a8aea825303cc08a802b05aa43fc3808703017e3a6c09484b115aa0fbc4068ae082b70cc42b940cf8816033a089c15b15b9013e027811302aa00ac4c98edd01fd044e01581131336045e015814b1da6265c02c80d51321044e0d58919005600c40898117035700ac910406582c2238c032891282c3018402f89ea8293178467e81358b8e173c56d411794be11c408084b909961a6408f862106663dfc7488116822700ac0898976824318e4073411382260b9419281111231044e192811317763762089c04d1231021671f8084821b241c4e640999fea32e203ccf97128d0166326896a809f00ac03c804f132600ac0aa8edd14e1013e015804f1332266c015868f1172264425a88a0809f00ac02780591242013c015805915d229dc04c8ad3012a157c0928ac50e221c4c3be86f70832186473c83ff13f22bdc140805f225d026602780590132039c1f783fd00562bdc56f85c50fe9016604c868f11720c5c04c80590d1e22e4259802b021a009c316809515ca0494524871113e23c74594410d81320fe434788b900560ff45728abd0fce0dcc0b040598d1e22e40158a6e809f00ac02780591242196c0808e4906e20264015810d15a60254092870d13ae044c8cc8adf16d617141ff8af6822700ac5698095158a0d341a38390821b0fe401583fd15ee1f5c080888314be12d42058099158a01840f0810d0b8a2b7a086c7d707fa040452f84b5081611e4265811f0aae052202cc02b14ed013e04c802b009e040432d8059024204d40869199122a0ec448b410d813204d432d868f08f204342f381010cb6392425984b508f2132c0158915122e164435687e30e2a1e7c0898f7f06660b241f2825305ee37ba09ac02b026a0ffc48e41358056247432d84b500562924461891311c62dbc16980650c320b8c084412187f200ac3ff83fd123a1f5c32d810114be12d42058479021a078448b410d8056244c23681011c920dc420584cb079a171464e81aa80b3040432d8e490d1e12cc52f84b5081611e42658059021a048431681350e9a3efc015886f023e3dfc71f8614826b12cc31681010cb639241b8802b1572058456483e11efd04861b884b300562b3c27a80950eb6049438987170ed21f94355861922da0d5c7198adb06ee3bd4560410d82420fe43eb865b0202297c25a840b08f200ac0868869026a2aec0f0c4790996047c3394135820239241b8840b09960f342e28c9d026a10bc0d5c1011efe0ccc05582c7059609fa086c061021905862e28135087a32e4380870313ae3a6c16683d0826b1a3c7fb86c9090e29143f5410d8cb6040452f833302c20432090c10114be102c23c84cb005621f40908fbf06c218cc08f86d6824300ac43e8a5f02422b0202cc65b096612d401583fd14920ffc4618b6f0c322eac35587030fc61c54092809510da21c402c89ec809f013c01588fe809f0264259802b009e04d4000862d14d504d604c804f026a0fe41f7802b14d200ac53680610b8a17840a4ccfd180e30a209ac001009f1a3c259802b07fa0ffc1fb834d068e04d404a812517de1c5c03087e51576013c3554135805629aa04cc02b15fe026421b8aea813300ac57f80ed0056248c259802b1112221c04c8af90c5a2b541fc8ac702430184086c7d70cb6040425a840b08f2132c08f83330ce6048464e8619058e2eac50b409980560ff45248ad507fe01cc04a834704fa2fba03cc02b013201e45788af31f2e2bba04cc02b1332266c7cb899680f300ac0a48079069235e420c878309c61b143e4812b21a22bea03cc1ab005601e457d84b30d1e) (ReplayFast.packedGroup 6 0xc421e8446806310f40158e150f223a6c00088ff086a00c422d836114ee1a6419286392276166c1ab901514d50d8670a8793005604dc190850d0c320266535857706c20d5c04c8a6888b7134c227c1552191111e5dd9200888b302469a80c918a110f62698f46886f241c47680ba886b0c74298441788162892203cc91190619ac64b44019be637621d0d1312559051e2238147253d0dfe2f3837e86830b541d0428983260a22151c20506810a7e151829e82d314140b4435b8caa0d6a140c65505010fee01392648333162452d404183320102183c6a3060d0d06411834087d7113c30a43e78a8633a21f2c3231a850f562e78a4687a700ac43d43d18056266a1d6c85918ae44720f3cc5503ce314a105cc6f041635921d2c02b13250e760158afe86e3053c6a2436788ba4532180c4750d0106d64e48a7481eb12cc07a401d803a354a0d9c1eb1b690496030878b0eba3c7409240f59c2a1e4474d8ecf01e904960d9870a80eb320c6dd82051bc1009e1d2802700ea044e76980a5a37e052a03ac02709720e9409289c900ea0c9444a8bbb05ca026c052814b188d009e1d289c9024a0c440138669237e00ac0a587670152044c5374027804e0e9409289c917760b940da83e5028506d6015841306e1044e097814b06ce06d4015891f02260fcc180436780562b440dac1b5065247e2180c02b0abe2b0a013c3a50622009c258839d01aa0d9c1a4830107290d9e1ce80d507a60e94188836708f227243b6861900563aac4bb43678056265c3338eab06ce0ca46bc8f6d1c2d0e761e9802700560f4401883a50d3e04942658e13075a0e741728bbb069211c425a83ff019e2b0c48f834d1e890f4e1d281250cd20f4c1f2834887a704941d2802b07a200c40138669073a0c4431383d2873b104c073869f0056384c1728bbb06e212e41ff85ad0d7640fc1ea8cec804f0e941fb805d005604941ce802715a2195c3ab8e9d06522b4c2b990391319009e0158125074a1a7c1f3802701aa384c53543e7824a00ac16a8669074a1a7c1e8831106ce263470980750826190c07382e5116d0f461d281e5024a0c9c25c889511420e944e4802b14ea0c4409283a503ca0c9c25c889513920f941e88348822700ac089891e87cb12d444a80d487630ec456240758d4a01d21d8c3b112410f8e68b82411a690f86586876287af09d460d4129822a04a21d9c77f090e0eca1eac35914d10f4e20c8eab0f06016483842b988be0ae21e8c02b05aa0d9c4bb43c980562b7a1dfc02b15ed0ed6015899887632bec56f80c11331049625b812508f213840a583ada37e0e921d4c27502571724523412587de00ac1d483f9025600ac1d4814b0ece0d2409283fd096e0fe418883ad074a23f48ff8329036a431c4c543ad80560c541d68ac087530ea41d243ad80c200ac1c1900e875304941fe892a8257247c5618add0e12265a092c02b074a12dc18889c9024a052c3b384e1069211148168329036a04ac4cb4125874a27241fe802b062240e445888bf0cc2049419790f5069229d4095c12b14ed0e9626983a38622013a1d0c46f0c9a3e04313867080eb0c9403a439d805621ba1cac02b13210e4601588cc871f00ac4c5438b8056244a1c4c2d515a10e0e16a8af486ff04d451f4373a052247a1b8cd790c86039c67741479ff2051a1b3c0f3022a12b47818f88857312a4508412b8c4604aa0b8c2b902e10cfe011833e86cb00ac57a436380562bba1aec4cf05fd0d6e23a86330d01046e015887881f703ec08d43438b060d0a1a5cbb9179207f45c143438d322ab219ec69919110cae017832a86731474345433581ce330a196c20b19150cae73a8774863707940f140498bf6012210cc07f0432422218cc69321b50c56015891c809314cc0924045808a0122171c02f2341027e0f2809e85b3037461c42d1805627d2166c02b15d90aae23d80728553334414fc29919c90a2629685090a9e43a401241a58a1206945e380208507102c50e42818c663a1a13fc4f30a764a9213ec4d1121509ce34082718cb60b82115c44b092e1b4a112c5ff1ec60494950853b2071084e109907c82e30aec22c41698bd245120a6c521044a140a099c8cd04ea2652092c3e31c85045e6f58dec822312e48cd40bf817e02bc05a8916817f2334059898e81732ec44c6409980c211b43ae8f1d0131016601588cd012a2632027c04f009a015c67b80e711da07948088059191612f45ec81e50ece11c41398d7b18ee082c0f88def1b5a180c28f85bd077245bc0a540ad83ca0a2202bc04f009a33dc05688ed01ce07948088c8b012605344a580570fae0f246bd820b03e237bc2a68dac815b079407382731af623b401590111916024c04d820b124624841fc83fd07de37bc2598c071226247448b83c11bd617141b9834280b30794015891b02aa024c6618059189101e620f8e5280b323b4808405780f22522026c04f0056015c0268af31e8e264c02c8a6515c501660278057009a0794193802b15e601645778f470456264a02cc02b1e8e264c4308093123501360f283270d3212e402c8ed3015a0b7c02680e7173e052c23c80b182020e8a056ced30296079425c869902e2132c015811f0222039c5cf8cd3093a05a43a9880511c50166138802b015a016416a891f132e024c08a80f3024a1c3438880bf1e3a)) (q (ReplayFast.packedGroup 6 0x14cc00485150afa1404014c63301cd007e151867724c20c442898327045e04948d582a3004e0cf430883ab09e60794026801f0b6239f41c082db0051007e18882810ad6015c015801f206e0d9c4cc903107a101368d583ab09e60c442b78281057e013219ec4f3031615bc14080e684d735bc1358dba865b0cb46ed82431b510cb60ca82991baa091c6d242db82a20262151c125235613cc193822f104a184c11e87ab0ad900a66ba80291bb906566b282471b010496193822f024a3824151819510490afe015801f206e256a0cac00b064e00242da8535043e08a440d9247083e0f9c930819505e20bbc19d84d10ca50a8e00581251c121454193822f043e00241bd8e3f057e0c3c248811f104a43e4923867b004e053c15142c79e1211d45dd42bf824a3824193822f05de0afa03cc81b00f2491a15fc82521f2491c33d841f058d0496193822f024a0bc417782eb104a43e4923867b083e0afc163c2c905872f5c5de829917a10afe0058327045e2094923841f103600242da8539058e114c3294125824a009c8f1814f052f0c442894125864e08bc14b82a9024a491a154cd4105863422092c027231e19ec09282a3864e08bc5d78d411a120b2414c82f51a710a5e005822f0452079400483ab0b6a14e416382bf182e113422982f505ee0ef40738413097643cc6a48d09032e0d7a0fecbbd171207f45e7423d9d0e039a070d0e305d6038211bc00b0ab225b2104c00b215e16ec27d857d0d35078e0f18d7b18be08346bf41e383c60cb46f741e38412081c64941d198ca0a8c66b417398ca3362092c41f0981042e0138efc819b002c00484d4802f16b40ad400980560334269815f002e00240b2846901c600c42538817029e430465f8cb706220a647b440ef9a4e34240f88c5081cb342469c82a11aad033608d815f02ca002400b80e3004e49fa05bc2970551028611b8c6902b501b6327815a80bf139c882405d9b7636a40f68de08033444c0b780350475005600586bd067212e423c928480230c74027400b80560394005887f016e017c22d842514be21ac09283d2801701b4008805f06a2002c00a87c50142017405b83f709da00640ad81770dde0544516406d8022017c05b805d099a0d5417c833c8023005427c801103c6006605b805f097a3e52008c00b002a017c3e280a10032004403685ad047a08ec1428f3480db002c00a87c50142056c0368603033501b60ad800b002a017c3e280a100ba02dc1fb845b09da08f411d8173037a10940aa80cd05b6207a02fc05f00ba01b48f3854280db01b41e9802b06a501b6077805f80560394005801500be028427684f90b722214439902510fd017e02e83ef00ba002c00883d300be0fb4072815500da314460480c30215017e1e3805e821700ac018810a80bf02dc25d805f00ba0fc41f6924302aa02340e8826300560e821a8c0b7097a0174266835100160d5420686b50d7247cc21540b780560dd405b888486eb0dd422f887286eb1f3c1ba445f88be0dd402e83f300be220443b886b23a621fa22fc05d07ee0dd605b805f00ba0f4c1ba802b110a220443b88730c46128c43583f5016e00ac442805f110221dc311837510e613f4276863f09f216e478d887e88b7017c015888086eb0eac1ba83d3016e017c015801f110a188c440437580be02dc1e984fd09da18fc01881511aad02de02f80b706ea116c45a4375805602dc22f837507a6206444487990f1e3be407240b786ea03bc05b845f806224cc1e9437580560dd21a9c889110a00c418f88188217312c40c40ef87ee017202fc05f01cb00ac400405f8022002c077806b005620c402f80e481df0174266800b081a0d4c008845f00aa01b423d83f307a622942348b6d0f263c7408580ef08b2196c2a1445f8056298c072c0e507a62294018845f1031039602e83510016006452f83f301ca21ac5fc83ef22bd0e86400887b10d60e8470a4557841235ba2a1c02b108908ee410823b02b507de2a18bc11b4607dc6e441d180ba34d46a9802b10fe17bc6a783ed03a108f611e88a902b515563498a20824b049489b45498d3218e489d86c31cf2414a15ec2bd1c523d322a1cbc103d2080c6da453b80562b3229bc4bd239114c6015887c82e3014c0b8452f805620ba0b1c163213d147e015895a8a33087483e42c78cca0b1c17582c48a2700c40274511977a2ed45c4450d83ea36a2281c20d1b9113d61d7835e89e3020c836858b093913be7258c5c85870a9c6ab40fd9eaa43cc07e82c289bf10fc3e3429f887e1de214bcccf053e0a5c66644db8cb2259a26ccf7b21ed135e0188908899303cc28888b28967157492444a9806211f224fc5c71e561ed480e449b9a2e482c65242e38b46387c74a9250832f062c69a8d171902065c1718c0886fb129c5f8437986f20df4201448b89a61192243c4d308f911fe7a9902c88fb0c8402744658642015a009d15116d1003600a800d000a004c23241678642059a236d0f31c163d5205bc0b70fd911961828f3a88bf11a40798f1f1c1d04960928792888f35ac5b6443d897e48321b0c02b064b272447f4107854a19b2031c06314a9034613a80b301a1026688d8d38806300c421e82e51776134c7c34031887a00c4269802b02aa38543c98841108a23fc864810714ee04dc19086191a260262018c4d302aa) (ReplayFast.packedGroup 6 0x180400f42cf859e01e48df8296859f01e4167801f0846005c10f822f0c1e047c187833305ca31ca167c22f09010a4621183510522185a00fc01f059e087c188832f0a25007e175801f043e08a46708cf90486336a167c01f00f3009c1c9401f80f2007c10f8229062209347cf8512849b009c0a78d271a6a053c12082431a2e0ad41b840fd9a4e090c69a40db9ade37341508db880f3007c00480e705ca0b8423a80790d6a1034215845b22760d6c01d8fff0d0101e600f80e705ca11d407e8907001201e424880db059e24fc016824c81fb039c8508e0921e612ec8d54079803e0b94013831100f203f411780e5049b007c170818b01ce0b9423a840b0826241c1178229062219e4210867d03aa06241bd853f0756498428390ef0a2642da03cc01f05ca009c188807901fb053c8df851280f308bc072801f05c223b44838009005a006c06c81b901ce0b9423a840b0a3a19e4210841f049a0bc403c84d1078a03f203cc01f05ca19e4170818b08ea104c117833b1a12352403c83ab06bd093610f822900120c3c1488a4d0a7a093200fc1ab003d14c630690f88a0f2ef41af8bdc87bf13341ef43c5878a194a27cc027029d130e15a82e0890312046734469804e0fc601589f2879736941508db6860f366c6ad82a11b190b2612583ca850713e494f4237860e14e20a4c35b0505050e015803115e101062838387008103f623a82c880af00ac07e8af70642015c01580fd15ee0fc4018831f132903f6000869900560fc429880fd15ea193411b82cd0292009c25c86210022050c29b8995023e04041998f7f010a0f9e1f583d38cca392211bc031211a265207ec02b046e00c407e9103132908de298823681fb196c015869909a6129c0188469029e26541e984bd0c7211d407e846d05960c447b443d381e62b9407383d30356330c42a84c2846f0b34171814883cb07941f3420983ca08220adc23702b500660f2801889e3079427845378a6e056a0b1c16302b513be0f284ee801b00340ad414783ca051a2b6c1e5106d0d0e0f283428acf07945b843198632056a2b2c1e520210216042815a84f309e40ad41418282056a2a6c1e50a9906ee0f281ba80670794019455f83ca409a2acc1e5224d150e0f28a188a730794556435186a2056a241c1e5090514d60f28f2e851b0794146453383ca39b228ac1e5200914060f2912a89fb079483444fb93fe056a27cc1e524e513b60f2906c89b3079485942ef85de056a26ad1c302b513160f291a4898307948dc44a383ca2dca23fc1e51ff111f60f285c088f70794892446f83ca42d211ec23d02b5117e2d2815a88b7168c0ad445383ca3832117c22f02b508c6118815a82ef07940bb42298452056a111c22302b508ce119815a845b08b40ad421d843a056a113c22702b5087e10f815a8437086c0ad4217842e056a107c20f02b50846108815a82df07940b744518b3e056a142c28502b511362d7815a887b07942df423f847e056a11cc23902b510ae2d9815a82db05b40ad44238b52056a11ac23502b50c9e0f2832683bf077c0ad4149829211941df440d8b6e056a0a4c14900220ede95f815a82930c54166847d077e00ac5678095097210341f880270d321afc36086190b1e0edc56083f301ce0522171c4b508e2009c213863922761a5420b810b0d7a00ec34b83c120a60b8c211442582023efa005c00b02b5105e0138c870c7a45b2206c02b15c90e0e16f84b2828703cc1b2846f004e0e0c80391fd1ee6050c194861908e211b21f8c02b15f10f9e808812d222e12ec03e43d380560c7481b8ae4877b0ef41e98201040630ea1e9ccdf041a30d21deccdd186e0814679400b801613620b1c00b02c50b8e00582e28743002c21e4375801611fa1b3c00b0d35021600580848283002c0a0435b80163a520ccc00b03310d56005870686a7002c3fe4351801625b219ec00b1465028e00580a28673002c42b432d8016276a17ac00b0fb50bbe005867485af002c51442cf80163982163c00b20a90afe0058f7a8547002c7a94291801638fa13ec00b0b4108f60058e1e8417002c280401b8016006a0f9cbe3245e07cc105413b85a6307206bc02b1319007e06b801f08ea04ea00fc23d003e0c9c11782d68277002c11e851d01ae0024319813b0afa136c280413b803e0c9c1178bf30af2007c01383110a260e4a045c00b08b209f409d808a847b007c193822f17a5035e00f8327045e2f4c639851d203d007e00f80e680f3133c85f82ef0591007e00580d708ea007c193822f043e08a4004868306b60ce434484510cb63a54704857d047a01e206bc01f064e08bc11480d72356463c4128e0913920a442ee913c85230a442f68de5077e18941b24291904a0a44071c0e305a600b40ed812585aa0b3c4fb40d780160c9c117800901ae16d487c882505d60bd417b8e090cca12ec07e83b9104d035e19385a5045e13cc350812501ae13cc19385a5045e009c35081250bb612ec10f822907720f0415184c5104a0b1c06e829504ed0a8e350840b0c220b0c24e823d84d60bbc1964125804e105c17a811f009b054416d8d40803f002c00f85330afa013400485150ca21402026c00b003e14cc00485150afa140471f913d0cba013436a86cd05de0bac20b86431e290136005801f0a66002428a857d0a02197411e800b003e)))) (q (q (ReplayFast.packedGroup 6 0xccc866857f06160a3c0b28ce30706238c1698109055a01940ce8b8f01a5067e0e9831d0b4e0ff404d83ff07160ff45578027186e0e342608c07190a067c5f58603070e316a0afd19f124209d457b401b8036102c01e8527092e10cc1e08b74825b18046bb401b825a06fc42481e9005e006c2628b97043e2dda00dc01b004e21240aa8b8a803707a40e3840f0816112c2208851003501a63f48688803721240f4802f003646c40e1822e8037125c24686c3037e04b411d844103d2071c017815f0822112c34081f700d2006a0fbc40b03f60ba40718bd483d32124665802504521104224839b109206fc09681f70a6a07a42b48bc31aee0ef2114c025088211241cd851b02be103c205848d045210cc322855b001508a64248229004a08be5ca8b9d054a2e4a114c025088211241cd81f7092e123441d82290436180435f92990932125c20784110afe0ac41864229888211241cd8025037e04b411d840f0a3607140b1855b05d1087e1028b8e837f102c2089211089211040df839b0c0a070414541bf837e2e2c0aa83ff051504b60968b9e83f700ac6bc41f9978607a60fc8b8303d22e020fcc1f503d62f220fbc3f902aa2eb2011c0c90045077e0e08688804709a401141a78402069a0edc34b170207ec5bd406b89da06a41644045808a01aa0e9c0270972458a0e8c4ed05fd01060208c6c83670f1c55741a98a9a001492d41a59b82140c63e4019803206120cfc6050c0205fa020c1f72156066a011c023008106562998012832712f42aa409d813a08e20c4c2b3214505960b28611041503c63498e8f055e0ce451786570bed02161828084818f0d6407880c9018e0f847194185833608d20c1c0b50b9e0af2078c0f1018a0ae20bfcc59047d05f60308aba82f700ac5614173939229da0b8c4a9124105ae2328ac482af11944904075864e01d42a1846f0d6a055c276817282af1adc35786b500ea150c2378173172e0be45cc849c80eb01d40ab415b8002272402b41578b1e150c237852503a105060188aee80eb0bcc03a854308de05041028c3c82830b2c23d4075864e14cc2a18501028201d40d786af0d6e055c6e485430a6614040a08075035e1abc35b815718fa07e46d185430a0205042998075035e1abc35b8157179e2f34276849c82af055c179815705da056c6fa82491b31056e0ad8237040a2df41248b8482b708145bf4157828e08140d9414798de07b464940758a8614cc03a41418a66150c08f8027029e0be4544413b8386352a09bc337028d04960f28aae824300c4538411d8062246a07ec3db0b0d038e169812481b70be411b40338d76288c25e80328133045425383111275014e49e8dda80a300ac30c8027062201441d28eab15c618e4578857306521d5c1d1405189f2186402881211995014618881371c2a487c1da401b83be006a023c0130012039c476890705e6037420f82790035007e04c8d408027009c00f814f0026087c11480fd06e1007e009801f0846002418883550a250096013815480270bac00f85f9004a004c10f822f032900a618b891306b22452012c013045e08a46b74013845e0bc42a2822901b600940ea802905d219a4009801f0bce08cc18382892241009606d802900260bc4167801f0bce08cc00480e300a2009417282bb02fa0a42012c18b0a1219a416f81890a5206942a787a90e4e0094023405188461144004805300a23eec0bf817b06a20b9470c84930291038e1678907003e00a417484c30cd2036c17885e7043e08a45c381850a52069412d40db80520b3c016884701b6038c009821f04820f2a071c013045e0c1a06dc013045e08a406d40d389a21092023cbed05422f9a014c22f104a004e009801f059e11342c282f10a12055c00b821f046608a4023815b0e4a1cb439f802921f218240698da31b8a372c2bd834f2105034e2fc801e808f007c02382cf089a161410f80d30bf237ea069c2471b61011e0698013003e0bc42848157002e087c1a7816b0e5a1cfc023852b0f62451c334838719d243e430486e70af6304c6d29153053206e46d44047802605ac395875501a6007c167881b05e215142288017045e08a408e866919d2190c0718413008e0cfc09d411d802605ac396873f01a6007c167881b05e214242a284510bce08bc114854f023a14a41c380e3008e04ee2fc8dd518520a640dc8de281c7133c26685e517c1011e0c28183065e05c402340d38026007c167844d0b0a0bc4284821f046608a40c98029003e005c87c8609045e0bc42a28229033e074c0098141059e11342c28509043e17e4071813b1b2637746d48de3069e05ac2bd80d281c708bc11482cf004e0b1406c810101c609da0cfc01f0452067c00b84230c1e0b9410f824c833f0b3c17882290466087c00f844d0b0a004c0c985090051064e28487a90e4e05ac012815b18c2090463540298cd2007c2f380090a9e14a4014835082b705ac0128c748027007c167881b05e2087c1178229033e064c6c4818b002e056c19d81810026124c24a82b5061d056e0c58545035242ec0238017001200b48a984f319d239d40ad4141802e00240a08530808f0024028804703b60cbc2a083850c1a0d42197c00f0006106c07442f185e20cba19dc67f0836190a197c01f043e08a42c785f922ea49bc6ff424d849a047c199830e85e3) (q (ReplayFast.packedGroup 6 0x190c209867719d239f48218e5f0702062c06f802717761dec16d40df9aea1b646ee40db819e1a7c06d802701be19dc81c804c81bf033c34f882501b7037417591410da9033e0678bd281a70a140718f86819f145c0098c731ca21adc27d401b8056006a043c07d010d033626880cc810f021c11c40cd804e05445d48ba3054e2e9a04ec2f31cd6027205bc8ed063500e601c884b060203a2011c8590046051c64980b704063254645847f05da30bc1278c8c80470814011803919f5008e10282011bde092c6fc826300ea38040f58db502ee05bc28d82f31bfa374c14d8de1027606bc61380231b3102de42c8263028e324c2f585750406322c03a824b192e323c285834f016e062c06681770a360bcc6488c7f0a56057414d860b19061bfc3c481c30c4e1d3c19f8bee819b00e461e40b7890630f2037c06f11c502960158ad0810f021c727405580aa0df2050c69905da0bcc06d4015812a12c43d990a706b20eca005c4b908f2009c25980150c62002a045d1e10939020e0158250810315f4151405f8052233402f891b1fca248a02fc4d302ae006c3ff8081062e017c1cc8082810300a44518923123e00a4466808107fe247414f8fa28103248c48f864d0826244c045891507fa24742a380808117244c48f84d30022105444c891c81071ffc171805e81030c5c256891f06e61182034c3310305017e48f802900d224744668cc7124500a6192892300be0c5c08e80810052247407385c70682034c48f40298102017c08e802707fa22641ff809b155e00a48de8c8e81030c940b8405f80be0204491405f91fe1b1c08e84b5004e00c4080811f1efe0ccc02780110642248402f86350d3214dc1f3808481033e7c47f4069919a248c0348fe5123501a608a89230c9a03cc0348eb7124101a60cf889880bf12f40ce811d08e21a6447f833308d9012e32d84790d1100f62868406806f00c44f9401b833a248a001c01b0d3e28bc00180cd0012195c25a88c30c660b1a001c00301e20a2c02582df003611e434f8a2f019a3a3c32b8037247e184406f83de806f000c078828b003611e434f8a2f01ce195c01e8027006e0f7c04090c08097195c23c8009000603c4145869f145e006c44e82c7050203342eb85d902ca00f401380e7016e333a01ec1bd03bd006e089801a806f2e545c8829d1719006e07880cd0d3e28bc02f86cd014a1d9c323400388f2195c066803700d2006c25a84b7007a000c00c848f145e09fc747848d01e2009c267808b0476390c02583f300560284041892080d3071c03440a189ba0682041c02b062a24540148591064237a2025c3e90106012a045c01b096a000c00c80cd006e20cc2478491004e086418640378006006c2478e8f096e009c0bf81e90141006e0018019019a002423c8027003600dc0bf80a100fe4a2c067827f011603f408c40cf814205fc32b84cf118618cc1638757095e0eec17f408ba516000c0138037014203c41f78e42806f4a2c23c86570036391c01b808107bd00de23c80cd0006009c0788019003600dc045823b0a4a133c36686470d3e033a045c7e1023100de06685250036391c0018019001203c401384cf006e08ec2c486cd0bbe191c29e814901031d5c09e814a806f391c26783bb0eae1a7c24e81390295006e24b8e8f066e228200cc0270221000e00d801908f203c404583c708062cac34980270006002406686310cae44e40058ea706f20b8c01b839b1c8e133c5188081020a20a4208823102963b2c14a927e820b01f486b401b88f2195c89c80cd001203c41f78b2b0c620d4a00cc479011603c400c80270006006c11a8105077204661ae8756820b133c59584af1f81006e34f808b003611e432b868901e228bc753882a811703c42478119145d006e001821b003211e407880271c8e006c0c984ff16560fe41e083b91116052c72380090cae11e4267808b0d3e241c4498454803711e406680030cae44e400480f1004e006c595924708be13cc2ef836680371fa433e8319146218c411e803d080614f41cd4019800611e432b9139019a002407880270816103c11582c7003248f400d8319080500661158479019a002442984db092e3a3c32b91390a7e20b42058411000603c4013823505fa0064595810503aa1e9c93f4105891a391c17084ab029500662068432800711e432b9139019a00240788027099e082434984b91da63f045188631051a09f41e384db0a7a000c1a181a9000f076c1a58201040e2eca001c019030a0b7c0dd8003000e07e41e28459027204120ccc77307b103368b987f10012009c0e580cd038a15742b18367033216242be80a0833300243f880cd0aba158c1b3833d22e607140e583fb01e211e401382d70bbe3c541f782fd16560282066c1990fe203c432b84790d3e28bc2b889c909d213ac06641cba2e61fc407881cb051506663f880f10ad60a2c32b80f10fe215842ad800905ea0cf41b381990ad611e41fd83f91656009c05081d3047503c607891bf004e03540a5833481e31d5c19489c9237e00ac23c800901e20c841da8115249e035436e8ae883d301fc17e8e0524fd074e8208c9f0fe106fe3c78e10833b06740df802702aa3b7404c8390837f067401384d70132232a0cec6c70745034e23c84b9004e1a6408f810b0d82186431b84190f061cf436288ff1efe) (ReplayFast.packedGroup 6 0x960418aaf087a3132011c005005627241418976804300140aa8361026e00841d284a71c1e1e4474d843480430d840498215000a008c08d811506c2024c010802b024e2b8c05187d90599008e2638360804300140aa813700420f941da402186c200ac0aa8021098e2bc2010c00507c9007e0028c76803b00142378c77000a11bc110401b800a1af2009c00503c5003e0118005804a007c007800518a2349c604801b018603246528d35003a03bc68480131aa601dc39987290a1e008490481b71a9d007600f8c51001e302400d80c91a6a0074111401b86c2006a00ec005003a1304665401f804e0554665802702aa003c47680e71cd615947028413044e08b41d591cb1a1203941af84211a91003e007802f005a00cc0128e6b003d00ce0178033044e33840028cdb005a003c63982eb048633e2019c02d005e003c01983270ada2abc06786990abe07945cf4033805a00bc0078039064e00cc35a80cc807300b4007819517a500ce19386b1024900b6017800f000a08b40ee90ab00ba00bc11681c7000a00b4019803903da36ca019c02f215607741168543001e3384019847a805b00bc11690ab03ba150c016829b19f6374c019c32705ee00ca01cc02f045a42ac0ee8543005a0a6c27e84e909ce001400481ed0bde336c6d2832705ee484c91d832d00ad00be007804d000a31bc641803903ba00bc0e38c7d0482318c0d891a10d06038a01cc04d001e320c62f8299187a0b6463f402d800a36dc70081ed1b99003e0128ccb001e00b402882e8805b003c1728025007239a406c80e7005a03ec3d18043056e46646034039801e0ba40dc8005144e13e424d400f808a20a40168053001e39a448380e7008e036423a86570d0211641cb8070801f0134022805105c2196c16c912118be071c195800f0071014600281c9038601d2022c7e900a2011203ac1e700f90146073804700f20cdc02840458cfe19e4414802d008a014e2678046809b001404680750026013411c8053039204340784053809a014c012801e80a7009c0aa805300ea004c043804d004e025c665802d01ba399407582770826353c6a48d531a12068c27a409780a63b7473890a101c1014e002808d00ea004c0268239010e025c0e4805305d1025e0268025055101d60268005011a07cc0f38087032a01d40f880251a11021e026808d000a021c0f381cd007d021e002808d0026013411c81cd0c0a0a2a03ec013047101d60028d65079636dc66d80dd054e36a43d386ed03120c02029c2ab0231013602981dd005e01340ba802509ce454c1f1405380a600ac0028027023a05446934053800a00bc02681dd1b4603142918caa809b001402680251a4d01360ee81b100a6362412b8caf04aa370c0268d3480a709040d88005048a063c6548d17009b009c09f4005800a06ac013804d072600141768079042e0bcc0268c7305ca009c7a3404d804e055404c82ed00f2190c210804d08360be40a28edd08ae0b94029404d800a026417680790c86104c179821700260874013814f009a354c6848c511a920ba41d783dc80a7001404c82ed00f2190c2058ce905e6085c108808700a609ac161836f1776061c1248d92800b00142998098800b026417d82f905da13b403a84d90a4a001423e831b1c6213dc02386410c8a1adc41384ee80eb13b417d82f905da01d419386b700f2209c03e821321ca2de4722407d85da0c9c03c86b709da0bec17c85111912439418d911717422e7c03e407f800a025a03ac0990a66026403a83ad013201fc176807921ca146203fc40b064e1adc03f8b790886028203fc07f013d01c60e7807081330bb403c809d042e026422980b68133027410b80990136027410b83270132023404e8217014f12fc0354099813a0bec04c80a7144642ac61e409981320272053c09d014e30f204ec2f3004e02747a38027029e039204ec2f305ca2092044c58906e901e63ab8047852e009c0a7804721910146013814f1996009c0a78d09031611d420981051a9244ec193801300a20d7c6a980e5075e39ac628404788ea104c013814f062201e4023818b009e022468481051a9244ec193801306be354c1d789ce8113009c0a7859901ba34e40288d5702220a6c69a8d4105be06bc68b824921cd011e03c804710ea46ec34182710601011e013814f02460c9c0098baf011211d4205809d008e0134170818101fa065a023d0a101fa011a04ec027029e0aa407282e101fa0272091c4750c7212f489d90f30f4a0392005c02705be012c843800a80970b7c025411984e61a0a04bc0970635044e14984b90996102c23890f31c9213c431e866502c5008e01181a4822307046a840fd804a0a1c76e83270026089c108822301fa354c6938c5100f201dc0738733082630443c68d49020b108420e90f301c903f623a90c881e3009466540e98386159a06fc6350c7a082a06dc0db01be08040fa8d1881bf347469640db95623112069c4750d0d02661938216811311a404c851e80fb048c03e849d011207ca067c2c317be2ef41798bc4810f009c06d80870622144c0a882a8810f009c06785171cfa10cc30786430cee3944320841f01d2021c3bd804c810f0b0c20980cf0026034c2a9818b050a021c5dd80131aea37741af83ab1c0a42c2069c02707022eec06f80d3031903a628b8e51019e))) (q (q (ReplayFast.packedGroup 6 0x2cc8d387770df60ffc4c1804c805b006c1ce802b005a2bc4021805707ee0f241fe8ad3006601c438280530e1901c6015802d15e2006c021805707fa2b4c1fb83c9073e00cc1ce801d0c9a122476a405393ae469a021c01b073a00ac2f3815f006600b4578801d00860f241f78ad3012a025c2e391c50f7e014637c92ac808700ac0338b0100a62b4a016c01b073a007401884a7076a444408a906b0f1d006e0158172802f005c31c844e802f006c00b85ab155e006c301801b002e00b4021402fa15600b60d480c4804b030c019402380a2009401f802d005e004c0c581ad037a008a028c025155e01440564023804601e202ec02b06fd00b6016802f815a0092016c6030049009e0158ad8804b00cc133802c8047017416586030bfe01f40178027004602642968025050a075c038872f02d101c61c080e300a23062012c0230a0a14b4017803f00e206440124071841e0964041405d804e17f404c825f00ea0174407825d00e1001e04f81fd000e0d0a04bc3f300990206015898e803300641fd851d1e9602043c340938056265203fc02b159d01ee0158ae080a30ff418e807e807b101c0d380cc8073101c06681f5007a014401c407380622bca034c66302022f9200ec02b003a247a02cc115094e10b40988431087642545b64045822a02d4034889b04a6121438f84390331007600e8141132e04541b184a7008a01342338072808b011402c83ed0149016600e8141132e04541b180af1479011602c801d0282265c1b187f700e500760228365003a016437e80a507f20ea40264073836a2bf200ec01d02960fbc022836500e62bf42e38345014a02541f9804d002a4ab406586fb096a1f047e38a7515f6047c34c8333012604047bf83eb0226025a039c3f30051014e1fc804c808b01140298996808b019402283f700b101961ff8028808b02cc1e68afd229e49a4378804507fe013200ec065003a0162032c06507de0292032c3f3012a01341d5876718a2032c1b490c2803b007405283fd07f20d941a2812b009900763b380cb095a1bf41b283ff009a0074063806715f901660158adc80a70ff456883f719762b72024c6990135007601480d50052052c1fb83fd000600a40268049132e263402c898f132200748278998809300cc1fb83fd009a01245648ad7012a0d646a483c318a1012601983fd0206000c026805315ce01245684053809a03040194049812a23bc1ac87631c6500a6018807b005640e43318003005229d2022c06121da3f9c56883fd06c900a622b83371fc2198c055802900060134022803700ca0b9c5dd807304da3054387828b07ee29b2022c3370146014c070816d0cc6198400180a7008a0b941b74045866e22fc22b8fe100920112053c8bf066e115c7f08225008901ee81c866301fd0136015838b01a601340588479016e029c4c584b914d2039c5cf807a816305ec0588ac70c9a02dc4b58abc816f02dc069c0b1009a134c0b540cf882e11c450a801b07822dba05bc0a7131629a4080804d096a02c426980110d32047c7bf83330c420fac06c83d3010902c6053898b01622b147658a6881630134001816702f5007625c80b701ba180c00e40a7814e2af40f0804c814f02bc25684631fc63b7c38e81291e3a0a94776404d94d2272456380a7009a3f941c740a780562afa03dc699016101be34c8427227600ec31c84bd0cb6188406980db0aba033a01bc02b00de00dc4ad83f11e520cc4053406f805603ac36384d301de00ac47180eb0a5e01ec4f5816100e603c44f7806f05a22fec4fb82e301ce2ffa037c02b01e227bc03d89eb00e6238c0b0852f07fa27b403782b913e205644fb834705d20b545f440f180f601cc01588e302c20fdc168828b07ad01ee1f9802b07fe0b4403d83f913d901ee1d580eb005627bc2e2806f0bce238c363828b04ea17840598c7b00f632b2077c46513f103ae01580a793f62724132408982aa111203fc15500b901ae554898114e2043c553405f806214ea020c01f0082017c25d806a80bf0104053807f09b1014e45f833701120112021c04301d6014c02f802480a7014c8da40eb805a014c6e44005800a227a003c005000d022e002808a81cb00140dd40e3800a045a070c0050505037600284d481b700142a440d9800a14da067c00507410036002800c819b001420040c9800a0c62042c00501090316002819a816f00148cd40a3800a0c12050c0052379027e0028184813b001435f409b800a1b0204cc0051be1025e002830a812700141844087800a2faa041c0051b5901f60028dec80f300146ec4075800a32c2038c0051bcd017e0ff802280830014020405d800a350a029c2030aad01463358db6809b00c455f4047800a07ba022c005253d010e002884e807336cc0fa8c9080670d84015805e805f001460f402d800a3702013c0051b2900960028d7a804700146f7401d800a12e48cd8693021600744e8809b155e4962010c0050d3e133c0108023025e052c01284b902163dd41e791ff2336147422081d10bf20a3405683c701b500960028023025e052c01080030056009c25b809b155e009462483f707fe0c8c1d8402780460084001802b0d3e133c013844108e20d240b98005022a04bc016809302960c8c6248559198500b6015891f12420c8c7b34027804604bc0a584e10041) (ReplayFast.packedGroup 6 0x154457182d300de00da004c011022a000401580091c2a3f943c88e9b2102437463384090036215401b806f15d5002e00089c9002600ac0058ae1001e2bac01983f307de013400a8ad4801f000c06a400d803a1324019400b8006035400583310032004c015800d0cce2b5a006c3f700ae00cc13a827b0c9a009c00e400b8032134c00183d1009e000c009808107e600ac001801301020fdc09980930b8e205c0038001009a003400e82e300160edc050828b01723712006c64d238a11ac2a387b90f16041c7934003804a000408084d10012003400784b90006102c2389183005239ec5e580df057e0e9c3534029804a00341f980010202009400680032306102c00784b900121344014916d01be0e9c34b86a680530db40674003804a00341fb80330002000c02b8275001e009c00e81010692039c016802907e60fbc0268349002a00ac1c44029803a0fdc02b8b930052013423b8be50c964032016c2cb07e60134014c5470cdd009e003800900020b8c00580e705163382007c001004a003400180310045000e080802b0006198c7658029003a466423b917901ce190c5ce8068801b009401383ff004a00c4006804f000624ac00e81670035003600083331efe0c8418e801b13921a6400785e1001a02ec4838cfc804f00ac0098025000200a403d8027026a17847bf843719f9009e019802b02fa01341fe8ac9012a005456b834d068e021c190831d1132006a012cf470001004e012801302a900960128edd0001009618180328043017c06b401380260066008848b0035004e00380130032226402b40198972001c06e815a8027016c009400b8012002a009c0330026004402b800100320fe40268b010dd200742a2854b009600da00cc001139200ac56a80190042035a00cc013079a178403f80190036172425c80070996000434c8333023e3dfc00680bb0116241c5cd40198022121a009c033003200ac1fe801115aa00041ff804d06261ddc3b986fb0fde0b0400e8a4900c600da008c9c9000300440008013004e019401280ec804f0094009802b085201ca00cc0190035009600886c700ae004c01880ff0032008e232801a8033001c44c40138022004c00c800300ae0fdc054802b14f229b4010c5cf0089007e00b815a8027004c00cc0a9006602bc01040138026001c00888990001004e0088001029600ac00983f7017a02fc6524013829600cc05480af189601aa008c02b002629e400c80ff024200440548a6b087e06fa00cc01907f200cc00c802b14d61bf41f98a6c8027006400980070056007c0648a6b07e600cc37e8a6c803f00ac07f8121015200445358033015e2c9a008c02b01fe0484054801114da0fb400cc01f015200cc05780190043312c07f40198066008400f80a90026001c01588410192006453583291801008600f80a9005629e4198804d00662fdc51d84df14d629b41f780fe803f004c0158029024229e42e3803304ea007c019804d0bce00ac010801d07de471453587bf012a0142010c02b10820b8c1f78a6f002a29aa00fc27514f201341ea8a6c8027004c00d802b0066007c00e802100460134014854714f245ec24f402380560fcc09040218036007c00e80330056004c0908a6d16021294010804c803f004c018802b0242006c00184648027004c00f80a9003604540158c210e461fcc2728a790006008a009c01b003a004c00f80a9022a00ac7948c2101fe1c6c2718f6b14de12d45fe40239e5203fa009c04d003e02a40158033015e004c600923901fe29ac38f87730c920fbc536401f8036007c01580a9066229e40018167003900861fc8a6a803f02a407f8033002700ac00d831f14f220fc42184a7022a02bc70a827501ea49d4239876b18621e3c3ca808f01220ca483a843101f203dc39a87bb0dbe1b8471887310e66170c22385f302f201dc13040118b9202d402c400f80ba015a003c00f009206cc0038013003d001e00882190022001c00780211aee0122010c013001e0082008c013004e0312003c011004616ac009800f155e001a011c013005d008602086990139007e00780070021004e056800f0d32180c04d40118092003e008808d003e004c25c81550022003c69f8023041a007c6a9400f8022007c046800e803f004404684bf0d66008400f814d0a42128c062856701d235dc815803d0039007e00f8603015900860088023040e0234010801f008e302c6718025194d0086008808d097e0084096851501890086008808d0972008404480328043148400886b3011a12fc30185bd007e06f4016401180420042013c03501c9008625f8aae802312e4008815318a10046018802100520042010c4b9007200c401584bf00be00cc13180ad07ea009c033802115e500e62028032805b044401c801c803700ac00d839d005a2bc40a18fe5076900b60158043077e014c569802d0792016e37e8032805b0fcc016405387f200b6019804d00a600ac00d839d00860efc53b802d08f2134c21f83b502020ccc08f8f7f0022013c05580611fce1bcc37a86fb09c63c743e08b2902123cac01b82cb054a15140ec805b08320b74042863b15d1014e02183bf006609d4026805307921bc4956802b012a0fbc5694053809a010c1df801b073a00cc059927b0de20184068404380360e741fb83c900560ff45698033012a)) (q (ReplayFast.packedGroup 3 0x12f401580090006205c00589930026020400086991c2a1e4c3c58f1d000e007486886190139001e003869901b212f4205913b084e11d431c88ed007601b465982ef06d500360048003072a003c003800c801f00ac0048003072a002c4c990e100350036006802b0012000c00589931d821864036400d80560024001800b132611742538013010200040108a3521c2386c2508ec1009a006c3ca83570c32189c1bb87bb003a005c73c8995006e272413783d10b8e17cc22383af0a8a273c446885500a9002600680110012008c005802b00220024579833101e6414439187f3003e3c842178331001600ac43c80010cce) (ReplayFast.packedGroup 0 0xc005800100360c840024001801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25879 : (runProg 6 (evenMask 217) (s25879,get4 s25879 0) p25879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h26 h27 h64 h72 h76 h78 h87 h90 h93 h96 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u26 (R u14 (R u12 Z471 12) 14) 26)
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25879 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4012 u72 72) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1109,Z5389,Z1109,Z1109⟩,⟨(R u104 (R Z2097 u72 72) 104),(R Z6764 u16 16),(R u104 (R Z2097 u72 72) 104),(R u104 (R Z2097 u72 72) 104)⟩,⟨(R u104 Z2878 104),(R (R Z7851 u64 64) u128 128),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4580 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1220,(R Z5677 u27 27),Z1220,Z1220⟩,⟨(R u45 Z2301 45),Z6997,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u107 Z557 107),(R (R Z4840 u27 27) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1507 93),Z5790,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u113 Z2521 113),(R Z7293 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3432⟩,⟨⟨(R Z983 u87 87),(R Z5253 u27 27),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1837,Z6054,Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4232,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1131,(R Z5452 u27 27),Z1131,Z1131⟩,⟨Z2201,Z6860,Z2201,Z2201⟩,Z2957⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4656,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u26 Z1316 26),(R Z5696 u27 27),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 Z2330 45),(R Z7055 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4866 u72 72) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u26 (R u14 Z1538 14) 26),Z5820,(R u26 (R u14 Z1538 14) 26),(R u26 (R u14 Z1538 14) 26)⟩,⟨(R u113 Z2555 113),(R Z7327 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3465⟩,⟨⟨Z1003,Z5284,Z1003,Z1003⟩,⟨(R u45 Z1905 45),(R (R (R Z6232 u10 10) u64 64) u128 128),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2768,Z7574,Z2768,Z2768⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4474 u27 27) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1149 23),Z5480,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u107 Z2226 107),(R Z6918 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2994 u90 90)⟩,⟨⟨(R Z352 u87 87),Z4725,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1408,(R Z5757 u96 96),Z1408,Z1408⟩,⟨(R Z2381 u78 78),(R (R Z7178 u10 10) u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R Z3208 u128 128)⟩,⟨⟨Z767,(R Z4892 u72 72),Z767,Z767⟩,⟨(R Z1646 u16 16),Z5849,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2616 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3614⟩,⟨⟨Z1028,Z5309,Z1028,Z1028⟩,⟨(R u104 Z1981 104),Z6364,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2786,(R (R Z7659 u64 64) u128 128),Z2786,Z2786⟩,Z3832⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4508 u27 27),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u23 Z1171 23),Z5505,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u43 Z2245 43),Z6952,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z455,(R (R Z4787 u27 27) u72 72),Z455,Z455⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),(R Z5773 u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96)⟩,⟨(R Z2484 u128 128),(R (R (R Z7237 u10 10) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3321⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5207,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1768,Z5869,Z1768,Z1768⟩,⟨Z2668,Z7414,Z2668,Z2668⟩,Z3660⟩,⟨⟨(R u93 Z1077 93),(R Z5355 u27 27),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z2029 104),(R (R Z6708 u64 64) u128 128),(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R Z2837 u87 87),(R (R Z7765 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4031 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1113,Z5406,Z1113,Z1113⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2893⟩,⟨⟨(R u65 Z239 65),(R Z4588 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R Z5683 u27 27),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨(R u45 Z2311 45),Z7005,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R (R u12 (R Z586 u10 10) 12) u16 16),(R (R Z4844 u27 27) u72 72),(R (R u12 (R Z586 u10 10) 12) u16 16),(R (R u12 (R Z586 u10 10) 12) u16 16)⟩,⟨(R u93 Z1515 93),Z5800,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u49 Z2526 49),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3437⟩,⟨⟨(R Z988 u87 87),(R Z5257 u27 27),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1858 u40 40),(R (R Z6100 u64 64) u128 128),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2720 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4246,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1136,(R Z5466 u96 96),Z1136,Z1136⟩,⟨Z2205,(R (R Z6882 u64 64) u128 128),Z2205,Z2205⟩,Z2963⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4676,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u26 (R Z1328 u10 10) 26),(R Z5700 u27 27),(R u26 (R Z1328 u10 10) 26),(R u26 (R Z1328 u10 10) 26)⟩,⟨(R u45 Z2334 45),(R (R Z7094 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R u14 (R Z694 u10 10) 14) u16 16),(R Z4873 u72 72),(R (R u14 (R Z694 u10 10) 14) u16 16),(R (R u14 (R Z694 u10 10) 14) u16 16)⟩,⟨Z1572,Z5826,Z1572,Z1572⟩,⟨Z2575,(R Z7332 u16 16),Z2575,Z2575⟩,Z3491⟩,⟨⟨Z1007,Z5291,Z1007,Z1007⟩,⟨Z1939,(R Z6288 u16 16),Z1939,Z1939⟩,⟨Z2773,(R (R Z7596 u64 64) u128 128),Z2773,Z2773⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4484 u27 27),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1153 23),Z5486,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u107 Z2232 107),(R Z6923 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z2998 u90 90)⟩,⟨⟨Z365,(R Z4769 u72 72),Z365,Z365⟩,⟨Z1412,(R Z5761 u96 96),Z1412,Z1412⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7184 u10 10) u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z776,(R Z4896 u72 72),Z776,Z776⟩,⟨(R (R Z1650 u16 16) u64 64),Z5854,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2646,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2646,Z2646⟩,Z3618⟩,⟨⟨Z1032,(R Z5315 u27 27),Z1032,Z1032⟩,⟨Z1986,Z6458,Z1986,Z1986⟩,⟨(R u23 Z2797 23),(R (R Z7684 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3859⟩⟩,⟨⟨⟨Z177,(R Z4554 u96 96),Z177,Z177⟩,⟨(R u23 Z1205 23),(R (R Z5663 u27 27) u96 96),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6962,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3052⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4797 u72 72),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u96 96),(R Z5777 u96 96),(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R (R Z1465 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2507 113),(R Z7248 u10 10),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3337⟩,⟨⟨(R u26 Z894 26),Z5214,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1779,Z5972,Z1779,Z1779⟩,⟨Z2673,Z7425,Z2673,Z2673⟩,Z3675⟩,⟨⟨Z1097,(R Z5362 u27 27),Z1097,Z1097⟩,⟨Z2041,Z6721,Z2041,Z2041⟩,⟨Z2841,Z7778,Z2841,Z2841⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4046 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1123,(R (R Z5444 u27 27) u96 96),Z1123,Z1123⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6815,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u14 Z258 14),Z4618,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1292 93),(R Z5687 u27 27),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2317 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R (R u12 (R Z591 u10 10) 12) u16 16),(R (R Z4848 u27 27) u72 72),(R (R u12 (R Z591 u10 10) 12) u16 16),(R (R u12 (R Z591 u10 10) 12) u16 16)⟩,⟨Z1519,Z5806,Z1519,Z1519⟩,⟨(R u49 Z2530 49),(R Z7310 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3454⟩,⟨⟨Z992,(R Z5271 u96 96),Z992,Z992⟩,⟨(R Z1863 u40 40),(R Z6190 u10 10),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2748,Z7529,Z2748,Z2748⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4276 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,(R Z5470 u96 96),Z1140,Z1140⟩,⟨(R u43 Z2214 43),(R (R Z6901 u10 10) u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2973⟩,⟨⟨Z309,Z4683,Z309,Z309⟩,⟨Z1387,(R Z5704 u27 27),Z1387,Z1387⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7144 u64 64) u128 128),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3193⟩,⟨⟨(R Z746 u16 16),(R Z4880 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1592 23),Z5833,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2588 49),(R Z7339 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3500⟩,⟨⟨Z1018,Z5301,Z1018,Z1018⟩,⟨(R Z1964 u40 40),Z6296,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2777,(R (R Z7617 u64 64) u128 128),Z2777,Z2777⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4492 u27 27),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1157 23),Z5495,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u107 Z2236 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4777 u72 72),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u26 Z1426 26),(R Z5765 u96 96),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7193 u10 10),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3237⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R Z4900 u72 72),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5859,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2651,(R Z7393 u16 16),Z2651,Z2651⟩,Z3633⟩,⟨⟨Z1036,Z5321,Z1036,Z1036⟩,⟨(R Z2017 u40 40),(R (R Z6532 u64 64) u128 128),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2815,(R (R Z7711 u64 64) u128 128),Z2815,Z2815⟩,Z3863⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4559 u96 96),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1209 23),(R (R Z5667 u27 27) u96 96),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u107 Z2269 107),Z6972,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R Z4804 u72 72),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u93 Z1496 93),(R Z5781 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7256 u10 10) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3392⟩,⟨⟨(R Z931 u90 90),Z5219,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1784,Z5992,Z1784,Z1784⟩,⟨Z2677,(R (R Z7443 u64 64) u128 128),Z2677,Z2677⟩,Z3683⟩,⟨⟨Z1101,(R Z5376 u96 96),Z1101,Z1101⟩,⟨(R u104 Z2078 104),(R Z6732 u16 16),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7795 u64 64) u128 128),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4216 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1127,(R Z5448 u27 27),Z1127,Z1127⟩,⟨(R Z2178 u10 10),Z6826,(R Z2178 u10 10),(R Z2178 u10 10)⟩,Z2946⟩,⟨⟨(R u14 Z265 14),Z4628,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u26 Z1309 26),(R Z5692 u27 27),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 Z2324 109),(R (R Z7037 u10 10) u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z4862 u72 72) u96 96),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u14 Z1533 14),Z5814,(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u113 Z2551 113),(R Z7320 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3460⟩,⟨⟨Z999,(R Z5275 u96 96),Z999,Z999⟩,⟨(R u104 Z1875 104),(R Z6220 u10 10),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2755,(R (R Z7563 u64 64) u128 128),Z2755,Z2755⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4332 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1144,Z5476,Z1144,Z1144⟩,⟨(R u43 Z2222 43),(R Z6910 u10 10),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2984⟩,⟨⟨(R Z348 u72 72),Z4708,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1394,(R Z5753 u96 96),Z1394,Z1394⟩,⟨(R u109 Z2358 109),(R (R Z7174 u10 10) u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3204⟩,⟨⟨Z753,(R Z4888 u72 72),Z753,Z753⟩,⟨Z1617,Z5840,Z1617,Z1617⟩,⟨(R u113 Z2605 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3566⟩,⟨⟨Z1023,Z5305,Z1023,Z1023⟩,⟨(R u104 Z1972 104),Z6314,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z2781,(R (R Z7642 u64 64) u128 128),Z2781,Z2781⟩,Z3828⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4499 u27 27),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u23 Z1161 23),Z5500,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2241 107),Z6937,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u65 Z434 65),(R Z4781 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1431,(R Z5769 u96 96),Z1431,Z1431⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7223 u10 10),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5193,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1742,Z5863,Z1742,Z1742⟩,⟨Z2659,Z7401,Z2659,Z2659⟩,Z3652⟩,⟨⟨Z1040,Z5325,Z1040,Z1040⟩,⟨Z2022,(R (R Z6598 u64 64) u128 128),Z2022,Z2022⟩,⟨Z2830,(R (R Z7740 u64 64) u128 128),Z2830,Z2830⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4570 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1216,(R (R Z5671 u27 27) u96 96),Z1216,Z1216⟩,⟨(R u107 Z2274 107),Z6978,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3082⟩,⟨⟨(R u43 Z530 43),(R Z4810 u72 72),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1500 93),(R Z5785 u96 96),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z7271 u10 10) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3397⟩,⟨⟨(R Z960 u27 27),(R Z5249 u27 27),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u107 Z1818 107),(R Z6040 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2688 49),Z7457,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3707⟩,⟨⟨Z1105,(R Z5380 u96 96),Z1105,Z1105⟩,⟨(R u104 Z2086 104),(R Z6757 u10 10),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R u104 Z2869 104),(R (R Z7829 u64 64) u128 128),(R u104 Z2869 104),(R u104 Z2869 104)⟩,(R (R Z4001 u27 27) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4016 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1110,Z5391,Z1110,Z1110⟩,⟨(R u104 (R Z2098 u72 72) 104),(R Z6765 u16 16),(R u104 (R Z2098 u72 72) 104),(R u104 (R Z2098 u72 72) 104)⟩,⟨(R u104 Z2882 104),(R (R Z7852 u64 64) u128 128),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4582 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1221,(R Z5678 u27 27),Z1221,Z1221⟩,⟨(R u45 Z2307 45),(R (R Z7000 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u107 Z558 107),(R (R Z4841 u27 27) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1510 93),Z5793,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨Z2522,(R Z7294 u16 16),Z2522,Z2522⟩,Z3433⟩,⟨⟨(R Z984 u87 87),(R Z5254 u27 27),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1841,Z6066,Z1841,Z1841⟩,⟨(R u113 Z2714 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4236,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1132,(R Z5453 u27 27),Z1132,Z1132⟩,⟨Z2202,(R (R Z6862 u64 64) u128 128),Z2202,Z2202⟩,Z2958⟩,⟨⟨(R Z296 u72 72),Z4664,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u26 Z1318 26),(R Z5697 u27 27),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u45 Z2331 45),(R Z7056 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4867 u72 72) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u14 Z1539 14),Z5823,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u113 Z2556 113),(R Z7328 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3467⟩,⟨⟨Z1004,Z5286,Z1004,Z1004⟩,⟨(R u109 Z1918 109),(R Z6236 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2769,(R (R Z7577 u64 64) u128 128),Z2769,Z2769⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4475 u27 27) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1150 23),Z5481,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u107 Z2227 107),(R Z6919 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2995 u90 90)⟩,⟨⟨Z354,Z4728,Z354,Z354⟩,⟨Z1409,(R Z5758 u96 96),Z1409,Z1409⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7179 u10 10) u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3209⟩,⟨⟨Z772,(R Z4893 u72 72),Z772,Z772⟩,⟨(R Z1647 u64 64),Z5850,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2617 113),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3615⟩,⟨⟨Z1029,Z5310,Z1029,Z1029⟩,⟨(R u104 Z1982 104),(R (R Z6446 u64 64) u128 128),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2787,(R (R Z7666 u64 64) u128 128),Z2787,Z2787⟩,Z3854⟩⟩,⟨⟨⟨Z160,(R Z4509 u27 27),Z160,Z160⟩,⟨Z1201,Z5506,Z1201,Z1201⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z6958 u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z4789 u72 72) u96 96),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1461 u90 90) u96 96),(R Z5774 u96 96),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u49 Z2490 49),(R Z7238 u10 10),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5210 u27 27),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1771,Z5870,Z1771,Z1771⟩,⟨Z2669,Z7419,Z2669,Z2669⟩,Z3671⟩,⟨⟨(R Z1091 u87 87),(R Z5358 u27 27),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u104 Z2032 104),(R Z6715 u16 16),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R Z2838 u87 87),(R (R Z7767 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4034 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,Z5407,Z1114,Z1114⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6792 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨Z244,Z4600,Z244,Z244⟩,⟨(R (R (R Z1252 u72 72) u87 87) u96 96),(R Z5684 u27 27),(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,⟨(R u45 Z2312 45),(R (R Z7008 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u16 16),(R (R Z4845 u27 27) u72 72),(R (R u12 (R Z587 u10 10) 12) u16 16),(R (R u12 (R Z587 u10 10) 12) u16 16)⟩,⟨(R u93 Z1516 93),Z5803,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u49 Z2527 49),(R Z7307 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3439⟩,⟨⟨Z989,(R Z5268 u96 96),Z989,Z989⟩,⟨(R Z1859 u40 40),(R (R Z6170 u10 10) u16 16),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2725 113),Z7512,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4248,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1137,(R Z5467 u96 96),Z1137,Z1137⟩,⟨Z2206,(R Z6885 u16 16),Z2206,Z2206⟩,(R u26 Z2964 26)⟩,⟨⟨Z300,Z4677,Z300,Z300⟩,⟨(R u26 (R Z1330 u10 10) 26),(R Z5701 u27 27),(R u26 (R Z1330 u10 10) 26),(R u26 (R Z1330 u10 10) 26)⟩,⟨(R u45 Z2335 45),(R (R Z7106 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R u14 Z695 14) u16 16),(R Z4874 u72 72),(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨(R u23 Z1580 23),Z5827,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2576 49),(R Z7333 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3495⟩,⟨⟨Z1008,Z5298,Z1008,Z1008⟩,⟨Z1943,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1943,Z1943⟩,⟨Z2774,Z7601,Z2774,Z2774⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4488 u27 27),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1154 23),Z5487,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u107 Z2233 107),(R Z6927 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2999⟩,⟨⟨(R Z374 u16 16),(R (R Z4772 u27 27) u72 72),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1413,(R Z5762 u96 96),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R (R Z7187 u10 10) u16 16) u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R (R (R Z824 u72 72) u76 76) u78 78) u96 96),(R Z4897 u72 72),(R (R (R (R Z824 u72 72) u76 76) u78 78) u96 96),(R (R (R (R Z824 u72 72) u76 76) u78 78) u96 96)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5856,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2647,(R Z7388 u16 16),Z2647,Z2647⟩,Z3619⟩,⟨⟨Z1033,(R Z5317 u96 96),Z1033,Z1033⟩,⟨Z1994,Z6476,Z1994,Z1994⟩,⟨Z2801,(R (R Z7686 u64 64) u128 128),Z2801,Z2801⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4556 u96 96),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u23 Z1206 23),(R (R Z5664 u27 27) u96 96),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u43 Z2250 43),Z6964,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3067⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4798 u72 72),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1493 93),(R Z5778 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),(R Z7249 u10 10),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3339⟩,⟨⟨Z906,Z5215,Z906,Z906⟩,⟨Z1780,Z5982,Z1780,Z1780⟩,⟨Z2674,Z7429,Z2674,Z2674⟩,Z3677⟩,⟨⟨Z1098,(R Z5373 u96 96),Z1098,Z1098⟩,⟨Z2048,Z6722,Z2048,Z2048⟩,⟨Z2844,(R (R Z7781 u64 64) u128 128),Z2844,Z2844⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4206 u27 27),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1124,(R Z5445 u27 27),Z1124,Z1124⟩,⟨Z2155,(R (R Z6817 u64 64) u128 128),Z2155,Z2155⟩,(R u113 Z2934 113)⟩,⟨⟨(R u14 Z261 14),Z4620,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1293 93),(R Z5689 u27 27),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2320 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z618,(R (R Z4859 u72 72) u96 96),Z618,Z618⟩,⟨(R u26 Z1530 26),Z5810,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2532 49),(R Z7316 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3455⟩,⟨⟨Z993,(R Z5272 u96 96),Z993,Z993⟩,⟨(R u104 Z1869 104),(R Z6194 u10 10),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨Z2749,(R (R Z7530 u64 64) u128 128),Z2749,Z2749⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4322 u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,(R Z5471 u96 96),Z1141,Z1141⟩,⟨(R u43 Z2216 43),(R Z6904 u10 10),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2975⟩,⟨⟨(R u23 Z310 23),Z4692,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1390,(R Z5705 u27 27),Z1390,Z1390⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7169 u64 64) u128 128),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3201⟩,⟨⟨(R Z747 u16 16),(R Z4881 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1610 93),Z5834,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2602 113),(R Z7341 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3521⟩,⟨⟨Z1020,Z5302,Z1020,Z1020⟩,⟨(R Z1965 u40 40),Z6302,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2778,(R (R Z7626 u64 64) u128 128),Z2778,Z2778⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4496 u27 27),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1158 23),Z5496,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u107 Z2237 107),Z6933,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3021 u27 27)⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4778 u72 72),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u26 (R u12 Z1427 12) 26),(R Z5766 u96 96),(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨Z2435,(R (R (R Z7201 u10 10) u64 64) u128 128),Z2435,Z2435⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u96 96),(R Z4901 u72 72),(R (R (R Z828 u72 72) u76 76) u96 96),(R (R (R Z828 u72 72) u76 76) u96 96)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5860,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2652,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2652,Z2652⟩,Z3635⟩,⟨⟨Z1037,Z5322,Z1037,Z1037⟩,⟨(R Z2018 u40 40),Z6552,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2818,(R (R Z7729 u64 64) u128 128),Z2818,Z2818⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z4560 u96 96),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u23 Z1210 23),(R (R Z5668 u27 27) u96 96),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u107 Z2270 107),Z6973,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4805 u72 72),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u93 Z1497 93),(R Z5782 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),(R Z7261 u10 10),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3393⟩,⟨⟨Z932,Z5220,Z932,Z932⟩,⟨(R u43 Z1789 43),Z6012,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2678,Z7449,Z2678,Z2678⟩,Z3684⟩,⟨⟨Z1102,(R Z5377 u96 96),Z1102,Z1102⟩,⟨(R u104 Z2080 104),(R (R Z6748 u10 10) u16 16),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z7796 u64 64) u128 128),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4220,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1128,(R Z5449 u27 27),Z1128,Z1128⟩,⟨Z2197,(R (R Z6828 u64 64) u128 128),Z2197,Z2197⟩,Z2947⟩,⟨⟨(R u14 Z267 14),Z4640,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u26 Z1311 26),(R Z5693 u27 27),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u109 Z2327 109),(R (R (R Z7052 u10 10) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 Z657 109),(R (R Z4863 u72 72) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u14 Z1535 14),Z5815,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u113 Z2552 113),(R Z7322 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3462⟩,⟨⟨Z1000,(R Z5276 u96 96),Z1000,Z1000⟩,⟨Z1887,(R Z6222 u10 10),Z1887,Z1887⟩,⟨Z2757,(R (R Z7566 u64 64) u128 128),Z2757,Z2757⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4340,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1145,Z5477,Z1145,Z1145⟩,⟨(R u43 Z2223 43),(R Z6913 u10 10),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2986⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4712,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1395,(R Z5754 u96 96),Z1395,Z1395⟩,⟨(R u109 Z2360 109),(R (R Z7175 u10 10) u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z755,(R Z4889 u72 72),Z755,Z755⟩,⟨(R (R Z1623 u87 87) u96 96),Z5842,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2612 113),(R Z7357 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3569⟩,⟨⟨Z1025,Z5306,Z1025,Z1025⟩,⟨(R u104 Z1973 104),Z6332,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨Z2782,(R (R Z7651 u64 64) u128 128),Z2782,Z2782⟩,Z3829⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4500 u27 27),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u23 Z1163 23),Z5501,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2242,Z6941,Z2242,Z2242⟩,(R u107 Z3035 107)⟩,⟨⟨(R u65 Z437 65),(R Z4782 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u12 Z1432 12),(R Z5770 u96 96),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z7226 u10 10) u64 64) u128 128),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3263⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5198 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,Z5865,Z1754,Z1754⟩,⟨Z2662,(R (R Z7410 u64 64) u128 128),Z2662,Z2662⟩,Z3653⟩,⟨⟨Z1041,Z5326,Z1041,Z1041⟩,⟨(R u104 Z2025 104),(R (R Z6626 u64 64) u128 128),(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z2834,(R (R Z7747 u64 64) u128 128),Z2834,Z2834⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4572 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1217,(R Z5672 u27 27),Z1217,Z1217⟩,⟨(R u107 Z2276 107),Z6979,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3092⟩,⟨⟨(R u107 Z551 107),(R Z4811 u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1501 93),(R Z5786 u96 96),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u113 Z2517 113),(R (R (R Z7289 u10 10) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3399⟩,⟨⟨Z970,(R Z5250 u27 27),Z970,Z970⟩,⟨(R u107 Z1819 107),Z6042,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2694 49),(R (R Z7460 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3708⟩,⟨⟨Z1106,(R Z5381 u96 96),Z1106,Z1106⟩,⟨(R u104 Z2087 104),(R Z6760 u10 10),(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨(R u104 Z2872 104),(R (R Z7831 u64 64) u128 128),(R u104 Z2872 104),(R u104 Z2872 104)⟩,(R (R Z4003 u27 27) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4020 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1111,Z5396,Z1111,Z1111⟩,⟨(R u104 (R Z2099 u72 72) 104),(R Z6766 u16 16),(R u104 (R Z2099 u72 72) 104),(R u104 (R Z2099 u72 72) 104)⟩,(R u104 Z2885 104)⟩,⟨⟨(R u65 Z233 65),(R Z4584 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1240,(R Z5679 u27 27),Z1240,Z1240⟩,⟨(R u45 Z2309 45),Z7002,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z559 u76 76),(R (R Z4842 u27 27) u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1513 93),Z5795,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u49 Z2523 49),(R Z7295 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3434⟩,⟨⟨(R Z985 u87 87),(R Z5255 u27 27),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1847,Z6070,Z1847,Z1847⟩,⟨(R u113 Z2718 113),Z7491,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4240,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1134,(R Z5464 u96 96),Z1134,Z1134⟩,⟨Z2203,(R (R Z6877 u64 64) u128 128),Z2203,Z2203⟩,(R u26 Z2959 26)⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4668,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u26 Z1320 26),(R Z5698 u27 27),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u45 Z2332 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3158⟩,⟨⟨(R (R u14 (R Z692 u10 10) 14) u16 16),(R Z4868 u72 72),(R (R u14 (R Z692 u10 10) 14) u16 16),(R (R u14 (R Z692 u10 10) 14) u16 16)⟩,⟨(R u93 Z1554 93),Z5824,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2557 113),(R Z7330 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3488⟩,⟨⟨Z1005,Z5287,Z1005,Z1005⟩,⟨(R u109 Z1924 109),(R Z6248 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2770,(R (R Z7587 u64 64) u128 128),Z2770,Z2770⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4476 u27 27) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1151 23),Z5483,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u107 Z2229 107),(R Z6920 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z2996 u90 90)⟩,⟨⟨Z356,Z4732,Z356,Z356⟩,⟨Z1410,(R Z5759 u96 96),Z1410,Z1410⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7181 u10 10) u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3210 u128 128)⟩,⟨⟨Z773,(R Z4894 u72 72),Z773,Z773⟩,⟨(R (R Z1648 u16 16) u64 64),Z5851,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2628,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2628,Z2628⟩,Z3616⟩,⟨⟨Z1030,Z5311,Z1030,Z1030⟩,⟨(R u104 Z1983 104),(R (R Z6448 u64 64) u128 128),(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2795,(R (R Z7672 u64 64) u128 128),Z2795,Z2795⟩,Z3855⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4511 u27 27),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u23 Z1203 23),Z5507,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u43 Z2247 43),Z6959,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4791 u72 72),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u96 96),(R Z5775 u96 96),(R (R (R Z1462 u76 76) u90 90) u96 96),(R (R (R Z1462 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2505 49),(R Z7239 u10 10),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3327⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5212 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1774,Z5871,Z1774,Z1774⟩,⟨Z2671,(R (R Z7422 u64 64) u128 128),Z2671,Z2671⟩,Z3672⟩,⟨⟨Z1095,(R Z5359 u27 27),Z1095,Z1095⟩,⟨Z2035,Z6719,Z2035,Z2035⟩,⟨(R Z2839 u87 87),(R (R Z7768 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4040 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1115,Z5408,Z1115,Z1115⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6806,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z247,Z4612,Z247,Z247⟩,⟨(R (R Z1253 u72 72) u96 96),(R Z5685 u27 27),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u109 Z2314 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3105⟩,⟨⟨(R (R u12 (R Z588 u10 10) 12) u16 16),(R (R Z4846 u27 27) u72 72),(R (R u12 (R Z588 u10 10) 12) u16 16),(R (R u12 (R Z588 u10 10) 12) u16 16)⟩,⟨(R u93 Z1517 93),Z5804,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u49 Z2528 49),(R Z7308 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3451⟩,⟨⟨Z990,(R Z5269 u96 96),Z990,Z990⟩,⟨Z1861,(R Z6174 u10 10),Z1861,Z1861⟩,⟨(R u113 Z2726 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4252,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1138,(R Z5468 u96 96),Z1138,Z1138⟩,⟨(R u43 Z2212 43),Z6889,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u26 Z2965 26)⟩,⟨⟨Z304,Z4679,Z304,Z304⟩,⟨(R u26 (R Z1331 u10 10) 26),(R Z5702 u27 27),(R u26 (R Z1331 u10 10) 26),(R u26 (R Z1331 u10 10) 26)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7115,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R u14 (R Z697 u10 10) 14) u16 16),(R Z4875 u72 72),(R (R u14 (R Z697 u10 10) 14) u16 16),(R (R u14 (R Z697 u10 10) 14) u16 16)⟩,⟨(R u23 Z1581 23),Z5831,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2579 49),(R Z7334 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3496⟩,⟨⟨Z1016,Z5299,Z1016,Z1016⟩,⟨Z1953,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1953,Z1953⟩,⟨Z2775,(R (R Z7604 u64 64) u128 128),Z2775,Z2775⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4489 u27 27),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1155 23),Z5493,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u107 Z2234 107),(R Z6928 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4774 u72 72) u96 96),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u26 Z1424 26),(R Z5763 u96 96),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7191 u10 10),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),(R Z4898 u72 72),(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨Z1678,Z5857,Z1678,Z1678⟩,⟨Z2648,(R Z7390 u16 16),Z2648,Z2648⟩,Z3620⟩,⟨⟨Z1034,Z5318,Z1034,Z1034⟩,⟨Z1996,(R (R Z6490 u64 64) u128 128),Z1996,Z1996⟩,⟨Z2804,(R (R Z7687 u64 64) u128 128),Z2804,Z2804⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4557 u96 96),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u23 Z1207 23),(R (R Z5665 u27 27) u96 96),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6967,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z4801 u27 27) u72 72),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1494 93),(R Z5779 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2509 113),(R Z7250 u10 10),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3357⟩,⟨⟨Z922,Z5217,Z922,Z922⟩,⟨Z1781,Z5983,Z1781,Z1781⟩,⟨Z2675,Z7430,Z2675,Z2675⟩,Z3680⟩,⟨⟨Z1099,(R Z5374 u96 96),Z1099,Z1099⟩,⟨(R u104 Z2076 104),Z6729,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2847,(R (R Z7790 u64 64) u128 128),Z2847,Z2847⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4208 u27 27),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1125,(R Z5446 u27 27),Z1125,Z1125⟩,⟨Z2176,Z6819,Z2176,Z2176⟩,(R u113 Z2937 113)⟩,⟨⟨(R u14 Z262 14),Z4625,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1304 u90 90),(R Z5690 u27 27),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 Z2321 109),(R (R Z7035 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4860 u72 72) u96 96),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u26 (R u14 Z1531 14) 26),Z5812,(R u26 (R u14 Z1531 14) 26),(R u26 (R u14 Z1531 14) 26)⟩,⟨(R u113 Z2549 113),(R Z7318 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3456⟩,⟨⟨Z994,(R Z5273 u96 96),Z994,Z994⟩,⟨(R u104 Z1870 104),(R Z6198 u10 10),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z2750,(R (R Z7538 u64 64) u128 128),Z2750,Z2750⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4324 u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1142,(R Z5472 u96 96),Z1142,Z1142⟩,⟨(R u43 Z2217 43),(R Z6905 u10 10),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2978⟩,⟨⟨(R u23 Z320 23),Z4700,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1391,(R Z5706 u27 27),Z1391,Z1391⟩,⟨(R u109 Z2356 109),(R (R Z7171 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3202⟩,⟨⟨(R Z748 u16 16),(R Z4882 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1611 93),Z5836,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2603 113),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3536⟩,⟨⟨Z1021,Z5303,Z1021,Z1021⟩,⟨(R Z1967 u40 40),Z6304,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2779,(R (R Z7629 u64 64) u128 128),Z2779,Z2779⟩,Z3826⟩⟩,⟨⟨⟨Z141,(R Z4497 u27 27),Z141,Z141⟩,⟨(R u23 Z1159 23),Z5498,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u107 Z2238 107),Z6934,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z406,(R Z4779 u72 72),Z406,Z406⟩,⟨(R u26 (R u12 Z1429 12) 26),(R Z5767 u96 96),(R u26 (R u12 Z1429 12) 26),(R u26 (R u12 Z1429 12) 26)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7210 u10 10),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R (R (R Z829 u72 72) u76 76) u78 78) u96 96),(R Z4902 u72 72),(R (R (R (R Z829 u72 72) u76 76) u78 78) u96 96),(R (R (R (R Z829 u72 72) u76 76) u78 78) u96 96)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5861,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2653,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2653,Z2653⟩,Z3639⟩,⟨⟨Z1038,Z5323,Z1038,Z1038⟩,⟨(R Z2020 u40 40),Z6562,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2821,(R (R Z7731 u64 64) u128 128),Z2821,Z2821⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R Z4564 u96 96),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u23 Z1211 23),(R (R Z5669 u27 27) u96 96),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u107 Z2271 107),Z6975,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z4806 u72 72),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u93 Z1498 93),(R Z5783 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2513 113),(R Z7263 u10 10),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3394⟩,⟨⟨(R Z933 u90 90),Z5221,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u43 Z1801 43),(R (R Z6026 u64 64) u128 128),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2682 49),(R (R Z7452 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3686⟩,⟨⟨Z1103,(R Z5378 u96 96),Z1103,Z1103⟩,⟨(R u104 Z2081 104),(R Z6749 u10 10),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7814 u64 64) u128 128),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,(R Z3926 u27 27)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4224,Z35,Z35⟩,⟨Z1129,(R Z5450 u27 27),Z1129,Z1129⟩,⟨Z2199,(R (R Z6847 u64 64) u128 128),Z2199,Z2199⟩,Z2952⟩,⟨⟨Z270,Z4648,Z270,Z270⟩,⟨(R u26 Z1312 26),(R Z5694 u27 27),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u109 Z2328 109),(R Z7053 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 Z659 109),(R (R Z4864 u72 72) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u26 (R u14 Z1536 14) 26),Z5816,(R u26 (R u14 Z1536 14) 26),(R u26 (R u14 Z1536 14) 26)⟩,⟨(R u113 Z2553 113),(R Z7323 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3463⟩,⟨⟨Z1001,Z5280,Z1001,Z1001⟩,⟨Z1890,(R Z6226 u10 10),Z1890,Z1890⟩,⟨Z2762,Z7568,Z2762,Z2762⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4362,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,Z5478,Z1146,Z1146⟩,⟨(R u43 Z2224 43),(R (R (R Z6916 u10 10) u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2989⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4718,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1398,(R Z5755 u96 96),Z1398,Z1398⟩,⟨(R u109 Z2361 109),(R (R Z7176 u10 10) u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z756,(R Z4890 u72 72),Z756,Z756⟩,⟨Z1626,Z5847,Z1626,Z1626⟩,⟨(R u113 Z2613 113),(R Z7358 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3570⟩,⟨⟨Z1026,Z5307,Z1026,Z1026⟩,⟨Z1975,(R (R Z6348 u64 64) u128 128),Z1975,Z1975⟩,⟨Z2783,Z7655,Z2783,Z2783⟩,Z3830⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4502 u27 27),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u23 Z1166 23),Z5502,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2243 43),Z6942,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z440 65),(R Z4783 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1433 12),(R Z5771 u96 96),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u104 Z2476 104),(R Z7229 u10 10),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3317⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5202,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z5867,Z1755,Z1755⟩,⟨Z2663,Z7411,Z2663,Z2663⟩,Z3654⟩,⟨⟨(R Z1067 u29 29),(R (R Z5353 u27 27) u96 96),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u104 Z2026 104),(R (R Z6652 u64 64) u128 128),(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨(R Z2835 u87 87),(R (R Z7753 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4574 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1218,(R Z5674 u27 27),Z1218,Z1218⟩,⟨(R u45 Z2299 45),(R (R Z6981 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3093⟩,⟨⟨(R u107 Z554 107),(R Z4812 u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1503 93),(R Z5787 u96 96),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2518 113),(R (R (R Z7291 u10 10) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3401⟩,⟨⟨Z971,(R Z5251 u27 27),Z971,Z971⟩,⟨(R u107 Z1827 107),Z6046,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2708 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3710⟩,⟨⟨Z1107,Z5382,Z1107,Z1107⟩,⟨(R u104 Z2089 104),(R Z6761 u10 10),(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨Z2873,(R (R Z7845 u64 64) u128 128),Z2873,Z2873⟩,(R (R Z4004 u27 27) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4029 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1112,Z5404,Z1112,Z1112⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6767 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u65 Z237 65),(R Z4586 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1248 u72 72) u87 87) u96 96),(R Z5681 u27 27),(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,⟨(R u45 Z2310 45),Z7004,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3102⟩,⟨⟨(R u12 Z573 12),(R (R Z4843 u27 27) u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1514 93),Z5799,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u49 Z2525 49),(R Z7303 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3436⟩,⟨⟨Z986,(R Z5256 u27 27),Z986,Z986⟩,⟨Z1853,Z6072,Z1853,Z1853⟩,⟨(R u113 Z2719 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4244,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1135,(R Z5465 u96 96),Z1135,Z1135⟩,⟨Z2204,(R (R Z6880 u64 64) u128 128),Z2204,Z2204⟩,(R u26 Z2962 26)⟩,⟨⟨(R Z298 u78 78),Z4672,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u26 Z1322 26),(R Z5699 u27 27),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7081 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3176⟩,⟨⟨(R (R u14 (R Z693 u10 10) 14) u16 16),(R Z4870 u72 72),(R (R u14 (R Z693 u10 10) 14) u16 16),(R (R u14 (R Z693 u10 10) 14) u16 16)⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),Z5825,(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2558 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3489⟩,⟨⟨Z1006,Z5290,Z1006,Z1006⟩,⟨(R u109 Z1930 109),(R Z6256 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2771,Z7593,Z2771,Z2771⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4480 u27 27),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1152 23),Z5485,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u107 Z2230 107),(R Z6922 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z2997 u90 90)⟩,⟨⟨Z359,(R Z4768 u72 72),Z359,Z359⟩,⟨Z1411,(R Z5760 u96 96),Z1411,Z1411⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7183 u10 10) u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3211⟩,⟨⟨Z774,(R Z4895 u72 72),Z774,Z774⟩,⟨(R (R Z1649 u16 16) u64 64),Z5853,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2645,(R Z7379 u16 16),Z2645,Z2645⟩,Z3617⟩,⟨⟨Z1031,Z5312,Z1031,Z1031⟩,⟨(R u104 Z1985 104),Z6456,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R u23 Z2796 23),(R (R Z7681 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3858⟩⟩,⟨⟨⟨Z164,(R Z4512 u27 27),Z164,Z164⟩,⟨(R u23 Z1204 23),Z5508,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u43 Z2248 43),Z6961,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3047⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4793 u72 72),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5776 u96 96),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u113 Z2506 113),(R (R (R Z7247 u10 10) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3328⟩,⟨⟨Z883,Z5213,Z883,Z883⟩,⟨Z1778,Z5872,Z1778,Z1778⟩,⟨Z2672,Z7424,Z2672,Z2672⟩,Z3674⟩,⟨⟨Z1096,(R Z5361 u27 27),Z1096,Z1096⟩,⟨Z2038,Z6720,Z2038,Z2038⟩,⟨Z2840,(R (R Z7775 u64 64) u128 128),Z2840,Z2840⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4044 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1122,Z5413,Z1122,Z1122⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6810,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u14 Z249 14),Z4616,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1254,(R Z5686 u27 27),Z1254,Z1254⟩,⟨(R u109 Z2316 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4847 u27 27) u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1518 93),Z5805,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u49 Z2529 49),(R Z7309 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3452⟩,⟨⟨Z991,(R Z5270 u96 96),Z991,Z991⟩,⟨(R Z1862 u40 40),(R Z6186 u10 10),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2734,Z7522,Z2734,Z2734⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4274 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1139,(R Z5469 u96 96),Z1139,Z1139⟩,⟨(R u43 Z2213 43),(R (R Z6900 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u26 Z2966 26)⟩,⟨⟨(R u23 Z308 23),Z4681,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u26 (R Z1333 u10 10) 26),(R Z5703 u27 27),(R u26 (R Z1333 u10 10) 26),(R u26 (R Z1333 u10 10) 26)⟩,⟨(R u45 Z2337 45),(R (R Z7117 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3191⟩,⟨⟨Z724,(R Z4878 u72 72),Z724,Z724⟩,⟨Z1582,Z5832,Z1582,Z1582⟩,⟨(R u49 Z2586 49),(R Z7338 u16 16),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3498⟩,⟨⟨Z1017,Z5300,Z1017,Z1017⟩,⟨Z1962,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1962,Z1962⟩,⟨Z2776,(R (R Z7611 u64 64) u128 128),Z2776,Z2776⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4491 u27 27),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1156 23),Z5494,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u107 Z2235 107),(R Z6929 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4775 u72 72),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u26 (R u12 Z1425 12) 26),(R Z5764 u96 96),(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7192 u10 10),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R Z4899 u72 72),(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5858,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2650,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2650,Z2650⟩,Z3632⟩,⟨⟨Z1035,Z5319,Z1035,Z1035⟩,⟨Z2008,(R (R Z6492 u64 64) u128 128),Z2008,Z2008⟩,⟨(R u23 Z2807 23),(R (R Z7696 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3862⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4558 u96 96),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u23 Z1208 23),(R (R Z5666 u27 27) u96 96),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z6970 u64 64) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R Z3074 u64 64)⟩,⟨⟨Z512,(R (R Z4803 u72 72) u96 96),Z512,Z512⟩,⟨(R u93 Z1495 93),(R Z5780 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),(R Z7255 u10 10),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3375⟩,⟨⟨(R Z930 u90 90),Z5218,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1782,Z5984,Z1782,Z1782⟩,⟨Z2676,(R (R Z7433 u64 64) u128 128),Z2676,Z2676⟩,Z3682⟩,⟨⟨Z1100,(R Z5375 u96 96),Z1100,Z1100⟩,⟨(R u104 Z2077 104),(R (R Z6730 u64 64) u128 128),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2853,(R (R Z7793 u64 64) u128 128),Z2853,Z2853⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4214 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1126,(R Z5447 u27 27),Z1126,Z1126⟩,⟨(R Z2177 u10 10),Z6821,(R Z2177 u10 10),(R Z2177 u10 10)⟩,Z2942⟩,⟨⟨Z263,Z4627,Z263,Z263⟩,⟨(R u26 Z1308 26),(R Z5691 u27 27),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u109 Z2323 109),(R (R Z7036 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z4861 u72 72) u96 96),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u26 Z1532 26),Z5813,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u113 Z2550 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3458⟩,⟨⟨Z995,(R Z5274 u96 96),Z995,Z995⟩,⟨Z1873,(R Z6218 u10 10),Z1873,Z1873⟩,⟨Z2754,(R (R Z7545 u64 64) u128 128),Z2754,Z2754⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4330 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1143,Z5473,Z1143,Z1143⟩,⟨(R u43 Z2221 43),(R Z6908 u10 10),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2983⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4704,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1393,(R Z5707 u27 27),Z1393,Z1393⟩,⟨(R u109 Z2357 109),(R (R Z7173 u10 10) u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3203⟩,⟨⟨(R Z749 u16 16),(R Z4886 u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1614 93),Z5837,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2604 113),(R Z7348 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3564⟩,⟨⟨Z1022,Z5304,Z1022,Z1022⟩,⟨(R Z1969 u40 40),Z6312,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2780,(R (R Z7632 u64 64) u128 128),Z2780,Z2780⟩,Z3827⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4498 u27 27),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u23 Z1160 23),Z5499,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2240 107),Z6936,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z429 u10 10),(R Z4780 u72 72),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u12 Z1430 12),(R Z5768 u96 96),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7215 u10 10),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4903 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,Z5862,Z1731,Z1731⟩,⟨Z2654,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2654,Z2654⟩,Z3641⟩,⟨⟨Z1039,Z5324,Z1039,Z1039⟩,⟨(R Z2021 u40 40),(R (R Z6568 u64 64) u128 128),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2827,(R (R Z7732 u64 64) u128 128),Z2827,Z2827⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4568 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1215,(R (R Z5670 u27 27) u96 96),Z1215,Z1215⟩,⟨(R u107 Z2273 107),Z6977,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3080⟩,⟨⟨(R u43 Z525 43),(R Z4809 u72 72),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1499 93),(R Z5784 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z7264 u10 10) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3395⟩,⟨⟨(R Z934 u90 90),(R (R Z5248 u27 27) u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1815 107),(R Z6034 u10 10),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2687 49),Z7456,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3688⟩,⟨⟨Z1104,(R Z5379 u96 96),Z1104,Z1104⟩,⟨(R u104 Z2083 104),(R Z6752 u10 10),(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨Z2867,(R (R Z7816 u64 64) u128 128),Z2867,Z2867⟩,(R Z3984 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4228,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1130,(R Z5451 u27 27),Z1130,Z1130⟩,⟨Z2200,(R (R Z6855 u64 64) u128 128),Z2200,Z2200⟩,(R u26 Z2953 26)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4652,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u26 Z1314 26),(R Z5695 u27 27),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2329,(R Z7054 u16 16),Z2329,Z2329⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4865 u72 72) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u26 Z1537 26),Z5817,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u113 Z2554 113),(R Z7325 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3464⟩,⟨⟨Z1002,Z5283,Z1002,Z1002⟩,⟨(R u45 Z1892 45),(R (R (R Z6230 u10 10) u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2764,Z7569,Z2764,Z2764⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4473 u27 27) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1147,Z5479,Z1147,Z1147⟩,⟨(R u43 Z2225 43),(R Z6917 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2993⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4724,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1407,(R Z5756 u96 96),Z1407,Z1407⟩,⟨(R u109 Z2363 109),(R (R Z7177 u10 10) u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3207 u128 128)⟩,⟨⟨Z758,(R Z4891 u72 72),Z758,Z758⟩,⟨Z1630,Z5848,Z1630,Z1630⟩,⟨(R u113 Z2614 113),(R Z7360 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3613⟩,⟨⟨Z1027,Z5308,Z1027,Z1027⟩,⟨Z1979,Z6356,Z1979,Z1979⟩,⟨Z2784,Z7656,Z2784,Z2784⟩,Z3831⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4504 u27 27),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u23 Z1167 23),Z5504,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2244 43),(R (R Z6945 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u65 Z446 65),(R Z4784 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1448,(R Z5772 u96 96),Z1448,Z1448⟩,⟨(R u104 Z2479 104),(R Z7234 u10 10),(R u104 Z2479 104),(R u104 Z2479 104)⟩,Z3319⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5206,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z5868,Z1756,Z1756⟩,⟨Z2665,Z7413,Z2665,Z2665⟩,Z3656⟩,⟨⟨(R u93 Z1076 93),(R Z5354 u27 27),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z2028 104),(R (R Z6700 u64 64) u128 128),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨(R Z2836 u87 87),(R (R Z7762 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4576 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1219,(R Z5676 u27 27),Z1219,Z1219⟩,⟨(R u45 Z2300 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3094⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4839 u27 27) u72 72) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1506 93),(R Z5788 u96 96),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z7292 u10 10) u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3405⟩,⟨⟨Z972,(R Z5252 u27 27),Z972,Z972⟩,⟨Z1833,Z6048,Z1833,Z1833⟩,⟨(R u113 Z2712 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3712⟩,⟨⟨Z1108,Z5384,Z1108,Z1108⟩,⟨(R u104 Z2092 104),(R (R (R Z6763 u10 10) u64 64) u128 128),(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R u104 Z2876 104),(R (R Z7847 u64 64) u128 128),(R u104 Z2876 104),(R u104 Z2876 104)⟩,(R (R Z4010 u72 72) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25879 ok25879)
