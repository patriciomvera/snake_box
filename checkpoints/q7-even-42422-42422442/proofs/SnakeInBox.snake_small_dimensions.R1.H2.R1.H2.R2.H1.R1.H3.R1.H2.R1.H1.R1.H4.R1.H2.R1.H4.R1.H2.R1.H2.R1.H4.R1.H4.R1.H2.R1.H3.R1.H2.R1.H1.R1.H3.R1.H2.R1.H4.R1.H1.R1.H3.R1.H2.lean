import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s14871 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 950356289807319082) (lf 155655) (lf 155655)) (lf 34638441930803) (lf 1990887) (lf 3228021)) (node (node (lf 663601) (lf 1071931485487333384) (lf 663601) (lf 663601)) (lf 105015911309471) (lf 1941733) (lf 1116999922857476160)) (node (node (lf 352291) (lf 7674728331454972461094) (lf 352291) (lf 352291)) (lf 12249124504285802479684) (lf 8121131065) (lf 139650460008506)) (node (lf 129205167038635) (lf 6510288921) (lf 3490079) (lf 9372062987713613070400))) (node (node (node (lf 11074084997) (lf 1071972721737187378) (lf 11074084997) (lf 11074084997)) (lf 35737953558553) (lf 15906709733) (lf 1008913529116033048)) (node (node (lf 10671562903) (lf 78069352562702) (lf 10671562903) (lf 10671562903)) (lf 4362575921) (lf 16040730801) (lf 123155503644696)) (node (node (lf 8412490009117514285188) (lf 104457765879864) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6510223439) (lf 17114816755) (lf 136353669906516)) (node (lf 4228259883) (lf 680011) (lf 3195187) (lf 1071972718918615048))) (node (node (node (lf 2751668233) (lf 1071972722542493758) (lf 2751668233) (lf 2751668233)) (lf 67624059232307) (lf 15638257831) (lf 15033720928)) (node (node (lf 972865490711134344) (lf 130852622024764) (lf 972865490711134344) (lf 972865490711134344)) (lf 1630279) (lf 13724918087124272316500) (lf 123155906297886)) (node (lf 31339370061863) (lf 102762974726248130400632900) (lf 1148555360443547838) (lf 9371810772940340330536)) (node (lf 7449600039) (lf 2056347) (lf 3457353) (lf 950357387842568212))) (node (node (node (lf 5301854223) (lf 7674593206973476683784) (lf 5301854223) (lf 5301854223)) (lf 35738356211743) (lf 16712016041) (lf 102266125443130)) (node (node (lf 105014031999119) (lf 765703200144965670) (lf 105014031999119) (lf 105014031999119)) (lf 119311039013001) (lf 2023543) (lf 13423181896)) (node (lf 97318121824421) (lf 1728711) (lf 3178761) (lf 1116994973712973882)) (node (lf 11289920813158002606098) (lf 1843297) (lf 3375457) (lf 1044951123033391140)))) (node (node (node (node (lf 1335429) (lf 116009885728810) (lf 1335429) (lf 1335429)) (lf 93696104730989123407855638) (lf 1925283) (lf 3449251)) (node (node (lf 12013707411) (lf 8560226073697495678984) (lf 12013707411) (lf 12013707411)) (lf 864796144299327646) (lf 8523735119) (lf 1144024269602144328)) (node (node (lf 1400995) (lf 855777391849996330) (lf 1400995) (lf 1400995)) (lf 100949364644900102929465358) (lf 1121531563521933528) (lf 123158187999296)) (node (lf 8633913990596238000266) (lf 15101272277) (lf 3227941) (lf 950352988990685192))) (node (node (node (lf 13221798021) (lf 116012436029496) (lf 13221798021) (lf 13221798021)) (lf 66524279136281) (lf 16443613413) (lf 1409187)) (node (node (lf 12282224791) (lf 1044913185855340558) (lf 12282224791) (lf 12282224791)) (lf 12953452704) (lf 15638077617) (lf 927836091439497240)) (node (node (lf 127005875314855) (lf 936856480001851448) (lf 127005875314855) (lf 127005875314855)) (lf 6510223433) (lf 16846250171) (lf 139654620758136)) (node (lf 3288653839) (lf 104576584825608356753915930) (lf 3178809) (lf 950350790370050062))) (node (node (node (lf 110512261111943) (lf 1071984269629177960) (lf 110512261111943) (lf 110512261111943)) (lf 138001260109995) (lf 16577781927) (lf 17047249022)) (node (node (lf 10671579275) (lf 747687702123823140) (lf 10671579275) (lf 10671579275)) (lf 13490512007) (lf 16712114419) (lf 100066832859176)) (node (lf 57728185999399) (lf 9003002017000365523092) (lf 8523817057) (lf 9150539916047970631720)) (node (lf 1450033) (lf 761941) (lf 3408207) (lf 14966587448))) (node (node (node (lf 927828394254614662) (lf 792708305234821128) (lf 927828394254614662) (lf 927828394254614662)) (lf 4228341791) (lf 7315742763) (lf 116559776604244)) (node (node (lf 8191210140627843072142) (lf 8560081975002093977638) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8560226109437932765320) (lf 16712130803) (lf 16644407416)) (node (lf 128104984289447) (lf 2023647) (lf 3457297) (lf 954873083708735560)) (node (lf 16308986035) (lf 1013431976714764448) (lf 3514795) (lf 950352991003951142)))) (node (node (node (node (lf 1335431) (lf 1044951123436044330) (lf 1335431) (lf 1335431)) (lf 100617327796375) (lf 7315726437) (lf 3383707)) (node (node (lf 151738241949714) (lf 936836692953399310) (lf 151738241949714) (lf 151738241949714)) (lf 1144019321196298398) (lf 16040911055) (lf 1144050657881211000)) (node (node (lf 1315106069458231330) (lf 1044931877552980016) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 8781650092566125297862) (lf 136905708339416) (lf 123158724870216)) (node (lf 130303739125925) (lf 15101272265) (lf 3211559) (lf 116007604027400))) (node (node (node (lf 9597689991) (lf 130856044576824) (lf 9597689991) (lf 9597689991)) (lf 11511056563710617518104) (lf 16443547813) (lf 13087752250)) (node (node (lf 10330573028832560988180) (lf 91270202982438) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1663171) (lf 130857723101360) (lf 1144008873553674264)) (node (node (lf 1035920284480454790) (lf 936856480001851452) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 123159329751240) (lf 16779149532) (lf 954857689606422558)) (node (lf 7449485327) (lf 2056413) (lf 3244349) (lf 950357387439915022))) (node (node (node (lf 900812293645844612) (lf 7674512142180183867400) (lf 900812293645844612) (lf 900812293645844612)) (lf 1126004372998013082) (lf 66527500509225) (lf 878307491057238046)) (node (node (lf 837756402512576650) (lf 8560081973902582349860) (lf 837756402512576650) (lf 837756402512576650)) (lf 99135754527527676485877828) (lf 16712114389) (lf 113260972589096)) (node (lf 57727649128485) (lf 581655) (lf 211114286383168) (lf 837769597792239670)) (node (lf 106114751766697) (lf 794719) (lf 3539279) (lf 1004393987374891044))) (node (node (node (lf 927828394254614662) (lf 74770817679368) (lf 927828394254614662) (lf 927828394254614662)) (lf 8523341879) (lf 16040943787) (lf 878307492667850806)) (node (node (lf 123708011454623) (lf 882796790993584166) (lf 123708011454623) (lf 123708011454623)) (lf 1663051) (lf 17114783987) (lf 116560447045686)) (node (lf 128104447385737) (lf 2023575) (lf 3375385) (lf 1117005968829251662)) (node (lf 16443138197) (lf 876645) (lf 3309929) (lf 116009617293350)))) (node (node (node (node (lf 1335443) (lf 1071979318270083114) (lf 1335443) (lf 1335443)) (lf 1107989974220161174) (lf 7315693605) (lf 13087473688)) (node (node (lf 1237015) (lf 765690006005432334) (lf 1237015) (lf 1237015)) (lf 4362592313) (lf 16040960209) (lf 102264782405656)) (node (node (lf 11342749829) (lf 1062946276330930224) (lf 11342749829) (lf 11342749829)) (lf 5436465225) (lf 2089211) (lf 123159127523406)) (node (lf 129754184655018) (lf 14564270233) (lf 3359023) (lf 950373879711924232))) (node (node (node (lf 11208351879) (lf 122608297689148) (lf 11208351879) (lf 11208351879)) (lf 34638710399027) (lf 7047274535) (lf 13423370312)) (node (node (lf 88520954912905) (lf 10737909816) (lf 88520954912905) (lf 88520954912905)) (lf 1026937276696404162) (lf 16443662515) (lf 92369580261406)) (node (node (lf 26940786663461) (lf 1062977062656868412) (lf 26940786663461) (lf 26940786663461)) (lf 1990867) (lf 8523833455) (lf 864785697729937448)) (node (lf 4228210703) (lf 1728715) (lf 3547567) (lf 1004407180038225934))) (node (node (node (lf 13624500363) (lf 936836692550746120) (lf 13624500363) (lf 13624500363)) (lf 173727132655674) (lf 15638257833) (lf 837761900606865448)) (node (node (lf 10551960982613777399822) (lf 936838887815741476) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 119311039013061) (lf 16712114389) (lf 139649252048936)) (node (lf 31339370061833) (lf 1827033) (lf 3219847) (lf 1116992774689718326)) (node (lf 105564995944616) (lf 1843423) (lf 3473751) (lf 122606552809508))) (node (node (node (lf 3288457225) (lf 882780298319200264) (lf 3288457225) (lf 3288457225)) (lf 140200686117051) (lf 1941613) (lf 878307492936286266)) (node (node (lf 123158188531870) (lf 936839987327369254) (lf 123158188531870) (lf 123158188531870)) (lf 663621) (lf 16577781943) (lf 105565599039546)) (node (lf 1044931881915941000) (lf 8120901717) (lf 3359007) (lf 1144030865128407124)) (node (lf 16376021140) (lf 1892581) (lf 3285391) (lf 1044957720237375526))))) (node (node (node (node (node (lf 1161964990027153414) (lf 950357389318963242) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 31339772796967) (lf 1892547) (lf 3277173)) (node (node (lf 5436219401) (lf 7674701293364533772296) (lf 5436219401) (lf 5436219401)) (lf 140200551866551) (lf 1941677) (lf 1144021520621748288)) (node (node (lf 417827) (lf 8560090984400371990570) (lf 417827) (lf 417827)) (lf 1695823) (lf 66528306077753) (lf 109964048269376)) (node (lf 837764100167843978) (lf 8120901705) (lf 3522847) (lf 9150593983432754987092))) (node (node (node (lf 13221568645) (lf 14160461880) (lf 13221568645) (lf 13221568645)) (lf 66524816023607) (lf 16443580645) (lf 1144021517937393688)) (node (node (lf 12282175639) (lf 855761998687174670) (lf 12282175639) (lf 12282175639)) (lf 106115691323553) (lf 15906709713) (lf 136349643374616)) (node (node (lf 1368103) (lf 114354578489400) (lf 1368103) (lf 1368103)) (lf 6510223433) (lf 17114816747) (lf 139652204838996)) (node (lf 3288686607) (lf 679963) (lf 3227955) (lf 1071979315988381704))) (node (node (node (lf 4899151881) (lf 1071979319612260414) (lf 4899151881) (lf 4899151881)) (lf 34638576115755) (lf 16577847527) (lf 15033983072)) (node (node (lf 1269787) (lf 6494001601647080685604) (lf 1269787) (lf 1269787)) (lf 5302198343) (lf 1675403390463279188) (lf 136350046027806)) (node (lf 26940786663433) (lf 9003002018649834406084) (lf 1148555359906676926) (lf 8265042157312772997160)) (node (lf 7449403407) (lf 9224371956932425629850) (lf 3375437) (lf 116008409333780))) (node (node (node (lf 647183) (lf 765686707470549000) (lf 647183) (lf 647183)) (lf 4362592287) (lf 15638012073) (lf 107214867365946)) (node (node (lf 8191075032088930599054) (lf 7010528451209908797478) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 128107132035209) (lf 8523817079) (lf 13825835086)) (node (lf 92919941079177) (lf 2023635) (lf 3293449) (lf 1144016571477246010)) (node (lf 11289920815357025861650) (lf 12986944728738600517712) (lf 3408225) (lf 1044957720103157796)))) (node (node (node (node (lf 1597573) (lf 950363986388828202) (lf 1597573) (lf 1597573)) (lf 93696104703966975552176150) (lf 1990851) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 8707800026287440527368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1144019871287689398) (lf 17114718443) (lf 1008922877850550356)) (node (node (lf 1466531) (lf 1044928579018129450) (lf 1466531) (lf 1466531)) (lf 100949364644900102929432590) (lf 136905708437736) (lf 136352327729216)) (node (lf 1053944578863022218) (lf 14564368585) (lf 3260709) (lf 1004396184519131144))) (node (node (node (lf 1105927) (lf 127557509644344) (lf 1105927) (lf 1105927)) (lf 66524816023593) (lf 15906676933) (lf 1597612)) (node (node (lf 1253401) (lf 1062927584633257998) (lf 1253401) (lf 1253401)) (lf 565315) (lf 130857723298000) (lf 954857689203769368)) (node (node (lf 127005875298439) (lf 1071971067906097208) (lf 127005875298439) (lf 127005875298439)) (lf 14027448521) (lf 137455329968348) (lf 819749700785061918)) (node (lf 7449485351) (lf 1827037) (lf 3211577) (lf 1004393985898496014))) (node (node (node (lf 110512261243017) (lf 1099005866588143720) (lf 110512261243017) (lf 110512261243017)) (lf 855786745484361882) (lf 15503777959) (lf 819744752982736926)) (node (node (lf 12550660251) (lf 8560036937906308562980) (lf 12550660251) (lf 12550660251)) (lf 15503843527) (lf 16443662549) (lf 102265856147496)) (node (lf 57727112241161) (lf 729159) (lf 8523817025) (lf 9150593959243499175976)) (node (lf 401449) (lf 15101305045) (lf 3440975) (lf 14161281084))) (node (node (node (lf 113259295359110) (lf 7231916385199915925512) (lf 113259295359110) (lf 113259295359110)) (lf 8523341883) (lf 7449960491) (lf 116561320181844)) (node (node (lf 8191210140077751713934) (lf 801731996895559718) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8560262138234951729288) (lf 17114800375) (lf 17047060606)) (node (lf 128104447402121) (lf 1826967) (lf 3522833) (lf 1008916279237279816)) (node (lf 8929061901273685835922) (lf 1013431976714698912) (lf 3539297) (lf 1004396186532397094)))) (node (node (node (node (lf 1597575) (lf 1044957720505810986) (lf 1597575) (lf 1597575)) (lf 135802505322663) (lf 7852597349) (lf 3473791)) (node (node (lf 14295441557) (lf 747675607227482126) (lf 14295441557) (lf 14295441557)) (lf 1581121) (lf 17114718415) (lf 86871619387416)) (node (node (lf 1315106069458231330) (lf 882802288551755824) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 8191291231262545068174) (lf 136905574121688) (lf 136352864600136)) (node (lf 130304007577765) (lf 16711950553) (lf 3227943) (lf 122604673794056))) (node (node (node (lf 10134560903) (lf 130856849883192) (lf 10134560903) (lf 10134560903)) (lf 11511308769138242404392) (lf 15369543845) (lf 12886237248)) (node (node (lf 10330573028832560988168) (lf 91270203015206) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1613893) (lf 129757943038128) (lf 8265096191712208519192)) (node (node (lf 8486322021408760414342) (lf 1062957271447273532) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 696403) (lf 137455329968348) (lf 1116987276192055326)) (node (lf 4228210727) (lf 1810587) (lf 3277117) (lf 116008006647822))) (node (node (node (lf 900812294652502150) (lf 87970057486344) (lf 900812294652502150) (lf 900812294652502150)) (lf 1126002723126591642) (lf 13282196222757368004648) (lf 1008913529518686238)) (node (node (lf 1302559) (lf 7010564478907416199204) (lf 1302559) (lf 1302559)) (lf 99135164195684672269221896) (lf 2040053) (lf 116559507521576)) (node (lf 31338833158153) (lf 974871) (lf 3162371) (lf 864791195556511798)) (node (lf 11879686313) (lf 778319) (lf 3391829) (lf 950352990869733412))) (node (node (node (lf 122889) (lf 936823494652919816) (lf 122889) (lf 122889)) (lf 8523341855) (lf 16846250155) (lf 900827140072210486)) (node (node (lf 123708011454617) (lf 1044926379994841126) (lf 123708011454617) (lf 123708011454617)) (lf 647243) (lf 16577880247) (lf 123157516910646)) (node (lf 1044931881915957412) (lf 9076798002143725928598) (lf 3408153) (lf 1144027566593523790)) (node (lf 16443023509) (lf 942181) (lf 3342697) (lf 1004407181648838694)))) (node (node (node (node (lf 1597587) (lf 1098994318964588586) (lf 1597587) (lf 1597587)) (lf 1107986125593821334) (lf 7852564549) (lf 878288798956634136)) (node (node (lf 2080579607) (lf 792711603501269006) (lf 2080579607) (lf 2080579607)) (lf 4362592305) (lf 16040960177) (lf 105563317338136)) (node (node (lf 15369314469) (lf 7674728336952530599984) (lf 15369314469) (lf 15369314469)) (lf 6510223439) (lf 2056435) (lf 136353267253326)) (node (lf 129753983303844) (lf 16711884953) (lf 3440943) (lf 1004417075240370184))) (node (node (node (lf 11208417415) (lf 129756532932668) (lf 11208417415) (lf 11208417415)) (lf 34638710399019) (lf 16040927463) (lf 13826023502)) (node (node (lf 119307817394313) (lf 107762877497404) (lf 119307817394313) (lf 119307817394313)) (lf 1026930679425286276) (lf 9224480056519836713138) (lf 11544018974)) (node (node (lf 31338833174565) (lf 1071984262045827132) (lf 31338833174565) (lf 31338833174565)) (lf 1728659) (lf 8523735103) (lf 7600923341861002149928)) (node (lf 7449600043) (lf 2056403) (lf 3195205) (lf 1044951121556996110))) (node (node (node (lf 909820593553129611) (lf 738665109706276872) (lf 909820593553129611) (lf 909820593553129611)) (lf 21206925373) (lf 16712016101) (lf 1116985077504344104)) (node (node (lf 10551960982613777367054) (lf 1044925280483246116) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 128107132035269) (lf 16443547861) (lf 12215222326)) (node (lf 57728186064937) (lf 1777863) (lf 3252619) (lf 1144014372453990454)) (node (lf 1466419) (lf 1827023) (lf 3359067) (lf 116009483075620))) (node (node (node (lf 5436219407) (lf 936823494652952584) (lf 5436219407) (lf 5436219407)) (lf 106115691372703) (lf 200118431989860) (lf 900827140340645946)) (node (node (lf 123158188531864) (lf 1044926379994873894) (lf 123158188531864) (lf 123158188531864)) (lf 893009) (lf 9372063017957968363702) (lf 116560715481146)) (node (lf 1400875) (lf 5973385241) (lf 3408159) (lf 1144050656337707128)) (node (lf 134152365310100) (lf 1925349) (lf 3482023) (lf 1062965521677123622))))) (node (node (node (node (node (lf 1106053) (lf 116009885696042) (lf 1106053) (lf 1106053)) (lf 34638441930791) (lf 1990891) (lf 3252619)) (node (node (lf 1225023082331226120) (lf 7674728314962298044424) (lf 1225023082331226120) (lf 1225023082331226120)) (lf 140200551866527) (lf 15906676909) (lf 927851487487967304)) (node (node (lf 1351843) (lf 93462515351594) (lf 1351843) (lf 1351843)) (lf 100949364644900102929465414) (lf 8121032761) (lf 113262583201856)) (node (lf 1053944578930204834) (lf 5973286937) (lf 3178789) (lf 950349690455752712))) (node (node (node (lf 11074183301) (lf 116011227922488) (lf 11074183301) (lf 11074183301)) (lf 31339772715033) (lf 15638241477) (lf 13087522846)) (node (node (lf 10671546515) (lf 882783596854083598) (lf 10671546515) (lf 10671546515)) (lf 12953567408) (lf 15906709681) (lf 139648178307096)) (node (node (lf 3691323431) (lf 127550328635448) (lf 3691323431) (lf 3691323431)) (lf 663625) (lf 17114816699) (lf 136354475212896)) (node (lf 7449485355) (lf 614427) (lf 3359031) (lf 122606285078542))) (node (node (node (lf 4899282953) (lf 1044951125986181200) (lf 4899282953) (lf 4899282953)) (lf 105015911276715) (lf 16040911047) (lf 16644333688)) (node (node (lf 3959676955) (lf 6567788577942053109796) (lf 3959676955) (lf 3959676955)) (lf 13893181639) (lf 1675405039932047444) (lf 139648580960286)) (node (lf 57727649128487) (lf 8117540287063797563540) (lf 1148553160883421374) (lf 9150485872852442087464)) (node (lf 7449600015) (lf 6510321749) (lf 3391821) (lf 950363984912433172))) (node (node (node (lf 5301854223) (lf 7674611221371986198536) (lf 5301854223) (lf 5301854223)) (lf 69823350956063) (lf 9150634525732254580904) (lf 107215270019136)) (node (node (lf 8191210140627843104918) (lf 792724797640802342) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8560262142083443769540) (lf 8121147447) (lf 14228488276)) (node (lf 128104447402149) (lf 1728663) (lf 3375377) (lf 1144019870012129344)) (node (lf 12550856883) (lf 123709622460577) (lf 3440993) (lf 1071972720797663268)))) (node (node (node (node (lf 1138823) (lf 950367284923760682) (lf 1138823) (lf 1138823)) (lf 93696104730989123407757334) (lf 8929278100447367282850) (lf 3219847)) (node (node (lf 1220629) (lf 8781587002582412951560) (lf 1220629) (lf 1220629)) (lf 1144019871287689374) (lf 16040943823) (lf 1144030866671910996)) (node (node (lf 1351717) (lf 1071950177185005610) (lf 1351717) (lf 1351717)) (lf 100949364644899552838074382) (lf 136905708437720) (lf 139650862661696)) (node (lf 97318390292645) (lf 16711885013) (lf 3326245) (lf 950357387037261832))) (node (node (node (lf 2617319431) (lf 127558314950712) (lf 2617319431) (lf 2617319431)) (lf 66524816023577) (lf 15906676901) (lf 12215148598)) (node (node (lf 31337759285257) (lf 1071934784022216718) (lf 31337759285257) (lf 31337759285257)) (lf 1614019) (lf 130857723297968) (lf 1008900884732313624)) (node (node (lf 819747502366670982) (lf 1044939574134423612) (lf 819747502366670982) (lf 819747502366670982)) (lf 15101206735) (lf 16779215084) (lf 837764099294576670)) (node (lf 4228259855) (lf 1810643) (lf 3178813) (lf 950352989393338382))) (node (node (node (lf 756688309476966532) (lf 639585917903945736) (lf 756688309476966532) (lf 756688309476966532)) (lf 1126004372998078634) (lf 9076870068535266164902) (lf 878301993499017246)) (node (node (lf 12550627475) (lf 6567806592340562624548) (lf 12550627475) (lf 12550627475)) (lf 1646665) (lf 2007283) (lf 105564391079976)) (node (lf 31339370061861) (lf 729111) (lf 8523620417) (lf 9371954888128416448552)) (node (lf 532529) (lf 1843421) (lf 3457359) (lf 14966587452))) (node (node (node (lf 113260302033034) (lf 7674638242969750470664) (lf 113260302033034) (lf 113260302033034)) (lf 69823216705567) (lf 16040960235) (lf 139649520787582)) (node (node (lf 106113677910169) (lf 8560090982201348735014) (lf 106113677910169) (lf 106113677910169)) (lf 8560262142083443769480) (lf 16712130791) (lf 102266795671606)) (node (lf 97318121808009) (lf 2023623) (lf 3178773) (lf 1144024268058640456)) (node (lf 12013838485) (lf 1013431976446263456) (lf 3178857) (lf 116009617260582)))) (node (node (node (node (lf 1204363) (lf 1062965521945559082) (lf 1204363) (lf 1204363)) (lf 855784546461073558) (lf 7047258149) (lf 3506559)) (node (node (lf 14295408773) (lf 747675607495917582) (lf 14295408773) (lf 14295408773)) (lf 35738356260921) (lf 1144045712696983758) (lf 92369177608216)) (node (node (lf 160535408844834) (lf 936845484885508144) (lf 160535408844834) (lf 160535408844834)) (lf 8781650092016033906830) (lf 2056315) (lf 139651399532616)) (node (lf 96768634470564) (lf 15101272217) (lf 3162411) (lf 950363984107126792))) (node (node (node (lf 11208302727) (lf 134154579509304) (lf 11208302727) (lf 11208302727)) (lf 11511308769138242289688) (lf 1892455) (lf 13087801408)) (node (node (lf 10330573028832560971784) (lf 93469226270762) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 5704851525) (lf 1990771) (lf 9150539907251877609496)) (node (node (lf 1035927981061849222) (lf 1044949469739221052) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1745107) (lf 16376496348) (lf 1144008873956327454)) (node (lf 2886000655) (lf 2056415) (lf 3326269) (lf 116008006680590))) (node (node (node (lf 900812294652502148) (lf 87970057519112) (lf 900812294652502148) (lf 900812294652502148)) (lf 173727132655674) (lf 108807751456828358694338600) (lf 1144021518340046878)) (node (node (lf 10551960965571011592206) (lf 90163980468260) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 99135754527527676485877768) (lf 136905641205973) (lf 123156577386536)) (node (lf 57728185999397) (lf 103367511432038938879508502) (lf 3187075) (lf 954863188104085558)) (node (lf 12953460909) (lf 1040479) (lf 3473749) (lf 1004396186398179364))) (node (node (node (lf 401423) (lf 1098953083654176776) (lf 401423) (lf 401423)) (lf 106115691405495) (lf 15772246187) (lf 1008913531129298998)) (node (node (lf 105563922088088) (lf 1062940778772758566) (lf 105563922088088) (lf 105563922088088)) (lf 15772278987) (lf 17114783975) (lf 136351656640566)) (node (lf 1044928033423917192) (lf 6510288981) (lf 3424537) (lf 1008922876307046484)) (node (lf 11946721428) (lf 942183) (lf 3244397) (lf 950367284655325222)))) (node (node (node (node (lf 7158066364012550996100) (lf 116010422599730) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1107989974220062870) (lf 7852564517) (lf 878301993096364056)) (node (node (lf 3691192343) (lf 792711603769704462) (lf 3691192343) (lf 3691192343)) (lf 35738222010417) (lf 16040927441) (lf 109961363914776)) (node (node (lf 11611185285) (lf 855781789896474674) (lf 11611185285) (lf 11611185285)) (lf 663631) (lf 2056427) (lf 139651802185806)) (node (lf 129754184655012) (lf 761931) (lf 3506479) (lf 1044951121154342920))) (node (node (node (lf 13356032135) (lf 129757338239036) (lf 13356032135) (lf 13356032135)) (lf 33539064487979) (lf 16577798375) (lf 14228414548)) (node (node (lf 972865490711134356) (lf 127554087092284) (lf 972865490711134356) (lf 972865490711134356)) (lf 8412670170696942895236) (lf 2007157) (lf 105563719991326)) (node (node (lf 22542605918217) (lf 1071986461069115452) (lf 22542605918217) (lf 22542605918217)) (lf 1744981) (lf 115457101795695841518534718) (lf 8265006128515753967656)) (node (lf 7449436175) (lf 1728667) (lf 3375433) (lf 1071972719321268238))) (node (node (node (lf 1171471) (lf 7674584199774221926408) (lf 1171471) (lf 1171471)) (lf 1564735) (lf 15638241449) (lf 100067102187574)) (node (node (lf 86441664369572064459407374) (lf 1062939679261163556) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 114912455598217) (lf 2007269) (lf 12483657786)) (node (lf 57727649128457) (lf 2023641) (lf 3350935) (lf 864793394579767354)) (node (lf 11289668611578869858322) (lf 2089183) (lf 3391835) (lf 950363985986175012))) (node (node (node (lf 401417) (lf 1044909887320457224) (lf 401417) (lf 401417)) (lf 140200686117047) (lf 1941739) (lf 954870335869190202)) (node (node (lf 303139) (lf 1062940778772791334) (lf 303139) (lf 303139)) (lf 761925) (lf 2039929) (lf 123157785346106)) (node (lf 1342130966965346338) (lf 6510288969) (lf 3440927) (lf 8265069192104676802624)) (node (lf 16375906452) (lf 1876163) (lf 3178869) (lf 1071972720931880998))))) (node (node (node (node (node (lf 1138821) (lf 122606955462698) (lf 1138821) (lf 1138821)) (lf 34638307680295) (lf 1925315) (lf 3408249)) (node (node (lf 3422724115) (lf 8781532959386884407304) (lf 3422724115) (lf 3422724115)) (lf 140200551833759) (lf 1957999) (lf 954873085252239432)) (node (node (lf 1368227) (lf 855777391849963562) (lf 1368227) (lf 1368227)) (lf 100948774286038799349235726) (lf 113643491687329514818043960) (lf 116561118134336)) (node (lf 1053936882281627786) (lf 8120901657) (lf 3195173) (lf 950350789967396872))) (node (node (node (lf 13221666949) (lf 116011630624824) (lf 13221666949) (lf 13221666949)) (lf 66524279136297) (lf 15638241445) (lf 11275624488)) (node (node (lf 10671546503) (lf 936826793187835918) (lf 10671546503) (lf 10671546503)) (lf 12953567392) (lf 15906513073) (lf 7822176175558769311768)) (node (node (lf 88859811120682653817520134) (lf 130849266171960) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 794705) (lf 16846315707) (lf 139653010145376)) (node (lf 4228259879) (lf 1007643) (lf 3424567) (lf 950349690858405902))) (node (node (node (lf 9740205152083657170950) (lf 1098994321514725456) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 105015911211163) (lf 16040911015) (lf 16644595832)) (node (node (lf 10671579283) (lf 747687701855387684) (lf 10671579283) (lf 10671579283)) (lf 15503794375) (lf 16712114419) (lf 11544100904)) (node (lf 31338833174537) (lf 9003002018649834406036) (lf 9408965512754617893054) (lf 9371873823335123632168)) (node (lf 11142112670088564097038) (lf 794717) (lf 3359055) (lf 116009886548010))) (node (node (node (lf 86871016292486) (lf 792708304966385672) (lf 86871016292486) (lf 86871016292486)) (lf 4228341815) (lf 7449976939) (lf 109964250415176)) (node (node (lf 8191210140627843104910) (lf 792724797909237798) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 7969930299079227113608) (lf 8523800631) (lf 15033794656)) (node (lf 97318121824393) (lf 1827015) (lf 3440913) (lf 927851485944463432)) (node (lf 16308953267) (lf 1013431976714764496) (lf 3473761) (lf 1071979317867429924)))) (node (node (node (node (lf 1204359) (lf 950373881993625642) (lf 1204359) (lf 1204359)) (lf 105015642841255) (lf 1876069) (lf 3416479)) (node (node (lf 151734215417874) (lf 9002947931467330224136) (lf 151734215417874) (lf 151734215417874)) (lf 1144019871287656606) (lf 17114718439) (lf 1144037463741677664)) (node (node (lf 160531382312994) (lf 96761050234928) (lf 160531382312994) (lf 160531382312994)) (lf 131405666967695) (lf 1121531563521933528) (lf 116561655005256)) (node (lf 130304007577771) (lf 14564368537) (lf 3162407) (lf 116007603994632))) (node (node (node (lf 2617368583) (lf 129756532932664) (lf 2617368583) (lf 2617368583)) (lf 66524279021593) (lf 16443547845) (lf 13087719478)) (node (node (lf 10330428896601853558792) (lf 7674728318260832927758) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1630403) (lf 1071986469257216176) (lf 1116987275789402136)) (node (node (lf 1035927981128999074) (lf 1071961172301299772) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 15101206729) (lf 16779215068) (lf 864785697058848798)) (node (lf 7449600049) (lf 1810635) (lf 3195197) (lf 1004396184921784334))) (node (node (node (lf 900803497552822404) (lf 7674485120582419595272) (lf 900803497552822404) (lf 900803497552822404)) (lf 1126004372998078618) (lf 1908841) (lf 878304192522305566)) (node (node (lf 12550627467) (lf 792723698129174564) (lf 12550627467) (lf 12550627467)) (lf 57729259970569) (lf 16712114405) (lf 109962437656616)) (node (lf 26940786647049) (lf 680007) (lf 8120967233) (lf 9372062974519473537064)) (node (lf 4362477609) (lf 1810645) (lf 3490127) (lf 950350791846445092))) (node (node (node (lf 113260302033030) (lf 7674647250169005228040) (lf 113260302033030) (lf 113260302033030)) (lf 4228309023) (lf 15906726059) (lf 139651064365182)) (node (node (lf 123705863954585) (lf 91263492096038) (lf 123705863954585) (lf 123705863954585)) (lf 8560262142083443753096) (lf 16712130743) (lf 105565330604086)) (node (lf 128104984289445) (lf 1630359) (lf 3227925) (lf 954876382243618894)) (node (lf 16443138213) (lf 843877) (lf 3211625) (lf 122606687027238)))) (node (node (node (node (lf 1597579) (lf 1071972721200316458) (lf 1597579) (lf 1597579)) (lf 1107989974220161190) (lf 7852630117) (lf 3342721)) (node (node (lf 954846693886673028) (lf 7010510423617259749390) (lf 954846693886673028) (lf 954846693886673028)) (lf 4362592317) (lf 16040960233) (lf 11543969816)) (node (node (lf 11611218085) (lf 1044931877553012784) (lf 11611218085) (lf 11611218085)) (lf 1712209) (lf 8523833403) (lf 116562057658446)) (node (lf 1062946280693907620) (lf 16711885001) (lf 3244331) (lf 950367282642059272))) (node (node (node (lf 13355786375) (lf 116011227922492) (lf 13355786375) (lf 13355786375)) (lf 1531963) (lf 7449944167) (lf 13423108168)) (node (node (lf 88520954929289) (lf 96767761121328) (lf 88520954929289) (lf 88520954929289)) (lf 11953940565910847266882) (lf 7852679219) (lf 9150593950447406153752)) (node (node (lf 1384489) (lf 1062963868517138492) (lf 1384489) (lf 1384489)) (lf 1728707) (lf 2089087) (lf 837764099965665320)) (node (lf 7449436199) (lf 1826971) (lf 3350935) (lf 950363984509779982))) (node (node (node (lf 11476787339) (lf 882793497022201864) (lf 11476787339) (lf 11476787339)) (lf 173727132655674) (lf 16712016103) (lf 819747502097350696)) (node (node (lf 10551960982613777399830) (lf 1044925280483213348) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 114912455614601) (lf 16712114405) (lf 136350717116456)) (node (lf 57727112224777) (lf 1777875) (lf 3195139) (lf 1008906383632629814)) (node (lf 12953460905) (lf 778271) (lf 3424599) (lf 116009483042852))) (node (node (node (lf 663567) (lf 855758700152324104) (lf 663567) (lf 663567)) (lf 106115691405471) (lf 9224444023324234301610) (lf 1144021519950659638)) (node (node (lf 123156108132504) (lf 855775192826740774) (lf 123156108132504) (lf 123156108132504)) (lf 614469) (lf 17114783927) (lf 139650191573046)) (node (lf 1044931881915957384) (lf 5973385289) (lf 3473689) (lf 1117009267364134996)) (node (lf 16376021156) (lf 942147) (lf 3342701) (lf 1044951123167608870)))) (node (node (node (node (lf 10000343173) (lf 950373882530496562) (lf 10000343173) (lf 10000343173)) (lf 35737953558569) (lf 6778560549) (lf 954870333587488792)) (node (node (lf 3691241495) (lf 7010564466812788293646) (lf 3691241495) (lf 3691241495)) (lf 4362575929) (lf 16040927409) (lf 116558433779736)) (node (node (lf 15369347237) (lf 8560145031993947045938) (lf 15369347237) (lf 15369347237)) (lf 5436465225) (lf 2056379) (lf 123159530176596)) (node (lf 3288686631) (lf 761883) (lf 3162419) (lf 1062965519663857672))) (node (node (node (lf 1122313) (lf 130856044576828) (lf 1122313) (lf 1122313)) (lf 33539064487963) (lf 15638257863) (lf 14228676692)) (node (node (lf 972861642219094152) (lf 129753110380604) (lf 972861642219094152) (lf 972861642219094152)) (lf 1026937276495052932) (lf 1675405039932162148) (lf 116558836432926)) (node (lf 57727112241189) (lf 64327135043605) (lf 1148555360443678942) (lf 9150449844055423057960)) (node (lf 4228177935) (lf 2056395) (lf 3424585) (lf 950352989795991572))) (node (node (node (lf 253967) (lf 747672308961034248) (lf 253967) (lf 253967)) (lf 35738356244511) (lf 16712016073) (lf 107214598930486)) (node (node (lf 105014166282383) (lf 7674728330355460833316) (lf 105014166282383) (lf 105014166282383)) (lf 128106595131529) (lf 2007253) (lf 12886310976)) (node (lf 57728185999369) (lf 1777815) (lf 3514795) (lf 954865387127341114)) (node (lf 11289920815357227327522) (lf 1826975) (lf 3318163) (lf 1004407181514620964))) (node (node (node (lf 663561) (lf 1062924286098374664) (lf 663561) (lf 663561)) (lf 140200686117023) (lf 15906726061) (lf 954870336271843392)) (node (node (lf 319523) (lf 1071947978161750054) (lf 319523) (lf 319523)) (lf 892997) (lf 8121131113) (lf 136351925076026)) (node (lf 102815948431499) (lf 8120967257) (lf 3473695) (lf 9150512907644345892928)) (node (lf 1499191) (lf 1925351) (lf 3195253) (lf 1071979318001647654))))))
set_option maxRecDepth 524288 in
private def p14871 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x694432421381fa1074088416588ce11ea08cc5890c0a16c412b40cd83162192014c38b06e5000e014811700050326285835d0a25000e43d841701920334441820f082e0bbc432800310da041425b40cd85de219400181a110d90326001886d10e60a74177886510de08f40d088830052046c08c841702ca0bbc432800310da04140d281a3111a213c2238039026a084c06484b30cc6105c2238029023605944448873020a11b420685050ec2132428540c984ea199406480cf019a007225bc1a5034622344278447095f00e409a441785de000c29442ef800621b417784b710c200a40b28417000604140c3846f08e212ba25bc00310da0bbc20b800310da04140c38471083706ac44642ef80ae0bba20bc1170051103e30285b087ef037c42c42bf8c16167a014c02910e5091e21384b2811f14b41d885348053023c44782bf0052106c4428247129d00a615f8029048e0fda014c00310da21ec14e808f111e00a4012888510a20cfc12d85b10ab6180428084c4848f064412342bf92a200a4156800310da21ec14e808f111e222c207811f082e0afc219833d071613040f6886f096e130c300855b0b62096a260c7990ad911a62fc8602881f253c4a84407855a0afa1fbc003020a0484213842d0965023e047887a87e700e409842ef80ea213a047c247000621b4082808f046e0fcc43082ef0262003401c824d109e06c444643f3800621b408281ab03520dbe446884f00ae0932177c00310da04141ff84470316223402b81b1109d078e096812f001a0ffc0c5408f800621b408281f303de2144439886f053a040c04382550b5a16bc2d885550ab2156c2cf85ef0ade06fc0f1808f03fe080c1f983f5044a08a4430845305d304bc12cc4411111091e432800310da14a40d182470072213a123c865000621b40828529034a04c4223888c812315742fb408b8c16163a017c55b0b25000e0488105005e05841fd8865048e220c0018121000a04b4107886f011608f443d408b812200bc1fd886502c2091c4418105000604840028131088e2234235812d041e21bc0ff846912b6214404581be848f00bc23483f7048d000e4ad88510862223c048802f02c2253c21382e912c621cc4448503081e0fe41fd886508d222141558105025e04c401582ef06de220c107886f010e12dc00184c104b2154a177c1ff12b62144218888f012200bc0b0894f084e0ba44b188731112140c2078469048e220c10782ee87f70584082840702420fe41fd895688d3058404881050202040c432886f080e04841fc83fb025e07940c24407800a001c09883ff030d0fde0b08091020a08dc1b78865030a060c1fd800702410dbe11d887a85df21bc25b81bf0982167c12cc60b0bf9091e4ad8851012200bc0b0894f110a091c447833f083621cc43d829512a209642d8855b0c02131428184a51111091e4ad885110e607bc437887b010e08e4100829503ba167c2aa85ad04a906fe04381dc81c306cc0df8864805f0244430802f01c221940828883037f07040df894881c300bc44181b310c100be2ff888f0b5221ec445802f10ca11a443080ff12b6214443981ef10de021c101823d03ba022e2d1855b0b2e05f2017c5ff111e16a4218886101fe256c428809110e604144ac8121026e05bc0f7888910de021c101808b00ae213c01782ef0b2215642ab85a100060fdc0f0408b90a221bc04380ff0f321e6c0c38183080e11d42388237048e22340ee85a10ab2164417781c30056213c00e808b06de0384188807092b3222c01489588b5321ec430809110e60414252849b111221d444681490a0a16a4432846f030e015c0e1884e8b5317fc447886101fe256c428887303de21bc0438203047a0774119859f0c1616a22ffc861012217fc444816f129e12944a845ff90e6140c2098149087217fc2294433855a00a421982ba92c70cf419f888512c30ab40148433057917fe43985030826256c42885ef0ab217fc262833d067e22144afc2ad005210cc15f495192a222124aec60b0b29256e0488105004a2574445842d024205bc0f681f3111221bc4478413096e040c4ad887292bb024443981ed03e621bc4478103096e105c4ac894f12b704dc0b0816f10c222241018503097e17f42aa858f0b3e0bbc00081e092b30bfc442495782622556006818692a7037c07a409192a622142198193111621ec0c68865023a11a44aa8851012221bc0f78799055a0aec15f838b0adb0f3c1a34091855a040411e808702fa16542aa856d01220cf415f495588d204040f681f310e621bc447823d082e12dc0be85950b2e15542ad85ad0bfa168c12b84bf0446077a4a9c19312a30bfc445494f820a00a42198120929b0a8c42c45f58bea252e30285889293213c446805708e2061a4a3c56500df18442bc406d80da0034037487590f60a7c43944ff8a0a13fc43a494580ae11bc0c545d387b20f9429f83bf062117062fd85c08a532184436819f10c9149e12281eb080a062a064c2530a52149c20640a5814a03ac064801c85df10e409342e985de0d6c17445cf8c1e174a2afc55f0b9d250e07986bc890b14942a1424d88e2062a125c3d7070e026c11680db016615e43088570818f09341e0824a814b029406380ea88ff11fc242840c9283032c072404b80960baa49fc261013e035a089c0fd0225) (q (ReplayFast.packedGroup 6 0x146c20645bf8c1216fa24bc4970191184e24086128bff0f342ff461388fa1032305c3cd0b111816275839b0bd1180e26980c881270e3c04940cd87be0a1c06646018b6616f22ffc3d901ea0fa22fec2c305a915962d985648b4f134c2d345f9873614322fbc4ef0bd3134c28645d3820a07da2e6c4eb0a1911ae335866908d516e60fb85b903f1024e26f80928b8f10842064497892e023a087c3dd021d16e601281208a4f0b14293456b8b7215aa2b3c52d0acd16ce30885c68b5f147c269852e816b147c25740af816a0d3405745a584e216922c9c3cd07b203bc2c945ab89da115c28445a985f623f2049c335079e024a2d3c08f0a1a120423e85288b4b0494106421787be02a406580ea842b08541b882168b470ec41d9824e85d30f7c17445a187b2164a2cfc30f00d909f61ee851909ee09f42a0459786660ad41a045958c2216922c9c39507d1163e27884f5081916261ec832f07220f9a2c1c6130b0317ec2e64579808602ca260c4df09810d1e1ec82308127024c1a3457583ca07e22b7c4ef0a1914ae22d852b081915b6295840d0a3614ba295c47d0a3a14aa2acc3df0ab115761be832907c5156613b89408a170cd428545578b72160a2aac6090b4d151e2f2852d8c1215d2294c4ed09d21032293c493062114861ee827f01ca0f042a0440f881e15e2289c5230a421032267c3390a4212ea1a1c335068d015619a834280a7014c0028054898f14641e6852e88d713ac1ee84c7099e146423544ff83ca031a264c4eb098b0f7428c8540895f0794127446b8a7e106e245848f0819105e1cd80bc881f18442f0440987be09ec05480e485070f6414143f789de0dbe1cb845f0a210bbe0f2821885d30a04054894085070e341e583e8821f0a0c087429587b20a5214cc52509d60f7413c8540852b0e4c1184249887614fa11dc4c7099e103211ac5e90b0108c61e683e883730e3428641ad87020f8a0bac44b08920dca087c525019b13dc2a040a588120ffc01a8130801f03340078529021e213c0668861014a003c436810b00ae093420d410f819a218400781a910d90336052800f10da043c441820f0199043e007886d021e0684432410f814a003c436810b035e06b41b740a5846e21cc001885d10f6003c436829d029a08ea007c00310ba06e407e800f046e043c2c486050b62149c43d400f837215542c3860d0bde09244328295111a127c00781b910ea0294118800302ea253439c400f821606e42aa85870c1a17bc1248865052a2234052820f046a003a14ac0a5037221cc085800310ba06dc0de8861109e083c11a8039026a222421a841504b314142294249814a08c40858183030a005402b8471098a213c44681c310c108ce08582ee801f22242238135001e08ca0dcc0a510e6000c42e813b02aa218411a8888814b02940f281b88423103c2c441b98372084409b80a5052608dc124421183720a4c05282370422092643d823b82321552108c8730216000c42e813b02aa0ba443041b9814a220c11888730372218410281e510e60a643a941b98422219405281e51106042c0dc8135088e06ec44641b9910600e40dc4211814a220c118887302161e6c124887b052a07943a9820510c209c43b280e1111a151c0e2844907ed0386223847112aa04d2052c883046221cc08580030f360964070817510f60a540eb875d0cca08ec432818503061014006800700ae09a410880a50e5d1006237818481c305a4430810b0462038212cc88310e6042c001885d080204ec0aa825910c22224432855b037306e44274401910608c4200886510f608ec39b4401910608c40858183030a038400683ff0262218212cc23110e6042c001825910b90fde257884e84b304ec0c2886107fe060c0068130846b042c107844102d204ba118c23109922192118c87b10e6000c42e823110c204ec2aa85870c1a16ac12c80ab036e223414f82350a0a127c444423190e6000c42e887b02160fdc1188155111211042ad8513109e06e4441423184b202ac2aa85870c1a16ac118810b082e04bc01c8447111a06f442743f790f604dc2ab42338006042c0f584b903fa13fc119423190e607fc1078231052a220a12cc10b0a5a21842ac855b111200e412c84c910ca21cc001885d10f60fdc09a81ff041e220c14a811087ef00e420b82590aaa16143058595080204a4223888d08d606ec441855d002a0fda2aec10b0006217407e81eb046e05f220bc10b026204b4223820f082d156e220816907e50966439810b0006217409b815504b204c22acc52d10c21324432884f037206f4441888d088e074c289455790e615542c486050b620a7c12d4555800621742a9c0fd021d14b626488650aa614b40da884e8aa706cc441452d929a254c42c44b786b60d742e944b58bf216ca119c0890216000c42e81eb096a12e4447841d096e084a088c0fd082a141408882330b0e18342d5452790ea095a289c10b041e04ba285c3cb068d13260c7888b0006217407e841910f604542c486050b6221d412d44c58216083c0f585270802003409a44c380ae061a260c3cf0a5d0fde1fb8066896f162c2fc8603097d101608583ff080a04d400781ea882f22340dd8882819b042c06682ef801a005409a840103d5033608582ef026a003c01c81eb109e10140d180cc85df0ffc223818b111a) (ReplayFast.packedGroup 6 0x2382331c4f5025d081e4ab827d0cc6081c36d4189821211c44a081888cc7255c0ed85190a8609f44b485310b461e6c48386db04062482330c6610cc6106a483c6db04061b7411e890692d702e402640118022004c2c749698a32254c2a14963885a0482121c23d048623da4abc1d50549250600b858e81cb03b4072440f86ea103a445c0f3068d1e6e238855a8b4b0c241cec39d07c515f629885a50a5d093e063824f019e061a1d0c57f0b0215f41eb80610586049c1d083068f0711fc298430589120b0c17983050a79169628c87370b4917c62ec858c81cf09dc07345638ac617c23bac31b0d6b0bcc18446b3890614c2290c6b307d20d741af85208d670ecc1d8827f0f3609fc2a043558b820d520d6c483011d037603281ad01b910fe241819c870f0dfc1bc83870d6510f621f843d06e5108e35a83810f050b06332825b88460b02108c1130422096a354c3df07ba0a4230bc32d07d518560e8819c8c1f0cb43544547813e250222ec3b3016b09d405a440f881e25221b7c041064e151a178c39708be0b92177c3930bed0b06210808e846b11c40c3408d8dbe023407886bb0d2e1b9404d837b0c161b84021836f0dd2117436d827d0dd6138c11a82ef0db908d61bd833301360f5c28b8669018a09b42bd857d046a049c30a82c1058614f43718487065a0c4417885718792175a177c3cd0a3e09d41778531054a129c1f3445d8c161b84021809b0c1e15c4037894086df182c37083cd0c120c5c19686e3056a01841618616835b12ec185408d8dbe1b9c046827d0dd606b42a486e8835b02340d686bb045309ec26982a50417255c04741ad811a09f437586970dca1b9c4b186dd09de0dbc37087750cd201bc2f083231291023637386e5078a18ac31486970eea1b6c04e820b0dd208a427289690d761524375851904fe13142a1835d06da13c420d84930dc60c844a4888b035a1b1c01f804303ae117437082eb085e02324b4c0d301ed259e262854309e21cdc20d896589ba023a105c3c509a6032423086c7064e082a4b1c62b0c52134c04780c9090211f423084570b7207a420646af8d621524357495b8dd2152437549598b2a15c24abc4a50191255639b841b0a7d254e24d82a492a30ac41e1494d83ae0a923b3c4930ecd25261e283e2928b124c18849438876108c206494184de017c06d42ef86be0d7413a82ee927f09a406c48fd819602d2447c429111b11b4206488b808208bc0d6485987f6031a2f2c06110b20c22105c0410a8e1b6a058c06101a902362f2852d0bc2165404e80b10166023401f81f902ee076c091820a8cd30314334477591161aac1c0877491170dec1ba86ac91130184306485d90ba0352441c06111210b1616283108e6f120439b487586e202f2439c4610c0521be03080d890db0e6c230851090cb103c1f148618a3213ac29f45e78b02179a42ec351060d21661d280d48ea70f343a948518a3e14c2334c26d0cd1213e29684108f370dc4072475d88c2032216ac2c300c210442df82d48ea70e441f4461785a616fc2084345856602341a2461186a202ca094c12909f21132279c2850a4a150225dc5810afd079e27981e7097516ae17a848d062110462be85cb082115b62d5856c8c1f027411480b28c1b0b0c183460987260f9a182c583060917ee1c483468517038c065828a8be70bcc18343a9874a0c1a1a4c349086607f2120c2410751177e28c8542801f003c00181f68abb0b0c2ae45dd87960e241f345db8926170e28c853e8b4b1d4c29f455d85e60c12013c0270575151e11285468a4f0c0418285b30b8510461e9875c82230554088440189ce16921e8c32b0a4d0ade1e8855c83c704240f142ab882205920dfc1090801038608480e08207040c0df4185820e06120f0c0ef128503661eb80d883bf040c0f041dd8206077a0bec10303b90406080817c822b0aac15b40fd81fa0452183c3d3060d0d06199834081bb0f5c06e40d587ae035206dc3d701b514f61ea853c861b0f4c186430b87a60c2a182c3d306090c261e983088b7718342dd45878c1a161a2b4c5fb0ad1049e30481268baf183c2eb45c58c1e17121d4c6110751166630885988b6f16dc30b45d98b6e17ca2b1c5df0ac50ea62ed83a88baf17741d443558bb20d52093c5d706a903fe07f812681af0f5c06b479987020f8e1e883e28ecb0f5c49f424987ba0922118c3dd0461130e08484c287e7041c1f9476182122512242c3dd09090936084824c85730ab415c42bd855a0af225dc3390975048608281208267041c0994135820e04d20c1c10903050fae1ec83ea87d30f641f443e787b20f9a098c107026104be083812e825b041c0964349866a0d221a2c33506890aee15682ba86270f6c18943ed87b20fb20c5c1090315156e0848184831304240c441878212061a188c3db06210c561ed83148a7f0f7429f454387ba150a0f5c10b03d503a61ef80e881c70f7c07140e587be0392073c3df01cd15061ee85408a8b0f742a242178502085a267c4f1099d14ae083855a87f706341fd450d8a1a03242d584e90a5503ae1ef80ea858f0b1c1b9475d81aa0e941834547813a06b61c083d10166151c0d64509872e117c284424989ea09223a9c4db0996106a39cc51901991cde23e858e8e5f10f423245358902137429a466987ae026c06b46658a3a))) (q (ReplayFast.packedGroup 6 0xd441854541818a201a1cfc04301090e762bf806f0b0217841ce8306861314fc2a0848704ba169406c839f074a0f8c2f38308905b0c841e383e30bc201bc2d9882c90670e7c1f1482d85e62066030885c902716cc2f087988b4b15fc03785810bc21692403c05f127d037616180c501b91d0616583728e7b1cf42a487408fff027c13080da898b137c285423184620d7426240c7821604240634407885e101a1a1c3cf06851fe6161831905a51fce4a38084881f031420747e78d2e045c34a40398072019a2eac2b50baa1572188c4b709260cb41d783b106220db429f455d863215723efc31b0be517562ea837907920d02163c4f9058d1f3603082f30f991f5628c82890a81137626e89528f9b036c25d87cc8fa30bfc49847cd863a0c1a3e4c32505e62222285c3890a151dce1968772896f124c1968617096e0f9a1a7c3d7069d1ee627b853e869f0bcc030831d0d2203541a785d70af51eae08b843e8f4b146435945d58b02175227dc403081613ec34447a38062019a3c5c4990a7d0ae621782b88acf159c042477f825a04bc01d8174859301640c54029859200a23bdc105021206521a1c4df0685185608b86148ec70754154404985920124175473580620132399c20f03d5151604d80b08a3b13dc2a2438b8a3214c21a4c1970a3a099a1a1c3490685085613a81e5054a085442c81f486930e2c1a446a9820a07d2348c2f300c2035425d83068d130abc19b8372817b0d5c1b280bc8d0b0d7443a442585da0b9c21284068ae30ccc2b8464d8c7a18fc00e462d8c5e18b400e44b983fa07d425c81ea8c97192c326801c88a3089c228401f803e25aa211c3870845195e1ee865681cb0284072468387261732140c28111f90f461ee83d08cb3028432c4681872a222a290c0f10a4118261e68608899f147c26041e983d2133a32cc0ed0ab100a619a80288a4f0bcc2934657866e0abc1cd84eb06e5130e269808e80ab0e241e58054893705b4090444d878214c2025c399055a0abc231804a84d313dc13444178a3e0f0a207c26d10dd0dae18b82f106360c8c342436986d2153c2a6869086d31a042a4868286cf0ac4157894485e30ab415782f086b319dc138c39b0bed09be1cd8337055e13bc134c0a306e5093e0508416848309fc0c440d7881e035a11ac2ad09e1050e34482b50d19046648d8901028604e4442896911bd030602b8234802b005412e8240802b030400a81190cb20a8c1ed83df00da1e9208cc3db07be01b43dc40c1802a23b402e83db06d20f741ac80c1023206f43d58807049e144440985050ee212243bd424f888205a40c781310d8e1f5401a81530f15046640c81b50ffe04640c781690fce1e8c363418f888205842138121000a04c208cc83307b60da41ef835910921444282877100ca1cca060c49b0cad00563e488ed076a005432b818f08de126c2ad824f030e08dc1db81e9001a001c00b80c104d21f7c41c87b91086070c3f9812d026e0462134c0150481030621680c102de0482120c8ed07ba0f7c134873504820edc261426991da0f74139826904de1d8c1db875a84830f741ef873504e21caa0dfc4890efd0306237810906ce0da41fd842d089a103200ac01505461f3200ac657018223b400a87c9037e11bc0c3800d025a09d436f40c1876a0eac29888ed002a11bc0c380070fa223b43634015802a075c4b8401587ba0f7c00a81d7048100560b38015041e0914354401586d60d6406088ed076a07d432b846f030e001c00a84c1012d1f264b787c88fdf042c08482528fc700d402645f187fe061a229c5f108a51f6621685328fa312944b187d90fa21f8c09d87f88fa305240aa87d08fb31fbc416813f0fb125c61ee83df07f60906120828e92df0a4c3e6496d888204ba3a5c54d0e9525a62138171004204824a9c4cd08192526384870b0a921c32099c4410265250603087a48fd70724256424186d20dac10e821b048219623d7c447025d1e8e09b883302aa054c42489070f451eae3d581c3036e1eba3d5c7ab037a1faa257c03902590ede1db83b5095d247e01a8130923b00d40964907806a240e220813091db0ed41d586b2823304642a948eb8a921b52471c2030d9109061ee83df048a0a3211fc23f04811f361ec83df01f11f263e6829f0f91234e36a854d0db123362238130918b00b407f465987ba0f7c32c828e8e5b00d400e46598cb20a32331c471088e1252330c057049919661db83b50cb1196e1ba89488cb307941294657876a0eac2984543888e0fca261c26b04e61cb20c7c46f031e130a16ec2dd086513c61c683cf09a2015216fc49105960c4215ec2df084a008c15e445189ca11442834267833a156a103c023084a0b7c15d41898312090c15281d50c5507461e78406831314642a18189093e0a920c4c1890c52042408281d1032906260c484f10212042c082810704ce081c46688d303662312133c1090216031c13e86570cb2099c264865b02160624282891c840f13c4083810b027e081a278c1090216041c476891f0366240a217c42b085e023a121c243098a1cdc4b24089811207aa121c4c509e2146420d8542840f055447541898a32150c4a9851912ae076c26284f10a8614c404785a309ba19844ab85190a6209f42628543040e023c0ed85a309ba0624121894d0cc5090e12188e30472) (q (ReplayFast.packedGroup 6 0x15c4343439d855a13c4346438d855a13c43454355855a002c00d8017002613c432643478086049a1a1c2ad09b2015219ec51f07be032c3544329855a222a16ac09b06d6035a160c4ef07be02a434442bb8a3e0a9e1e686b2850f0eec1da837284970eac1d6843c84630ecc22642258a3e0892116c2c10a6108962d1853083cf037c3d1412785860ad417987f90c020c1a08cc2c306aa1fe2064c5d30b71024e09d8910811b13340f3400f801e024c04680c90a961b7c34085890dc10326007808d0192182c3b6408d81260324046854b0dd502360078119015602341164119824e024c064800f079a08c435882250a960462118c0930192003c1ca80f307ce1b7c2a58772845b003c1e6800f024e185c37142258c1e003a099c0430706026c16a85050265049e16180930706049c112831f00860b4c2de85b300c617ca112c0c90d2e1bac049800f0a961a0436f4127801e0acc44582b50dc9024e04986e881630e8409383a30161082e1968608812718ac314809283730a1c28e413380c20c7c161809b109e15e2064c00f01921b7c340808d001e0f3406486df0d0204641a3835d0f15023615d808c8233003c2ee808d07d5032600783cd0a6e0324374860b096e1b8437181190b261aec03087c90ba2155c3ff85a50db6043c36e4119879a12dc371860b0dc20c7c34b822d0086046439c86db013a12fa08cc697052603d435d823100c2097412540c9801e1a0c337866d0127135c007c1b90bfe003c04986e704e2134c26186030bf2032427684e9041621cc23e84a308be0ae408c840d0216174a08cc6c7002619ac3338133064e0ad408c416b82d6241a0f8c0a303e2086a0fbc061073a0ea4424417989da115c288409583ae21b43ae846109da07cc0bc4089813a1002007c6e7001e1b7c0dc854d0dd5003e1498225011a133c1498225011a130428d84df001e07fc0dc84810686022404a81f702421d742ff42258552003c0ff81b903ae1b1c105857d044a04940208853123a22c2007c2930372003c2b3865d0cbe0e32007c6e706521aec149827b001e0234153400f8372210c2be827b0152137c2608343054a253404783c1012a1b1c25380eb0e6a0104193800e86531b9c0dc86db067a0ca43bc884308390ca619e8329083b06e44ad43298526210c1fb808d0d561da420e875f0cd215fc2b4805f06510cf619e81b90bfd0cf6149833d092f0234235c2a90417134c105441d84ea0a9a0dcc41d0dbe0624120827d03721b9c23587510e560f161e2837510c911ae20e86df0dce06e423583a586ea0f141d2446b84821aea20ec6e70a9e06e420e8487092611ac3b8832100c6196c2f085b30d6911ae2698497083b1b9c430854f0dd106e635781b90dce1ddc2a7837f0dbe09f412087550e620c8e1e383a483731b9c2758861090e11ac0dc85f90b9a1aac1cb87690bb60c8c20e876e8d5f14642604565891611da185c0430586018c18f80850aca0c2a234c8f302a2239220ec3c708390c8e23483230ecd16263a9858907960232059c09d01651ab609787af09ea170a2ffc95b0dcd034600b801b01a21aa2162c32b0589159e2b387568afb1abc35645678eb215243ad44d1879e14642be44bf808615e40e680630acd11ae268846a88d30c6418d876a87c70f1c1f1441d902615721fac3930bfd077e1898494810f021c0ef4213883a0b3c0ab82130b16163423485d9097e0fd422a449b8042126a2b1c4550ac6011a3a5c74b0e9d079e28d81e68d07134c341488b89be01522acc0f10ab20d7c44543ed872603c41f6488b81e20d1a306c31f0c1917a61b885e890cb1504193886486530ca40e482a891130fd407f4875921623ec0da88a890df120c42844c9850a1322262c3230cb50aee26f83cf098a015404780950856162415d438d89a6130c064838d011a082c154426987ba09a22b6c3cd07cd0e361c683cf0ad91206240896490bb123416245f581de17d22ddc0df00d9045620982cf067e04542dd84548a6b106408940e781e2039a13cc519079a131c2988535099a25520c4c27903111e2e1e685190f1614c226bc393079a135a2d3c39b0b4d16be1e685ae807b00f4098450d8906130a26bc4d30a19032626b84210191216622083f28beb0e541f6410383fe040a0b2c41902ca17d407e428b85160a3a425c4150225077e10181de8b4304ec0894579870a15e2079c0f30b41206602b818a82f305e40b980350269077e04582bf118a0fd40ef420d86a20832280c82b0a02212a22dc4ed09d2103411d845a8b07124c430453d801a04c2239c8cf11ae051446343a788e6156a1cfc5b300de2062194c329073d0e9619388650a8d0d4e08784f7031611cc29f430d81b603641a88353074a0e9c18685830a7921262f0834c9067149429f45d5890e17522f2c4eb10d911d623a81868b4b031412f80d8869b036c06c834d106511462d9806f0bc910162bf85a50b020d2c18542c987061142119c4750591083e1078245046610140c543a1863e0e82182c31906090e761be832900c20e72421c38d09a215ba1cec2c307390ea619083a88613019418448398bce0c1a200c225080102ce02082250165201e0098017055e019c189445b88b603221d4c5b300de018406d80d906a20ea2354c33712a117be08586a885cb118c17245bb8b7617ba2f2c0610bca) (ReplayFast.packedGroup 6 0x19e28085051069005e009801700cd039606f82a30b76039419680f881cf0ddc2cb40e581be0a8c00d80f881b30a243dc828c80d3059c03440d78416002a06ac05703cd0336291856481970f1c1b740c385ea217204dc3cd0c2d024e158809280b3016423a409586ce002a049c807001501c60ce800e808f02b40234069806a2332027c069009e11cc0a0814911a101a60348469029a05544744069918e230c0ad88ca809f04e409f80928097019413180d880170334025863b0016013c31a86430312192418d80a0809f038c066400b819a012c31d800b009d006e1e683eb0ada0e5407a400b8c1618e418c82c301ce030c005801b002e004c03087c90d22174404f85570c5a036408782650c91013e13880688097012c318804f0c860394312404f8c4a01a427e804b002e004c2a780710cf20da4065828509e60dc40274071813601a6034804b00e20254327407180e218d406a80cd0c8e0a6432440d581ae0f3403880e901ae191c1c983e7062e03ac33f80cd07b201a431d806101ce0fd4061826f0ce2027c06a40eb846a191a074c64701ae0d0c31f864701ae0e4c1f3831701e618ec30c837b00c20e8c1a3863881ab0bcc1e980d50af615fc2b885810a721ad2038c64701ae0bbc03840e787b20ac419b83cd082d01c6038862e81c70aec00740718026100c09a801700d201c413082930c76102c00d8065012a07ac144889f112e080c451409581ae16bc323406980d2190c04a86470c76038c07783e30c3103961e6833c81c70a5432340958c8e035c31a83a3009618ec005801b002e004c07883ed05060c5c31886390c9a025432c837700ba0d1c30c40d780d2190a064c5e70cb501a632380d70026005c03483e1009618ec15682af01c60cc41cb845f05d600fc031862506aa0c8432d85e10bd611442b58487010a0724064862a81c70ab4278832105e2189403088af1122038c33e82b50cf5038e15684f107c203e414c80a10285035e32380170026033406580d704ee01ac075835f0bd1035e31a864701ae153432440d7899203360258630814301942448273080a0c3204ac0cb01cd013e03580ea80970b04025804f0c85012e1e3863b019a012c30c83210f32178403780950c4a026e12085490c91012e027863b009603141278642809702841cc804f0096035c329404b81c602841cc800b002e18ec17980cd00960f4c00d801306fe0ea42f1862507be07c404d80c30ae203a4326409b813609fc07241f18a2e090432440e3819a03b431240a1809e033431d801700260cc405080ed061201a431282f3055a0c74030839f115e178417e8639056e190a050c04f066218ec00b801303e2189400b8013014201ac07183b307821acc00741f181a601a418e888281d30e3c31280d7819a012c1ef80a1048213ec13d80e8809f0334340804e813710240f8404f8c32035c04d80cd05aa002c009804f055a006c00b85fb0c72193415a804310ad026e1ec82370c76034c19483590a2a146412f809b0c7d033616080cd0c6a153c17340d7855a002c15780130722035c197826885cf182c32142c18096191a0f8c0a109f503461108578819b18d4025863b0582191c17383d9046e0f3428c81f101a2033430c832907690c1632382e78a961922172c483001d0b0631a804b0c8e09c62a7864284db04944494269809a0b9a127c37f105907de271830483e30f741e685190b26034206bc2ad055e0e4419782e48097035c31a80d700960ab4278850d092d025606285448097025402540c9890612b204ac2370036102c0ff81eb07fa143443984d30191012e1cd826901ae18ec00b8013009619c413782c10ca201a407c8940809709a40f8826d009613bc436404b8cea18ec190825d0016006c00b8013009619cc0fb864b01da0254127426d83e209a431d800b0036005c00982710cea0c842f2804b01d219dc339864b04da07da074c017002603b4050806b01d107c60f8800b0036005c009862c83e30e6c00584030026028c27783f70ade014409881f1017d0c26062862484d3035c31a868104d2035c31a829505ab03c431242698c760f3415684f101a60f6411b80d10a2a146412f8355013703141e4809a84bf0bcc06283d30c3e09a4311409b81360d3a06bc2d501ae0e4c12f83090bee1872184c25f01ae0f64005801b002e004c137862c84bf18ec12f862501ae0f6406282370eca0c2428a8359879a0342184c3a3018a15ec2bf83a10b021f2206bc25f0c4a035c16a863b0c420c24226868e86130e3428b82f3018a0f4c134c5710af6103a12fc0d705aa186432180ef0529035e2008309046e035c1cd8293066e0abc2a6865509d609a43ea40d788020c2412f80c50a9a0dac06b844d0739035e06b8099013e195c1ac444d855e0cdc1cd826909d60a4c11b87d486130b54200861b0c760ab41b584f10a9a187c311837509d6146418444018a9a1004324441d8a1a003a200c2d50c32028432b42d586aa18ec16a83e30c86153432484eb10c20dac243865b0bc216cc26985090aba18e21f1c34307260b041d183b58016006c00b80130c5a193431c809d04420dec2bc8043056a15dc2e087f887470cbc17842d5874608dc31282d507b20f3406885190c910b563218355018a097c16a43a986360f8a1d1c0ab05260fd42a6864287430f4c15684f105e6)))) (q (q (ReplayFast.packedGroup 6 0x47c21887af0aea1e6a015c04f004a0004238810906720cdc015840d0236047c21380eb0d8d00ae02780250002042419b833b005601d43d480570182047400e803100fa1e1a015c067087610d4027800f01d600940008109066e0cec08b811d02fe0074015802f00620d5c1b280bf06c61a540d380e9048a086c36482030f8202b43c6402f846e044408085b1005e069c07f80e103fe09140864067887603ac027802500020d8c1b286610f36045c07e81a90f76019c0f7821b0219044603a87b4821b1b2410181a90f6103f603a87a881d705040ad87f681c301d43db404f804a00042388109039203840fe819d01fa022c2238173009e03ac0fa8025000208dc0f28245021a050c3e787dd040a1b22086c58b096a04340d38101106d04363f88101853a0952075c1c9004a0004084847103fa03f4070819d0116111c19d8661097207fc07580750f6a1eec14e811081d71e9c0d487ce81c300940008471021207240fa81fd0f36079407080eb01fb0ce419b8942804b03f401240eb82e6013c363406786ae0d8c287815b0dae140c033408782b61f5a012c17b039203cc043810b004a05ec1b1835702ca020442280eb03de20a4287884702b6140c37481170dad021e04380fd0102207a07ec02502f6072424c80f281df0cd44af4025804a06940cf87fc81d707240754025804a069441f402581de0a7401240ef810e06840778237021903be0bd83bd0776095407785b10b5a094c0f281a50346252c4ae87bd020212bc1f8807d01fa1e840b187e4821b0ce419d81a510421ccc4204087810e08f41de83bb02f6076c12980ee81e7066400740ef82f6072436e8195022e072c3654087810e04340ed81f481170ce419b888e810f1f6c0d28087011502f60b1891e810f068c41f87b5010e150a045c19f0fe1021e0b1807d0f21016e0a287e0808f111c2064025834a20c200fc07d0f1d00060238025003e2004402805b0002050448387e88003009419a805b057a2034402804700021f4c1b1836501161efc369833f103607bc0438802811700043e98025004203ba043c16b0fd2086c471405b803e2004402881102b6011c1b183570a22141436b4047804a00043e9836306ae045c0b18171100a204402381ef1036143c28186e8808f1fa4402836306ca200c10d82030db500b608b800e804b1e2400f807d1001007e00087d3004a064c1dd83ad0a66201400f878900021f4c1b2835703e61efc05f80ad0fce051c0af87e9102214ac03987ac804b007c3c480010fa60d941ab802503e61efc0168805017e02b402d8694805b007c3c480010fa600940f987bf026e05840b787e9100a20440168439010e203416780470ac2022c07f820303de200a043c02d00021f4c0f987bf066a258416681ef008e021c4014025803e00043e98335103602f4012813702c205bc3f488051022104c281895f102210e43c4802d00021f4c40682cf08aa17b404580ff040607b4401402580021f4c012881b0f120d841b18357129e04844068805084e204428782eb0a06057c09140bd900a007c3c487bf00021f4c19a836506ae02b405f80bd026e05840b787e9102200b421c84130a0604544068961059a158a05ec01f0f1202b400087d3066a253c406833f0d4e016e0a3815f0fd2063c408401f80021f4c0b6801f0936253c21680f2803f016c01880010fa600840b6804d003e02f4072880b100a0ef41dd836306ca2024128816703de200c10c820104721bb20b3c00102ce1f4a00fc0010fa6016c018816d003e1f1a02dc0010fa60eec1d6805b03e605a43ec849a82d300043e9805b03e6059e1dd83ad032614ca02dc80500021f4c010816d020a0ef41dc8337066a0cec1b1836502ce064c02d8815003a00d43f4816903de086c40182030d92052440882bd05fe20320b4c3bb075a14ca0b3c7bf100a00043e9816d066a0d8c1ab849b12d2253c1fc84311022203440d850f067e140c3a48149123e1fa20b2c43b02c90006000880482cb0ce419b84211119050e0a68552826b065c007400180020434075c195001d000600087e9020e0ce419b80eb102e111c0348789026a11b42068421085210ac408881b101a140c1094135821a03d2075c487101200043f483bb07720d841b18357026a03ac18a852b1022055429f8511053e14143a781d70f0103ae09a80eb090e00043f483bb06c60d5c29f8143123e1104408851102aa14143a74143890e0eec1b1853f06c20eb41ab878902a605943a38815094e129440783e705da0c7c190874281d700043f4813702d203ac40841358286059c40480010fd20a7c09a817d088205a448f878902a6122439d417d86c60d5c40885110a0a06fa09ac48707720d8409a831482cf14ec40582a30f8d050e29d880a81d71054425843701d5048e167874481e7203417f88148003000419a8123083e10544068811057a03ca09ac0e50f8d048e09d8809053e084207ac19b001d03ce3c4807300fa1eb43e380e51001000609d80010b22161c2a940ef81de1f1a000c80b040a04ec00082bf0b0a03cc07f83ef0b4103ce09d8335005a16844258789083e204415e880c80032024405820506c60d94091821d02760ef41dd8339067609440f58803047205f40ee8001111103be19a833b0172025a075c58d0bb20962074c7c5015a1e52043c0870ac1) (q (ReplayFast.packedGroup 6 0x11c407f40a188ca182c043c1cb00f71b5c03cc8eb0db1000e000849d00e205c4001406d80021274024846100f6122c249809501e6096c084858f00da01e40b8807080f7000421d80870ada0f341ad85310a3e01ec0794087839a252203ec13508e20282024c1cd0091000e03e80028093072c366402988e200bc2cf8495014e01241ef84430052257a040c075114901b603684f30cc101ee33084710466077a03cc07910f601ec426405780421f8a000c001095a12c448c807100720bfc16d8912807310cc01bc2ff1225000600084ac8067015c01c400180e202040b884b1004225a421382e302d223b402880370066130c171805308ca05b41ca808704960fa405c800082db0cc418a816b875e0efc298408182d6020416d84b082d701c4219808180fa21fc17f887880070204001408380fa01d44264079810601e44534169806201420b3c69500861b3a0b2c0630e09058e1e6838a82bb23040db88b48117022c007415b921624b40d988fa82b321bc007414580e62272012c921004a22e200dc32d0035012e0258065028a15fa013c4df004d05461e38864829f00ac38340c38656030a0a6c48f0916124c005840c828f2184245848f0b06002c11d41458b0205020a1c3db09f21d020a0c2f30c19044615782b1022104e64938905037a228209bc3510fbd049e1bb8319024d04ce24182a703a60d22091c4a3095201c2090c4ed09d211fa08ec1d3001d043610d803d86e605d401e408b823a146400b87a5090612041d7810d0836022a08ec4cd03d1031e08b81d3087d02b614280c7023a02b42ef411f835a003a08ec52512cd046e1428484822b0ebc23b410d84621fba00bc2b1002d02b6249800a812f025c0fd40a184ce04d2045c5c30b1e060406640858f4a003a035c043063e0212015c02b0c7e18f42d3802b00d61afc3408241015901ae31e863f00561a0438f8327021a0624391806b011611f442880a107560eb41d78717022a123437882c506460df4387406b821a0624391802b0d0201aa086c02b0c7a18fc37d810d0b4e1c82086c02b0d021c7c1e3810c822b0e6c0bc80a304ea13bc4a68373007a0872086c37f10c902ce3e484bb081d00ae01580b30ab200ac05980f10ea61c3c29087230df6145c135829501361c840fb8716816700ac05986fb05761b92059c6bf0056182c38783250d3e010c31e863f0a82017c2bf85810ad21f24042871703920cb437282a7090610fc12380c0805700ac38f869f016608a437880cb10e61b4a059c10d005700ac38f806b0e4609f412086f106461afa044c0b312b20222089c27b0549044618a800a821b03dc2354103863e04ca080c2a7001d03fe11d808e81fb24140da88a081d703ac3a540ef8e7a1cfa075c54f0a961d32073c3c901cd03a61a486b281c312c421d84b281bf137c04740d5879e146c265852e819f002400c80970bdd03061df82df0cc902b6035872281170e6c0bc823b08b617e2043c43d08c901ae39085490e3d019e2a486c280b722e442a815f117901660c380590ab6033c1e1404f8d9208ac37a402780aa009c2854047870a16fc296861105a500be02b806a805b10540ab81128057108c1c3837506f61ada00bc2af0016005c2498314804b037c450401f836a06f447f401d86c60d9410c4001805a0724038801f07760d8c29f801d0056154c2c282bf004a0004017829305420a6c3e188370f9604443b080df046e09141478103103900be00e802b0aa6162c25a801f004a0004017823700ea095441f87b5035e20dc03e879101aa1f2a017c02500021d8403a802d003e009400087bd035e03840278046805700b4007801f0fca00ac00e8025000207240ce87db00ea1e9c02d82a1005e1b343e784af042a1d8202dc1c903ea05cc10781af0fb900ae0e4802d00e200b400f8025000200ac22087cf005f06ac3f2402d805a007c00e802f004a000436381910fd5011e0d581b10f5100be1d6802f077614c2017c01d004a0004017819108b21b1a00ec0250002011c02d801d027205043eb4047803a04e40a087d7003a050441780ef05fe209a00ec047066a257c00e80670ff60bfc3fa4067808e0094000805b8322003a023c01d0f9e05343f6402b82120ce419b802a803b0074023844100b6021c3f0405b829a05444154047803a04dc48f8046809f083c0fa4047808e1e140ac87d6808f05340a7878e803b0094000801d005e04dc08480470a7a013c3cf80ef05fe1e5a027c337067600843964047826e05640ae882b10b2011a017c10906720cdc237842d08190076220801d02b20574415401d888200743ce815b0f1d0076012800100420cdc19d8109006a007402b844100ea1eec0ad87b2805711bc2e3401f8056208c01782a1003e0094000810903920304330819d02ca00ac11b808b00ce016c12a804f0b61016e09c805a80cf019c3e785530b1612d415082548117111c04581fc80cf04dc2a187cf02a21fda027c94b0aa61f5a017c02b008d007e015801f104a0094000802f0182011e03a87b2805f04242388339066e047c2068447034e1fb200fc02500020424238802b06720cdc19d802f023e047420684470fda06a43d98057003a00c400f402f88e2042419c833701821e6c3d98245035207e43f68431008d00ae0278025000211c40848339066e00ac223840d0236) (ReplayFast.packedGroup 6 0xdc0ea82a70066000401582570b6a16dc2a8837500a20c8c37a4037899e007428f818903aa120c15380330072014402780370de500e62418614806f00dc01c807a809f00ac1bc804e809b028c241877b11da1bfc3928647078a00ac19a83cf01aa136c1c7804d02860384163833080af0dfc2a481510e01014636280670d81013e2a483230ded00d608b8034809b19943c1404992ae21bc1484045897a00ea020c6990d261a742a081cb00be0c9402287f2805b00b4351403f8baa1b42009c0610025007628f81e504ea0edc22e84ff003a08944ab847d00b100ee01d84c4807b120c0cd403b8bc6173c07340398396049411388e4806f1ebc4b684ac806b0aec099401586320052019c277054900b61c08088804b146406c85de804712241854015856a0f2400a4021809e087c11186d6803f02ac0208166802b0b0c293401385860e0c1eb809f09ca02c42084011889e12aa006c72909121c6a003c31d064e1df2000c2e50001000e39b85c28003000408e800d0006009400381d50041001e006893d000600541fd88dd107620f40ec801f127212ac21b802d10fe00dc01a891f014a112c22480110152013401e800705c2062c02980b705d1004607c88be801b000c00a83fb0042075400680bb088e03f402481310026029a006c021004600fc008801500660d4c0068090806700fc00a81d5003e000c1fd80ea802300540ea801f00060fec00880ea8047005401081d5003e000c01b802300660fcc1ff82811031008e00a801f00060fec011891f0071008e01081d5002a007c01b84ab00060ffc2258449025600ec02680070046062c10b80f905fe22ea026c051009a0b8405182870a6223b41d682c68077005400f800307f600e642d8881007600e42c6403b802a007c00183fb010e14d201bc003002a0fec257891d025a00443c988810f22213401d877f038a21dc14580fb0736021c024401f8006041c220852b0952240c088800504b608b40e8801e8043000c00a81d9010208c40108131001a02d40c1402184620ffc05a8184802b008400180f502c20054012c0690a861284039887e8043008400180f502c200542a180768043000c00a806909420bec43d40158006003c07a816100da00540ea802100ba00fc01b805702be249c48281bb00b6009407c4057927601fc04a402181ea00dc041815f02710056036800301ea05842558071006a015c0108051017a24741cc80a305ae1124143801501c901c6038807c80db000c295811101ea109c2208107011e08b4332811509b900b60ab802d09fa012403684f70d5901c64318071110103ae043813a80e306ec03840e58a620eb40ba4091800604b409884f90b8500e604880388007000c000407f81ca22f2038c07110ed01de250807280070474001407380fe01cc453407181ca2152036c5c3009100a6266814c8007000400181d5001d000e0018029031a0762014c08f000604240368029027601b6036849f00e101b603684a900e101b6255801f040e03bc2d4806d027a0bec46e406d85f621fa001c0f5000600de082808f027600a60a3806c8007000c07a8105011e10c40f9802900421cd42668037029a170c2ef80e50d0900de26980b88053000c014849f094200dc42f807f11f100de01b80e500ee052c0ad4037917a052c42a4029806e000e001849f094221d4075812f029200a209dc4c3009104be47c8923029224d207ec4470f5e04c4006810f049903be077887a80ef218c0d9887680e301c403b89250276236a077c8d9027a23e2075c0fd11dd02ee034849f010d01de03b8070812b242c0dd892c810f021c46d885b02be2352043c08702a6055443e4087924a055c43840839276242c0de88a880ef052409f88d4809303ac07740378092039403b401f803e00dc49b401183c604b4097818110660fe40084081825a04bc00685f0805b10540ab8453005901f64318881037a213203bc15d1165012603b804911fe06cc4864077921224bc0db88f680e323ec464815511dd01260e081bb11c100e6233847b0556106446d403785f224ca014c0771129007e17d87d08007000c47f88e1037a2252001c003003e06dc4564003921a070c44c400180520f34298851f00060004305807d0866244c17f89188053130c04a8001009200a4001800100f603cc2388037092a198c21d88e7122e0524487403780e2000c48c8039010100a603880031232025400080290926002c268895f006d00a60388003123200040798083096600e419882ff12260b7416c88690052051201cc00312320cac01c40838002000c48c849d01030bec48a40498916124c2478087011d000e04080030966182c05d832d00921a0402982a5055216ec04140bb81020f34298851f000201f405d80f28103023c2698080826b234c36640ff8a9a18d2040c08f012a0004040848b0926123c043c00b09b9020604380f30172000c00080710102111c221844501fe0eac1d6894d055205dc3d580b70f3609dc07b40ff8a62214405dc117074d02de05d80b706e502060008471000612cc24a832b061e10cc040807505fe22aa05cc949014302842a7854d0e510286392854b0e4d02560828109026901b636b86cd0a9e1b52001c0010876023c24e806d0006122c0c4809500fa041426e400384b6000421d808f0006134c05040a78212))) (q (ReplayFast.packedGroup 6 0x16c01386ad04d900160178031000a1094203812305d5007602b889b0b7622da006c011002e0b940b5808f001a10c400e80cd005a000c2e1401d8022005c172808f001a10c402b80030d5e257c28c87b9004a12b40048463003a25b40258068801b0044000800d00b205ec28c80190392047401380390bbe170c3dc825d09c200f4025803f044e0bcc03181c70b3a166c2af8555041a0c1a01cc0170099003600b82e502d60334006848f0071003600b800d0b85005e0828109002d0066172816b0bb6124c1e884f70bbe002400c40398072047a026c4810005008602f8017020a0b94196808f020210c4027401d803a0082025c01d00c1011600e8164804b00740124041803a18ca01ec01d0ddd00ce00e869a805300743864023803a1af200cc01d0511004600e80b8800700a408f40018066000438d800306220062001c0010e3600cc32280030d86028400485db01860036240802c80071c94000871b006619140508519007a124c3dc8721074a1bd2000c03300061c940118000800700cc00082630006004419780350586012c3e680c5013e0032008c0190065000e0198019063a000c243800100ca1ad42e885570a82151c006c6ff021e1bd2001c00100ca177417987210792182c01a82c30632050415a83770b92172c2e285bf06020044168400186061b0c020800d0012182c01980410d860c0c00684870c8a1c94000831b00ba00ac0dc8003007a1bd41c584b109561c8408e848100a6196c013817b0bc204940318599038d0006392803300821b0c181800d078e0bcc0318317090e0f4c322805d003600040dc811b0b8600f437a86ff09c21c84199865b0bc216542d9823f026e0822020c0330c8a01043928045062e0284031803d0eea0324390404580821c94022831b0c8a00cc00d811f090213340a6892a808b00cc050804180661b0c3058009003100ce00e870a8033002c39440158c1600d2004c5190202007400a80330e16002400c40158d5e010427e803500ce153c00e8633008a121c247848b092600e401f8015011d011600e8633000601140474041803a00d439c86f30e121394320803d0706088c38f848105ca047c25e84cd01ce05342e786070a0e0b242278027023a12b201fc01d0e0900ee00e86f8806700d401d841d0e4a1ce42c986f50d46131c25e80330ae6173c26f80e70e4100ee20e80350c8a00f4390803b006f12f408f4035807e00dc0208637006a1c52020c03f001600dc01fc01d0e0500de388854f0a9a18dc38a80190e25009e013801d026a00dc01386d50c4e153c00c86d6806f00743664027803a1b3401380510dad009e00e86cd0082182c3678627098e058c01e8003004e12f401f86d2806702740684007803a001a00cc2e5028e023a007c00f00660132004c5190216002400c81050c8a181426984c1012d0086010870b006e1b32018c031005e03d2034c8f105fe23d2019c03301e5019e390871f0a9e053a030c6cd024a1bba02ec2970001014e1d783b10492007e00f80cd005a14fa028c6830083002c36c4037844e1bba008c479002100ce23884ac804f124c001402385e60c6c131806500a2036c1a683511071005623c801480370a7c0004013863e004a005c60b0036002c013401b8a96006c3898637006d006e2a58293083a1c841e682b900461a8c2c986c300361c6c05981590dfd008e1bb82b50666152c19283d50086008c37a84e7013a088408c871b065a24a2011c54b0902010c05582b5079a1914192808d0066014c020871b00c2008a029c54b0a6e1b5c02981cf110a21ac19684a1001a221a020c49100b900ce02080330a61018603a812680bf0cb42b6835b0b56017c18983bf0201017e071881880bb0b2c22c812880a301bc2f0857f0b020ea41a587de801f0144007405b818e003a02cc43f001d015e0c6800e801710bc26d80548007002c001405180160482027c00b0181013600585288093002c12140418016184a01ec00b09a100e600584dc806f002c26b4035801609e2019c00b0cc900b6005858e803f002c2894017807a003a005c00b003e005c321802d0c8e153c31a40178482005a00fc00b005a192432385490c85002e0058311013600cc00f80f10c6900ce182802d805a035c321402d806600b40054033803a03fa016c5830c9100ae1508000803f002c1968092803b003c286801f005607543b180f1035a255c12e82a707761dec1e687a50c161204241801d11da01240198041006a07bc005866501c213e418b83e5021a026437f87130d86003406e871a8057007c3928763005607540768113003e00dc24187290dea00b430a86d6805700ac00f81ad0ec603dc01b81d5003a0134028402b806e00e200fc01d03aa1d8c24081ad09be00ac34082a70c1603c406780350082007c36886b90d2a040c3674041865a024c060401f8c1600d40298041003e08bc0e588668073255c00e82908057120c30a803700f200e43b181ad09be00dc0ea811301da00ac1bc804f0a921a9406586f6809f1c9c37980890d4100e601b8051003a00dc0d684df00560f5c1bc8333035a12f402b87270dfa031428b8541079215ec2e785d705ee0d0201bc1ad099a12043b1848303aa090407b877b018e05342e184ad09620d741b8872f05c602fc0f9819c806703a400ec293046e062428f801d099e) (q (ReplayFast.packedGroup 3 0x84003803f00820044161814100860e142e585d1002e16fc2b5814f0bfa0b4c1c483cb089e0acc02a806b000a0724282800109aa003c28840078006008400382e5002a058c38e80190282005c06f87228033000c00382e502c60084031871c802f17242e7803701cd002e0ac800a80230c7401f400d821e002e001800b0e02001c01d400b879a0212004c32f0069001e0058002800b14b40238345015d000e20e8011000602b404540038022000c00c8001000e153c18e871880070b940b5800100221abc28c8019002e0034015801b0a9e120402480030e32170c3dc802506ba0db427a86f30012007c031801d000a) (ReplayFast.packedGroup 2 0x60054001800b0d0600040108007007e01140a080050ba200cc2ab80090046004c2a0800d0079002e0038003004201140018015000e003c0198009004600a40018021007e050400b814f079602cc005400980060084003803f01a607842fa85fb0012053c00b8140801f000c00a80058006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14871 : (runProg 6 (evenMask 217) (s14871,get4 s14871 0) p14871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h16 h23 h38 h64 h72 h78 h87 h90 h92 h94 h102 h120 h126
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u5 := (R u38 (R u8 (R u6 Z251 6) 8) 38)
  have u2 := (R u38 (R u8 (R u6 Z260 6) 8) 38)
  have u14 := (R u38 (R u8 (R u6 Z262 6) 8) 38)
  have u22 := (R u38 (R u8 (R u6 Z263 6) 8) 38)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s14871 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z6402,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1361,(R u113 Z2512 113),Z3845⟩,⟨⟨(R u8 (R u6 Z369 6) 8),(R Z6853 u94 94),(R u8 (R u6 Z369 6) 8),(R u8 (R u6 Z369 6) 8)⟩,Z1610,(R u126 (R u120 Z2771 120) 126),Z4580⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7546,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u38 Z1964 38),(R u64 Z3065 64),(R (R Z5147 u14 14) u78 78)⟩,⟨Z1077,(R u43 Z2249 43),Z3465,Z5787⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6522,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1419,(R u113 Z2549 113),Z4104⟩,⟨⟨(R u107 Z545 107),(R (R Z7128 u92 92) u94 94),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u64 Z1640 64),(R u120 Z2876 120),(R (R Z4916 u14 14) u78 78)⟩,⟨⟨Z932,(R (R Z7733 u92 92) u94 94),Z932,Z932⟩,(R u8 Z2058 8),(R u109 Z3143 109),(R (R Z5180 u14 14) u78 78)⟩,⟨(R u23 Z1150 23),(R u45 Z2306 45),Z3555,Z6018⟩⟩,⟨⟨⟨(R u8 Z158 8),Z6618,(R u8 Z158 8),(R u8 Z158 8)⟩,Z1473,(R u113 Z2605 113),(R (R Z4170 u14 14) u78 78)⟩,⟨⟨(R Z616 u92 92),(R (R Z7367 u16 16) u94 94),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1784,(R Z2970 u26 26),(R (R Z5068 u14 14) u78 78)⟩,⟨Z994,Z2176,(R Z3260 u128 128),Z5381⟩,⟨(R u23 Z1166 23),(R u109 Z2327 109),Z3656,Z6190⟩⟩,⟨⟨⟨(R u8 Z309 8),Z6800,(R u8 Z309 8),(R u8 Z309 8)⟩,Z1578,(R u120 Z2672 120),(R Z4326 u22 22)⟩,⟨⟨Z767,(R Z7492 u94 94),Z767,Z767⟩,Z1881,Z2999,(R (R (R Z5093 u14 14) u22 22) u78 78)⟩,⟨Z1016,(R u107 Z2232 107),Z3351,(R Z5461 u22 22)⟩,⟨(R Z1278 u26 26),Z2435,Z3758,Z6330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6414 u94 94),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1383,(R u113 Z2517 113),Z3861⟩,⟨⟨(R u65 Z440 65),Z6869,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1619 u87 87),(R u23 Z2807 23),Z4620⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7597 u94 94),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2020,(R Z3099 u128 128),(R (R Z5152 u14 14) u78 78)⟩,⟨Z1093,(R u107 Z2269 107),Z3491,Z5978⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6546 u92 92),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1423,(R u113 Z2553 113),(R (R (R Z4130 u14 14) u22 22) u78 78)⟩,⟨⟨(R u107 Z557 107),(R Z7140 u94 94),(R u107 Z557 107),(R u107 Z557 107)⟩,(R (R (R Z1677 u92 92) u94 94) u128 128),(R u120 Z2885 120),(R Z4959 u22 22)⟩,⟨⟨Z971,(R Z7748 u92 92),Z971,Z971⟩,(R u8 Z2067 8),(R u109 Z3151 109),(R (R Z5191 u14 14) u78 78)⟩,⟨(R u23 Z1154 23),(R u45 Z2312 45),Z3581,Z6114⟩⟩,⟨⟨⟨Z177,Z6680,Z177,Z177⟩,Z1510,(R u113 Z2616 113),(R (R Z4188 u14 14) u78 78)⟩,⟨⟨(R u109 Z659 109),(R Z7402 u94 94),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u107 Z1819 107),(R u90 Z2976 90),(R (R Z5076 u14 14) u78 78)⟩,⟨Z998,Z2206,(R u64 Z3270 64),Z5405⟩,⟨Z1201,(R u45 (R u38 Z2334 38) 45),Z3682,(R (R Z6256 u16 16) u92 92)⟩⟩,⟨⟨⟨(R Z348 u72 72),(R Z6820 u94 94),(R Z348 u72 72),(R Z348 u72 72)⟩,(R u23 Z1586 23),(R u49 Z2688 49),(R Z4346 u22 22)⟩,⟨⟨Z775,Z7507,Z775,Z775⟩,Z1886,(R u107 Z3028 107),(R (R (R Z5099 u14 14) u22 22) u78 78)⟩,⟨Z1022,(R u107 Z2236 107),Z3395,(R Z5475 u22 22)⟩,⟨(R u90 Z1287 90),(R Z2484 u128 128),Z3763,Z6350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6430,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1400,(R u49 Z2523 49),Z3881⟩,⟨⟨(R (R (R Z484 u2 2) u14 14) u26 26),(R Z7062 u16 16),(R (R (R Z484 u2 2) u14 14) u26 26),(R (R (R Z484 u2 2) u14 14) u26 26)⟩,(R Z1624 u87 87),(R u120 Z2819 120),Z4728⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z7647 u92 92),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,Z2043,(R (R Z3103 u92 92) u128 128),(R (R Z5160 u14 14) u78 78)⟩,⟨Z1128,(R u107 Z2273 107),Z3500,(R Z5994 u94 94)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6558 u92 92),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1434 u26 26),(R u113 Z2557 113),(R (R Z4148 u14 14) u78 78)⟩,⟨⟨(R Z588 u16 16),(R (R Z7310 u16 16) u92 92),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u113 (R u65 Z1723 65) 113),(R (R u120 Z2890 120) u128 128),(R Z4965 u22 22)⟩,⟨⟨(R Z985 u87 87),(R Z7776 u94 94),(R Z985 u87 87),(R Z985 u87 87)⟩,(R (R Z2097 u72 72) u102 102),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R Z5216 u22 22)⟩,⟨(R u23 Z1158 23),(R u109 Z2316 109),Z3601,Z6126⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6758,(R Z190 u72 72),(R Z190 u72 72)⟩,(R Z1516 u94 94),Z2648,Z4216⟩,⟨⟨(R Z665 u78 78),Z7429,(R Z665 u78 78),(R Z665 u78 78)⟩,Z1858,(R u126 Z2984 126),(R (R Z5081 u14 14) u78 78)⟩,⟨Z1002,(R u43 Z2223 43),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R Z5443 u22 22)⟩,⟨Z1238,(R u45 (R u43 Z2383 43) 45),Z3688,Z6296⟩⟩,⟨⟨⟨(R Z352 u87 87),(R (R Z6839 u92 92) u94 94),(R Z352 u87 87),(R Z352 u87 87)⟩,(R u23 Z1590 23),(R u113 Z2720 113),Z4476⟩,⟨⟨Z813,(R Z7524 u92 92),Z813,Z813⟩,Z1890,(R u107 Z3037 107),(R (R Z5132 u14 14) u78 78)⟩,⟨Z1031,(R u107 Z2240 107),Z3432,(R Z5491 u22 22)⟩,⟨(R u90 Z1343 90),(R u49 Z2491 49),Z3799,(R Z6366 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6440,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1409 u92 92),(R u49 Z2529 49),(R (R Z4052 u14 14) u78 78)⟩,⟨⟨Z512,(R Z7098 u94 94),Z512,Z512⟩,(R u64 Z1632 64),(R u120 Z2869 120),(R (R Z4910 u14 14) u78 78)⟩,⟨⟨(R u90 Z923 90),(R Z7656 u94 94),(R u90 Z923 90),(R u90 Z923 90)⟩,(R u38 Z2050 38),(R u126 (R u109 Z3134 109) 126),(R (R Z5173 u14 14) u78 78)⟩,⟨(R (R Z1145 u70 70) u94 94),(R u107 Z2277 107),Z3536,Z6006⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6572 u94 94),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1467,(R u49 Z2579 49),(R (R Z4156 u14 14) u78 78)⟩,⟨⟨Z602,(R (R (R Z7353 u16 16) u92 92) u94 94),Z602,Z602⟩,(R Z1778 u102 102),(R u113 Z2928 113),(R (R Z5057 u14 14) u78 78)⟩,⟨⟨Z990,(R Z7787 u94 94),Z990,Z990⟩,(R u109 (R u107 Z2140 107) 109),(R u64 Z3213 64),(R Z5317 u22 22)⟩,⟨(R u23 Z1162 23),(R u109 Z2322 109),Z3620,Z6140⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6773 u16 16),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R Z1542 u14 14) u26 26) u62 62),(R u120 Z2661 120),Z4270⟩,⟨⟨(R Z748 u16 16),(R Z7455 u94 94),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1874,(R u90 Z2988 90),(R (R Z5087 u14 14) u78 78)⟩,⟨Z1006,(R u107 Z2227 107),Z3320,(R Z5451 u22 22)⟩,⟨(R (R Z1248 u72 72) u87 87),(R u109 (R u107 Z2409 107) 109),Z3721,(R Z6312 u92 92)⟩⟩,⟨⟨⟨(R u8 Z359 8),(R Z6849 u94 94),(R u8 Z359 8),(R u8 Z359 8)⟩,Z1602,Z2734,Z4516⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z7533 u94 94),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,(R u38 (R u6 Z1956 6) 38),(R u107 Z3045 107),(R (R Z5138 u14 14) u78 78)⟩,⟨(R Z1041 u92 92),(R u43 Z2245 43),Z3460,(R Z5498 u22 22)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R u113 Z2506 113),Z3823,Z6384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z6406,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1362,(R u113 Z2513 113),Z3847⟩,⟨⟨(R u8 Z372 8),Z6857,(R u8 Z372 8),(R u8 Z372 8)⟩,Z1611,(R u126 (R u120 Z2775 120) 126),Z4588⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7583,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1996,Z3067,(R (R Z5148 u14 14) u78 78)⟩,⟨(R Z1089 u87 87),(R u43 Z2250 43),Z3467,Z5854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6534 u92 92) u94 94),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1420,(R u113 Z2550 113),Z4120⟩,⟨⟨(R u107 Z548 107),(R Z7129 u92 92),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1659,(R u120 Z2878 120),(R (R Z4918 u14 14) u78 78)⟩,⟨⟨Z936,(R (R Z7735 u92 92) u94 94),Z936,Z936⟩,(R u38 Z2060 38),(R u109 Z3145 109),(R (R Z5182 u14 14) u78 78)⟩,⟨(R u23 Z1151 23),(R u45 Z2308 45),Z3557,Z6020⟩⟩,⟨⟨⟨(R u8 Z159 8),Z6620,(R u8 Z159 8),(R u8 Z159 8)⟩,Z1477,(R u113 Z2612 113),(R (R Z4172 u14 14) u78 78)⟩,⟨⟨Z618,Z7399,Z618,Z618⟩,(R u43 Z1789 43),(R (R Z2971 u26 26) u62 62),(R (R Z5070 u14 14) u78 78)⟩,⟨Z995,Z2202,(R Z3261 u128 128),Z5385⟩,⟨(R u23 Z1167 23),(R u109 Z2328 109),Z3671,(R Z6198 u94 94)⟩⟩,⟨⟨⟨(R u23 (R u8 Z310 8) 23),(R Z6809 u94 94),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,(R u23 Z1580 23),(R u120 Z2673 120),(R Z4328 u22 22)⟩,⟨⟨Z772,Z7493,Z772,Z772⟩,Z1882,(R u43 Z3005 43),(R (R (R Z5095 u14 14) u22 22) u78 78)⟩,⟨Z1018,(R u107 Z2233 107),Z3357,(R Z5463 u22 22)⟩,⟨(R Z1279 u26 26),(R Z2457 u16 16),Z3759,Z6332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6418,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1384,(R u113 Z2518 113),Z3866⟩,⟨⟨Z455,Z6870,Z455,Z455⟩,(R Z1620 u87 87),(R u120 Z2815 120),Z4676⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7600 u94 94),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2021,(R (R Z3100 u92 92) u128 128),(R (R Z5154 u14 14) u78 78)⟩,⟨(R Z1094 u87 87),(R u107 Z2270 107),Z3493,Z5980⟩⟩,⟨⟨⟨Z88,(R Z6550 u92 92),Z88,Z88⟩,Z1431,(R u113 Z2554 113),(R (R (R Z4132 u14 14) u22 22) u78 78)⟩,⟨⟨Z565,(R Z7141 u94 94),Z565,Z565⟩,(R u49 (R u1 Z1688 1) 49),(R (R u120 Z2887 120) u128 128),(R Z4960 u22 22)⟩,⟨⟨Z982,(R Z7756 u92 92),Z982,Z982⟩,(R u120 Z2081 120),(R (R u126 Z3205 126) u128 128),(R Z5210 u22 22)⟩,⟨(R u23 Z1155 23),(R u109 Z2313 109),Z3582,Z6116⟩⟩,⟨⟨⟨Z187,Z6682,Z187,Z187⟩,(R Z1513 u94 94),(R u113 Z2617 113),Z4206⟩,⟨⟨(R u109 Z660 109),Z7406,(R u109 Z660 109),(R u109 Z660 109)⟩,(R u107 Z1827 107),(R u126 Z2978 126),(R (R Z5077 u14 14) u78 78)⟩,⟨Z999,(R u43 Z2212 43),(R u64 Z3271 64),Z5409⟩,⟨(R u23 (R u8 Z1207 8) 23),(R u109 Z2356 109),Z3683,(R (R Z6258 u16 16) u94 94)⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u87 87),Z6822,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R u23 Z1587 23),(R u49 Z2694 49),(R Z4348 u22 22)⟩,⟨⟨Z776,(R Z7512 u92 92),Z776,Z776⟩,Z1887,(R u107 Z3031 107),(R (R (R Z5101 u14 14) u22 22) u78 78)⟩,⟨Z1025,(R u107 Z2237 107),Z3399,(R Z5476 u22 22)⟩,⟨Z1306,(R Z2485 u128 128),Z3764,Z6352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6432,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1404,(R u49 Z2524 49),Z3884⟩,⟨⟨(R u90 Z501 90),(R Z7085 u92 92),(R u90 Z501 90),(R u90 Z501 90)⟩,Z1625,(R u120 Z2821 120),(R (R Z4904 u14 14) u78 78)⟩,⟨⟨(R (R Z906 u2 2) u22 22),(R Z7653 u94 94),(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,Z2044,(R (R Z3104 u92 92) u128 128),(R (R Z5162 u14 14) u78 78)⟩,⟨Z1134,(R u107 Z2274 107),Z3501,(R Z5996 u94 94)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6560 u92 92),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1435 u26 26),(R u113 Z2558 113),(R (R Z4150 u14 14) u78 78)⟩,⟨⟨(R Z590 u16 16),(R (R Z7311 u16 16) u94 94),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1731,(R (R u120 Z2892 120) u128 128),Z5042⟩,⟨⟨Z986,(R Z7778 u94 94),Z986,Z986⟩,(R u45 (R u43 Z2103 43) 45),(R u126 (R Z3209 u94 94) 126),(R Z5219 u22 22)⟩,⟨(R u23 Z1159 23),(R u109 Z2317 109),Z3602,(R Z6130 u92 92)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z6769 u16 16) u92 92),(R Z192 u72 72),(R Z192 u72 72)⟩,(R Z1517 u94 94),(R Z2650 u56 56),Z4236⟩,⟨⟨Z724,Z7436,Z724,Z724⟩,Z1859,(R u126 (R u90 Z2985 90) 126),(R (R Z5082 u14 14) u78 78)⟩,⟨Z1003,(R u43 Z2224 43),Z3317,(R Z5444 u22 22)⟩,⟨(R u120 Z1240 120),(R u45 (R u43 Z2393 43) 45),Z3708,Z6298⟩⟩,⟨⟨⟨(R u8 (R u6 Z354 6) 8),(R Z6842 u92 92),(R u8 (R u6 Z354 6) 8),(R u8 (R u6 Z354 6) 8)⟩,(R u23 Z1592 23),(R u113 Z2725 113),Z4480⟩,⟨⟨Z822,(R Z7526 u92 92),Z822,Z822⟩,(R u45 (R u38 Z1892 38) 45),(R u107 Z3041 107),(R (R Z5133 u14 14) u78 78)⟩,⟨(R Z1037 u92 92),(R u107 Z2241 107),Z3433,(R Z5493 u22 22)⟩,⟨(R u90 Z1353 90),(R u49 Z2492 49),Z3800,Z6372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6442,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1410 u92 92),(R u49 Z2530 49),Z4056⟩,⟨⟨(R u43 Z519 43),(R Z7108 u92 92),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u64 Z1634 64),(R u120 Z2870 120),(R (R Z4911 u14 14) u78 78)⟩,⟨⟨(R u90 Z924 90),Z7667,(R u90 Z924 90),(R u90 Z924 90)⟩,(R u38 Z2051 38),(R u126 (R u109 Z3137 109) 126),(R (R Z5175 u14 14) u78 78)⟩,⟨(R (R Z1146 u70 70) u94 94),(R u107 Z2278 107),Z3539,Z6008⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6586 u94 94),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1468,(R u113 Z2602 113),(R (R Z4164 u14 14) u78 78)⟩,⟨⟨Z609,(R (R Z7363 u16 16) u94 94),Z609,Z609⟩,(R Z1780 u102 102),Z2942,(R (R (R Z5058 u14 14) u22 22) u78 78)⟩,⟨⟨Z991,(R Z7788 u94 94),Z991,Z991⟩,(R u109 (R u107 Z2141 107) 109),(R u64 Z3220 64),Z5375⟩,⟨(R u23 Z1163 23),(R u109 Z2323 109),Z3633,Z6150⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z6784 u94 94),(R Z244 u70 70),(R Z244 u70 70)⟩,(R (R (R (R Z1545 u14 14) u22 22) u26 26) u62 62),(R u120 Z2665 120),Z4302⟩,⟨⟨(R Z749 u16 16),(R Z7456 u94 94),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1875,(R u126 Z2989 126),(R (R (R Z5090 u14 14) u22 22) u78 78)⟩,⟨Z1007,(R u107 Z2228 107),Z3322,(R Z5453 u22 22)⟩,⟨Z1254,(R u109 (R u107 Z2419 107) 109),Z3733,(R Z6314 u94 94)⟩⟩,⟨⟨⟨(R u8 Z363 8),(R Z6850 u94 94),(R u8 Z363 8),(R u8 Z363 8)⟩,Z1604,(R (R (R Z2756 u22 22) u56 56) u62 62),Z4520⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z7534 u94 94),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,(R u38 (R u6 Z1959 6) 38),Z3047,(R (R Z5142 u14 14) u78 78)⟩,⟨Z1042,(R u43 Z2246 43),Z3462,(R Z5507 u22 22)⟩,⟨(R (R u90 Z1357 90) u92 92),(R u113 Z2507 113),Z3830,Z6386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6410 u92 92),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1365,(R u113 Z2515 113),Z3854⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z6863,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,Z1614,(R u126 Z2778 126),Z4596⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7588 u92 92) u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2017,(R u64 Z3070 64),(R (R Z5150 u14 14) u78 78)⟩,⟨(R Z1090 u87 87),(R u43 Z2251 43),Z3488,Z5970⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6538 u92 92),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1421,(R u113 Z2551 113),(R (R Z4124 u14 14) u78 78)⟩,⟨⟨(R u107 Z551 107),(R Z7138 u94 94),(R u107 Z551 107),(R u107 Z551 107)⟩,(R (R (R Z1673 u92 92) u94 94) u128 128),(R u120 Z2879 120),(R (R Z4920 u14 14) u78 78)⟩,⟨⟨(R u23 Z941 23),(R (R Z7736 u92 92) u94 94),(R u23 Z941 23),(R u23 Z941 23)⟩,(R u38 (R u8 Z2062 8) 38),(R u109 Z3147 109),(R (R Z5184 u14 14) u78 78)⟩,⟨(R u23 Z1152 23),(R u45 Z2310 45),Z3572,(R Z6108 u16 16)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z6654,(R u8 Z160 8),(R u8 Z160 8)⟩,Z1503,(R u113 Z2613 113),(R (R Z4178 u14 14) u78 78)⟩,⟨⟨(R u45 Z634 45),Z7400,(R u45 Z634 45),(R u45 Z634 45)⟩,(R u107 Z1815 107),(R (R Z2972 u26 26) u62 62),(R (R Z5072 u14 14) u78 78)⟩,⟨Z996,Z2203,(R Z3262 u128 128),Z5387⟩,⟨(R u23 Z1168 23),(R u45 Z2330 45),Z3672,Z6202⟩⟩,⟨⟨⟨(R u23 Z320 23),Z6812,(R u23 Z320 23),(R u23 Z320 23)⟩,Z1582,Z2678,(R Z4332 u22 22)⟩,⟨⟨Z773,(R Z7502 u92 92),Z773,Z773⟩,Z1884,(R u43 Z3009 43),(R (R (R Z5096 u14 14) u22 22) u78 78)⟩,⟨Z1019,(R u107 Z2234 107),Z3392,(R Z5472 u22 22)⟩,⟨(R u90 Z1281 90),Z2479,Z3760,Z6338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6422,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1385,(R u113 Z2521 113),Z3868⟩,⟨⟨Z459,Z6871,Z459,Z459⟩,(R Z1622 u87 87),(R u120 Z2816 120),Z4692⟩,⟨⟨Z883,(R Z7602 u94 94),Z883,Z883⟩,Z2022,(R (R Z3101 u92 92) u128 128),(R (R Z5156 u14 14) u78 78)⟩,⟨Z1122,(R u107 Z2271 107),Z3496,Z5986⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6552 u92 92),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1432,(R u113 Z2555 113),(R (R Z4142 u14 14) u78 78)⟩,⟨⟨Z579,(R Z7142 u94 94),Z579,Z579⟩,(R u113 (R u65 Z1714 65) 113),(R (R u120 Z2888 120) u128 128),(R Z4961 u22 22)⟩,⟨⟨(R Z983 u87 87),(R Z7771 u94 94),(R Z983 u87 87),(R Z983 u87 87)⟩,(R u120 Z2083 120),(R (R u126 (R Z3206 u94 94) 126) u128 128),(R Z5211 u22 22)⟩,⟨(R u23 Z1156 23),(R u109 Z2314 109),Z3598,Z6118⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z6739 u94 94),(R Z188 u72 72),(R Z188 u72 72)⟩,(R Z1514 u94 94),Z2626,Z4208⟩,⟨⟨(R u109 Z663 109),Z7412,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1837,(R u126 (R u90 Z2979 90) 126),(R (R Z5078 u14 14) u78 78)⟩,⟨Z1000,(R u43 Z2214 43),(R u64 Z3274 64),Z5411⟩,⟨(R u23 (R u8 Z1209 8) 23),(R u126 (R u109 Z2358 109) 126),Z3684,(R (R Z6260 u16 16) u94 94)⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u87 87),Z6823,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,Z1588,(R u113 Z2708 113),(R Z4366 u22 22)⟩,⟨⟨Z809,Z7517,Z809,Z809⟩,Z1888,(R u107 Z3033 107),(R (R Z5127 u14 14) u78 78)⟩,⟨Z1027,(R u107 Z2238 107),Z3412,(R Z5480 u22 22)⟩,⟨(R u90 Z1341 90),(R Z2486 u128 128),Z3793,(R Z6362 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6434,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1407 u92 92),(R u49 Z2526 49),Z3885⟩,⟨⟨(R u90 Z505 90),(R Z7086 u94 94),(R u90 Z505 90),(R u90 Z505 90)⟩,Z1626,(R Z2839 u87 87),(R (R Z4905 u14 14) u78 78)⟩,⟨⟨(R (R (R Z908 u2 2) u22 22) u26 26),(R Z7654 u94 94),(R (R (R Z908 u2 2) u22 22) u26 26),(R (R (R Z908 u2 2) u22 22) u26 26)⟩,Z2048,Z3105,(R (R Z5164 u14 14) u78 78)⟩,⟨(R (R Z1142 u70 70) u94 94),(R u107 Z2275 107),Z3517,Z5998⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6562 u92 92),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1439 u26 26),Z2575,(R (R Z4152 u14 14) u78 78)⟩,⟨⟨(R Z591 u16 16),(R (R Z7323 u16 16) u94 94),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u38 Z1742 38),Z2893,Z5044⟩,⟨⟨(R Z988 u87 87),(R Z7782 u94 94),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u109 (R u107 Z2129 107) 109),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z5221 u22 22)⟩,⟨(R u23 Z1160 23),(R u109 Z2320 109),Z3604,(R Z6134 u94 94)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z6770 u16 16) u94 94),(R Z193 u72 72),(R Z193 u72 72)⟩,(R (R (R Z1540 u14 14) u22 22) u26 26),Z2652,Z4252⟩,⟨⟨(R Z746 u16 16),(R (R Z7444 u92 92) u94 94),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1862,Z2986,(R (R Z5083 u14 14) u78 78)⟩,⟨Z1004,(R u43 Z2225 43),Z3318,(R Z5448 u22 22)⟩,⟨(R u120 Z1242 120),(R u45 (R u43 Z2394 43) 45),Z3712,Z6300⟩⟩,⟨⟨⟨(R u8 (R u6 Z356 6) 8),(R Z6846 u92 92),(R u8 (R u6 Z356 6) 8),(R u8 (R u6 Z356 6) 8)⟩,Z1599,(R u113 Z2726 113),Z4496⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z7527 u92 92),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,(R u109 Z1930 109),(R u107 Z3042 107),(R (R Z5135 u14 14) u78 78)⟩,⟨(R Z1039 u92 92),(R u43 Z2243 43),Z3434,(R Z5494 u22 22)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R u49 Z2496 49),Z3813,Z6374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6498 u94 94),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1411 u92 92),(R u49 Z2531 49),Z4076⟩,⟨⟨(R u43 Z522 43),(R Z7109 u94 94),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1636,(R u120 Z2872 120),(R (R Z4912 u14 14) u78 78)⟩,⟨⟨(R u90 Z926 90),(R Z7689 u92 92),(R u90 Z926 90),(R u90 Z926 90)⟩,(R u38 (R u8 Z2053 8) 38),(R u126 (R u109 Z3139 109) 126),(R (R Z5177 u14 14) u78 78)⟩,⟨(R (R Z1147 u70 70) u94 94),(R u45 Z2299 45),Z3542,Z6010⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6588 u94 94),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1471,(R u113 Z2603 113),(R (R Z4166 u14 14) u78 78)⟩,⟨⟨(R Z614 u92 92),(R (R Z7365 u16 16) u94 94),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1781,Z2946,(R (R Z5063 u14 14) u78 78)⟩,⟨⟨Z992,(R Z7791 u94 94),Z992,Z992⟩,Z2155,Z3237,Z5377⟩,⟨(R u23 Z1164 23),(R u109 Z2324 109),Z3652,Z6158⟩⟩,⟨⟨⟨Z300,Z6787,Z300,Z300⟩,Z1572,(R u120 Z2667 120),(R Z4322 u22 22)⟩,⟨⟨Z750,(R Z7457 u94 94),Z750,Z750⟩,Z1876,(R u126 (R u90 Z2990 90) 126),(R (R (R Z5091 u14 14) u22 22) u78 78)⟩,⟨Z1008,(R u107 Z2229 107),Z3328,(R Z5454 u22 22)⟩,⟨(R Z1275 u26 26),(R u109 (R u107 Z2420 107) 109),Z3735,Z6318⟩⟩,⟨⟨⟨(R u8 (R u6 Z365 6) 8),(R Z6851 u94 94),(R u8 (R u6 Z365 6) 8),(R u8 (R u6 Z365 6) 8)⟩,Z1605,(R u126 (R u120 Z2762 120) 126),Z4532⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7535 u94 94),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u38 (R u6 Z1961 6) 38),Z3052,(R (R Z5143 u14 14) u78 78)⟩,⟨(R (R Z1067 u5 5) u22 22),(R u43 Z2247 43),Z3463,Z5769⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R u113 Z2509 113),Z3842,Z6390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6412 u92 92),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1371,(R u113 Z2516 113),Z3859⟩,⟨⟨(R u1 Z414 1),Z6866,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1617,Z2787,Z4600⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7589 u92 92),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2018,Z3076,(R (R Z5151 u14 14) u78 78)⟩,⟨(R Z1091 u87 87),(R u43 Z2252 43),Z3489,Z5974⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6542 u92 92),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1422,(R u113 Z2552 113),(R (R Z4126 u14 14) u78 78)⟩,⟨⟨(R u107 Z556 107),(R Z7139 u94 94),(R u107 Z556 107),(R u107 Z556 107)⟩,(R (R (R Z1674 u92 92) u94 94) u128 128),(R u120 Z2882 120),Z4946⟩,⟨⟨Z960,(R (R Z7738 u92 92) u94 94),Z960,Z960⟩,(R u38 (R u8 Z2064 8) 38),(R u109 Z3150 109),(R (R Z5186 u14 14) u78 78)⟩,⟨(R u23 Z1153 23),(R u45 Z2311 45),Z3575,Z6110⟩⟩,⟨⟨⟨(R Z165 u2 2),Z6666,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1506,(R u113 Z2614 113),(R (R Z4180 u14 14) u78 78)⟩,⟨⟨(R u109 Z657 109),(R Z7401 u92 92),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u107 Z1818 107),(R u126 Z2973 126),(R (R (R Z5073 u14 14) u22 22) u78 78)⟩,⟨Z997,Z2204,Z3263,Z5402⟩,⟨(R u23 Z1169 23),(R u45 (R u38 Z2331 38) 45),Z3680,(R Z6242 u16 16)⟩⟩,⟨⟨⟨(R (R Z347 u72 72) u87 87),(R Z6819 u92 92),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,(R u23 Z1583 23),(R u49 Z2682 49),(R Z4336 u22 22)⟩,⟨⟨Z774,(R Z7503 u94 94),Z774,Z774⟩,Z1885,(R u43 Z3018 43),(R (R (R Z5097 u14 14) u22 22) u78 78)⟩,⟨Z1021,(R u107 Z2235 107),Z3394,(R Z5474 u22 22)⟩,⟨(R u90 Z1284 90),(R Z2482 u128 128),Z3761,Z6340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6426,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1397,Z2522,Z3875⟩,⟨⟨(R (R (R Z480 u2 2) u14 14) u26 26),Z6872,(R (R (R Z480 u2 2) u14 14) u26 26),(R (R (R Z480 u2 2) u14 14) u26 26)⟩,(R Z1623 u87 87),(R u120 Z2818 120),Z4708⟩,⟨⟨(R (R (R Z904 u2 2) u22 22) u26 26),(R (R Z7643 u92 92) u94 94),(R (R (R Z904 u2 2) u22 22) u26 26),(R (R (R Z904 u2 2) u22 22) u26 26)⟩,Z2032,(R Z3102 u92 92),(R (R Z5159 u14 14) u78 78)⟩,⟨Z1125,(R u107 Z2272 107),Z3498,(R Z5990 u92 92)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6554 u92 92),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1433,(R u113 Z2556 113),(R (R Z4144 u14 14) u78 78)⟩,⟨⟨(R Z586 u16 16),Z7152,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u113 (R u65 Z1720 65) 113),(R u120 Z2889 120),(R Z4963 u22 22)⟩,⟨⟨(R Z984 u87 87),(R Z7773 u94 94),(R Z984 u87 87),(R Z984 u87 87)⟩,(R u120 Z2092 120),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R Z5212 u22 22)⟩,⟨(R u23 Z1157 23),(R u109 Z2315 109),Z3599,Z6120⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6742,(R Z189 u72 72),(R Z189 u72 72)⟩,(R Z1515 u94 94),Z2628,Z4212⟩,⟨⟨(R u109 Z664 109),(R Z7424 u92 92),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1853,(R u126 Z2983 126),(R (R Z5079 u14 14) u78 78)⟩,⟨Z1001,(R u43 Z2216 43),(R u64 Z3283 64),Z5416⟩,⟨(R u8 Z1218 8),(R u126 (R u109 Z2361 109) 126),Z3686,Z6294⟩⟩,⟨⟨⟨(R (R Z351 u72 72) u87 87),Z6833,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,(R u23 Z1589 23),(R u113 Z2714 113),(R Z4368 u22 22)⟩,⟨⟨Z810,(R (R Z7522 u92 92) u94 94),Z810,Z810⟩,Z1889,(R u107 Z3035 107),(R (R Z5128 u14 14) u78 78)⟩,⟨Z1028,(R u107 Z2239 107),Z3415,(R Z5488 u22 22)⟩,⟨(R u90 Z1342 90),(R u49 Z2490 49),Z3794,(R Z6364 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6438,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1408 u92 92),(R u49 Z2527 49),Z3892⟩,⟨⟨(R Z507 u78 78),Z7087,(R Z507 u78 78),(R Z507 u78 78)⟩,(R u64 Z1629 64),(R u120 Z2867 120),(R (R (R Z4906 u14 14) u22 22) u78 78)⟩,⟨⟨(R u90 Z920 90),(R Z7655 u94 94),(R u90 Z920 90),(R u90 Z920 90)⟩,Z2049,(R u45 Z3121 45),(R (R Z5172 u14 14) u78 78)⟩,⟨(R Z1143 u94 94),(R u107 Z2276 107),Z3521,Z6002⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6570 u94 94),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1466,(R u49 Z2576 49),(R (R Z4154 u14 14) u78 78)⟩,⟨⟨Z596,(R (R Z7333 u16 16) u92 92),Z596,Z596⟩,(R Z1755 u2 2),(R u49 Z2902 49),Z5048⟩,⟨⟨Z989,(R Z7783 u94 94),Z989,Z989⟩,(R u109 (R u107 Z2139 107) 109),Z3211,(R Z5316 u22 22)⟩,⟨(R u23 Z1161 23),(R u109 Z2321 109),Z3613,Z6138⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6772 u16 16),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R Z1541 u22 22) u26 26) u62 62),(R u120 Z2659 120),Z4266⟩,⟨⟨(R Z747 u16 16),(R Z7448 u92 92),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1870,(R u90 Z2987 90),(R (R Z5085 u14 14) u78 78)⟩,⟨Z1005,(R u107 Z2226 107),Z3319,(R Z5449 u22 22)⟩,⟨(R u120 Z1245 120),(R u45 (R u43 Z2395 43) 45),Z3719,(R Z6310 u92 92)⟩⟩,⟨⟨⟨(R u8 (R u6 Z357 6) 8),(R Z6848 u94 94),(R u8 (R u6 Z357 6) 8),(R u8 (R u6 Z357 6) 8)⟩,Z1601,Z2731,Z4512⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z7531 u94 94),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,(R u38 (R u6 Z1950 6) 38),(R u107 Z3044 107),(R (R Z5137 u14 14) u78 78)⟩,⟨(R Z1040 u92 92),(R u43 Z2244 43),Z3436,(R Z5496 u22 22)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R u49 Z2502 49),Z3817,Z6382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z6510,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1418,(R u49 Z2532 49),Z4100⟩,⟨⟨(R u43 Z531 43),Z7120,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u64 Z1638 64),(R u120 Z2873 120),(R (R Z4915 u14 14) u78 78)⟩,⟨⟨(R u90 Z927 90),Z7707,(R u90 Z927 90),(R u90 Z927 90)⟩,(R u8 Z2056 8),(R u126 (R u109 Z3141 109) 126),(R (R Z5178 u14 14) u78 78)⟩,⟨(R u23 Z1149 23),(R u45 Z2301 45),Z3553,Z6014⟩⟩,⟨⟨⟨Z141,(R Z6590 u94 94),Z141,Z141⟩,Z1472,(R u113 Z2604 113),(R (R Z4168 u14 14) u78 78)⟩,⟨⟨(R Z615 u92 92),(R (R Z7366 u16 16) u94 94),(R Z615 u92 92),(R Z615 u92 92)⟩,(R Z1782 u102 102),(R (R Z2968 u26 26) u62 62),(R (R Z5067 u14 14) u78 78)⟩,⟨Z993,Z2175,(R Z3258 u128 128),Z5379⟩,⟨(R u23 Z1165 23),(R u109 Z2325 109),Z3654,Z6182⟩⟩,⟨⟨⟨(R u23 (R u8 Z308 8) 23),(R Z6797 u94 94),(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,Z1575,(R u120 Z2671 120),(R Z4324 u22 22)⟩,⟨⟨Z758,Z7468,Z758,Z758⟩,Z1879,(R u126 (R u90 Z2991 90) 126),(R (R (R Z5092 u14 14) u22 22) u78 78)⟩,⟨Z1009,(R u107 Z2230 107),Z3337,(R Z5458 u22 22)⟩,⟨(R Z1276 u26 26),(R u109 (R u107 Z2421 107) 109),Z3756,Z6320⟩⟩,⟨⟨⟨(R u8 (R u6 Z366 6) 8),(R Z6852 u94 94),(R u8 (R u6 Z366 6) 8),(R u8 (R u6 Z366 6) 8)⟩,Z1608,(R u126 Z2769 126),Z4568⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7536 u94 94),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u38 (R u6 Z1962 6) 38),(R u64 Z3063 64),(R (R Z5145 u14 14) u78 78)⟩,⟨Z1076,(R u43 Z2248 43),Z3464,Z5771⟩,⟨Z1360,(R u113 Z2511 113),Z3843,Z6392⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14871 ok14871)
