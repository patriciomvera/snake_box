import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s30614 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 57349) (lf 57349)) (node (lf 102815948431499) (lf 1116987273641295896) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485877768) (lf 116561118134336) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487591464) (lf 1062957271447273484) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 110512261111941) (lf 3309933) (lf 110512261111941) (lf 110512261111941)) (node (lf 133602945163411) (lf 6715371534432717832222) (lf 133602945163411) (lf 133602945163411)) (node (lf 62127843434569) (lf 7822347334334842257472) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 792724804888477732) (lf 1957999) (lf 1957999))) (node (node (lf 2080579607) (lf 11275624488) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124558541550600218) (lf 7527046293573482151976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023647) (lf 129756533489772) (lf 2023647) (lf 2023647)) (node (lf 136905641205973) (lf 936852088397889596) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10773348923200854310916) (lf 900827140072210486) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187619047702584) (lf 1008900882853265452) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 8707709954294892953608) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162371))) (node (node (node (lf 1335435) (lf 3227973) (lf 1335435) (lf 1335435)) (node (lf 59927477723173) (lf 13690830872) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443769480) (lf 136353133035596) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835670185) (lf 8707601871202370748430) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5167489035) (lf 3375481) (lf 5167489035) (lf 5167489035)) (node (lf 105015777091763) (lf 918821190502826014) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858317001) (lf 8855446073854818779212) (lf 114912858317001) (lf 114912858317001)) (node (lf 131407344877774) (lf 8707709969688055742500) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10330573028832560988180) (lf 548910) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9224227824150619963546) (lf 123156577386536) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101272277) (lf 855758700151930888) (lf 15101272277) (lf 15101272277)) (node (lf 16577880247) (lf 1071986465498316908) (lf 16577880247) (lf 16577880247))) (node (node (lf 127005875314855) (lf 1116999922857476160) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953526449) (lf 1008906378532012078) (lf 12953526449) (lf 12953526449)) (node (lf 1876069) (lf 765690004797243404) (lf 1876069) (lf 1876069)) (lf 3244301))) (node (node (node (lf 10000343173) (lf 3490127) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877965025444) (lf 954865381221548056) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100344827885064449117683724) (lf 16644014200) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846282987) (lf 828759097989333006) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124955783) (lf 3408255) (lf 113810124955783) (lf 113810124955783)) (node (lf 7010591510958326464662) (lf 10604216350) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728707) (lf 116009885581324) (lf 1728707) (lf 1728707)) (node (lf 16175194289) (lf 8707800042780114944038) (lf 16175194289) (lf 16175194289))) (node (node (lf 12550627475) (lf 13087752250) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244535) (lf 1008898683830009896) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056415) (lf 8781289765007005958152) (lf 2056415) (lf 2056415)) (node (lf 16712016057) (lf 8707800054874742849596) (lf 16712016057) (lf 16712016057))) (node (node (lf 57727112224777) (lf 1080987068958376032) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943859833552900) (lf 1117002666804314158) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 828753594659684364) (lf 15906676933) (lf 15906676933)) (lf 3490073))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 132504104607917) (lf 1008918473160097816) (lf 132504104607917) (lf 132504104607917)) (node (lf 131405666967695) (lf 864793391358541882) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016824881924623630630956) (lf 8781496933888400261134) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3422724115) (lf 13087244312) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184567) (lf 7600923336363444011038) (lf 136902151184567) (lf 136902151184567)) (node (lf 729159) (lf 122607359049770) (lf 729159) (lf 729159)) (node (lf 16846332147) (lf 8707709972986590625834) (lf 16846332147) (lf 16846332147))) (node (node (lf 1843359) (lf 15033172003) (lf 1843359) (lf 1843359)) (node (lf 34638307647519) (lf 131952938975276) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827023) (lf 828759097586679816) (lf 1827023) (lf 1827023)) (node (lf 14020088513050138345532) (lf 9003083094431732973676) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 101716705222793) (lf 1008893184392282136) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503794375) (lf 123157516910646) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 107763951239180) (lf 16040911047) (lf 16040911047)) (lf 3326247)))) (node (node (node (node (lf 155659) (lf 3244349) (lf 155659) (lf 155659)) (node (lf 1053944578930204834) (lf 105557411610648) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 110514274869385) (lf 12885917760) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 1098992666072973324) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 109962438189190) (lf 3408241) (lf 109962438189190) (lf 109962438189190)) (node (lf 1089971177395601554) (lf 94568603549726) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7583965263) (lf 954868682440998976) (lf 7583965263) (lf 7583965263)) (node (lf 7584210991) (lf 6936741473815424745508) (lf 7584210991) (lf 7584210991))) (node (node (lf 3691241495) (lf 11543273516) (lf 3691241495) (lf 3691241495)) (node (lf 103916399648939) (lf 864783491727212584) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798002143725928598) (lf 1062972120223285308) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1117027414004498644) (lf 1098981674983522364) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1026915284316102818) (lf 100066497888310) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691421873) (lf 12885426222) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876163) (lf 8707718961494147710984) (lf 1876163) (lf 1876163)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511147) (lf 16107044888) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893214411) (lf 131955220676686) (lf 13893214411) (lf 13893214411)) (node (lf 9150634525732254580904) (lf 6789149494732342476814) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9887797121270128132100) (lf 3473785) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015777091751) (lf 1116979577059917854) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178595529) (lf 8855446074954330406990) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913489) (lf 6936741474914936373286) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080595987) (lf 107215269134382) (lf 2080595987) (lf 2080595987)) (node (lf 35738222026797) (lf 7084369471799921393704) (lf 35738222026797) (lf 35738222026797)) (node (lf 16711950553) (lf 1071931485486940168) (lf 16711950553) (lf 16711950553)) (node (lf 66528306077753) (lf 8707718984583891894322) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1035920284480454790) (lf 1008916280780783688) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 565315) (lf 900822184887795758) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 936826793187459084) (lf 7047258149) (lf 7047258149)) (lf 3457297))) (node (node (node (lf 13221666949) (lf 3473749) (lf 13221666949) (lf 13221666949)) (node (lf 34637770743823) (lf 102262903357464) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306155323589) (lf 7822284278442500816950) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 936845489046421518) (lf 15772246187) (lf 15772246187))) (node (node (lf 113260302033034) (lf 3539327) (lf 113260302033034) (lf 113260302033034)) (node (lf 9076653869361651826838) (lf 7527091324072197799966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 129757338238988) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175177937) (lf 846773498377895978) (lf 16175177937) (lf 16175177937))) (node (node (lf 1548437) (lf 13087801408) (lf 1548437) (lf 1548437)) (node (lf 35738356211759) (lf 954857684640055340) (lf 35738356211759) (lf 35738356211759)) (node (lf 1728667) (lf 7674584199774221926408) (lf 1728667) (lf 1728667)) (node (lf 8389615675) (lf 8781713131959281877052) (lf 8389615675) (lf 8389615675))) (node (node (lf 92919941079177) (lf 131954482577520) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377215173) (lf 112158508154926) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 1098969576328445964) (lf 15369543845) (lf 15369543845)) (lf 3473695))) (node (node (node (lf 1122313) (lf 3228003) (lf 1122313) (lf 1122313)) (node (lf 131953275011240) (lf 1008919572671741976) (lf 131953275011240) (lf 131953275011240)) (node (lf 131405532684431) (lf 918836586887086138) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873069) (lf 7674728318260832927758) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013756563) (lf 10603487262) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 9150485867354883948574) (lf 136352328261814) (lf 136352328261814)) (node (lf 974919) (lf 950363986388828202) (lf 974919) (lf 974919)) (node (lf 16846315699) (lf 9002947950159027896362) (lf 16846315699) (lf 16846315699))) (node (node (lf 319523) (lf 16107044899) (lf 319523) (lf 319523)) (node (lf 106115691405495) (lf 7084387488397454164012) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401323098192) (lf 936845488643768328) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 210014909087806)) (node (node (lf 6789194545579406164104) (lf 92362064068632) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15503777927) (lf 105565599039546) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 130853695766540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 123151745138712) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 123158724870216) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789388489) (lf 1071986461069115404) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885787659) (lf 3506545) (lf 2885787659) (lf 2885787659)) (node (lf 34638441930803) (lf 8264916051025648255006) (lf 34638441930803) (lf 34638441930803)) (node (lf 62128917192781) (lf 918844283468480584) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449731119) (lf 846773497975242788) (lf 7449731119) (lf 7449731119))) (node (node (lf 12282224791) (lf 918828887084204067) (lf 12282224791) (lf 12282224791)) (node (lf 138001528610995) (lf 1080956277062221864) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901717) (lf 1098994321514725456) (lf 8120901717) (lf 8120901717)) (node (lf 991351) (lf 936856486444400708) (lf 991351) (lf 991351))) (node (node (lf 1368103) (lf 918841538850160698) (lf 1368103) (lf 1368103)) (node (lf 12953575601) (lf 14227767342) (lf 12953575601) (lf 12953575601)) (node (lf 1892547) (lf 9002893888271801679880) (lf 1892547) (lf 1892547)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 3391821) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577765) (lf 918834384642424856) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893197963) (lf 131955623329876) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 8781397854696597929998) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080497671) (lf 3219847) (lf 2080497671) (lf 2080497671)) (node (lf 135802102669479) (lf 105563719991326) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353741) (lf 1117009264142909524) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792662138960) (lf 6936804525309719674918) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3959644171) (lf 136352529055790) (lf 3959644171) (lf 3959644171)) (node (lf 1423172670715281452) (lf 7527136365566029725736) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 761883) (lf 6272532570977943535624) (lf 761883) (lf 761883)) (node (lf 13872496542763149099064) (lf 8560145035292481929272) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 31338833174565) (lf 1080976073842098252) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 1116994970222805038) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 96766955520012) (lf 7852564549) (lf 7852564549)) (lf 3195157))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585063) (lf 954868679756480536) (lf 61027123585063) (lf 61027123585063)) (node (lf 129756131049668) (lf 918834387863830582) (lf 129756131049668) (lf 129756131049668)) (node (lf 68726792478765) (lf 8781451897892126474254) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5435940877) (lf 1335320) (lf 5435940877) (lf 5435940877)) (node (lf 35737953558553) (lf 819742001921966110) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311307415701) (lf 950352989795991572) (lf 119311307415701) (lf 119311307415701)) (node (lf 132506789224625) (lf 1044931881982558250) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1288046537603203086) (lf 13423370312) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 4362592303) (lf 100067101294636) (lf 4362592303) (lf 4362592303)) (node (lf 1126021966727823514) (lf 7674593206973476683784) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 16846250171) (lf 8560226103384309628990) (lf 16846250171) (lf 16846250171))) (node (node (lf 128104984289447) (lf 10603446296) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670172896167502018) (lf 1117015860944044078) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274567) (lf 936842186350477324) (lf 7047274567) (lf 7047274567)) (lf 3195173))) (node (node (node (lf 1677795333) (lf 3211625) (lf 1677795333) (lf 1677795333)) (node (lf 1466419) (lf 1117009263874179096) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 8855392020763685584954) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057627309) (lf 9002947934765865107470) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46730922074117) (lf 900827138461597726) (lf 46730922074117) (lf 46730922074117)) (node (lf 1531963) (lf 918821193724297246) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 1062965521945559082) (lf 1777875) (lf 1777875)) (node (lf 68727329415253) (lf 846777896827060280) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1368227) (lf 16643981347) (lf 1368227) (lf 1368227)) (node (lf 105565935583414) (lf 8265042159511796252716) (lf 105565935583414) (lf 105565935583414)) (node (lf 1843417) (lf 7674647250169005228040) (lf 1843417) (lf 1843417)) (lf 16712081601)) (node (node (lf 8560118009301034107016) (lf 900812289282998296) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729796874309) (lf 116560715481146) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 1044936275599491084) (lf 66528037642313) (lf 66528037642313)) (lf 3162419)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 33538124898317) (lf 12214255640) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262142083443769540) (lf 113263388508236) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474212521) (lf 792723703900438542) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624270987) (lf 3195253) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508519) (lf 819741997224280094) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510223433) (lf 1117002667073142856) (lf 6510223433) (lf 6510223433)) (node (lf 131957436268774) (lf 1062946280089419812) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 31337759301641) (lf 1116999921515298860) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001260109995) (lf 105564391079976) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288921) (lf 765686706262343688) (lf 6510288921) (lf 6510288921)) (node (lf 974903) (lf 1071971072335528016) (lf 974903) (lf 974903))) (node (node (lf 88859811084653856798556166) (lf 918841539252813888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559225) (lf 1015854) (lf 12953559225) (lf 12953559225)) (node (lf 1925283) (lf 9002947931467330224136) (lf 1925283) (lf 1925283)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 3539277) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486564) (lf 864793387331960856) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551710789) (lf 136354475212896) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 7674611224670521081870) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301985295) (lf 3473789) (lf 5301985295) (lf 5301985295)) (node (lf 100617327796375) (lf 116558836432926) (lf 100617327796375) (lf 100617327796375)) (node (lf 1080987069898653896) (lf 936823494854443016) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107185) (lf 8707709970787567370278) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1532059) (lf 13087719478) (lf 1532059) (lf 1532059)) (node (lf 12685107373) (lf 9150485872852442087464) (lf 12685107373) (lf 12685107373)) (node (lf 614427) (lf 7010402333927667777544) (lf 614427) (lf 614427)) (node (lf 16712114409) (lf 7674701321951836094524) (lf 16712114409) (lf 16712114409))) (node (node (lf 57728185999399) (lf 1008922877850550356) (lf 57728185999399) (lf 57728185999399)) (node (lf 55531042086981) (lf 927847081589604398) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443580645) (lf 936838887815544844) (lf 16443580645) (lf 16443580645)) (lf 3375385))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 1008916274136809496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322785372643846045710) (lf 1116992771468492854) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 62129722466349) (lf 7010609502809062080526) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 149538950201356) (lf 109964249595928) (lf 149538950201356) (lf 149538950201356)) (node (lf 66524816023593) (lf 9150422816960100646942) (lf 66524816023593) (lf 66524816023593)) (node (lf 972894631594852500) (lf 1004406082002976804) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8255348851) (lf 8707664936990316838954) (lf 8255348851) (lf 8255348851))) (node (node (lf 10671579279) (lf 13691805772) (lf 10671579279) (lf 10671579279)) (node (lf 4228341815) (lf 112161729380396) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 7231889363602151653384) (lf 6241820749) (lf 6241820749)) (node (lf 68727329366077) (lf 9003083072441500418116) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 128104984289445) (lf 900806791724777496) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412670172895966150788) (lf 109963377180726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 1098971775351734284) (lf 16577798375) (lf 16577798375)) (lf 3326245))) (node (node (node (lf 4899282953) (lf 3342697) (lf 4899282953) (lf 4899282953)) (node (lf 11289920813158002606098) (lf 123153624596504) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53331750412365) (lf 7600977398250670227520) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855504637150434525356) (lf 792727002838024212) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295408787) (lf 1080971123556745246) (lf 14295408787) (lf 14295408787)) (node (lf 33539064487979) (lf 1008893186271871006) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777815) (lf 122608164405308) (lf 1777815) (lf 1777815)) (node (lf 13724918087124272316500) (lf 1062950678941237304) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10773096719422698307588) (lf 1335420) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 105015844192414) (lf 8265096202707324796972) (lf 105015844192414) (lf 105015844192414)) (node (lf 942181) (lf 8707691939896383438856) (lf 942181) (lf 942181)) (lf 16644833472)) (node (node (lf 90068884532267570048622626) (lf 11543085080) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729796874249) (lf 12483264570) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487820872) (lf 936853181466918924) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3359031))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 90117) (lf 90117)) (node (lf 129205167038635) (lf 376856) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485861384) (lf 123158187999296) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205353373736) (lf 1044949469739221004) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 92368171745412) (lf 3342701) (lf 92368171745412) (lf 92368171745412)) (node (lf 133603213598867) (lf 7379454321087469649950) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436465225) (lf 8855365002464456196160) (lf 5436465225) (lf 5436465225)) (node (lf 7584211051) (lf 6936723459416915230756) (lf 7584211051) (lf 7584211051))) (node (node (lf 3691192343) (lf 864783491928686632) (lf 3691192343) (lf 3691192343)) (node (lf 105016045559987) (lf 11274666024) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023623) (lf 130856850423918) (lf 2023623) (lf 2023623)) (node (lf 1117027414004498644) (lf 1044938479454978108) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 95119098552453) (lf 918841538581725238) (lf 95119098552453) (lf 95119098552453)) (node (lf 175926223028284) (lf 1116987273910353964) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892581) (lf 7231979435594699227144) (lf 1892581) (lf 1892581)) (lf 3187075))) (node (node (node (lf 1597579) (lf 3260741) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 13825064984) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 13691224140) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063176) (lf 8781388847497343172622) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3020005381) (lf 3408249) (lf 3020005381) (lf 3020005381)) (node (lf 101717107957927) (lf 927828389891784734) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573325) (lf 1008918475039309900) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974385) (lf 7674701308757696561188) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028832560988168) (lf 1597486) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9224218816401005428890) (lf 131952670539816) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368585) (lf 936823494652559368) (lf 14564368585) (lf 14564368585)) (node (lf 16577781943) (lf 1099008063262589036) (lf 16577781943) (lf 16577781943))) (node (node (lf 127005875298439) (lf 107215269625920) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953526449) (lf 1116992771199516718) (lf 12953526449) (lf 12953526449)) (node (lf 7315726437) (lf 96766552817676) (lf 7315726437) (lf 7315726437)) (lf 3293453))) (node (node (node (lf 11074084997) (lf 3211601) (lf 11074084997) (lf 11074084997)) (node (lf 34637770743847) (lf 1008908577555300376) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114947084) (lf 7084387493895012302902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 846773496498847758) (lf 16040943819) (lf 16040943819))) (node (node (lf 86871016292486) (lf 3441023) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653869361651925158) (lf 6863008537417445982238) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990867) (lf 14161412108) (lf 1990867) (lf 1990867)) (node (lf 132507191877809) (lf 9003074048749571244070) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12550627467) (lf 12885426211) (lf 12550627467) (lf 12550627467)) (node (lf 35738356244527) (lf 11543101484) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826971) (lf 7674512142180183867400) (lf 1826971) (lf 1826971)) (node (lf 9187586568371679461560) (lf 8781587031169715273788) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 57728185999369) (lf 1117015865977405536) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747322053) (lf 109959484866606) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 936839987327189004) (lf 15906676901) (lf 15906676901)) (lf 3359007))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (node (lf 132504104607913) (lf 1080976068271767576) (lf 132504104607913) (lf 132504104607913)) (node (lf 131405532717255) (lf 8855337977568157040698) (lf 131405532717255) (lf 131405532717255)) (node (lf 110016382146554406048989228) (lf 7674701296663068655630) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10134659219) (lf 774706000279396382) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297257) (lf 7822284265248361283614) (lf 136901614297257) (lf 136901614297257)) (node (lf 974937) (lf 950357389318963242) (lf 974937) (lf 974937)) (node (lf 16443662515) (lf 7674701312056231444522) (lf 16443662515) (lf 16443662515))) (node (node (lf 1843393) (lf 15033720928) (lf 1843393) (lf 1843393)) (node (lf 4228309039) (lf 136350985551916) (lf 4228309039) (lf 4228309039)) (node (lf 1826975) (lf 846773496096194568) (lf 1826975) (lf 1826975)) (lf 14020088509751603462204)) (node (node (lf 128105521225897) (lf 1080950779503951896) (lf 128105521225897) (lf 128105521225897)) (node (lf 13490512007) (lf 131953610063926) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 114361021104140) (lf 16040911015) (lf 16040911015)) (lf 3162411)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277117) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053936882281627786) (lf 109955994992664) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595147913) (lf 112163608428616) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915945) (lf 1062977062656868364) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 109962438189188) (lf 3441009) (lf 109962438189188) (lf 109962438189188)) (node (lf 1089973376418857106) (lf 6862963501421172195358) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53331750395977) (lf 1080969472007602240) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856700463) (lf 8707628904894762926116) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10671546515) (lf 13087637548) (lf 10671546515) (lf 10671546515)) (node (lf 138001394393267) (lf 900812289283047464) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777753) (lf 950373883335802942) (lf 1777753) (lf 1777753)) (node (lf 134706416615636) (lf 936853187909517374) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 8412490009117514285188) (lf 107214598537270) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575613) (lf 13422362670) (lf 12953575613) (lf 12953575613)) (node (lf 1876131) (lf 8781505937789120135176) (lf 1876131) (lf 1876131)) (lf 3260675))) (node (node (node (lf 1089541) (lf 3457353) (lf 1089541) (lf 1089541)) (node (lf 130304007577771) (lf 16643981336) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772262603) (lf 136353267253326) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579047833768) (lf 6936723447322287325198) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1171471) (lf 3506553) (lf 1171471) (lf 1171471)) (node (lf 105015777091735) (lf 86869740470302) (lf 105015777091735) (lf 105015777091735)) (node (lf 132506252353743) (lf 1080977168588996686) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695761) (lf 828759099599945766) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080595979) (lf 112163272884270) (lf 2080595979) (lf 2080595979)) (node (lf 68723839311931) (lf 9150404808059149271080) (lf 68723839311931) (lf 68723839311931)) (node (lf 16711885001) (lf 1098953083653816328) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164312) (lf 7010609525898806263864) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8486322021408760414342) (lf 1117002671837872200) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 614467) (lf 927843783054671918) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1044913185854963724) (lf 7852630117) (lf 7852630117)) (lf 3490065))) (node (node (node (lf 13221798021) (lf 3490133) (lf 13221798021) (lf 13221798021)) (node (lf 61027123585067) (lf 900825483422728216) (lf 61027123585067) (lf 61027123585067)) (node (lf 1062963875027697860) (lf 9150449851752004452406) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9224444023324234301610) (lf 1044931880103510030) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113260302033030) (lf 107212987154456) (lf 113260302033030) (lf 113260302033030)) (node (lf 9076653868811560468630) (lf 7600878300367170224158) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632900) (lf 950352989393338382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175177905) (lf 855780697632653354) (lf 16175177905) (lf 16175177905))) (node (node (lf 12617728148) (lf 13422362659) (lf 12617728148) (lf 12617728148)) (node (lf 35738356211743) (lf 1008900880973807660) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056395) (lf 8560027915313891016712) (lf 2056395) (lf 2056395)) (node (lf 1007731) (lf 9003074060844199149628) (lf 1007731) (lf 1007731))) (node (node (lf 128104447402149) (lf 756691601501437976) (lf 128104447402149) (lf 128104447402149)) (node (lf 125907571875973) (lf 1008919572671741998) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041038983332) (lf 96768432095244) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490079))) (node (node (node (lf 1677795335) (lf 3309923) (lf 1677795335) (lf 1677795335)) (node (lf 131954281685164) (lf 1117005965339246616) (lf 131954281685164) (lf 131954281685164)) (node (lf 8781650092566125297862) (lf 8855364999165921312826) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307900154029) (lf 8560226076996030562318) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7748434236364146507923) (lf 10940039198) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858475176) (lf 900806795214782494) (lf 136351858475176) (lf 136351858475176)) (node (lf 581655) (lf 950367284923760682) (lf 581655) (lf 581655)) (node (lf 9224480056519836713138) (lf 9003074050948594499626) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 352291) (lf 16107462768) (lf 352291) (lf 352291)) (node (lf 106115691405471) (lf 7527136367765052981292) (lf 106115691405471) (lf 106115691405471)) (node (lf 193520556802136) (lf 1044931879700856840) (lf 193520556802136) (lf 193520556802136)) (lf 210014640652350)) (node (node (lf 8560118009301034123428) (lf 11274616856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486430125394151096454) (lf 109963645616186) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 134152230699020) (lf 1908841) (lf 1908841)) (lf 3326251)))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 33538124898341) (lf 131948911902744) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595131529) (lf 131954818023496) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388457) (lf 1099008059235991564) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2885804043) (lf 3391859) (lf 2885804043) (lf 2885804043)) (node (lf 31339772796967) (lf 9150359766565317345310) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510223437) (lf 9150512912042392404040) (lf 6510223437) (lf 6510223437)) (node (lf 132507192090831) (lf 855780697230000164) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12282159239) (lf 918828892922937388) (lf 12282159239) (lf 12282159239)) (node (lf 105015911211163) (lf 1116985074618056744) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385241) (lf 639585914816921608) (lf 5973385241) (lf 5973385241)) (node (lf 8121147447) (lf 1044942877501489220) (lf 8121147447) (lf 8121147447))) (node (node (lf 30239724216359) (lf 954870335869190202) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575601) (lf 15033172014) (lf 12953575601) (lf 12953575601)) (node (lf 1892515) (lf 8560226073697495678984) (lf 1892515) (lf 1892515)) (lf 3326211))) (node (node (node (lf 4630585349) (lf 3440973) (lf 4630585349) (lf 4630585349)) (node (lf 130304812916909) (lf 1008906378532012056) (lf 130304812916909) (lf 130304812916909)) (node (lf 15772246155) (lf 136353669906516) (lf 15772246155) (lf 15772246155)) (node (lf 7315742763) (lf 792727002435371022) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154239495) (lf 3375485) (lf 3154239495) (lf 3154239495)) (node (lf 105015642841255) (lf 109961766567966) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353737) (lf 1117015861212676192) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792527921232) (lf 7010591501604692099110) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1302683) (lf 10939760686) (lf 1302683) (lf 1302683)) (node (lf 1423205656064114732) (lf 9150449844055423057960) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 680011) (lf 792711608869699592) (lf 680011) (lf 680011)) (node (lf 16712130805) (lf 8560226100085774745656) (lf 16712130805) (lf 16712130805))) (node (node (lf 22542605918217) (lf 1117004870861127756) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 102262903357486) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 765702099425329164) (lf 7852564517) (lf 7852564517)) (lf 3227925))) (node (node (node (lf 2617368583) (lf 3391835) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 1116998268757737496) (lf 61026049777679) (lf 61026049777679)) (node (lf 129756332400836) (lf 927841587118587958) (lf 129756332400836) (lf 129756332400836)) (node (lf 62129722662989) (lf 7674674275065304383502) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5435940873) (lf 548888) (lf 5435940873) (lf 5435940873)) (node (lf 66524816023607) (lf 7084387480700872769566) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704738771093) (lf 950352990869733412) (lf 134704738771093) (lf 134704738771093)) (node (lf 16174948529) (lf 1062946280492073002) (lf 16174948529) (lf 16174948529))) (node (node (lf 1288063580369010710) (lf 13690830883) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4362592287) (lf 102266124582956) (lf 4362592287) (lf 4362592287)) (node (lf 6510321749) (lf 792727002032717832) (lf 6510321749) (lf 6510321749)) (node (lf 138004951548090) (lf 8707800055974254477374) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 128104447402121) (lf 819741997224149016) (lf 128104447402121) (lf 128104447402121)) (node (lf 7822338331541218279556) (lf 136347764326446) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 1044928579017981964) (lf 7047274535) (lf 7047274535)) (lf 3227941))) (node (node (node (lf 40133852209157) (lf 3228009) (lf 40133852209157) (lf 40133852209157)) (node (lf 63225878437907) (lf 116556554731544) (lf 63225878437907) (lf 63225878437907)) (node (lf 8781650092016033906830) (lf 1116994970491748410) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307497500845) (lf 8707908115977032499214) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1243006692703223812) (lf 918841536971112478) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638710399027) (lf 9150512888952648220702) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827033) (lf 1071972721200316458) (lf 1827033) (lf 1827033)) (node (lf 68727597867109) (lf 855785096081817656) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1400995) (lf 16644333688) (lf 1400995) (lf 1400995)) (node (lf 864796144299327646) (lf 7600977387255553949740) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843409) (lf 6936804508817045258248) (lf 1843409) (lf 1843409)) (lf 16175079617)) (node (node (lf 1400875) (lf 918826688060915736) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 123157785346106) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 855787287454646284) (lf 66528037642281) (lf 66528037642281)) (lf 3195187)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 59927477723179) (lf 12482723864) (lf 59927477723179) (lf 59927477723179)) (node (lf 7969930299079227113608) (lf 116561923440716) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803273) (lf 6936714440123032567822) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476885643) (lf 3228021) (lf 11476885643) (lf 11476885643)) (node (lf 34638307680295) (lf 837756396002197534) (lf 34638307680295) (lf 34638307680295)) (node (lf 7583965257) (lf 8265069198701746569292) (lf 7583965257) (lf 7583965257)) (node (lf 1080995317913796814) (lf 6936804524210208047140) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 31337759285257) (lf 107213927448620) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010609527555859234970) (lf 109962437656616) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8120901705) (lf 96766150148104) (lf 8120901705) (lf 8120901705)) (node (lf 16712130803) (lf 1098992670099800144) (lf 16712130803) (lf 16712130803))) (node (node (lf 88859811120682653817520134) (lf 954870336271843392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559217) (lf 837769590141796398) (lf 12953559217) (lf 12953559217)) (node (lf 1990851) (lf 9003074032256896827400) (lf 1990851) (lf 1990851)) (lf 3178761))) (node (node (node (lf 2483200005) (lf 3359055) (lf 2483200005) (lf 2483200005)) (node (lf 1062946280693907620) (lf 900822184887795736) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 59928820162629) (lf 15033401440) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 8560054940210190172174) (lf 16846266603) (lf 16846266603))) (node (node (lf 43433863667727) (lf 3506557) (lf 43433863667727) (lf 43433863667727)) (node (lf 135801968418983) (lf 123155906297886) (lf 135801968418983) (lf 135801968418983)) (node (lf 696403) (lf 950373879711924232) (lf 696403) (lf 696403)) (node (lf 16175194345) (lf 7674701309857208188966) (lf 16175194345) (lf 16175194345))) (node (node (lf 10671579283) (lf 12482723875) (lf 10671579283) (lf 10671579283)) (node (lf 12953559213) (lf 918826691282436136) (lf 12953559213) (lf 12953559213)) (node (lf 1007643) (lf 7674485120582419595272) (lf 1007643) (lf 1007643)) (node (lf 16712114361) (lf 8707718990081450033212) (lf 16712114361) (lf 16712114361))) (node (node (lf 57727112241161) (lf 1080980471888609364) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412128261) (lf 1080969471201902638) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241477) (lf 1062939679260966924) (lf 15638241477) (lf 15638241477)) (lf 3408153))) (node (node (node (lf 13355786375) (lf 3440993) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 1117002666804314136) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920481182758551566) (lf 7527136375461634375738) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 68726792429645) (lf 7674692289463813898254) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 149538950201352) (lf 112163272884248) (lf 149538950201352) (lf 149538950201352)) (node (lf 66524816023577) (lf 837756400431480862) (lf 66524816023577) (lf 66524816023577)) (node (lf 1098997070630109332) (lf 1062972118612672548) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7852679219) (lf 7674674290458467172394) (lf 7852679219) (lf 7852679219))) (node (node (lf 12819095695) (lf 13825761358) (lf 12819095695) (lf 12819095695)) (node (lf 34638576082975) (lf 113261241024556) (lf 34638576082975) (lf 34638576082975)) (node (lf 8389369941) (lf 7674611221371986198536) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675347548) (lf 8707908152260916215888) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101716168319113) (lf 918821190502694936) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 112162400469046) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 101166881374220) (lf 15638257863) (lf 15638257863)) (lf 3162407))) (node (node (node (lf 40134926082057) (lf 3178861) (lf 40134926082057) (lf 40134926082057)) (node (lf 11289920815357025861650) (lf 136347764326424) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62127843434573) (lf 8855355995265201438784) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080994218401956012) (lf 846773496901500948) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14295408773) (lf 1116999920575774750) (lf 14295408773) (lf 14295408773)) (node (lf 34638576115755) (lf 1116979577328959518) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728711) (lf 116011228856382) (lf 1728711) (lf 1728711)) (node (lf 13724936101522781798484) (lf 1071957878195994680) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10773348923201055662114) (lf 1597564) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1581121) (lf 9150539918246993887276) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 9002839845076273135624) (lf 876647) (lf 876647)) (lf 16107962560)) (node (node (lf 90068884478223274941366282) (lf 954857684640038936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527527676485877828) (lf 109964048269376) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820840) (lf 1044939574134423564) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3178809))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 90119) (lf 90119)) (node (lf 129205167022219) (lf 100059182383128) (lf 129205167022219) (lf 129205167022219)) (node (lf 114912455614661) (lf 131954281152576) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404873) (lf 1062963868517138444) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 109960357789828) (lf 3285391) (lf 109960357789828) (lf 109960357789828)) (node (lf 837769598262853778) (lf 7527028273677414498334) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62128917192783) (lf 9150512907644345892928) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211047) (lf 7674593222366639472676) (lf 7584211047) (lf 7584211047))) (node (node (lf 2080563219) (lf 11543085091) (lf 2080563219) (lf 2080563219)) (node (lf 105016045559979) (lf 819747494782418984) (lf 105016045559979) (lf 105016045559979)) (node (lf 1630359) (lf 950373883201585212) (lf 1630359) (lf 1630359)) (node (lf 136355885498596) (lf 1062952877964492860) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 125905692598437) (lf 1080963977066709046) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028280) (lf 12214255662) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925349) (lf 7674701293364533772296) (lf 1925349) (lf 1925349)) (lf 3219847))) (node (node (node (lf 1335443) (lf 3293509) (lf 1335443) (lf 1335443)) (node (lf 59927477723149) (lf 14227767320) (lf 59927477723149) (lf 59927477723149)) (node (lf 1663051) (lf 116562057658446) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 6272640660667535507470) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5167489029) (lf 3424633) (lf 5167489029) (lf 5167489029)) (node (lf 101717107957911) (lf 954849988058660894) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178595533) (lf 1080976069077368908) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946281) (lf 8560226089090658467876) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573028832560971784) (lf 107214597963822) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9224227823600260169882) (lf 136350717116456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711885013) (lf 1044909887320064008) (lf 16711885013) (lf 16711885013)) (node (lf 2039929) (lf 8707709977384637136946) (lf 2039929) (lf 2039929))) (node (node (lf 819747502366670982) (lf 918844288233209928) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1581241) (lf 100063880069166) (lf 1581241) (lf 1581241)) (node (lf 7852597349) (lf 846754799297871884) (lf 7852597349) (lf 7852597349)) (lf 3162383))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 1080966172666970136) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114897932) (lf 9150422830154240180278) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 855780695753605134) (lf 16040943787) (lf 16040943787))) (node (node (lf 927828394254614662) (lf 3473791) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9076653869361651925142) (lf 7084369466302363254814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728659) (lf 14966718476) (lf 1728659) (lf 1728659)) (node (lf 16175177961) (lf 801737502104109098) (lf 16175177961) (lf 16175177961))) (node (node (lf 1269909) (lf 12886237248) (lf 1269909) (lf 1269909)) (node (lf 35738356244511) (lf 864785690750468140) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728715) (lf 792723703497785352) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 8707908141265799938108) (lf 2056315) (lf 2056315))) (node (node (lf 97318121824421) (lf 123158389555296) (lf 97318121824421) (lf 97318121824421)) (node (lf 125907840344261) (lf 1008918473160097838) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 1044926379994693644) (lf 16443547845) (lf 16443547845)) (lf 3408159))) (node (node (node (lf 13356032135) (lf 3162467) (lf 13356032135) (lf 13356032135)) (node (lf 105564995944616) (lf 1117004865827602456) (lf 105564995944616) (lf 105564995944616)) (node (lf 113813078204559) (lf 9150485882748046737466) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016824868412175078228012) (lf 8707718964792682594318) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12013707411) (lf 774706001822973982) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897448) (lf 9150449838557864919070) (lf 105565532897448) (lf 105565532897448)) (node (lf 729111) (lf 950360687853895722) (lf 729111) (lf 729111)) (node (lf 16846348531) (lf 8707718980185845383210) (lf 16846348531) (lf 16846348531))) (node (node (lf 15033958558) (lf 15033172035) (lf 15033958558) (lf 15033958558)) (node (lf 4228309023) (lf 11543740460) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 855780695350951944) (lf 1843297) (lf 1843297)) (lf 210014909153390)) (node (node (lf 128104984289417) (lf 1116979577059786776) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503843527) (lf 136351656640566) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 127555160834060) (lf 16577781927) (lf 16577781927)) (lf 3195179)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 8633913990596238000266) (lf 112155286683672) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455598217) (lf 113263120072776) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 1071984262045827084) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 8929061901273685835922) (lf 7084324430306089467934) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843418185) (lf 1116998269026631744) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449960495) (lf 801737501701455908) (lf 7449960495) (lf 7449960495))) (node (node (lf 12282159251) (lf 878301994438541356) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 918826688060964904) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510288981) (lf 1044951125986181200) (lf 6510288981) (lf 6510288981)) (node (lf 136355885383892) (lf 1062953977476120638) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 1026913085091496068) (lf 878307492936286266) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953575613) (lf 13690830894) (lf 12953575613) (lf 12953575613)) (node (lf 1925351) (lf 7674728314962298044424) (lf 1925351) (lf 1925351)) (lf 3285391))) (node (node (node (lf 872488965) (lf 3490121) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 1015832) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 13825441870) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052578913616040) (lf 7674593210272011567118) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 2080497675) (lf 3539321) (lf 2080497675) (lf 2080497675)) (node (lf 135802505339063) (lf 100066161770526) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085556937) (lf 1117005965608026190) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510992464) (lf 936845490657034278) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3959676955) (lf 123158389325870) (lf 3959676955) (lf 3959676955)) (node (lf 68723570860077) (lf 819747499480105000) (lf 68723570860077) (lf 68723570860077)) (node (lf 761931) (lf 6051171642093026263048) (lf 761931) (lf 761931)) (node (lf 13872496543863466033208) (lf 8707709980683172020280) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1035927981061849222) (lf 109964250021960) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 1008908577555300398) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1062927584632881164) (lf 7315693637) (lf 7315693637)) (lf 3522833))) (node (node (node (lf 882795696851320965) (lf 3359063) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 61026049810447) (lf 918839882200645656) (lf 61026049810447) (lf 61026049810447)) (node (lf 114362968260804) (lf 864791192335286326) (lf 114362968260804) (lf 114362968260804)) (node (lf 1941613) (lf 1062946278613024782) (lf 1941613) (lf 1941613))) (node (node (lf 927828394254614662) (lf 107213926793240) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1515577) (lf 8264961087021922041886) (lf 1515577) (lf 1515577)) (node (lf 102762089264516544363790356) (lf 116010289053710) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057660081) (lf 882802295396925482) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302559) (lf 13423108168) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 1116987273641312300) (lf 4362592311) (lf 4362592311)) (node (lf 1663131) (lf 792724803009429512) (lf 1663131) (lf 1663131)) (node (lf 1007675) (lf 7674728344649111994430) (lf 1007675) (lf 1007675))) (node (node (lf 101716705222823) (lf 774706000279355416) (lf 101716705222823) (lf 101716705222823)) (node (lf 125908377247941) (lf 1117005965339246638) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 846770192460890124) (lf 1892455) (lf 1892455)) (lf 3522847))) (node (node (node (lf 2751537159) (lf 3342691) (lf 2751537159) (lf 2751537159)) (node (lf 131954281685160) (lf 113258019799064) (lf 131954281685160) (lf 131954281685160)) (node (lf 8191291231262545068174) (lf 9150512904345811009594) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823949) (lf 8707800029585975410702) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1220629) (lf 10603749406) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780456) (lf 7600977379558972555294) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 974871) (lf 950373881993625642) (lf 974871) (lf 974871)) (node (lf 2007157) (lf 9003083058147849257002) (lf 2007157) (lf 2007157))) (node (node (lf 417827) (lf 16107044931) (lf 417827) (lf 417827)) (node (lf 105015911309471) (lf 7527172396562072010796) (lf 105015911309471) (lf 105015911309471)) (node (lf 193520556802128) (lf 1062946278210371592) (lf 193520556802128) (lf 193520556802128)) (lf 1720442135784570942)) (node (node (lf 8560118005452542083208) (lf 819747494782369816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1646665) (lf 112162668904506) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 855785088431357964) (lf 62129454227529) (lf 62129454227529)) (lf 3359023)))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 136347495284760) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035209) (lf 136352864600136) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 1099009158747635724) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403045515) (lf 3506547) (lf 10403045515) (lf 10403045515)) (node (lf 34638441930791) (lf 774706005648179230) (lf 34638441930791) (lf 34638441930791)) (node (lf 7583965261) (lf 1008916276016054344) (lf 7583965261) (lf 7583965261)) (node (lf 132507192058063) (lf 936845490522816548) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 819742003734659206) (lf 918841537910636588) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 138001528610987) (lf 100066832859176) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288969) (lf 738665108095467528) (lf 6510288969) (lf 6510288969)) (node (lf 974963) (lf 1044949474571255888) (lf 974963) (lf 974963))) (node (node (lf 88858040197222780681601030) (lf 107214866972730) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581247) (lf 16107044910) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 8707800026287440527368) (lf 1990891) (lf 1990891)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3457357) (lf 1409392645) (lf 1409392645)) (node (lf 130304812884133) (lf 1116992771199516696) (lf 130304812884133) (lf 130304812884133)) (node (lf 8634004080183119200394) (lf 14228095060) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960523) (lf 6936741461720796839950) (lf 7449960523) (lf 7449960523))) (node (node (lf 3154370575) (lf 3391869) (lf 3154370575) (lf 3154370575)) (node (lf 105015642841239) (lf 112160789856286) (lf 105015642841239) (lf 105015642841239)) (node (lf 1080987069898670284) (lf 1117024657305698416) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192107241) (lf 7674674288259443916838) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269907) (lf 13087244334) (lf 1269907) (lf 1269907)) (node (lf 1423205656265465900) (lf 864783495753891880) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 679963) (lf 6789041405042750504968) (lf 679963) (lf 679963)) (node (lf 136905775554793) (lf 8707800052675719594040) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57727112241189) (lf 112163273277516) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 900825483422728238) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 96768029392908) (lf 6778560549) (lf 6778560549)) (lf 3277077))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 61027123585039) (lf 105561438289944) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695823) (lf 9150593966940080570422) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 8560117990604973473806) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5435924489) (lf 1597464) (lf 5435924489) (lf 5435924489)) (node (lf 66524279136281) (lf 7822257243650597011486) (lf 66524279136281) (lf 66524279136281)) (node (lf 134704470204565) (lf 116010289233956) (lf 134704470204565) (lf 134704470204565)) (node (lf 8892402629997261095088) (lf 1071953479746830378) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1288063580369010702) (lf 13691543628) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 34638576148527) (lf 105564659515436) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321741) (lf 6936741458422261956616) (lf 6510321741) (lf 6510321741)) (node (lf 68727732084845) (lf 8781587032269226901566) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 101716705222821) (lf 837756396002066456) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412634141899923931268) (lf 102266795671606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 1062942977795899404) (lf 7449927719) (lf 7449927719)) (lf 3260709))) (node (node (node (lf 2751668233) (lf 3260777) (lf 2751668233) (lf 2751668233)) (node (lf 11289668611578869858322) (lf 1080987063388209176) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1712209) (lf 7527172407557188288576) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152652) (lf 8781695092272004923406) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1243039678253408274) (lf 954870333990141982) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 34638710399019) (lf 927828392979054622) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777863) (lf 1098994318964588586) (lf 1777863) (lf 1777863)) (node (lf 68727597867093) (lf 936849889374634040) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1466531) (lf 16643981379) (lf 1466531) (lf 1466531)) (node (lf 105565935583390) (lf 7822338316140471222316) (lf 105565935583390) (lf 105565935583390)) (node (lf 843877) (lf 7010591485112017682440) (lf 843877) (lf 843877)) (lf 16644964576)) (node (node (lf 32438747504683) (lf 954855485616750616) (lf 32438747504683) (lf 32438747504683)) (node (lf 57730333745221) (lf 131953878499386) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129453998121) (lf 936852081955274764) (lf 62129453998121) (lf 62129453998121)) (lf 3227955)))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 59926403964941) (lf 12885426200) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560226109437932765320) (lf 123158993305676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803241) (lf 7674584203072756809742) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624500363) (lf 3277173) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855638) (lf 864777994169073694) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7584096337) (lf 8855365009061525962828) (lf 7584096337) (lf 7584096337)) (node (lf 131957436268750) (lf 7010591500505180471332) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10330428896601853558792) (lf 376867) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150620029098) (lf 113260972589096) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973286937) (lf 828737101985054728) (lf 5973286937) (lf 5973286937)) (node (lf 16712130791) (lf 1062977067220303976) (lf 16712130791) (lf 16712130791))) (node (node (lf 88859811120685952352403462) (lf 1008913531800387648) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559217) (lf 864791188308672558) (lf 12953559217) (lf 12953559217)) (node (lf 1990819) (lf 738668406630367244) (lf 1990819) (lf 1990819)) (lf 3293449))) (node (node (node (lf 4630683653) (lf 3440975) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877965025450) (lf 918836583665713176) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 59928551661581) (lf 136355548954736) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 8781415869095107444750) (lf 15906726091) (lf 15906726091))) (node (node (lf 81605370723245044522893318) (lf 3359103) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015642742935) (lf 131951999451166) (lf 105015642742935) (lf 105015642742935)) (node (lf 942163) (lf 1004417075240370184) (lf 942163) (lf 942163)) (node (lf 132507192074417) (lf 9002893904764476096550) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671579275) (lf 12483584058) (lf 10671579275) (lf 10671579275)) (node (lf 105565801365676) (lf 8855364989270316662824) (lf 105565801365676) (lf 105565801365676)) (node (lf 12765696388744587329562) (lf 8559928836122088685576) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 136905641238713) (lf 8707746011679214305340) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 31338833158153) (lf 1117009268907638868) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681079912863791333380) (lf 1116998268757737518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 1071946878649925644) (lf 15638241445) (lf 15638241445)) (lf 3424537))) (node (node (node (lf 10134610055) (lf 3473761) (lf 10134610055) (lf 10134610055)) (node (lf 106114751766697) (lf 109959484866584) (lf 106114751766697) (lf 106114751766697)) (node (lf 12322920481182758518798) (lf 7600923351756606799930) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 68726792429613) (lf 8560136005003482988558) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 149538950184968) (lf 123158389325848) (lf 149538950184968) (lf 149538950184968)) (node (lf 66524279021593) (lf 7379562407478526738462) (lf 66524279021593) (lf 66524279021593)) (node (lf 9002984002601856041108) (lf 950352991003951142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 111830139851395719213236274) (lf 7010609518202224869418) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 8191210140077751713934) (lf 13826023502) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341807) (lf 116559775957036) (lf 4228341807) (lf 4228341807)) (node (lf 8389369933) (lf 8781415865796572561416) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347516) (lf 9003074071839315427408) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 128105521160357) (lf 927828389891653656) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302198343) (lf 113261912113206) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 103365904662540) (lf 15638257831) (lf 15638257831)) (lf 3211559))) (node (node (node (lf 79791760605869319544422404) (lf 3195245) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 102816619585683) (lf 756691601904173086) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465229) (lf 9150503900445091135552) (lf 5436465229) (lf 5436465229)) (node (lf 1067481769849749676) (lf 8707709960891962720276) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 116558232961156) (lf 89620801880094) (lf 116558232961156) (lf 116558232961156)) (node (lf 94902964506261946789871642) (lf 94569274638376) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023635) (lf 116012436815952) (lf 2023635) (lf 2023635)) (node (lf 13724936103172250566740) (lf 855787295105073212) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 88255274378863047984037892) (lf 878304194132918326) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356260921) (lf 954857687324721196) (lf 35738356260921) (lf 35738356260921)) (node (lf 942183) (lf 7010609499510527197192) (lf 942183) (lf 942183)) (lf 136355549806784)) (node (node (lf 90068884532266470469812234) (lf 1008900880973791256) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135164195684672269221896) (lf 112163071557696) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807456308923179341512744) (lf 1062953972912341004) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211577))))) (node (node (node (node (node (lf 155655) (lf 3178813) (lf 155655) (lf 155655)) (node (lf 837764100167843978) (lf 102258474074136) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128106595147973) (lf 136352327729216) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404841) (lf 1071971067906097164) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 900812293645844612) (lf 3375473) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1089973376620322978) (lf 7600815249972386922526) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6510223439) (lf 927847084676726848) (lf 6510223439) (lf 6510223439)) (node (lf 7584211023) (lf 792727003911766052) (lf 7584211023) (lf 7584211023))) (node (node (lf 2080563207) (lf 11544059948) (lf 2080563207) (lf 2080563207)) (node (lf 138001528627387) (lf 837761893560336424) (lf 138001528627387) (lf 138001528627387)) (node (lf 2023575) (lf 1062965523153518652) (lf 2023575) (lf 2023575)) (node (lf 136355885498580) (lf 1071960077219250236) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 774711505958748292) (lf 1080971125167358006) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 175926223011896) (lf 12482723886) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990885) (lf 8560145008904202862600) (lf 1990885) (lf 1990885)) (lf 3227907))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 15033171992) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302231115) (lf 123159127523406) (lf 5302231115) (lf 5302231115)) (node (lf 8855486620552901755048) (lf 792724803412082702) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5167751181) (lf 3449251) (lf 5167751181) (lf 5167751181)) (node (lf 135802102669491) (lf 1008893184392413214) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085573321) (lf 1117004866096398412) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946257) (lf 8707800041680603316260) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269787) (lf 102259078152238) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 11275305000) (lf 1548349) (lf 1548349)) (node (lf 15101272265) (lf 1062924286097981448) (lf 15101272265) (lf 15101272265)) (node (lf 66528440295481) (lf 7674701316454277955634) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1035927981128999074) (lf 954873085252239432) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1581233) (lf 864793387331960878) (lf 1581233) (lf 1581233)) (node (lf 7047258181) (lf 855761998686830604) (lf 7047258181) (lf 7047258181)) (lf 3375377))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810471) (lf 1116994970222805016) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 7527136373262611120182) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 882802293517877262) (lf 16846250155) (lf 16846250155))) (node (node (lf 113259295359110) (lf 3506559) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076626847213796245654) (lf 7379517371482252951582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 122608163454988) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 828759099868381226) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1548443) (lf 12885450816) (lf 1548443) (lf 1548443)) (node (lf 4362592315) (lf 918828887084220460) (lf 4362592315) (lf 4362592315)) (node (lf 2056403) (lf 6936714436824497684488) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 8781695117560772362300) (lf 1024123) (lf 1024123))) (node (node (lf 101716168335525) (lf 1117024662070427760) (lf 101716168335525) (lf 101716168335525)) (node (lf 112713432342661) (lf 1117004865827602478) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 1071947978161569804) (lf 16443547813) (lf 16443547813)) (lf 3440927))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1080969475564863656) (lf 112158508154904) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 131405532717199) (lf 900822188377571386) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057873101) (lf 8781505941087655018510) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013723795) (lf 107212987285534) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120780456) (lf 864777998195752990) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 679959) (lf 950362886877184042) (lf 679959) (lf 679959)) (node (lf 16577880243) (lf 9002893906963499352106) (lf 16577880243) (lf 16577880243))) (node (node (lf 303139) (lf 15033983072) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 7527091331768779194412) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401323098192) (lf 882802293115224072) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 210014909153342)) (node (node (lf 128105521160329) (lf 86869740339224) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893165191) (lf 12214829110) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 129754184122380) (lf 15503777959) (lf 15503777959)) (lf 3244331)))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 1053944578863022218) (lf 113254932529176) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107668906181) (lf 116561655005256) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803301) (lf 1099005860212703244) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 7822194193255813709854) (lf 1499191) (lf 1499191)) (node (lf 5436448841) (lf 7822338331533634011208) (lf 5436448841) (lf 5436448841)) (node (lf 7449927727) (lf 828759099465728036) (lf 7449927727) (lf 7449927727))) (node (node (lf 10671546503) (lf 878307491996762156) (lf 10671546503) (lf 10671546503)) (node (lf 105015911276715) (lf 927833887449923624) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 1062965524495695952) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 1071961176730878014) (lf 2023543) (lf 2023543))) (node (node (lf 1026915284114751620) (lf 900827140340645946) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691389105) (lf 13825065006) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990887) (lf 8781532959386884407304) (lf 1990887) (lf 1990887)) (lf 3293443))) (node (node (node (lf 1409359877) (lf 3375437) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511141) (lf 864791188308672536) (lf 103915728511141) (lf 103915728511141)) (node (lf 15772278987) (lf 123159530176596) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 8560036925811680657422) (lf 1925227) (lf 1925227))) (node (node (lf 3154239499) (lf 3187075) (lf 3154239499) (lf 3154239499)) (node (lf 101717107859607) (lf 102265185058846) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178579145) (lf 9150593983432754987092) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792662171728) (lf 1044931881714122790) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3959644179) (lf 131954482479150) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311917) (lf 7379562412976084877352) (lf 68723839311917) (lf 68723839311917)) (node (lf 1007709) (lf 6124958618387998687240) (lf 1007709) (lf 1007709)) (node (lf 13872496543862660726840) (lf 7674701319752812838968) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1384489) (lf 1008918479804039244) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 1080966172666970158) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1071934784021839884) (lf 7315693605) (lf 7315693605)) (lf 3178773))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 34637770711055) (lf 927847081589604376) (lf 34637770711055) (lf 34637770711055)) (node (lf 129756332400842) (lf 900819989354315830) (lf 129756332400842) (lf 129756332400842)) (node (lf 62129722712141) (lf 1071953477867782158) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1006739465) (lf 286744) (lf 1006739465) (lf 1006739465)) (node (lf 35737953558569) (lf 9150404802561591132190) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400632852) (lf 122607358820366) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175145137) (lf 936845490925469738) (lf 16175145137) (lf 16175145137))) (node (node (lf 34636696870935) (lf 13422362691) (lf 34636696870935) (lf 34636696870935)) (node (lf 35738356146207) (lf 94566321864748) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056347) (lf 6936723444023752441864) (lf 2056347) (lf 2056347)) (node (lf 16846315707) (lf 8560172060188781084734) (lf 16846315707) (lf 16846315707))) (node (node (lf 97318121824393) (lf 86864505847832) (lf 97318121824393) (lf 97318121824393)) (node (lf 117111747289221) (lf 113258019799086) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 855777391849848844) (lf 7449944167) (lf 7449944167)) (lf 3178789))) (node (node (node (lf 4899020807) (lf 3178857) (lf 4899020807) (lf 4899020807)) (node (lf 1080969475564863656) (lf 1008922871206674456) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8781650092566125297806) (lf 927843786141843514) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823917) (lf 8781587005880947834894) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46730922074131) (lf 13087522846) (lf 46730922074131) (lf 46730922074131)) (node (lf 136352328261800) (lf 9150503881753393463326) (lf 136352328261800) (lf 136352328261800)) (node (lf 12618104419557378146326) (lf 1044951123436044330) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 68727597867123) (lf 1062947380406353970) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1351843) (lf 16107724912) (lf 1351843) (lf 1351843)) (node (lf 864796144299327646) (lf 7822320301741961707564) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 193520556769360) (lf 6936777487219280986120) (lf 193520556769360) (lf 193520556769360)) (lf 16712081633)) (node (node (lf 8560118009301034123400) (lf 864783491727163416) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259987013) (lf 113262180548666) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454227497) (lf 936849882931986444) (lf 62129454227497) (lf 62129454227497)) (lf 3457327)))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 1138823) (lf 1138823)) (node (lf 59926403964965) (lf 8321875992) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906121) (lf 13422788680) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835899561) (lf 6125057700878335901710) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476787339) (lf 3178869) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 10603577374) (lf 31339772698647) (lf 31339772698647)) (node (lf 62128917192777) (lf 1080973870054113352) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796814) (lf 1044931881579905060) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 31337759301653) (lf 1080971124496269356) (lf 31337759301653) (lf 31337759301653)) (node (lf 102816351084699) (lf 102265856147496) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120967257) (lf 747672307484426248) (lf 8120967257) (lf 8120967257)) (node (lf 974951) (lf 1062963873080770640) (lf 974951) (lf 974951))) (node (node (lf 88859811120685952419553314) (lf 900827140743299136) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 106115557171377) (lf 16643981358) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925315) (lf 8781587002582412951560) (lf 1925315) (lf 1925315)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 3490125) (lf 2483134469) (lf 2483134469)) (node (lf 846773498580123812) (lf 100063880069144) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1679437) (lf 131956428636256) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 7010528438015769264142) (lf 7449960491) (lf 7449960491))) (node (node (lf 5301854223) (lf 3416479) (lf 5301854223) (lf 5301854223)) (node (lf 135802505322675) (lf 113260301500446) (lf 135802505322675) (lf 135802505322675)) (node (lf 1080987069898670280) (lf 950352988990685192) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175194349) (lf 8560136018197622521894) (lf 16175194349) (lf 16175194349))) (node (node (lf 1269899) (lf 12215148598) (lf 1269899) (lf 1269899)) (node (lf 12953559227) (lf 8265042157312772997160) (lf 12953559227) (lf 12953559227)) (node (lf 1007691) (lf 6936615357632695353352) (lf 1007691) (lf 1007691)) (node (lf 16712130793) (lf 8781587028970692018232) (lf 16712130793) (lf 16712130793))) (node (node (lf 31338833174537) (lf 1117005968225271886) (lf 31338833174537) (lf 31338833174537)) (node (lf 55531042054213) (lf 918839882200645678) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906709733) (lf 846766893925957644) (lf 15906709733) (lf 15906709733)) (lf 3293461))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 11142112669538808283150) (lf 954873077803057176) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12322920481182758551622) (lf 1008906380411404342) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 68727060930605) (lf 8781478919489890746382) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 149534520999944) (lf 107214866432024) (lf 149534520999944) (lf 149534520999944)) (node (lf 35737953443865) (lf 8264979101420431556638) (lf 35737953443865) (lf 35737953443865)) (node (lf 1098997070630109380) (lf 122607359000612) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1990771) (lf 1098975077511102506) (lf 1990771) (lf 1990771))) (node (node (lf 1288063580368977934) (lf 13690830915) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 34638576148511) (lf 109962706092076) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389402717) (lf 7010528434717234380808) (lf 8389402717) (lf 8389402717)) (node (lf 68727732084797) (lf 8707800059272789360708) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 97318121808009) (lf 864777994168942616) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670170696942895236) (lf 105565330604086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 1071950177184858124) (lf 16040927463) (lf 16040927463)) (lf 3309861))) (node (node (node (lf 4899151881) (lf 3309929) (lf 4899151881) (lf 4899151881)) (node (lf 11289920815357227327522) (lf 1117015860944044056) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 44535523156041) (lf 9150485886046581620800) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994218402152620) (lf 8781713106670514438158) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1243039678052057092) (lf 1008913529518686238) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638710399003) (lf 9150593953745941037086) (lf 34638710399003) (lf 34638710399003)) (node (lf 2023641) (lf 116011094638652) (lf 2023641) (lf 2023641)) (node (lf 68727329300565) (lf 1044936280431722552) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1351717) (lf 16644595832) (lf 1351717) (lf 1351717)) (node (lf 105565935550622) (lf 8855355984270085161004) (lf 105565935550622) (lf 105565935550622)) (node (lf 876645) (lf 7674674271766769500168) (lf 876645) (lf 876645)) (lf 16644964544)) (node (node (lf 90067113590792198824411146) (lf 1116985074618007576) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259970569) (lf 136351925076026) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 1062952873400696844) (lf 66527500509225) (lf 66527500509225)) (lf 3309875)))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 13422362648) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262138234951729288) (lf 131955086458956) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 8560027918612425900046) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 909820593553129611) (lf 3252619) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 93696104730989123407757334) (lf 900806791724908574) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 101553901350691461298487368) (lf 927853681746493516) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 131957436235982) (lf 7674692301558441803812) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10330573011789929414664) (lf 1335342) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227824150620029082) (lf 116559507521576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901657) (lf 846751500762972168) (lf 8120901657) (lf 8120901657)) (node (lf 16712130743) (lf 1071984266475061352) (lf 16712130743) (lf 16712130743))) (node (node (lf 100616656707719) (lf 1080971125838446656) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581245) (lf 954863182198259758) (lf 1581245) (lf 1581245)) (node (lf 8929278100447367282850) (lf 747675606019325964) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178765))) (node (node (node (lf 4630814725) (lf 3457359) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763674276) (lf 927843783054671896) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947140) (lf 16107143280) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 801737500225060878) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124955787) (lf 3383707) (lf 113810124955787) (lf 113810124955787)) (node (lf 135802505322663) (lf 136350046027806) (lf 135802505322663) (lf 135802505322663)) (node (lf 1745107) (lf 122606552645644) (lf 1745107) (lf 1745107)) (node (lf 16175194321) (lf 8560226090190170095654) (lf 16175194321) (lf 16175194321))) (node (node (lf 12550660251) (lf 12482797626) (lf 12550660251) (lf 12550660251)) (node (lf 1564735) (lf 9150512894450206359592) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 8707502788712033533960) (lf 1827019) (lf 1827019)) (node (lf 16712016089) (lf 8560226102284798001212) (lf 16712016089) (lf 16712016089))) (node (node (lf 57728185999397) (lf 116561319788628) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115941660810297348) (lf 105561438289966) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 96768163627020) (lf 16443613413) (lf 16443613413)) (lf 3473689))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 132503030833321) (lf 927853678659469336) (lf 132503030833321) (lf 132503030833321)) (node (lf 12322920480632667160590) (lf 7822284280641524072506) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 68726792233005) (lf 8707709957593427836942) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1204243) (lf 136352529055768) (lf 1204243) (lf 1204243)) (node (lf 11511308769138242404392) (lf 7527136360068471586846) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1098995421161226388) (lf 116010289283114) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896691) (lf 7674692304856976687146) (lf 16577896691) (lf 16577896691))) (node (node (lf 1581215) (lf 14228676692) (lf 1581215) (lf 1581215)) (node (lf 4228341791) (lf 123156845821996) (lf 4228341791) (lf 4228341791)) (node (lf 1843423) (lf 9002776794681489833992) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675216444) (lf 9003074085033454960744) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 128104447385737) (lf 954849988058529816) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893181639) (lf 116560447045686) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 104465416306700) (lf 16577847527) (lf 16577847527)) (lf 3309863))) (node (node (node (lf 110512261111943) (lf 3244397) (lf 110512261111943) (lf 110512261111943)) (node (lf 133603213631667) (lf 92369580261406) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412361) (lf 918839885421969472) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080994217999302828) (lf 8707800032884510294036) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1237015) (lf 107212987924510) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 7084324435803647606824) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728663) (lf 122609506582608) (lf 1728663) (lf 1728663)) (node (lf 136905641320661) (lf 882808892869345340) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10773348921001831055364) (lf 878307492667850806) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1441187619047702584) (lf 9150593961442522431532) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942187) (lf 7674692286165279014920) (lf 942187) (lf 942187)) (lf 136355549806784)) (node (node (lf 90068884532267569981440010) (lf 1080958476085461016) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135754527523827993837576) (lf 113262583201856) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807751456828358694338600) (lf 936856480001851404) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227961))))))
set_option maxRecDepth 524288 in
private def p30614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c3c287db0f62108c00380f689bb226c6a1803d07660ea47ea81d91b26174c0158b671aee1ca42d281af02d220743c187db032e18b43fe88010f0a1e3440f889910ea0efc37e84dd0bf518b66bb82df06f609aa26ec02b16ce35dc39486ed113632ec3168d950cae2d8c5ae852509b918b62e186770c7218fc316481d8752169440e886f112e0f042fd86fd086e19547f74fd580562d9c6bb89131b1a16c47ea8d930e523fb27f7c67b1b293fb66bb81b90ba609a435185fb10ea1e3440082df06f609923c8c7910f6d3f560158fd182de16f40c44b759a46363465d8d9508a610f411284df16e91fee45787e28db705a444d8d4300562d9c6bb80e10db60a4c13c87f10f06207444b87fb122636341d485b1007a132437c83bf0e4a1ca41f68d930d9e18aa3fdc02b16ce35dc14981690db6226c6a180e104f21fc43c1886f0ff606bc0ec8d930b4a1ca42e982df0bf60dec351826a913700ac0b78047113636542e1818e9137348c326804700562d9c0b78fd11ab6063c0c3889b0b0e16f42e485c7038a08946c684531afe10f47ea8d991aee364c3948c211aa235c41498bdb0e3e0b1c27c87429fd306a400b820a9fa3087444dc64d008e00ac0b7818f0b9200d66c6843d08a62d62015c16f042208c411782271b2a35fc6918d5b0c6602440158fd11b1a17240c681af038a07540ec8d511aee364c2e980351a863fb444d88811fd1226e2d183ad098e13546cc87590e521bf444c889b0f0a1e24438887f0bfe19941f6843707a93fa61d68fe907b13fb60b580df01ca35c417c829303fa1f9c44f87f504e93fa60148fd3885a113a440c01901f900d66c985a3075a18cc6918d7f042203b401a8fd3110235c47f4843707aa0f64291842107c63fae7cf814a9fd31b8c048863302d602a43cf87830fc607f4178828b01d2052a440cd990eb2350c01a80910c66084465d8fe90cca02a444087a390aa1e8a7f4c3ad086e0f541ec8fe78a46136a7e9c035075a02440b582f901c207f43f187830f3e1ebc05480f7086e131c1ec48218f42227c4104fd19a4600e41188d95087a16b41d4822f1afe089c6ad802b012218cc0b5821102de3f440c685870b8e36643ac866510f621fc3c187890fc620840fe83c105e20be42648d711fa6350a7e8cd23007208c46ca843d045e089c6ad8091042205bc0d781c503b235446c985d31fce1e0c7e84fe79b2a348c2d683a9012218cc0b58d7f0fb61f8c4328fc903f607f42c08d3b04860bc417c86d71b0a35c414580191fcb007c7f0c15b018500ae048863302d608440b780110056012c0238d8d1a860ea42d6843d01521e7c3d087830f121f8c41081fd07820bc417c84c91ae236647efc6e305152d9e0ea816f122636345b38b6b03112dce1038d5a96d7011c6a18d230056003c1d4816f0b0a16842e185c71b2a366421e84c9078220843c487a10416356c048821d01512d9e0ea8b0182de061a489c16f009617240c54911872209aa102cb471226091c1298d5b1a76081404b8206840b19146cb863f1b2a19243178cbd040a2d1c7ef8b6b1aa209446b48d85061e35c44888b671fc20184348846b16e524464888293032635dc58081d503c635246c985af0d4a198c0bd8fe390fe2dde44f87d296d719143248b471fbe08146cb863f1b2a1634489805f035a06a47f18d851ad207446c986a516ee098c1a88b6a9fc7017c7f0c36d01853f7e6cb8cbd08de1a445b94fdd8b5e00ec0c04fdb8c9202741064fd98dc60c241454fd7861235fa7eac3091fa703941454fd18f3e02a2434c78910d216027e7cd3b1b2e025c7e6c64504153f2e33187e3115e21ea33fc303050a0a1c0088587031d19ee33d85850cfd3f260b58053048a06627e3c7a7019722fc3e140c98192005c06549ed85b20b4c16d89ec9f8b05d409a813905153f0e515807718293f0602885d303313efe09b8d8b813a15426aec0970c7e083a6abcd571b1635041248d5c9b1709541258d309aaf355c69c824d1b153ef6388872f1b1f0e1445288a710253566447882a8c5b18b41238d9707e2363a316cd5b07e23562315c62d0b0618aa7ddc6d304d93ee62af84bf0a4214227dbc55f094610a42364f918ac23e427dac40f080e14227d9c6450d353ec6187828d0b2a083a7d7c64704153eb677b86ab1df13eae32086969f530c8c7d3c7510e9e167a09ecf7f02ba04f401444238ba6066a20ec42309ea10727d2c3ad09aa17141ec4fa382de3e862e4818e8c8702d47d046418c8619042a84fa1939e02e44ee4f9f826a04dc0144f9d90b2180e45b88448c03180c2ba86009f3722dc42c484182de05c40f647998f3221027ccc527094e0f7c7c78f93084210bc2eb861f0d313e5e27687669f2b15841ef8429094211b27c9c55f094e3e461ef84709f1f0f7c2af84a708d93e36214844a9f1735346b081b91ad51a7e322820e8d3b1a7c2c6869c9f131f0c45f87b89f0f04b43a681551f0b1d9c7c1c7cb10c2231a7c0c5090e46167a18ec207041604e432386490aa10c6e18e854f06353dfe085813b02b93df64bb89730b3d3dee28f82d50e593de635486a71e893dde28685530ad53dd62aa84930ad93dce5158c0705a22f927b8c10902a53dbe24e8f6d8a3215ba7b5c555092614642b34f69808e063a7b3c16b04960bd40fc4f6581ca0a227b1c16702f9) (ReplayFast.packedGroup 6 0x1f543fa8180a0631cec3845021805635240b385850b4216e40c08d930f9e174c0da88af0fb64082817c02b1a9200ec0b385b303021f3c3e987d5115e227c44287db0f421ed407b84c7099236341ec85850b76364c2e981b5204340840cb82431ab50f660158d4902ce32ec65e83d907ae10dc7da8d93036a108c00280a91a450a168138d6902ea00ac6a48167050e0a142c3859b0dc6004406f80e51b32350c2d9803b03021f443ea88b1110a21c43da80f7098e13246c682e905ca0f5c39281af03c607341f68d931aa2174c2ff5027a04e35a2816cd5b042a348a815cbe920530d7c5585027842240946bf8397067940960158d49043e348a0fcc24305ea07e40fb857b000a0672811c5d90b3d40860ba802b1a92059c107801f012e0a3469d828f00a6066a207c6a5081d407e1f18028a03b024405450198b1e161c80c901b8e82189280cc02b1a9216cc35186bd0d8e365c6ca8759081d405e1d484c9077d40563f39013913e1f4c0c0501182ea0064144500f82ea16342ca81ad00320a32806cd971b0a3d9e31b8f668feb00ac6a485b31b321b8c0158d490b4216a46c9873d0e091e260158d4902ce05e40158d490c5700dc6914579812e083a207c6310cc10a6e7f983d884f71a8c33a40e7812200ac6a48d8502ce039c0fd81f70c660bd46ca8d7f046635a2073c7cf0056352401b8d8502ce32ec65e87e70f121fd413d8d51030205e42bc85a10b5e16cc2d485b5035e06c46ca8d991b2636346b48d770e7a1b1c119862b0c4a35fc203840f0b1e164c2ec82f50a12039c6b8829b04ed039e15280e705113e96291850884f71f3c0158d49006e36148068d9304f635c439ac5dd02e200ac6a48167197632f40c081790b4216bc2d985b5035e36546cc8d8d0dc60eb42cf86690c4a189c39a8fb50572018c0d5427ba01a364c2ee81710f9e00ac6a4803702ce0bec0c081790af216842d785b30b6a06bc13b827b1b2a36646c6828f052203840d58d771a86003439e8fa50ce21892806c7cf0056352401b900b82ce16a40c050098bce1422803c0491f4900ae0158d6890e7227c43950058c7219da0a0c143028200a2801c16b0fb61f8c0cc800503f540062ca86988f031e040054fff9a4636541d68d8d08a610f44ac4ffd8bae1aec34c4ffb82d20a4c13b4ff98b8619da3d9c7b3113e20227fbcd951feb1d641994f6982de3da27f9c4470aa11fc645787f09fe3152c2274fe9886e3fa20c6c16f0b7a06327f7c5c31fdb05bc0c64fe9898e13247ecc3d91b193f5e03085089f9f0eb41ec4fcb80ca14225a3c453087a2d1a7d0cd8d08a610f45c64cb980be06a25bac5dd1b252dce2e3818982de06225b5c0e51fbd1e563ca888296cf22bc3ed492b8ff607f244dc091087a3f2c0fe489982de012c2e4818c90f71ce4312486d90f6198a411c5810f2a21b240ecfd71ab5201e31981f88fe719d43cbc63b0c7a15423c6c6390d311e0e2cf802903461e0a3c2cd231b2a0eb46c68453087a24aa3c1c59f00521c8c36cc11305910a6600f82010515063e0b785c70dc6063c0088288806b1f7445887e4805700d40e2802a830f07140b781870316160c2c28fe8830f003400781a90b1a082a015c02b122636340b7818916d6061a14bcd951ab6081631f820a806b226c6a1802b16ce35dc0b78d5102d20a5c6cc85c7006a361414a82051afe06240c781af03b2003c0088d931a46174c14c8305032e1f743c287e50fe61b646ad86db1fb235c236dc0e104e91b6604881ff0c5e18dc3198d971b2a1ae433b430584860c146ad429985e23f7c6b882fb16e508160158d510532356c14b8d99040a00ac14b8d990b8e13760b7800f031d08160b785c7041618fc102430584a2093c7e7429980562d9c6bb80351b0a0df46a8816904860bd4691809104320cc40fb87fb100d00d614b8d9900560a646ca83051afe13746ad821b0db2012c01a8d228db30a5c6cc85c7005619fe0b7818e89bb0a5c6cc8299060a35fc2e38d51005605bc102c18f1b2a05bc007804b0416348c6c684530c8a10f411282051b2d0c166ca85c7005605bc0c7800f0096348c6c68453087a2d6410e8d5b060a081a1facfe11a750a6601583f4852f354444d8d4300562d9c6bb86ed0db635c426e828f052a361414c8d7f052e364c0ec89131b1a13245ba86c70726099a316c7fb0f3d0a5e01586db1ae20a3c5b38d77052a361414c8d7f052e1d646ca83f58726207214bc02b16ce35dc0dc85d30e52169444d8d430c5a17fc1f688990dfa225c3c18296853305bc33f429780562d9c6bb87290b4a226c6a181b90ba618b42ff83ed11321bf444e878d104617ec14c8297052a1bb465c8cbb1f423f546c683a9007a0fd41f783c109de213c3cb88c309be1b645ae86591b293f561d6804b0b920f5236cc8650d46174c2d281690b8619e431785810db21d9a7d0c89b1a8610dc7d08d8d075200f41e04fa180562d9c6bb82951b0a226c65d83ad009617241eb84db0a4a148435183930ef9226626384c91b1a21d61d6804b0b920f5a316c02b16ce35dc39485a51136350c0b788710f0a226431686fc903b1b2c13544dd9136350c015816f09ba18b6264862c89bb3544015816f09ba18b66c6804b1f4113767ea81d91b26174c0158b671aee1ca42d281af02d2226c6a1803d09ba1a8c2fd886f10e2)) (q (ReplayFast.packedGroup 6 0x1b5c371820f1b32003c04687590df63fa4054428582ea0a641478d23045235fc0268d77005635240b38211045636542d7803703021f3c45787db0fa222c43fe8175041e1a7c2c2858d0b2e18bc6cb82850eb236641528d8506fa0cd46a882b905760f640d781bf1b261b3c43d43d9809a35dc0ba82df0e4a1c0c1d387770ef2097c7dc83c180ca06a219ac04d1aee05d40158d490362175421142a5851e00ac6a4804d1aee059c1598d51036217540cb819b04a6013c1fa4285805635240b385af006e01346bb8d7f03021f54442889d0fa6227c404887f197632f419a86650cc2103c1be8437087a1a8c6c98d851b1a0ad415b8fb507a2188c26387250e721bf46cc425182ea0acc1468fb10b1e005c0d6424f82ce06c41288196833b039410882291afe08ac6ca8d2301d200ac6a481670b5e00dc0c087d5110a22740ba828b1fbe165436b8d990eb21bec26380fd001e083a074c02b1a92059c2d78037009a35dc0c087d3113e2024178830f1b0a0df4198404d9ad20e8c3db80e9054635441508d85050a09f413f828f1ad205d40ce8297054a356c6bf82f1049e1f3c3e988af113e1f6c404804d1b3240c41158ff6809b350c0158d4902ce15e46c981b50ba6065c0cd8305009e001c11582011ffe00a402685c50f69093e0158d491a8600ec0b3824e854b00ac6a48d43007635fc0b3821303f222bc3e7824f83023fd42d98d930af236620cec7b71afe03a41518d51054236141478d69005635240b3819d049e08441158d5b1a46090c0fc88af01cd07e63ed87e303f1093e0ba80e9054635441508285052e40c46c2419d8f6e35fc07482a31aa20a846c2828504fa05d40158d491b2a0884691819d060a093c5a38d8c849f012407e8d7f005635246ca822109aa40cc6cc419d805635240ba828501d20a94150827d054635443db8d950c561f3c45787db1a4600dc0b3828f1afe08843f18d8503f2356c3eb8855104a16bc1538cbb197a08040ce824f1a760f6426383c11b1a0eb402484d11fae00a21ecc02b1a92059c074828f0f6e35fc110862b0f9e22bc3f182a31aa20a846c287db03f2356c142820102ea35a413e8d230fa6227c3d0887f07b210f46c683ad0092220401443d98056352401b8167015200141ec819b035e06d413686cf1b250f660158d490b5e15ec2e986631b261a8c441419d805635240b380e9051e1edc6bf8d95044218ac3e788af0fc60a8c6a882a11b0a1f6c0fc8d5b050a08040ba82a504fa348c01b87d710aa20943e9889f0f420a9c3c287f51f4200ac6a48167009200a402783d9033a16ec2e98d928feb00ac6a480371b2a16bc6bf84c70782363426a8d990eb22e62315c02b1a9218ac3db8d7f0056352411085af1fb90f061d4843d07811ede07482a305420a141788d690fea0c246ad87b71a4600ac6a48d851aa2090c01b88068f6f0a1414bd0191a4503a6142802b1a920a5c6ca80e90442085c40e40e980563524074902f1b3216cc14282f11ad205d469180370f6e35fc18483031ab6361481088068f6f00ac6a48d23006e0a5c6ca80e9205e36642d9828505e2059c3ac87b6a0671d645b250138ff61f3a14bc285202604e414b502f82ea1b8c14450218492090c8108d3b00be3542809c0e90fd705d43748288852f0a146b481750056352465d8cbd052e10dc7f98d8d1a4616d401f87eb2032404a816c855104940660158d49042a087c40e501380563524495c1670152404c3d047eb811a02446ad822b04090a5e14282f11ad200ac6a48167052e0844119822b1ab6348c048892b0fd607f431786371b2e19d42c186989107078c13647eb8056352401b87e70fd6227c40687d311063fd46c98d6903c635fc074817505121b8c80c8d98925708ac6ad8d23012200ac6a480370422059c36386b91b26365c7fa863712561f3a805cb670f9d3fd6015900b1a913f760b381808f6f060414dc7d3113e2024199429781d235a40ba82890b0e1654365867881d30a140158d49003e03a414b8d7f061240b214bc21102ea00ac6a4821304420a5a074c0e51a860a1414180e901be009c00882f11ad205d48178d7f1fba365414d8d990b7e1ed60158d490076059c382870b0e7a131c6c980f70b5218ee3db818110aa1f5a14dc02b1a9200ec0b385b303021f4c3ea889f110a20243da80f70662131c264829b06f6363431d82e905ca17041eb859f0a56078c1f084209fbb0394015902f1afe350c14282f11a92059c7ee87d3113e20248198ff51b3140ce6b481750e760ba4175838f039a09746c28d5120630c145a1502f805635240728d4300760a1400c82f11ad205d43fa83090606356c6c29021100d409e0da8d50900f00ac6a4816703021f3c45787e3100e36541198b42853732ec65e84c7099236342e0829aa043090c6a881cd0349406e319809101ce1fec0fd457983c61cf417742859ad20e8c1424423805635240b387db0fc6065c0fc82511ab61a7c6cb4285850a0a8c6a882a11b0a0a3c8138d6902ea00ac6a4816720420a2c7ef8d990b66108c3158180884716540158d4902ce1f3c45787db2036364c2e981b50846065c02982431a7615e46ad501b8b1e161c0f186cf2035408614282a31aa20a846c282a7054a0a3c813802b1a92059c008802701be03941408d43007640bc6cc90212062131c07b87b5110a) (ReplayFast.packedGroup 6 0x2a3640b83c102a924ae2db8676922312fc26b490f90c2217a045cf8902410226044800d01152276168838490ff13942b5487b90e217fa423c07707f921163a4832b0ebd20963448768903b22fc42b480b8ad6215c45f87c3117a15ea403cf7707021ff642f87f590c2205a2f3c5e710891f9642b87e3917e22f23edc719069a1d9a3e9c71906ca1d9a3dbc5190ad51ed63b387a5917a22fc40783808f13155c18286b9116a138c45b878590b215aa39ac3df08411bf645b88b48df7229c42346d7897614342678f9d1eed1ae63a383050ece22d42f3c8b7118115ee7cb815288ab1d7c2b5840f9f3622d21fac6ed0ebd0f0643087ca8727217c43088aa87130e0419ac7c3061322fc40743058e8e1d7a173c4330aa105f601f817c8573148c26c42b387861362158c2db0a3e048a128c4311f1d093e2f385e50a11090e3228698833b05c40ce82b10a12179c1e0419d82e2069c173871d2011060645580e990c21f02001c0031ad1013614a85d5049d000e0158d491a4600dc02680e90006059c0c082f1061e40646ad817901221f3c45787e303fa18cc31b8d95033a365a0c0c1811afe409402687890f9e22bc3ed82510486356a128c04d01d2000c0ba802b1a92059c1038209003e025c2ca8645051a094469d8d97051e354412980530329090e0748393009a06046bf90250f121f3c45787e3005635240b382430d82365c31b83f5009e354469d82b30549090e074839304850a5e04d8550833b1ae4488404d81d201346bb802b1a9206c40df8d5101ce364a074c0e9052e0e9c0ce42498a5614220cec19d1ab636140018b430496365c360826a833b03a46c28003009a35dc1848d7f06fa2d52074cd85000601346bb8175005632f4074819d03da06046bf837d204a0e9c5b4890f05ea356c1048207168a403c00b800f012e0d6c15c813d1519090e001826a83f318fc104419d835e07446a8819d030235fa0cec17500060c140268d77052a00ac6a48167204a1e243e788af0fb607e40cb8d5b0baa365c322820881d336140c08d7f074e03a20c0c003030103a60268d7706fa000c0ba902516d20bd46ad802b1a922bfc0d882091aa216340744181873a0cf2074c207002e06a2073c175056617740e881a6817b05d45b5408d8c7208fa027c637049a024c0fd4003842205d40748d5b00063544027805f017a35fc124825d01ce02340d640bd817a03a46ad82430122348a073c0bd000635440748d5b009a35dc1598d85030235fc1be8b88817b05d40018d51009e017c073819d01d2356c108804d1aee32ec65e80bd1afe1e243e888b10ffa092412e825f011a06b414782b305720aec6c2837d04960b7c6cb87250d361dfc23485710a11023602f824901ce1e243e788af0fc6163c0d085e31b2e18dc7b38d851fca05d40158d4902ce0a3417881fd011a3f82124c0e70f121f3c45787e302ea06a40d285e3056640320fbc5dd03a232e2073c04d1aee05d40158d49035e06fc5ba81a8817b03a46ad8d23012200ac6a480370466365431985af00063544027805f033a08440ba8167197632f40be87cf0fa222bc45887e30ffa07f405e8d8506aa092c1a18d970bc606b465c82b90576097412f869b08d214240268d7705be1c942b8877e817b03a46ad82331b2a18cc108802b1a92059c69180910fc607f417880031aa20acc1c48370809f000c6a8819d01d2356c69d804f049209346c28d970bc60cd412f8698809f03a46ad8093000635440ce821102ea00ac6a48167048635fc20780e705661e243e788af0fc61e940fd81f70c6618dc1788d951b2e1ae42f1869b066a06b422a825d009e02f40a6836e81cf08440158d4902ce039a207c04d1aee00ac6a482431afe000c6a880e91ab608440b381af037e364c2ee833501cf361417a81f70fc622bc0738d22848703a46ad8211005635240b382331b2a348c2d78633006e40540fd400381d2356c108804d1aee00ac6a481b10486000c69d824580a609140b386d7033215d42bd817b2026103a36bc1670fb61f7445788b10f9e1f940bd8577081d090e0158d49036208440b38d8504860a540c08d7f03f222bc3e78788830308440158d4902ce08cc6ca901b1a45000e026802b0dae03a46ad80031b2e06740c886fa800701346bb802b1a9206c410881670c6e091c2ea83f5032e22bc3ee87cf11621f940fd800303011b5e1c8828f0dad1bee7fe81ed07b11b5e0ad83768ccb030c31dc05d0a1118ae442880a8af31f4445887fc833b0674691442382b60dd2207c093048a07ea1fac2470baa400a1ecc6c1072609b219ac1750566069a0cec62f01d2356c108802b1a92059c01b8091033a365411986391afe365c0c087cf115e1f8c0fe81fb1ece0bc41238d851aa20acc8074181842201346bb802b1a92059c0c081790b5206c46c987351aa10a960ad836e833b00ac074864d047e35242d780370b2a08440ba8167033a131c19c828b01be03946a1863b01ed067601580e91a9216bc6ad8091006e18bc2cb85950b0a08440ba8167033a0a9400881810f9e22bc3f181fd05e20a2a14cc71f050b14ac3108742833b00ac6a485af006e24aa074c21102ea08a41158d7f1b2a348c074819d1a860a641428286854b10dc21e8fd8853300ac6a481670b5e00dc0c087d5110a22743e9889f0f4205d42c385950b36))) (q (q (ReplayFast.packedGroup 6 0x42be216844ca15b040c16a8122a1571c447f450a987ba1162853c5fb214b213c43850a3808a0f4a850c5bf0ced427e215855090fb044c43e509d8ed6426e46390998782055a84bc0cb10ae15aa84ac7470eb5424e2a986f51eee3e767ce84caa123032c0a847858c061e12847c4e907f9423622e8ff70ed11e663cc88908217042c014508b8e2242263a38766a10f195435750858bd61d0a841c5c507a91c36214846a8e0f1c342c38706a1031d341ab9024a0ff109c22c507d8b523d8a075c10b01d541ee5bb8178a0f31e3c42846d9833e1b6283ad0750e5541de37a8f7aa0e741cc0914fa380963e8a839c7bd20e541d627483faa0e7216c2b7505990ae15ba81ec42708ad3f063a183b30bd60fea7c3c5370ec122fe02483d4916f1a241b1876a91631094457c64d089d229e3a38fe0914b16ec1e8489f8f0e1e8244dc71f0e8522561ef84189127010402284d8911f016c2844885879a244243ec10d005119e625f867890f316b444d413d8ac604f218ec173063921ae096903c90cf04b482c46d78aa61b5a36dc35f1f0d05f62da817c83f305cc0fc416d82da1b6a430c1bb1f8106560b4819484f305b413c427782da09da13ac16d04e906660b48198832f05a40cb41fb82d607ea0fec16b03f907fe0b581fe877b0ea41de43bf87520efa0bdc16702f5133e25d84ce899712ec265417f82ce05fa0bcc16702f11eae43087aa905b21844164787913e1e1a3ffc89f0ffd213e458884e903f22c440f47b191621ec23e8c8b10fa12196458887c906b223c41a47a9911e1ea2277c8a709dd215645388a490a722dc4294793916e1e4a418c8b7106114f645f853c900722fc40147ed917e1fb2406c80d10f1209e40688268f3b21543ce4801910a20022c0c8af0b011e0645787808dbb225436e485391261b722c0c8650b0121464358580909f219c2c0453d90a214f23c9c8530a7913be42784ee80171e4c005478b8f16002a3c3c787001541c638890398e9a04b481c506f8ba6066e0b4819a95ff148c57f4f7b8e263dea15cc4bf0571013e0b5804e85330b8c14c4cb982e232e26aec1731ab93f7e0ba8fde9f5f05cc7d7469f82e61a7a1e8c3ad07a10f5e1d683d68dd7130c37540eb898a03aa0c5c16f031506ae0b881aa835b05c40d6420782e6081a0d4c1710351069e0b881a6834b05c40d244df897e137a26cc4bf09b110d61d8843487a70eb41e943d5875a0f52236c56108d90fae1d783ea841f05cc107420982e60822106c1730419082e0b9820a88df1584237446b8ac211aa238c56108e111ce2b084729a9300ac6a44d71800635c2145c17505150a360ba828c851305d4144428782ea0a1a7b2c1751ec940de1b6903683ef05c40fb4fdb82e63f6a0c3c227030d3dfe2b18f7ea0db0114226506b8a56186c3a1415d8ac60572455c151115314e422c484b8852113a41bd0030e590a7e081829e80f717dc03d482b8ac20f7c28448058e8e1dec3af861b0dda1d0a3e0c8050f891cc61b681110589135e430883687ff212c45d407b897e01ec28f82dd115213b427481230f7e1f044478861105622ac1ff873107661bb426b42c385861d7a81ec101207922a625f851f05ba17dc0c0872f09d622a4455888f10c220ac3e083ff023a0ecc07684d88303147c16e807b0bee048c0c0872ea0d3128c22550678202054a832c7bd0245418e1848384a0c303b426d505f901e0e0a414c8a7105141766a8811ca0331d3480c48bd917e22f43b3505b8e9a0d6438c87669017202c27284e32049416628b874d06be202a266c4bb099919e626b8aff079219e282bc5450a11410616c83848f8741043e1478f801621543c74fcd82e63f3282ac1010241414e03a8122a0a30d947b8484b90c2212a40dc0dd0f5b206c3d6483b85ae27e2102c8bf107504960b98204823b0494272811ca09f1f8c443504d86a22d0a825c12120931ef44094aff897e2bfa159c4bf0565411e431904590320e1a446c88f1119410e1a883849f173abc0e18f8aa08322fc81fc80f07093e462548f908fdf231444787eea07b1d243889038916b1cb4161c2c311692a3605a8a8d070540ee37e8810a0730d7c812502f8a3e40ba3e5c367016a1f0c0ab88bf0f96215c430856b118e14bc3b350378ac6044409f815ca06b10a42a84fe98aae1d1c7f447c38f8622f40a990318a761d9a817c12103021cb2161c8b711450b061608507058540967c28152a04312ec37a84cea0370cac1c050198e220d1c3da501582a60cd619a8384a01f0c241c1500d8e221ae2804c51708ab155c22a4fe7897e3f9a402c8b710091fe645f87f8a0071f8c450484d917e21342774fff8ffa0e1242fc53b0fa5206640d88188feb217c19587f49fef231441fc88f107d3fd603b8122997b0d9465e4fe98ece3f963f2856a9fc30d9c41245678a2a125c2b34fd9898615427d8c4c5097e03f27d0c7470fa53e6e03b811e997b1d1c65e8f709f13145424c856890ff203c40b88bf10c21f0c42f887f02a53d9e3db810110c6054c3e6c81b0f9936660908d5190b61ef645387bc9a871c7438d859e997b3e0c3e943898712054a3fac7f507012dd645b88b50ec12dae4078817117e21843e1885f02a62da6298856a968f0d343d2c7a50fb50c2618488bc903b20743e14b458f961fd41c144db897e136a57fc3c309ad) (ReplayFast.packedGroup 6 0x37cc6e682171b6d37ce10e91c09bab37dc75082151dc136ee6dd8219043e3a2a6ddcdd5042636ea0acc1b502f502560ac80950185373e6f98dcf1dca08646fe4dcf843608946e74df39e763b7410e8df29353270c2f889a8a38b3b2c74982131df9470e3d68862a383088c74451bf83763a02762c1d716013a367628eef042e3a328dec5c31ed146ee2e1818894c7124c24e8a62a373145c2b551b788b614b42b451518c3e45428dac5550ad146ce2aa84910ad146c606080bf005142b628c849900ee15bc6a890aca35f216c7b551ad808e012c26c51ab8b0a1a6a8d4c0b708b1456e08487130a2e0d948ad8a91952215aa8abc5570aaa308a7bdc8550f7a3dea159c52315fe0acc37680ed22ad449e8d48657224d46a6611865916c9469e3888fe9234b0d9c5c251a38a4645423e3c17502e60c6c49e45338f9220fc3e380b707ba13bc2998458a0c3147c0904f7b8a3e41847bd51a18a6e115a830d0610241455e3899156a33f16fc382519d8e8e3e128cdc7050b8a1362801c7470e5a400c3b25199886200a28cbc523056543be19090ef063546563a4875ea327057c56051918eb6029c889518f8bfa463640687d8a317057c55748278e323fa23c2c5530f0904ee41383bc81d704ec07551898f3a21da8c3c4610969446e213845aa05f1bb4817410f8a4e446a085c10f0215295e288851b14ad10d632a87490ec104d609a84350aa13dc605d8b96811704240458f70a1db0f748765185840e45f28c1cb770f41460632f8760a2ff08dc6ae8240a2fb45f48bf8ec9043e372a8bfc213042a37728bece911b6a0864743517b8426085c782517981c6045276bcf091bd6086476b5177801a22028bac04722e7171c33f435986b245cc1b3835d158545ce54c835f17350d661b1835906ca2a6a8b8c00f003e03f28b4c51722d145be0248fcea1db01dc876516d8a5e15aa8b5c109020627928b4c5110a3e29ba8b3c5db0bb21422267c553099d32be5388519195d4596250844ca187430c2b45163820604828b0c0e501f9457e6a8856a906f1d1c41b876687271cb41c98568a2bb003c105515b8a6214bc81251598406167a8abc103205d45461ef84a9084144a64728418a18722f442b50a590b63dda829c6f50e593fe6295861b08312e0e2ee81ac970309fc3854b7f801e02125bec07501b52dee344876a9047025c014406b80fe00a2005c82300d6002a5a7c63f1ff1238e5aa816311c52d363a387111f092d2e3a390c296931d341ae8766952b0b748294a91a0a2215a547c4a508dd2a2e07e814a93f73d940a548e5808a3f3a471c9fb16fa45444fc8b5502be238c5c08a9116fe040438887471695238e5aa815f16922a3c54a88e311ca44a425d85530dea424c38887471eee40247f4885710b2216c3f186030dfa21543b284cf0eb61cb439585ad0c620b7408b85cf22b2213454583ef05e617f442990a4969304045a68b4916f52d360808b4d17061c443e58b4e969b154c25d81011eee215c42c885b01961bf442a8b4d0dea424c8389156a2b30bc48abc711060a2134396872b06620b742d385d122ad2d36080914b1699455e1f788738bfa21cc4045077a0ee0e4c7bb515580f2036a8a9c0b708b945465aa8b7d0ee22d828a7c0b51685453643187ad01b5452e1b3913e96fb2d540b18b7ca2933e0c3b54b7d96fa2d7a5a5cf85169544be05a80da96fb27e45aa815f22922df45478f6f10ae1f8c897514982be2a247bb88570fc62d944538b42a28f0d744125145823e450e076814aa2830d8489fc0b502ad2d263888b48a27b192404e820aa2770d6c0aa5139825a0d7c3a6880aa26f1c44396513580fe02040144b498f962d22899c60d0c32167a898c6390b3d44be4538b48a25b003c7f5512b82a2049c0a5512982be2a4a878c0b702a12de609690f093fb062c00681a893f727f44fd851916f127f6289850d13f9449e32a8b58a24b0ef47ee8827904e1f62891c5c107a90fae1f58508a10304248405121816e42a288fc3b308a144762e283d0a237187c2598420a233243c2b551178dc21c1288ac3df08d5444e29b8442a223243c2b6510f8a9a113a886c5c507ad442e05b81548f0b1e14267510987ae170422750d587ba43527c6c4a51f1921b62c0886ca20f09fc37551058c2e167a881c5c91f9d440641f885ca1ff1a1c22e845b09d614e40a850fd87be12d287dc7e3040a1d1c343876509d2117287cc05903d543de2eb869aa1eb02dc36d50f38d021d92878c35f20cd43be3748f6487ff132c1ff875aa18f431c46250ed820202dc08f90eb8f7a20f2874c829080542ce25490b2a1cf0f7405b883d10521002872c82907f942f628e86ed09be0ecc20190bd07f9438e2758122a1c3068439185e8a1bf011404250dd8a461c041e48910a1b7188430b83d4a10304b484050d980aa021286bc10121ab02dc45550d3907e1f22868c7470ec9433e276872ca19b14dc3b2505181961f8c42fc85f20a1432e2cf90c9885e1a4c23548658c62168c2fe866310ca21c2863c83f08b543163a387110ec93e1605a83671f0a055a861c7d320063dea860c041010942fe04b8fcc907b1f1c41e88aaa1370d9484d87d2a17b13ac3948122a17713ac1fe50b98c9a1aba85bc7110ecd4186376906088cf19042338434a16b0b3416450b387be11b2858c3b52125)) (q (ReplayFast.packedGroup 6 0x196e28b85550e8e1d6c32f865b10e543e632d875a8cd319a42cf50b1a1f202121ddc5550a2e15ac42c86fd212a0eec85882f78aaa145c2b588590dfa215c3f186f50dba422c3a38305077210e417b8872a50f49dc503513f816a0362439c85b10aa216437e88570fc61c443a383050e5a1cac3b2833105ba173c43950fd86ce2eca84ac6f50cbe42521ddc6f50775284e080913e930f284c0af8c04930b26144c380288f67107c87e841c87771d1c28b85550ad61b74943900910b20eec30186fd087240843ad81290cbe0cc43d980f2a51b148c7bd528b8b8245ba40dc8630926206a21cc6fd0c06157428886f5099610e49254f9d89160ed47ce8568a513171c38252878aba145c2b584bb0dba1bd442c86fd10ae157409687490a7a10e621c875a835b01640d651918dfa20c42ae865f23214a1688b870504fe0c7a941cfd509bd4a0624991b49427284c55e527f820203b48954a7583ea0c02509ca13186e3dac42b87e30e2249e41b38b94942729d42aa87110a2e15ac42b80cb0fc649fc50946798a4619e293fc3670ece49f629d927b816a055293cccc90ecd49de1b380b5218614ec0aa527585b6287a939c10120712a36096832b151949c61a89063211549be1a987472116230446288c90dfa223440c875b0d661ca41c2526d8e221a2490ec35124391e6624a868b24da1e64843526d8d16446a935d03b070549a6006800f0185499e29384a70e690cd605a834f066a055a7dec5731e5d1f0e1a987c309ca3ef2932c427016e05448698458a4bf032c3f1925e8fa7040416d87c287130d4c1c4853b0f69022e081812101161ee429d87e30fa53d5e7ae8e7f09923d5a889c52f2225498e39183e51f71498607c80fb00511f0e38883530f8501ae29384a707be1064210804500d5497e1a98653a16e14ec833464f8ca6193c427525d868e418c8d0525b86560ca45b252598ae63d0292bc5731de9495606c87a724a7032c3f181550a7642da397c51f05b61cba928c43d1e213ca674c917b1da53b9660486f518013b6676c8ee51e520be479d4ed9a4a23b841798ed8a4a30bec17a8f249e130ebc2608508826b007c26281349bd737ac2648db09dff04dc218809e9cf73bfc78484c91cf5493e1f18066a49b0d4c1a38aaea49712ec2ac8792a4931dac923cff722351ae638883530d7149161d9923a9f5b3eb477a50038e22400a21ac55d08692a5628f8a94a1631454858509b8212426a546c34f1519482e1b3920aa283010404148b78e3222da0acc5a902b132be8b48caea12704248a046dd8a1a424a25ec4bd0db9214e25e885285ff171417f52438e8e1f6a8bcc05722f13b160218ec494af147c52b5241812e081a0bec16702f948fe29084d8a3431d341a390b6a3331a1c8d0876890171d1c1a9880a8acf11c423783e72331125e2b3849710ba22343594fa5897e3e92233c09908cd22d638888b5060948de03b80daa3a30eb42cd8589246d26c621391d09237245448d89b50cb227224afc95f0dea25ea48bc5251221245648a86550cbe245a48ac9b10cae24524d4c62313523d7a91ec8c10dfa1d6a834c3ad076241a291dc521122148e61da865f1c0148de3828910a46b1d4c2a8450f8a1e146c4de4f7d8b12166c2cb85911ef948ce34c8472a4631a1c05b8e74925f1a1c348892e935326a44e0522f86be15ea916c4ed02a548ae0bb8db7044236ea189c3130aa148a610b8ef89d173a2c11c510b86be442a913c3b1098204cc2a84d4d9a9a35ac74b81b31d5d3fe61d683af1ff1489629284d8a20b0454284506185b64182843c495210d2256254889485ff13541eb42fd85fe14ec17e47638c1644123aec75d0a5e1d8a66cc6570d5d3326297853b1ecd31263e688c90ed124d61b28c48926724cc49a859e93fb17740e285bd13f9062e1038209001e062a663c0b915e932fe66c8cc7197e08846645223a00e1062430c17502e60c8a0b4c16910c1488602c8082a43f1634105518da31a17ea90ec38506121daa0c5c5850315486e8238f76a43317740d34cd7998a335c10f8cf8a42f04b48334cdb8c3a1dea66cccd90446087c6844cd999b2089466d45018a02157c27987790ef61b3c3a15101884e1d1c880521580b206aa909c63303f548463438bcea41f02dc5dc520d8c62198a905c35306ca2e72904c3531535481e02c81a8a40b01640d2520380b248062ee81a8a3ff1a243438b0e96232c443488b3c95030d9c1b18a80950f02e405a8a86a1031c6484051fd8aae44e28fdc353069a0d1c56151f98abe1dea8f5c05123d547de0e7805923eb178c0d451f380a2066a8f8c5610d3947be2e785fca3db014c12991eb8baa06628f4c6a3239d479e335859e9f933f2401a804ea3c719148f151e5812e1a7a8f1c5e30d414786351869ca3bf00dc0bc51dd80623d8a8edc06500be11b28ecc5cf0b52463c8ebc0371ec547562068fd4a3a71a443b451d187ba11fc22c51cf8c7219d28e6c69507ca11aa8e5c429094a19b41e6844aa393104c2dd804507ad471e1298eaca38314542b751478e9a451a880c4850d0e46fc3b284e309d215a48808456a37f2314463883f121e115c27085689dbb377474882231e093a2e12082088c2f185c3a14df3911a21726eacb230be22c6a6a6cdd5038206d46a64dd5a37e35126e6cf031bca087c74b4db79baa) (ReplayFast.packedGroup 6 0x27ac931861f00d63e9c95d46b98e4a1ae43bb47559f4e154235cd2f3260e15741fd87550e4a149c8e88a1b11a20d4c52b91a70d722324326865f064e20644fc928f01f241044f5861f26111d5619586b887f74c1c97983fb0eaa287a21cc6f50aba0d4c3a391a714ae230430184392566132c094812b007a03cc21e843b0f5e4954058878094af0d4c84547558eaa1bd4512475594ae157451283b526150fee98392f307f6287c9798a2322420d4c7fb908a87f74bcc50f93070aba123c1fd865524dd0fee9798a29261a123c290843709560fec37687590eaa48ec26d804907aa052438883530b761ed43948f3e87f712ac986865f07f6123c21b8a1b02724c3c193814b13f20d4c8458a03119202d440c904124aa27ac21e825f1e36401c788530f8aba1ae2986c48f1452148421b84ab261a1bb491d84db00920f542dd85c11eb6280c3949270a61b15748d3c353234d0fee247855d0e920cac1a2851b0e22468435c87b520e2230c376872909d620a41fd530b86a6422c2f384ca88b311f422c530980d6097c97c5121891e109c8905307a5e62872982cb990dea2e42981c52109b54c06274903ca48b149c1ef84a70835407e1d7901e87f749141fd52f38fa64bca97fc7bd10260e1a41cc7ad10714bf616a8bd6a5f715cc73752f9840208f297bc36717114bd629092eca5e7040460487470e223e145c443898e220e22894c4a707be149c8949266a5e317042db8418a5df01a493352ed8292136a975c8130709228616d851f0e220d4c4504443892a029c32c8442a5d3499c5fd52e787661bb491d52e5820241c45f44d8b9b160c72925c42724954b8e8c18178a5c31bd43af52df902214ec5ba511ba1a6446a96ec54d02950cd60808334a5b72e840a681648ca7032c3f18652a5b3081422f52d78d3e4af496ac1370aa14b4e2a7814aa5a316242cd87048357093c0d552cf8b12164431252a98b064aa291ac59b0b2e0ec491a52cd8b12164431152bb88621542919c591075e165c1d89232a52301540614ba182c62e82881c04b22054276077907897430e945d04f0f808e3fb25d0c3a7144e0dec0a6808b02023c3c388929105aa2e8495d80b50d124272948cf0f25764a42450c72d1142032c3f1903120cd4a461ca8ef29e1f4a441bd814d011610dc1b4849517261a8c05a868906ce391478591871e1d4b2e8ba92c99faa48ea963c1011f094b160d281a700c6093a961c52109b6420c91f52c18352018c16252bf8cb2029c6f352bd813a083a106c63f04194aee1b38365174111160ba827d0f051106220852d08894a4693b929114854ae605a8e44a56f4abc2e085510ea219d22f9c6a30be54ad62e48f68a567144481052b181ca0b12957c5c10c7a19d2956c7250ee94aae31f8674a553163433a44f9808e03f20c0c7110202060227bc4f709f20b12953c6e10ea54a964c3919ea547015404145f38be637528d3c747234d4a662c285950e054a5694c8a26821b0b04164810d051506b60f581ad03e149e608090f0a36b0adc15a8508a34f48f484550f98dc64a224c3c5870b2a19d232dc42708f21a448df876a8117196c8ad808a857311e48da408b8cb6022c15c48738b8619fa045ca2701da0b5428f83650115196e4c382b910e643e428b87110aaa15ac42b80cb0926196a87cd29524f243e428b91a6a1f3145c0768f6b10b61ef482a88590c06155481082dd0e223fa41b38b9121f2098c58150f98a2e03b47b5885b0f7a41543888fe906ce0b74581833706d203ec28b87111fd20d9c17880ed1ed6216c3de90550f8e04e4080811f00d20b34491807721f22e2c37685230c3e24440f881ef079206840cf867f1f4e4984950c201064149e67b5810110ae1f8c388927920e20d9c5c3528da51a422a94fc1a103dd4a762e38feca5370d7c1b38baca5330b7459052839fce4a0a949c5bf0e0521ce4398a26a50f3e1450842b985722aec15c9287144d4a4638886db016a2842946c36714214a1e15c887390e630ea93bc10120e22fca8cdc56107be3e92861d19b09b521ce3a3871102023e145c942f79f0a2e8215cc2b905ee274443990ad156521ce560810305aa3dac83b885b251a2ae217bc2b90a2e155454842b98572274415c9291155e3dac42b87e30e222d2454b42b985720bdc43950b1a16207c2439c5170aaa287c245856910ae032c388865ba4ee280a1ddc35b242d0bde24992911ed6215c06585170aaa1c445bc9277170d0ae61dd89d107762ab439282f71fce0ae41e4865b0a2e155455784930e221d3486183b986ba2a5a17bc3ed15820ee43a48ab90dea402419682f687732ae437a8f6b0dba0ee443952858dea2fc21ddc72525260eec7f382b90792196c94287110a2e15542b5913910ae124c0659286a50b3dac42b80cb252e1bb41f690f88cb70cdc09c836925090eee32d83bb0a2e155424987110ad2215c0659277142d0eee1dd8a248cb7196c94a529796f22fe294acf6b10ae1f8c388927906ce2e6232dcf6b10ae032c1f6865b21f21bd45f8921706b62e4287ccf6b10b21bf442b80cb0aaa2de487c465b9ed6215c06585170aaa4a541788f6b10b21bf41f6865aa1f31d1c87c8872a52b1bd4249871124ee2e42439c8590dfa145c2aa87470eb6197c43952939432155428b856b10ae032c5bc8bd525230cdc947c1390295)))) (q (q (q (ReplayFast.packedGroup 6 0x469642b80cb0ee246765cb90d71455284e28c810110b61ef442b80cb00ea49fa42fc85f10ae284c08491a5145a280c38c919ca34b042428c87b7208a14bc5cc87191f09284e5f390971431217e06587e310be28645c291a5142549ee6169097144549562b7856d0a32155c516520f86ce474a8d3c7510d264082895c01d00460ebc061846c9153081406580b702ae055427588a8a1af0d9c50950d58202055a84bc519208941c62b7856d0a32155c53d50218ac210a425292550e1911e623c930098a715940b24b69a5fa2872329c2db144113ce27884f28c23332408085170e22194c5b444f389e6362a302c6110c09313e1ad8c429743155484b913a965b0d9c8454b1d816a483a302c6050b3d2a36216809e94e70d3c93d4a37816e30b22f0c5e10d35233e2b28778860b155c18248ab81962fa489d8b8890934cdc0a547cb885211ba3c8c49d0add18d609c8a8c8a7b040483044e7865a195c25ec7490aae41141f7c40f0ec10eae2a984ca829f052c1938382820b05342b2808b02c903d621484a5089d03ce1978386811715940a6837b26821a8c04583ef14420fbc07987110a2e286c1af86db1fd22122079d34107de22ac3e58a3701e629cc7bb88571742285a079c10509ce0bc41f7915b0e22145c2ab90450e8e3fa442b814f0fc614f43b283ab0c6a145c822885b10aa2164301890f0aae233c51290210dba1bd407a803d0e5612f407985cf0b4e1e4251bc33706d24c6c09c87110a2e280c1b38ba11fd2215c470856f0eaa121c53647cb87de1c4428b87cb140522ae8ad87110a2e28dc7f4836714090fbe9a083ef0aca0dec0a686a30116040438885170f962e321f7c10122b61c442b2837b029a4d04351808b0a2e41c409c8337163a0fbc45590450e8e3fa442b885b067e032c10287e30f7a4c6c3b28a950d0226245ee8b15090e435486b8bd907b644aa4c4c4a50eaa0ebc38648ab8202456c28b85651312262c3aa8c53090e02dc2b7885710b6032c10287bd21aa22ac54a8c4f07b62cb4895c4af0786148c5cfc61f08310fbe08087110a2e1f2c8ad86a322560fbc5cf512b82021c4428b933a963b4d0483881010e22145c39287cb267a411442b885b01961ef454a933f163a44ac1d692d109bd44ae09c833706d24c6c080875522562e3a58ed04510b61ef442b820501960cdc09c810101da047c0348077163a47442918950963b0da498d8755163a469c5c54b1d963a2c6c24380b7115612bc1e1852326294cfe388933d0a2e04049a086a30aca0dec0a6808b07de4cfa547c429151d0fbe28b904510b6215442c860310ae1bd4395872d05ba0fba3aac4bf0ac210a425291cd0ea940d62b09034879f0f3c26c51a7895e187c8d3512b816e44aa996c42909424cb2839c49900ee41ca87fc0b721fd4d0639285650ee941c638881010a2e1f2c8388b86a05f465c57f80ed205d4cfe3e58b90a67b040428b87110f962e6299dd15b0f962e9299cc6810d5d4cde2a684508ba3140c03343ef8aae145c25d90210dba213401e85a70ba20fbc99ac5fd077a207e40f88708f231e4442850b988521284998844f0d0242e293fd27f023d4cce32b86b2a0db41b40a5513b825a44ea998c429094244528e5c561239a3f623aad1cb0ea93e362528429239a15841ef90c91fb219b41e28f8c9fb3167c7d38fd8a65f14c42b4532d87861132995c7c9019620fc42b91b6a27702d489d52dda5ba113275fcd931d4a06cc75f532987ca142232dc5550cb53f3e2e08fcea64f04e44305325943a0b7458c53238a5a115a17fc04905fd4c860cf8066a63f0ca41c1508389b2420c26d5119a232205a98ec04716010b6616c82db13d52d0628b880f102e1f8c4878b40a49f067c927531b82ea05cc18d5319808e4a7298bc3dd08ee0ff298ac3db08354c4e2e085bf12214c462e08676a61f0d9c5da530d8b1a19da985d08b0bce498a836c54d20da3e7a984c5990ced18ee030863a9ecf155c7b351098d9e1dfa829c51120a5123637a848c968345b485b4b2d965a456c5a04897a21211323fbc581112d03d60b680e10fee1e4407a80f3007a1b72983c58900514b9e24c80dca5b70804191510b825a442a95dc32f07054ace2da8fdc96eb2dd4408526f80be030a5a2c43f25ce1d6a0a9cb4502a5497e28b83530e22040492f8cc916d3215c5b49024a4d7145c82252638ab64aca92ac4fb0aa1469e1e1841ca303156c422512186561d24935875ea19f1ff4822507f8ce2113a822c5570ad50e4e28b8392915b4114456507589ca433a2acc65f014e444c469448d891a15626c7c7470f690b4e16982db1431356623c907e8d730ed46ac45598ab20ed42f886b888b3109c22c4d598a22156426547af816e109c3d74ba1816a0d9c9294a8d8672052a1e8c5c107a11ae628d86b8941f30bc37a8c3a91a7157419791809147157442243fb97420fec96d47ef816a228a12cc7ef04b1228e05b8a0e909302d450b47af82ae434c22c43fba5e60fec51646b9899621243018d59114641d221ccd8f0e590fee1fd930725e6289446988cf0a2210e21fdd30725e60fec51180b7084e0d4c52b88c5118e20fc1e0845909d6055a1fdc72507f64c1c97986b90eee1bb491d83c91fce03e40a288d10e4a149c8e884bf0abe280c3888747151a02d49388f851436426c16c80ff1432) (ReplayFast.packedGroup 6 0x55a313c139062a362a312c51d22c5092631386250e3e092279fcf431ef23cfc3528f409e873d0c7a386ab1e913a46748917b1d913a0e0de81b71d05449601f91249fa307647e8538f8052050495051f38d26445240fc15b01910efe01785a507ee13241df881f0bfd402e01891f320163d8a186c139061a362a9b5c1d526d54e3602081e1254506760ce92c4a71716bc11191d6a18f1a4405c90c70ec94e2634384890e8e421c443903d840a1f8c81e84e90ec94e1e170871f05894e1628c8fe8a7070d9c30853818b0617749bfc70b0e8549fe93f88baa6fb1d241968a74904b1d1c41250ab8a2e42aa3fbd11907051be63fb86f8a6f713a422f509fa13e167a9bcc4a30f9506a603281a898db155c28c911918d92dae1a1838290ff203c5b5887f0fc640c627190308243040c16a8120968f0b445a353778e220b6c3da537581c603f29b9d17122ee031a825c2db08720e14276904aa6e30d4c8b6905ea6df19b42cf536d91264b0a157c43b07e60ef20cec2af03394dae1178188a6d318cc0fe4dbba49a2fa26dbc017001e020a6d9cdb71b76089410d8db2a41b1a9c90653678b5205fa9b2c1b102fd06660cc800503f53d562b98f5498db0b44636516385a2458a7fac51d1fe94d8e42b87e3228d4d86099815ca6bf0d4c879903ea6bb4d6c3d984b8a6b714ac29484b8a6b3006400f80c6a6af124c0538f75260f470c06c43f587ea4c0a6eac16f260e3fb22fbc193164117ce2f98dd50bee304a143c6e3050d4d3621484a520fd4d160f08082a65f1f440bf521d890e2eba76ecedd2439100627284eb0801046628e84eb02321002913c563244d4cae95e93118fca4682960c4ed11794af628b856ea55f08143f190cca4ab1bd445044798fc6081434884790ec948de235846f07ce030a382c70b244a1c12917c04303193b769178de7043e3b72917c2210446377290ece991b6a089476e43eb849e0faa8d4c37b05a63dca8d2c6470411467625f84c30e152dee1a88b7aa223126c91b5107893248da87fc3490709434e1d282e8a19b117422d84e92199406e3b58ff708bd3f16348921c8edb055c0aa84eb09da14e429d845f1fee1db20e3c2a9038d3e5601685a3087a3dee1fb83bc995708b443941c7838e069264cd111116d31c61a6900f248531b61a0901a98d70b042c787212581318e1af835318b9303e0ab815509ca4cba270c7c9265620fc270845c975f155c2b64b07890e22a6454885721a529c600d80210185221638085251109119e2a68466899f143426743ab8a1a0eaa524c721220d291622392ae9483192495e4a3f85aa3dea4fdcfc513f528ee24486b09017155c40542b385aa0aca299c4830a6521e60b5887894274c442264a079932281c50991390e9a0d7c63285570aa6215c8698a3b144a4cb45364a3ba34a3dbc46387690d024cc46554a13940e326489c8c650aae215c9a78a5d18ca215c9a791390aae3dbc64b4a07993229c451d885f147e284c5208f77140e215a509ca3f10be284c24e8c711eee215c8798bae942714640a6856502ca217c2b7885721e629141cf8f95015612841ef85190a56303c5098069084218845834a4590be318a51fc85f265a31ac6318a45147e292405b855721f64d0a635c49d090e31aa631c5190ade215c065820521e62ebc87f8baa9477217c64c8c631476215c6368a07940e43ce1b391a8a0e317d406d8401015641c2636c10110be32646318a3b18da215a838c3db09d243cc2394c63893a12646314c9994e205342b2877102c931b6065914b170d28ee9a7856f0a3228ea632c12d0fc6032c3a6922e94e3217c0828c65196231b442b8f770f6e29c2636d13918e61d1c9a28bb098cb31b442f8105265a41c40658857269e32648fe8c64a0e304148ce4c6d90be0414636848720e2215c065910b148e49545d84c6d98da47f4656527d8bc6090a8d4c0cb24fa4d12869c0b7090e4d342b785310a5a13840aa90d323514d5604b926ea6a741449a153518ce211429a7c49923814d36243856d1152215a84dc0b52135495628c810106ce1a4405d9254917b22f4407516d81961f8c3b4876b0a7648b25b5c353101e205c5b587e3121e45b47cb534b859a1d0a9a4c2e30e854d1e11e8fef046d4d163f180cb06ce3e5c8a5534390ae15b240ed093103a15b29a0c027002a03f299fc0e509f136666cc8f6ea67b354408f533b8b7e1c2a99bc3b1075a1142222c27f08894c563a3876098b3409462c530180ee2ce297ec4c509860a22968c2cf070946663b584e923313dc67b88c2aa4ff243c8225099a3a6231c05d9098a4f70f9423650918f4e14c48485255a656055a658c5570aa632c2664c3670d1233243b488c7234b243c1e087b70a62419a812c51902020d9438c8a91199214c481248058a5620128a2c52509b5217e42f814d0aca05940829145145a28a42ab849d0ada215c3f188a71405451619b81390202146492a885710b6032c10287bd233a49ec24e914b234a2c0c03a9144a34b04048a590ff171e45140348077171614ac31091a4a4f7452c5ca5111a222231a92ac5191ede411461f407380e603c408f51a587be128421048518de21bdc4284c0f8202216c3de8857019649fa42fc14d0aca0594082885f066e0da498d8139029a46947bb925508ea121c24c927b085244ac3aa8f8d181d)) (q (ReplayFast.packedGroup 6 0x146493c815f109a262c486897f25760d44492484d90b61ef442b81031fea213416884bb13352136081871910992e7e4bb8535173e23c62b2815f0ef514d629a8015003a021451d895d090e159442f816511e201dc3b8895d0b2e164434b84b711f21a1c6cb4535947614644ae8487173e217c47c87910d0e215c29a92ae9ccf48744ca4b9f895e3fe251dc2b9128126ee05d93b893630d8c9fb49318d220d8c7334919804600742f8c0c7206d0ae615c85f088ff1bd44dc42b988fe0ae44b3447f820a11fa47dc9bb0dea272246dc6f513590ae60b182b88a6b02e4473447f91de057c15cc5f11292257423f82b911f6149c46d85f1129214d44ae83ad075e058447c88cb09120b6c2b9841908364b3c0f381e524ad23ee47d85f112924f2c46e48fb8be2252447d895c91b725744a485f111b623ee243932a91bf130491a48db8572259c46cc3ad002a0ebc00e8527173e12cca0945f18a6a3df223bc6870a650ae623b853505721df223bc1610572252429a895d08ee23e44e3847fa342231c1e0910a88ef252429a895d08ee26ac47d83dd09023d9c34388c5107e454a23bc94912ba11dc47891a10d0e23144468a3a88ef25242cb82b90b221a5c29a92cd08ee17c44ae8023003a03149184477a342231c1e08b7911b10ae64a482b912a20eb41d884770962113223bc53508ee159446d88df07f6058446544778a6a25740b0847f05b624c423b89189263439c479491987ba4994477447f87ba26cc47d847724c90ae64a8896708fe25744a485350a2a0ae442b82051362246405c89309233145498882b888ff25644b3895d08fe14544a49279123214d42b7886310324e8c99589309233257423f85352656246253ac34314e9504e041841aa8231bd44cd5351a47e45d491d51d18a42474251dc5f1147549e61d683b126a12e7e1d683af0a4e12cc5cf5265825a0404932522b88f224a27cec50d1f3914d629a941112f6259c2ab91391292057c4774e57825a49e2728c55d138938c67338e31071e393a49cc103127138c67288e57052638c26d9d22b1b65504629a8163129114d629a88d49ecf0d1ca0648f78d2202e46a0453592ba25eca0983470e9214d447b8101025a42647b3892c91ef1d241a388f70a325044822453592f62574a09876f279223e43438534a827166c17885970ea6489aa08c8570fc6474c473540f82c2259aa06c74d0d0e1da2a05c76f13914f1e0808345278d50261d683b108953c2638f8f08a80f0b6c38890528f0b145c3c24f098abe14a4784522f83be48baa02c363104d500e38f856302223c227f1c5470a821422330c6310b5e19847f191dca60f4c1c2b451c3a386441aa00c33706353dee0808f7a8cd319bc33453ff8f2e24aa9fec15b25212c2e099903493d34ff44f4807716154ff603a807914154fee3a690b70fca46e29fcd04509c642229fbc519104d2e0e5c7847f171507a60f48b8303e143fe16890fea5d74bac09153f585b60cd280fc421083a0f1c80f53f385b62d8a9f8c1b11ded4fbe0b18b54a7db15cc78553eb85b649b229ec0ed0a794fa603487b2a7cf0d34968465b8e32196a9f2c7b91fe9211e1da8846a33302042959150a07f0d3482882d1207d45ce632905ea1d7122487550f18fc608143438489233143ae1a990cd8d0e433405b876c8a6b1d1c19583470a67403c3b444ef8a6613bc29a90f09f3714747cd50e7816e120c1ee810121d63fd27e5d1ad22e53dee28e807721cd23962e288e487d73f2c1f5403380663dea6a7ce831a9d4f8e02080fca7c301241e953df895244528dbc51900ea121c05c80db0f4e1ea4102885d236d496e92d8b52a7bb03b48b14d519aa2458a9edd23701914f6608d802f00f9405e2e785fd10de2d9c1238168807b00f480b53d784223e8a8c4c5ff231201f29eac72914554f4e1f68084a7a30b6c1c2440188023fd251fc103147d29d61948a74a2db0d4c8b650cd8f9a23243e4883f016e1a1c86653cfa7763e0c7f053cd86a645b481f407189c6048a005c07100154f2e16d925c8217042c28453a586a64e929e4c35318ca0cac82f53c7825a0cac0a953c5a1e61e9c897445d87ba120c22e508d8d224232982d305172d4dee29b937aa787470c8aa53c18aa6155c61a50cf8656433c1c148378a221bd43888836a77f1c7c16347858dea1e1283ac2db20ea4182824d04902394ef631093b6a153120c85450bda17a03b408e811f0e5204629ddc0b527730d9c0aa537d94e63f1c89f5317876a4c5a32dc3510cb54b9e03b92e6a5d71ef497547ab8f56205a3e0c7c126f94ede2958420a76b118434e53b382ea05c41604f7b8b4e3dea9d8c009000a0a4c13c93af8afa066a0ccc5d50c6e091c0cc4e85a75e3a140dd8ebea75f05dc0e08ebe9cd339a473553ad8e221daa734cd3b07ee39a29d5c10507f54ea62db8674a74f0cac5b5500d8ab61bd48064cdb99b61d0a9d2c747065e403c85b53a386864c7a9d0d05d0ad54e7e0769302a73b0cac620539b80360084063539995820cac557462d815218b40fd539789860a2a9cad263157119063208ac092bf257c4bb53938132031a9c8c34106922a6a410c82101514c362fa8c14a5330874743517b8b064c327bcd29921413b967728c068c831bd455c4357974e2a741ab8b9c8bc3142432085e09e8f1b4c1354f439892) (ReplayFast.packedGroup 6 0x45c20aacff7103e0e440ad9269131e108c2b882b50eee1b0436586a31faa05bc86c857302720bc478482430ac20cfc0558e511f1643242358deb0a8a10c443e85090e1e1c8c39092890b3e24442d080fd0c6a099489e81af06460c9c3198ee50706203c06587e321121d9c29d81550c822bea319c841181618cc7ae8f5f1d86366c4c58eea8c6718cc6c88ee71d7a024410e8034981737247048e0f1a5637644c5c3f9202d18ce3198d5f01aa3ba2420cf591dda38543198f60856b056c93490d90ae215cc09c8f0904860e4440f833f01561dbc4c9826b04da0ce417188410e861bb473380ff0a0a0af415a887d03da025c04c832308d61d14340898b182e302c6098b8b1566421c879888693173e747fe8f43091e262a7a1cf4313cd3ff65338ca50936262a7cecffd183e288424d8f9c9ffb15743b488c1118e1bf41e0875b02ae195455e4f9d80ee00aa733c39104da09ac09c881f0ac2399c7288f9d0a1246747fcc5830b0a1a62733c33902b63c2440f831506223f8c16383e5038a399c7d34ff782b60e440b24f9d903e056c7288f8b1bd60b1a7c5c05f24de025404c8e5108d53df625f85509e13007401180c29d5f23143d48fc301b50aae15582ad1fc539c61c8826b02b608fc9aa8e709d57445439a8e8188624a42738c39104da09ac121823f130207b2733c5bf047d39462b084fb08ca15426f5c561236a15142354dbf87ee30526a2c3071491303e1c283090ed12b8e24780db22aa01dc4fb42438d9e090a51dc8f306ed090e1c8826b04860ce4211498f8032007c06142438722056c1ba839104da078c0fb815b06ee090c04b830f0186017416389930eed090e0ad839104862b8c13681d904d649a440f823f0b6e263c0b281451f620e4413681d904d608fc2db85610aa21fcc2518a3b125a48dc1f280211f4d263e0ad839106ee0514934881f0762152c218842f08ca4c9c191887d131e03940b28fb901f9090e1c8826d03b209ac2eb8699048602325cfc54902952d3e61a83b5182d2b8e0ad839104d618d41ba4a49802e00840118fea88470e442114a3b872211ac2518164933b18e47fe499587da448a01ac637048e00d24c9c71f06ed264631b8247012200d68f5803503f50c4e18a8312931f1c84811498d9bd637824c5cac100ee4f145cc46b98dea1ae24c2c0ab26c121fe1a9887e86af47ec1ab49838a3a41ca09dc03f0275048628f81209303025c9fe48cd8a3a23322d6c52126d90abe2d682ae86970d2c9c8497f8aaa3e7243cc02310f118ce10e863292fb08b45a749778aaa39422d8c42f23e500f62d8803c925b0ec44964929822624a24aed2330115119e2a28466927341a404548058ee220123c1d3b30f0524ce32292d6925f157484a479981721e62039c51300e521e6010912c8c6718cc43c492da256022a16cc2d9264924a603f924e924b1d947fb845c923304b489d87c186b61f02486c7a70f52032c42e8c0e91f34f0c7c448f38e9e2922478d18f02f1239e08d807c827716d409d817c8cc7123c24d866291c316bc7b148dd91ba3e2c75588dd91ba35840dd8ef691bb06e40db8d6a91b7237446d8e8f03723a5a46ece811d5606fc75748db836a4fc2454c5af23b9094e6df8de904a6368a426cae715c61bd4572482586a2209223fc3672131033623f89c4811722a442680cd02c6022c4e288dd02021c443a38f851259233624190ec915321340a680cd0e4a25742cd80230b12007445488cd134626748e8870313361bd41fd80c5133202dc3bb84b11ce223642418996919b22a44b38a3b019a1c948e888db109a033447087d3274a2332470c7d311c1236e19c8139002a009c54548a9909a0414066484d915221344b348d78dea400a454c16111dd2136477815f019a1c94467465b8d220d443b542b991b6269a066c0cd0cb623ba066c0cd1292058c15c40cd92ee0ae4426940b0e8e0d4c15c8977019a3c2407f895d016e055c3e688c90ed21dbc497484da1d62572066c9770572257400a802700460074066876f21d6261234bc48921990336491895d01760dec00e85910046196c066895d0b2e1a841bb893085730ae44b3465b8572503a2b6c0a71c0914d628c90ff0ffa46ca270d2af268511e60df8d44857314d44bb895d057211e424385970b3616442c4856d11fe1384499456d890e15b445484e106a61dc4494456d8e8e121c479856d0d22239a2b6c555084e46fc81e876510ae138c2b444798aca12d400e8023018a25742cb85910d2e11e405b88f311f2213447f4479890e24bc73742b982be25dc29a8479134625dc29a82b908f225742cb859b0b2216244da89191316196c49942b98572265423cc15f12ba155c243856d10ae11e44cc8747245511e64ae82b902be235c2ab84870ada215c48c87e311e2121c2ab856d10ae1f8c3a3847924862492478d2431305235e4c8898d1cce215c42d87e310521ef447889930a1a490c4be94030a56235c4c78077262d23c61d685252806235c912897d0a324f72270c0bb0d220d9c270876c909b155488045f1875a0ec4357864d08a114d646a895d090e25dc1d685190a6a2e7c91387450be21494912940301da057c2b78857109a1f8c4c087db132d213642d87bd12723e6a2f8c5351476007401189510be225741ee853511e221349a748f191e214d2426c8631032))) (q (q (ReplayFast.packedGroup 6 0xc0c31c859f0b6e16fc2e08cef19ea1d0c675841f0e520fdc63b430382aa339c0bb8423047e2d52152c6390d350a360bf8cf304771b0434e41bf8d4609b20bfc68102aa339c0008cdd0a92151c26184c5074e05fc674832106fa05b4146828f071608ec1528cef177206fc2e786871612073c181438b800233742a284fb08e611ac0fb86d319de3d1c2d481bf042205ec3ea880105be1c942b9877c82ff1a042a284fb02fe0e9c0008cdd047633bc0df85cf054a2e3c3438303039e2c0a181c1bf0b5205546738177097e32dc01893670fb220342fd85fd0e520fb41fc83f719ea33b467586d3223a0c0c5dd42a5847633bc2e781bf0b520554673800119ba05dc25f86910d1a1a2415281cf196e00c49b387d9101a17ec2fe872907da0fe41fb8cf519da33ac369911d19060c0e22482db047e108c4ff42a5837e16a40aa8ce7167a1b4c3658ced084633c40bd87d90f2a203433185fc8477000466e85dd03a21b3c9038cb7037a47fc588417f80f611ca0b6cce906fa0b3427e84ff19c60b1417982911885055666f816d196e0524668803b0002337425f91f7039e33cc0bf8cef0b5206fc9b385cf0fb2203411d815519e21a942fd87250e0d08ee67782cd09fa13c467a87430e522c920bfc1cf240505b60a48cd1000233740de811b13d605b40bf81d119bd05fe67a82cd09fa13c4677874327a905b66608155019e332c0b685c5233905b667585b5198200dc0de817f0fae40b40008cdd02ee15146788451044610f47ca8b5919de07dc11d4001800212fc0b685b50b5233ac67791c9073633020b6c16d1981065e35e819583ca09b20b6c1b1000206543e78b670fe21f5c0cb8ceb007e0f4c0b3816d064e152425f84c527c6052a0b6cce707520e2c0a48cd10606064416684fd09fe0b1c6718293276203840b6878f05e2014c1528cca8607130c262830305150f4e1cd8000832f1f644068001036205dc660857d032e339c10f839b098612fc8e48cef0ba60f4c676840d07da17f42ff86ab0e4a1ca4678929319e910362a284bf0ae90f4e67384bf081a0f4c886844919ea33c411f9032832f33042be87d9101a06c425f819710c232dc8e4840d214633bc88683d70892174c67a85830b0a33c439485fb0d461a9434c8cf290c309e4000457d800201141cdccb704f3033c665807b19bd065e66081b119da09e4022819684f333b466087d9101a151425f827919de174c1cd83ed0aeb225c1e9439b8bfa17fc35186ab0d521ca466f8cf119e633d42df8233200909e625f91c9032f035465b4195832a06c425f8278800306c425f80010fba1f440cb82798b5e16cc2d48cf119ea33bc66091df0422337c36387391ef1065e00087dd0fa206569b28007806e3302000cce9052a06c425f80070fe21f3c000906f033633bc2ba9365007e00c467591c9196d00060d884bf000201449b29367196e16d467791c919d5001e003819719bd001e4c58ce719d20a5427e82cd09fe064416481b10afa218467182791ff6001c0ca834319be0e6c5eb486189fa0b3427f819105924bf20cbc98b19ce0e6c674829509fa0b3427f8191059206c426184c5032e066c003886119d20a5427e82cd09fe0644164827506862f5a4c5cce9052a13f416684ff03220b240d885490a8e130c262832706420a3467182f304ea09dc00393ae90c30a246714633852624da211c221042633c210ec423043a372c10d8ddc843b089410e8ec88847379c76982191e090f667ea931912210c1e2e7803103820fe447842b5a3ba0fe48c742438d12421a03dc81f0722056c03d83df04864cb425093310d820f641358777277a0dd431a91712521090e40f807b07be090c0ad92690ac20e440b284a724ce15c420c8eab00aa4d1495181d70d82025413583750c6a0ce473892f1251612fc3f9407b80f60e4415a8779103e10a41c884a30eee1b2c22742b5903e10a4121839102b6264c7fb84a30ae21dbc1ba837704d609b431a82e3089a0bfc3a141558b7e467203dc39102b60ddc2118ff7056a0e443bb815508463fdc15a85710ae6056c9348391103e1b2c03d86ed0e0e12fc96180ed02920c1c3198bfd27562ac2319c6c102b63c249348391103e0cfc31988610a3e412a430c8610ca64eac4e84861870a203c3f190b68c6704e42b0833f0a761d14728855110c237ac218832310fa0c74284825f0e1e0b6421c84e50a36147c80a89d8860f301c183874718810c1e09c8f0924d2158419f80ab060e097c11f8173012e0c5443e8e510a121c3c3198a5b14ca29ec2478eaf211118ce319884185ae2c92319c8bd07090c1e3138db310822d0a03dcff70d821b2c0aa8423056a15c42b981390486056c934881f0ac20e4419f830707a60f5425f92c30b16052403d8f7d06261d146d9823f16aa2d0c319884194022a4c9f983348c6742dc4648819070a0b6c4fc407b897e056c93490d91e12090c40f856107220cfc055854b086211947c5887d0a121c3c15681ed0c6642246208b27145a01ec60b4633918a23243d488190c6630845718c148c670b641c28b1917f601ec50e430791e63c244c792690ac224442e580fd060e1514218842f08ca030c00d805d1f010c1e09c926908d648dc6a28e5082ab108c7fb82b50ae215cc0ad92690722207c7ea87770d8205542a5874f060e48dc9448a491222) (ReplayFast.packedGroup 6 0x1d1c16d87110dea0b0c82944b78706203c40b87e3121e4fe2225c351077f403c8454361841644f410481430aa10d5e8fd835586ae0efc1aa836115a50efe6278ac4859f0efc4f682d7059e28d221dd23b117e4c0a20fc51d10521ef487183fc881b015423083d087a71a9443243d1812e031a1dfc3bf13de27b44fb43bf877e2ca416a8b32877f0b444f68b2a87470d441a98a9e872f16a40e08f62871f02440d9821500690236046846a871716ec7da85090c460d0629283d68607149428442fb995e45a4286851314ed0abe6be8d5505f635ba150c1a105910a3694492c884f30b6c516426786822e1a0f3c34306922f520cdc5212185063e2e38704831b284c33d417f898a4e5a0b6c35302cf48b4844415586ca29f203ec2f11ab900f680992128067343c3ac8d10805f0724903400783ba0632000ccdf0002334c26184c5000e32dc017822f1982339c01981d504ba339401e828b04f205b201ec007196e0004669802f198208bc2a4854704f20c82019c00119a600bc11785490a8e130c2628033007a0a2c14482a1064100f60008cd3005e08bc6738ce30a8e15241918033046233c46608545113233ac228843d17da00f41798bfd071e33a201ec545113211441958c2280670004669802f046233c41178ce7006633d43ac8b2719ca001c65b8cc1036e070c66e8cef03ee033c66540338002334c017822f0a924c640a5402f8002334c0198b73000e32dc0008cd3006645d4668802f035e07140ea81d919ba339467780510ba600f467583f711ce1e6c5b3819b051e0a4c0c78ce2807b00047d18cd28067001c0008cd309fa13c467a8033007a07540ec8ce519de1d0c39492b519de32dc27d84f119d6107c6df403d80024c7466940338002334c2a4803319ca00f467785bd26d6052a01eccd10002334c0198ce503aa244c67584c9000e32dc27d84f10bd60fdc20f83a1198212fc5b78545014e323c22684510d9a09ba019c007196e3344017800119a612fc08d8033035e07140ec8cdd19de01442e985a50e520efc675887507da4622019c007196e046c0008cd3097e244c67584c913ea06dc0e18cdd13fa33ba003c00119a63b140008cd3000e1524117814a800f010c7d84001897e13140b3800127c63342000c0330076001c67785a902ce00046728cdf03c20e8404483ed007a33740da85d302aa1f6440681bf0bf900f60b3800119ca078404483a1000e152427d84ff09e24884022841904da12cc902816505520572019c03319be0004672816700aa001c27881e1074236dc04480c7112a09b2019c00119ca059c02a804500f9001e0b380070422000467284bf03ce4724675803f0b6a00cc668817f19ea3f743eb902d02d200f2019c03302cd05a61f6808882cf32dc0b48ced02ce034c6654167996e059c66f81f719ba06cc181803102aa1f643ca87d7205a05a4676800119ca078c00382110a8e151426184c1097e13ec13686c70d7a33c4679846b0c9616bc157920d273618146758437114905a666f800119ca0e840b38cdf0da200044418ce482cf337c1338cb70062001c0008ce502ee33bc2d481c102aa1f64406816907da0fe46768cc1019e059c6658cf1047e0e5c14683a30b9a174c1c58cdc874717ec1cdc7250da61df2146c6a30d4a12dc2308cf282d333bc65b8031038205543ec880d0b52337c133800119ca05a4676828d19e6173c2fe85ff0d461c941d1877c82d305a465b438b839a32e2146ccb7051a332c0678cc0851b337c3618cef196e00c40e081550fb220343e78b670b52099c003800119ca05dc27d84f108c2461c25b841f089208fc1cb826d039a337402885d320de17fc147872505d1099e65b857319da05a606a8cc082cf12fc1f683f719d611241e84155800e08440008ce51ec616cc2d48cf502fe33ba046c5d70119001e1818cdf04d6001c66f86cb0ede33c4146815480fb4d1466f4033897e13149f14007860605a466f800119ca0e2c6778267000e33c4019807d19da1aac3bc872502ce06d40e08cdd196e0164022934482cf16cc1e9415582d205545b2407d86063d1c66f4033800e33c40008ce519be0c0c1c58cef04ce05a42d9816719d600fc20686d30efe1c941cd807d006619641e9d18d07a5103667583a919e233bc2a284bf09f613c4676841908960fc421d8c9116da0ef46478651205a2142003c00119ca337c181838b19de001c365877f0cf61c941cd8437081a33ac019c00119ca337c181826702d216cc019902d10ee17fc1f683f7084632da019c033077a32dc1f6842383c20222206ccdf0d960e6c33d800700023394181826702d216cc2e084490cee33b431c8cf30d5217ec997887084cf174c2e78cdd19e60734360826687a74e2c660439b8606337c0d7826687171d04884430399be00041d08ce4851b088c660417f898612fc2dc873d0e1105a667a800119ca1cec25f870680fb33ac01f8cef19be000467283a316aa13ec2788afd1ec607840e687cf0fae1f6465b841f19ba2d9c816879d101a0fdc2e9816900a2402c0198b7100fa14d42fe4155897e2d8c37a8b5c8003000466f408d898613042db913080030e9c146800119ba05fc67985e302aa339c0bb854509f60c0c1be8ce900f61b042368699011a3d1a181c00119ba05fc67991f7196e178c0b882cd0986130427d84fd09e2)) (q (ReplayFast.packedGroup 6 0x3f5c02e80c482b7056c0b241998ff606624c0c9811e753ade2e785d51d6d0f561f683d48bfb08547e5446187da17f2063c461018d3fee0f183a104d93fde7e58fdda306475a7e5c0372039017e02f83d09f6b1f6440686a523dd2086113809706390ef601c8821077921ce10888729f630a548374fa39c122afa7ced30f15b93e5693a8c149d27174c7494f8b944e0b445f04bc5978a0fec5e84f8788c23eca59bc075166d0e2608082db071127be525807913dd1b1e36389d900f2272a4f4c0b513d11b1e03a86c6963b2c7457080b915392cde03b8b36868b040409683449f0329341fd8a52942b28341fd8a149eff157498a4f7b95be19545734a7786a60d7c62d4a6194c227841fd8a769ef3161c2ca86768c8f191c3a949b18e9a492c46089b0905f01dc28e88290f7a20ba7b8c21104d533a69898ce89ec30d9c4dd869122913b461b380bb1da13d7e8798b8898f731ec32b865918fd31ee645865f18f53cae1d28f2a9ebb05040148fa725413cae1ca8f2a9eb342045fc4f438caa2ff2794cb4917113bde212911e9ddb01dc03a8b2e9dd31a243438bb89d2f3e9c74b482fa1763e6a23dc47b105d3b9e390827f0e6137662548dd923353b4e348847d01724922768c69120351c8e32a8a4c85431c8c1504d5d86a63572762cb7702b118a631486d49d8706141204ebd8402080c3c14eaf9ac6033c7214eaba246090274cc00f1d31121634384849d3310b444b48ada26612b489a901e8e5b22b43964e97a2b20c8247cc49911f13a4e0d9900a9d23190455f456790da159a743c37b05b124460b78910807b085c01e42cf86f60b3a1cbc031072d071e02f81c690f3005c43c45b1895216c2233c53f08cd3a1628d90bc9ce3163c9c04e678376405a186c339061938560348e8487a7173c1e94e0f89063dea704c2db13a137ae3918dd98a061c848654dcb828610b47ec4dc998162a5a6dfd3eb176536c67d193509b373dc455480b915e536467f9923a8d2702e43494ccb9f0626c2349c69106a233446658533101e13a429b92d888bb1a4422e464b8d26080c3254d8f8ac21c8c9944a7d875e0ec453e4345868a054a6bec3c308a535be089819f058d357e24993529abb0d4454b4d45869e2e524fbc34d13ed34469ac8f7e931704fc2b1898a99f30d4425b4cf580ea0b5c091498b8e3e262a679c4bf110a33c67d3909e99df40d43a88fa71a864ca20cec71f0a4a12fc0ce82c499b71c7c29282e319b5096e3f6825a99db12fc98987f2833b0b2c171819c99d711b404544918caa1242674c7970ced339e16b80752092410a672c68126e1338e3a68bba99c30d441a98aa899bf0d4c8b9471b8e3a1c6c3344cdda1e6285a45bc351116d334e67d850899a30d441c14ccba01e196a660c61b112932de16b9042995f186c2958894989f0d446274b6d86a21a4432d937b23a52a66376934a9317262c81b425783e6095a45bc37b069a482c54c4309916e0c245b6438185a20e022dcc4890d0e43c42dc4c9989461c32647c5090353093c0d44c83a10a1aca627c3471759310e089887d02824b6a605c68906a21d1c2994bbb8d120d442994b738ce6479a5b8c4a310952dbe16892ff22c50ede1db90788c6718cc71f469b8b1e1a6a2fbc5f717c104667cd849b02311a6e2ca869a96db0d241c1449189221aba5a3c71106a2363a5a2c4b120fd2cce348847d16652cf62b986d49667491c862445d8172117222dc6af110e222410286fd1f0e116a4c5c98b0a11192e217864a965b152c2a6831e96574eec7c18b2c96531aa47814a9f872a2a7a40ec49d10392c4616b838689cb319442b879109ca138c81c46f9868e0cac37c4b058a961132571c35d27f52a7e1d38efc8fcb1f945d74a818cce4dba2e3c5bd0b8e1d0a53ec4730115292624e8c9894271a448624485890a4aba1c0c34d0a320e044ff8b4694034d8c7b749ff8a5e446237cc74726ee155c28c8789208a3fa442b88590e2a1c5c3f186fd0ed24c542d586310df127f6348892493ef1f6c168906293eb0b5c03a83830f6a204c27684e320c90afe120823726264aaa15ec2bd057e0faa4f6c36701764232417c6870e8e157432a8427207a20bc4598b4493630d7ca0649938d1248421ecd1ad07b24a74941498b80c213ec2a88e51272524460b9917d046e241a473c8db11ba010c7f748bf943a300c5c48c0913622f5a245c48b2381210628c93a085b30b645158841180d22967678e9504263c02441cdb11a36046c6ed48779da2379410c8f0290db0ebc1d8846b0115219674888651d32086c74348659d22088479448619de2376c1128ef890a3191435047eb88d642fc89e846c8e7b1cf494d835d154d1e6e67c8cc5043233823cac59d0e4200a414086ea8e7b4a6c56b47058e0a3a3a26ecfa30e79082610482070b0a137239ecfcb12211306260873d04464a6239ecdb5042e372a384c7091d2500f6048803d27151c2678682171d951c169148ec68d9b04e419046c780ee2a0a331c49d229a3dba328cf832295188e24e86b2818f01546db80c68bf7163c80045cda1e61a242dcc8870d5d16ce91e88a68b5f0c6c3f583208afb1f3446488b682ab2a040aa8b04837b3bdc0de8e968aeb02e484645358b5621b227fc85b10aa2164301851507560fdc39544f190ae3dd2260ce991da608546f342c38ab6) (q (ReplayFast.packedGroup 6 0x2acc055911091fb302c5c34477a49a1d1c47b847727922ada47bcaaf21d62fba458c161088600f455e87c5a7922fd2221c16108851e4e108833c888728b43e288b106722d9409c803d0abe0c9c2b9844311fe23f447b8a5b0cf61e4a52dc429109611347bc917b031a17046788639120713ec38648f795ea1a4c555444396ca0c9c080835326e243ac0a983830d0214c429c880f1022032c41890d5088602ac6119379185922c63e2832711532fe43a68cdf17762aaa3e2c03d187d1e4e578856d892a19642b6466194ce0fec4f34581864e05842c082db20321f4c55745819436337c4e843c98792376221cc42d168909e625889390d6e21b201ec76f04f21dcc01e8c0687eb04b41af8747064e419c63287c511661e4c4589314807b058413c87730ede159401e833907ea10e4558871107f649cc62d43f584f21dcc558803d269a0ce438882790ee64b9451c90f5149d00f613c87730b0200f413c8773156100f613c803d0ee62d543b7855f064e15c40a3814918121d1c1fa86610c8212fc6d890c3247e0c343a78ff3098119863889273258e2e9a320d2f70cc10fd63a38a0921e60d9c59588b30c8214c41fa427984f21dbc45448b591a640ec95d48a982c2214e55f832707122e5a396cf0b1bbe03546b246db8aba306a13cc1610ae20c9c0a4827901561cb419c822911ee1c4436d8a1a8e5b09e40558853064e1cb40c0c9e706a6060482f4279864e09e44548339116a0b6c19387110e8e2d1c80c92090f6923de4ea8e09203122d62258a02915309e43968853829215c4114472d8e5a0c9c2258b428e5b0c9c22593a5139d09e60a48571007a159419382790e5a1adc114872e8f87392406a8da284531f4c114472f93ce0fec1a98a6707062a3c4078a6d016e060213cc3270bd609e416d838710262154388872e84f3279c13c87c28e5b05241938b3d0d02093419382db070e203c8b68228849b4dc44f3403d8ede09343b98c0702c200f2330d08b0e8e230437e88531801190652a900d14a100f6126803d0d961dcc0648b710b03159428dcab107f62ff221ccf8113ad093601e86cf0d961dcc3b7843902c202ac0649267064e338428d86410e8e093412f858107062a4c40886fd11a62dc4577424d84ca0ce41778e8706ea35d412693008c83160457d451b94f61d1c4f283530706203c06587e31f2e055a21cc161007a1b3c0649267064e1cb421c844b152d10e6193872d0e222aac57589e706a2334428d807705b610e440986ed0f7a19049cf811c83030d4c929403d8da61b043b9876f007a060433048538ab64b82330c16110a62ef46468ae514a61d1c08080b508fe32147cc937918ee198403b8d3a90a705842b2885311521d1c5588711258e2e22454c711177e2b9c1fd92c718fe14ec5478f61190d214e3888a551412275c3a38b2b1f0a3e0429c84eb151e1e067688a4e871343cc4078cd083030604369803d0d821dbc2b8816102920e2415a858115522794348807715e63e64574438987120c9c396c7d306a60e0c1df8cdd101d060601e825f0d821dbc2b283270ae205840a481810b022a4c5548afb19a223dc3a3881115e61bf49bc88d315dd16061938ce10706203c8798b9683030c9c0c08389864e08a44e7844b13cd08a638883270a3e0b6c39686ed09b619020c0c3530706203c3f18229151e1f4c1a983bf142e23dc536403d8da61dcc3b7803d03020bbc743822f9aee34740688d3484530fec1c48a5714cd06063b98b190da61dbc3b986c10d9e00f4117816104ca08a419c83751aae2ef45048a9d03022ed2117c55f1f26149c21081610a0a140c27d8265163a323c11785811a79198663b848f18f9160669781b51a5909ce57086911539093603a807914b506a628281a880df156c37a85111169013e0678db8807b00f43b98264807b1b4c36786cb0d821dcc114822f009e0ad410886a31b4200f41268b0901a6033c6dc81c11c0500f601e8e6b01aa36aa01ec63702d6173c3308e6d1b5238742d1802d0122070401e83971d3e240c59a91d904961f3c3888747211601bc3fd87810b0223049b482730dde214a330c3f901aa36746d681c10b523ed41cb404f845e08a410886d30d820c9c02782b59ba239bc06a8dae809f1b4c36786cb1b420ad402787e716ee034c0678e051b72380c0e088a8856b1b3c36586a30cc203546ce8dab1b5a07042d185cf0569198636986cf0d961a8c7368da91c3a39ac0e0803d0b9e3a7c22586609ba3034c0678e069b433ac46e880d31b413ac606780d51c713a6e9ba85089a9f353c6ee4e8380863fb2675c3af076233aa6a7ce4301a23c025bfc01716fd17766b18ddd01aa3c022e8c14b026605920e5c1cb0b7a0196032921884931b7c94440658bba480403282488a0f141c2e84b0180f63cea447c057111d06260c48b010b0a4572124c0630491199608586649a8f351c6a78eb09a8f351c0d98e831d35351e6a381b11ae540760a588790a920c7280dc5c900963fb412f867e9dbf3b7c7a05017834a069c00b921ea02728dc5554e9f8b5207048c68396860712fc18142239e823a7c1118df4a01f057c0614edf9dbe085c74f4eaf8c8a43da1ecc52107b11e1e7578ddc81c303843c3500b90f218d4107500198c62b82085c56302153ff62ef86a0862b1b8418a86469faf21f41634fcb818a) (ReplayFast.packedGroup 6 0x32c24a833d049a1ddc294803d068a224c080814d064a157c0a3814911be16b426c93030766102439d8733087e0c0c29c842720ce054419f8355200202ac9d9825110f90c361b983cf049a0c9418643cf864a01bc1cf8bfc868b0cf4192824d060201bc1cf8327068a2ff46028655079e0c3619c830c879f1d1c3b088ab11650c36037839f16aa19ec1864373873e09340378c04868b156c36d4325807a0d14294837311260c9404282290e664bd21b9c161049a01bc1cf8c01073e01bc1808ab10976156c602837311122fa425183f486e70c9c1cf806f06020ce452d845716a90d16126839f0eed0cf60b0806f073e2ac2192c149232d0936037839f0aca1dbc0b082a902c21dbc180806f073e09346038ab1064e1902186c5730ad90c061cf806f181109be3308a7a849b1dbc01e852102924c0c26c90c3232e0c3486f41678e9a0c020a9c6571e1901be0b0815302ce01bc50d93c913a101be0b3806f02c2054c193824d068a0c9c6e48abc849b0c9c557835317ea09345ba8477085215cc457416780de05840a98327115230fa0a9c26f00de058419c815315120d4c19c832711fa059c47f415384de01bc0b08339064e0c941a987472576203c3f181530ecd0c96137806f02c20ce4193832511de2af20a9c4ed02a623f2192c8ff157909be037816106722d9401e8069064e2b0461f835321d609bc6168a5b18450c3636f822880df1dbc0b0806f10a5093647b8bf480df01bc2c04181a4e22d0a037c7250272058401e855f0aca0c9c2b8814903021d1c03784bf11264c0c861874f0dc61b7c1148085232e0c34192833f26ee146a114c05700b63ee2037c725064e01bc16d8fa3144a0d4c806406f8e8e1c44193806f0f6a0d4c11489de830305242b8839f0e4a1ddc2b283270452060412680ab0d021cba137c495014e0e0c3d580dc846b43ec4434233825a26c201ec2350292051c0b085710ae60e7c1198435007a0c9c137833d06720dcc3bb855f079e33b4981873918124c0c376847b24ce16e47a186388b73125424d8c7488f711ec2dc43cf86e60f3c8158c09059a1d1c5fe8655092a3dfc45987e30ed24224340870f0c72261c99d8743275210bc3cb84fb08d518e66ca811b1cfd0dce51c837314a90cf6137839f007a15cc21a8b550cf631ec19e426f84de0ce41cf803d0eee05240a381610ae215cc21a855f143a2da42148b71089a18e498186ff19d118e66048be915622eec60045b98eba22cc2dc8ae118ca31722dcc0cb0e450f3e81588890b7109be1cf803d0292051c2b88573046610d419386390eee0b342af86971b6229dc9819197079e09bc39c826b21611a5e5aa8c0908af115c2448bfe86e70dcc4eb447b88f63dec32a869718f12da66048a1d11131d1c774902b0ed2231c1e0872315c22de462e472397d2395c55844578e8e195c7748cd9110e222410287e30dfa1d9498a84e90a5a156c22b8c808b732b9c34b8c868a3727441fd8a2088b72da47b9437398ca29344598442867b09ac67042a98a36301a119c233046b10d401e839f180908ce0b0833d0672318c1cf803d0eee1d0421a8573205616e411a82330e5a0dcc15482e308b516e681585b905c62c64136872d19c20aa46a6889908a61c8c03a802b0d5635aa2dcc3731a6a16e46268ccb1b0a1aac6c34ccb80ee03540678e6325d20322626cdfb0d5637e22dccccb1471116e6a68b18867b10d41cf8c63007a1ddc39d83270ae6051c0a49303067a193433d86391562116c62685b9190d31361b38bbf08b72ffc05b8c0117fe156c343848908b50cf6631839f007a1ddc21a87410ae62d542b6833d04de0b8c6268d1d0b722ffc52d9267149a2d1c63a426f96aa09bc67086571811347668e8ab09a6b36246fe80d51ea534761b28bd6989b31ec32b8b7115ce321c626869699c33c5c6f380d51ad928be4eb8365145d318e0b08c628e471c8c52a4c63873e00f46318ce1073e0dd2670c16119c133a625f8ced0cd61d4c7f94ce1873e00f46708c638672318a670c39f086a40ac66ecfbd1aea03546f64c6384d6358492b80d51bb531365738365189929de25f8ce888f729dc56f847b15c129de53b847b18c521ae61f8a29157a21ac5fa4ccb93ae42045174c7d99962de214fc713053d054e32b92bb02a614c496f49038dea306a31cc55f08522dc40c6863912061e5a5bac74706a604040a983830a622dd25ddc4bb0ab60fd25a3c49b00ee09ac6b44b09919a30aa52dc1390abe128c214884b089a06341d6859914b510d60b0843495271a1c2448cd8888719547bf4435864e00f42218435067223f447f816706a623be47588ef06722a2409c855f0ae6296c33d856d1569059e19c81390e8e157c19383830a66203c408868101961f8c37e8167151223bc47588d3156a128c52d4167a11213b40b381570a6202ac98a9379224d23fe3a388ff06a62a2455b86570d0e122466c8887111208143f186fd0eca4c54274932291ff1d1c1c18533101e204434380cb0dfa2adc5ad8a2320ce195c298931491fb1d1c55e8b6106a60e0c299880f10221a0406587e30dfa422446984ed183e055c05580b726f230a221ac161086922c62c6858f0ea511de5f683830caa204437e8f7e886b493445884430e8e0c9c23b88fd279227441c185331022205434086fd0f5210d455a933126f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a5c86284e10d1e1a3412a8ab710d2441c4048ab3066212a478044cb8a2e411443187ad10b6215442c86fd10ae1f8c2ab8725154e2a5c3a38711218a13843ad872b0d02095455b864d0bd61b54883880488bb057c46b42fb88ba057c55d82fb08ba057c2658101253628d43e688c921150bee22e815f15760bec31a80fb02120da422e872506760e943f292ad04c219c493c82411492207445d883991e622aa40ed295253a2cdc0448d791ae61d646bd47e585f6117439287470eea19c49a68a4914d2284452c875787ba120c4f642fb88ba057c55d845d05f60422265ca111472290a17dc2fb24ee1c94383833b074a0da431a88f3268245c48bb8775074e19c412088ab008e22646ea845104fa2cb217dc72505f60cec53787470996230494644cb8dea156c30186fd099511760af8517020a411442b82050fc61d5c3f2881d0ce24d34524845c903b04140af87fd10d51f963ab8517208a215c10281050212057c19d83a506d218d49d992ad04c219c49a69279048208f4064820124c21f9422ecab3152e117455b47e595fe24a498c4795950e2c0a3abc33b020a057c3ab8517208a2164301863501da4e523abc7570e922ae428b904510b21bf430185570dea132e26592628eaf04148c544cb89961d6c07683b30c9a212226cc56b10ae44e443f410982c6057c08444918d121242084c4d90212315c5688a0716d23142084c4d917c2136408487950eae1dc45f14757970a12742ab85190ad62174446885b0f7a215c3f18a010d121d5c270908721a22b0c5658ac909da18d485c80ed1f362b1a3cac77117c6274c5028757893a1d1c3f28fe089b3136461d815f0ead090e60e8243186d1d5e3ab84d917261d1c38c92c715751d5e0af874709b2284484d89e089b3057c3ab84d915811d5e3ab84d90a32057ca028a968eaf136408487710aae057c4c544d9a04a042426c87711eb2155c0a691391039136642f8a0309e228821b2ca0717d904260af810909b2042417bc8e70aae0bdc1b2851910710d964f291fd148d0bde2ab82f70a320d9428c904510ae23dc28c85571521136662a916b19661d1c38c8a3286cb23f456742f793ca217c47742b396ea052a084c15f05661c4417b82b31576042408182d505661c44507836513be40bc82893e519290d9608482b302060b54388833b06ca3cac5a58b930eae3e12084c2b30e2229e44f081090e8e4a1a159cacd141e1e5408284d9215a2bac29182b3147e46bc57847958a2e26c48ad8794959b041455644d98a2e42b4822885b09b22aca519caf71f0a2f4217bcc57159a28cc3a3810105ed28d690b8a3502ad23f681288fc936326c44f34b758ce2443a507c15f05f62dd461c82fb02be2dd45078b4b98762f845138b4b15752dd65ba8cb10ad6215c3f18c41157e3e845f24b75820a2b044e88ab920ee2ab2473c8e715f52da62788ba4903b2fd45c3881d155d2cce5d08b9895f30d9c95c4ad78b1e182c38e937e95533e9c0a08029063e0a0c74b48ab9d8622aa553d0ab157d29961b28be094b7127406d4a55a63606140c18f5c949312bc6be4a39825a2caa1b2c36306ca2a9a4c5c98b139d28d65d680b515ad1b6e2c281850db5277e57c83fb1945235e08289d08b5f153422645118a22235a0d3d1790a11050e0a1801f0b5d06960d381a50b1e40424eac635268e011c11b49b1a2b629ea278d0f309e10a9e1538b2c9317278c52489d291ff008c00b800f003e22a247ed405155123de8798ba291df28d46af8a6491cf316453d48df9e12257245dd31b030a060c87c8249222e310c16248af84fe31aa35fc6bf23c6476c8fa45f38be62c949868c3c91574c6c11e82410402080c0c1859f10fa0a8221ac71f086922a698d938e91131464080933d0f6d21fe8798bb290a720bc42d483d8dda115241cc56b10ae20e46329051188920e656c84d7159d1ff63fe8aae900b12a455947fda28e2a5a3e0c9d5139e451c4f1407980f241c23cac9d3280a273a320c6690c821e523d5c36d2635138605c84e08f2f1a9478c435d86ba2e223cac1850b3d1d8603a86628e7701a433145af840216ba397c4a908391386243869109c110d621a82c88e4f0f7c859852b20ad1c8e7ea8eaa8db719bc74543cf89260f3a34bc691236d0c962ab83248cc300f492c429f85aa0a7a22dd1a908b5192e08993208c831d4432546398ac233ba2dcc111131516b63b788048b0300846e5419da70e06722bdc71d1ce1156605c8b328a37166c3ca44ef835e239a26cc523147d107e20f885a88f70d4c23d447786a611da26bcfe520b512ee1a3902884b31a4412c91d288f70e0c23bc80f10fe032c3f185310a5e15ea22bc5310a5e29d2220c6ed084d04f60b9882302790fbe2a9865707de3dda213c557084d10d625f8525191d109e93f9194881f14947e0891687eb01dc74243cf8aaa029c98343bb9eea103c7ba849310b220c42ac4373a4d61ff4079435589364cca1a2c07709323a1219ec12d0f820eea192c3ef24d50c3632f8e128603036c7e390d481b3029c32c80d910721102128d24d070509361d9882e84670f74241851f020202dc8738e0f107a1c9c2774151a1be11320a3cc7f18c2322c6448c8704662b9a037c05b1f6d00f601e806f073e287201ec301079e157419383730caa0e7c037830d0e8e1d8445d84d71166) (ReplayFast.packedGroup 6 0x155c3c545f192b225ec4bb85190f22217444688630f5a216437e849d0be20eb432a878b0c461abc2f5868114fa02ac06d93e909711e2e0458561075a0ec448b86ed0eb61d143a48f7d0272250233fc08b075a0ec48b245f192de14ac4a885250a5612e400a801d010a0eb403b849b0be24d6c6c683b512b117c699b864d12ce126c03b808b07620ebc7bb866310ba02ac446933908e512e604583b1075e269c4dc807709363dbc331885d015622342398ceb0d0217c425c423d874e01e42cb8023047a082c260c079016600542c4867f098108f603c85970046162400e867d201e1e2a10ec21d047a02ca3cbc32f18e11e2e045895d094a33aa11fc23f1b6602ca3accf7d22e106063fa9044816702cc0c08a888de7146403b8499269e216c42a88290f7a3a1489b41818302281c5ac84f11685132e2b283b786f60592059c9f902be2d945aa80b30302413485540b396c62d940598b5d0a4a2d540c08519026612fc3a3904510ae218c3f187ad24860edc376870108aa496c485890716a20db481b81110156132c17182a11f4e16e2265c907121602cc5ae818115fa132c3b0848709262d845ad875516b10ede0c0855701662d742928b550aca136c07683b719b62bf441d807510810ede0c08519208a215c3f1924316a1095e24c8853269d02ce4fc80b303021bcc5aa8b510a1a154c2b58863103203be1a6889c8167095c05940af8a1a02ba059c9f9030214342a9856b10c61eb440c885b0f7a20a442c86fd10ae1f8c3798b55121224145a9874d23420d1c3b48b631f2e1d9c27487170e2a1d645a1868d0f162d5c057d10700ee12640398f9b015e02cc1fe80ef076d1e2e14c86ed23022d923accafd10760e1212bc1810a1a154c2b588631032215c3f686f30eb20db4088903701561e2c4fc879707be04e45aa8b4306a233441c28327059a4fcc38f852b05923f8c0c8825706411e5e81b80ab030214342a9856b10c61eb48838b568f172d6c81b80ab030214342a9856b10ae1f8c10286f316aa2db45a14759830215940b286f3898e0dec47145c78aea1d6a0c0cb5f27de06045b189f916be1dbc5b085c716ca0d4c37990d50f9a23244128b428de7453c2e346c78e8e27da2e3c5c716bd06060c08b5e8b8f0584544457d8f921f3441f88c916d915d63768759190514f6907852d9f061db2279c4870a324abc82c44e5890e0d44270852f0a5a15d427490c6883f01dc9a78499083d136652b88a111861bb43de853d260506060b0816316aa13645b289cd05b6060226cd3ef16864fd44fc44cb96fa2bf2248c409082214221dcc17322b10cee18b8f151e3a1a9c78f4317862e1aac3548f20862f1e5c78b42ff9c2a3afc8138d4885f7086473c84c91d990afe215844e84ff08647654269812e44f47d7855084c30c5c279424380f209a2013c011004e03947eb41ef93d21b1a0d1c60b253d019e0d18066834315f4849407982c606840af80791581042697c887c80f301e43b881ee80f301e40af81a1157501e603c81a10212090c12ec15f1579090e0af8a970a32155c2b5885d111a057c2488ab4821301e40f781a102be2af428c85570ad6215c3f1815f0ffa127428c85570ad62174446810902be237c1d386350272057c19d8a97074a0da49d9871f0d121abc326823d0482080c100804710fa0b249c3927d01ca09fc2228d0301fa160c67940798342057c4f081a100f2057c4f189db139e1a24248888711221f8c48790d109c646ca03cc10902be278c4e786890e8e1274465855706760e945d784e110ae216c431885d13ba1f8c41487ad111a10a485c87c121a21abc4ec83690c6a138c326807908a2272c17f825d107107be130815f157e06860d082bf1875068617d87710772040415f815f03421cf451a87cd11922e4c4538c3683430afc0d08b9321e6221c12141a1874a04241b4833b05f6057c46f82bf074e18d49d981390e3e06848bb917101862be45c941a1910a03e407d84cb0db249844548201085a027c3a8874f1f4e03243b181a1265a43040f744cb915e3af44ea43b9857e289a17dc2bf04c230e215fc261057e0bec28c84cb0b8e281c1dc84d909ca15543b88ca48ddf0d7c87e45c78ee2217c2e384f11731171e6528cc91791132e2658c73227213941af8555196a2c1c653934d1959132e42f8ca709e22f4a17dc2bf05f6281c26591390771132e2aa8a66877331a42788bb285f7217c50b84f114cd0afe17d855704c20ee43db8857057e44e48798b86857f155c3db88570212057c3b888df21e62e542ab87b710ae43cc1b483a50ee2217c178871f051e0cec108837b09962e4431a80fb01f20e9c15f44cb8aae1edc42b90f30e8e216437e8101123a24845c6865508861d6c19886ed101218ac3ff84cb16060b7c14289831715132e03a8761111202c405680f101de1e2a15fc52527661c7c15f85c71fda1b640148a5504024aa411e43b98aae0ee489c8a07170e13c451e445d816a12744868a5a87730bec3b8885f14c62ebc42b90f314050bee5038261172e13c4610426184c230ec130815f020a2b02130c26102be0bec55d815f0e4a1c443a38a61258e2f12130c10504c21c940af8aa707722aba130c10505f6057c19d821106f64ab4130845d156a124c1788517208a218c3d688570fc6155c39284cb0de61bbc55388e911da)) (q (ReplayFast.packedGroup 6 0x218c3f188190fb624dc3d5836d06724ecc05982cd01e509e63a689f682eb23440b88175059a0b4449b8111277d09ae82387908473064c4a2896302c223ac11c89730fa6234211cc16111d600f42cc80210b261dbc0a788d1047225e487593c712b624f4993854b0d3248da11cc8d10ede053c23a90eb12b6129c4a68077278a247a109c6ed228906ce11c88650165064e2cc81930732162c1ce807902de05c40d986770d8a07ac2778900836700542cc802503260e6400980210b1616741c68783073a01e4059817302de05d43828e8d0e120a4449b4193923e057c0c98079016605cc010801b11d6030c05a8213072206cc71981f51279084e0b987c703ea0d6c71b41b3867e053c2cc81710b2605d41b48699126e1a24718419392f201e4059802102ea006c48f81b3127a1f1c1b4836b126e23ac06180b50426064c48083a504c618cc720421382e605bc0b88e251c56084c70b41b380f202cc48f817302de004c0b8801b065a07d47548e891d92098c48081b30106355212ecfdb234a1d64103414f829e097455e414f84d6301413c814f067e0c3461f92bb016603b431a87c5187d09e661f8a29180a1ddc13c8747172a04047cd8c1308fe339c9638c291646138c31083b084f309e43dc414f829e30dc5148c3f27922fd409c874702020dec01e8777075e1ce45ca90f308fe4b1c3dc8c2909c6450c1d8c14f186e3e6c08f92ef18250ebe0a78c370ae20dec3bb8353187e0c3495d80b30e8e28a409c8015061a053c61b803d12d60e144fb82cd05ae2f8c591871f11e6185c3a1860b1d2d0c360a78c37061a09ac60281611a8a2af2186c80f0196053c61b8161157a28a486a80b5172909ae0a78163186d09760a78161186d08f640987bd101e1f8c0659067206241520a7ca2904ba30144b68969047a053c5fa86f9187d053e00a830d157a09746028b9514520ae45f18351026609ac614823d186225ac81b80c1017e49840a78b9504ba30141a8880f102e1f8c48793f9187d0ae628c90ff13fe27da135cb9504ba1394602423d8762005412e8c05047a28a47bb88630f5a2e5440c90ff17c60ebc81b80ab220e304c1ef836d022204cc2b182b90b2a16342c2896b06a233441c2832705b63a5c61e826b0e3e14ac66943af972a09746028f7710c620641d78bf4847b3ddc42b80cb047a2e5215cc2b9076330a45ca855309c10ae67bb885701962e5411e8f770572218c3d68819172a09746028a2921fe2f8c08883b117ea0db481b80ab220e304c1e58c3d05b6410a1e5c01507be15845ca825d180a25ac38f852b0a12130c2cf8351070a33ec16682a104d90ebe1d78b6a857300545ca825d180a3fe41a882b9157a28a42c38f7710c61eb440c856512d643fc1c28be3059a0b6c16b8c3d16461c7c3b183b117ea40dc39880ab04fa441c8d88c13079602041ef93310a564d7420c43b1972a097460283510a1a154c3fb83af865630fa11ecabd047a44ec5fa43ad8b0646aa12ec25d061b08f45fa91fd187d08f642f823d183d0ae67bb885704f343cc5ca423d89e22e52105c01502e6208a066d1bb0439022e19c80b2810b4d3c03b905c80470b6c9384015802a12e48e8823d0ef100761968426802b00541bd84b904161dda00ac01501160eb42cb8589003a268c4df80790166008c33e89b50ee6272448d80a70ada380425383b51359008e00a85970b1224e413c8676803b008c15c820b002a01e42cb85890cee24e40668085016612e4045830d003a15b425389aa861b00542b286f507f6058447a42b9804612e4a0889a08417005404584ab02c224b2011c0150416008c13c80150ee62662011c20b0572008c4cc42b9802a022c2cb83af0b221a6464c420b8b1210dc2cb82b90cea00542cd84b90e06022c1d68023133e0c3432a924522524b3c0f28f22804716242cb8675002a00f42cd84b90e06008c03c80b3122a082c7a58eeb0432384a186c4b91342266c4cb848d133d0ae600a84b9011612ac436868105721dcc4d0899b132e43142f386b88573236400a40cd8972240c4d9401589721de400a82b90972270c06680790b361624381808b0b2e1644186878b0cee502425089a8861b005415c84b91386033403c80b30b3616243818597135e19f40538e128573271403c80b30cae197c4e0878b135d005600a84b90ee9021625c88fb138d00564bd80790b12022c1d88597004600549ef820b0f1619f426040158f160ae403c80b30b2e162433e8015003b12e41d689bd0e7626ca00ac079002a12e428785570166166c2c48703003a12642b488590dfa0c3460d86f50e8e1c4418284ff0eb608940428d2a861b01e405984b912be464215cc0790166166c25c85890e06165c4d582b90f1619f44d280a70619130636084c08f17022c2528ceb02be3c2239dc0a7247112e639d89670ede12e239dc23d129225ec25c873b11aa146482288570fc6218c3d6874712460d443c587688e77022c1d68cae8973235425c816111bd19fe3a38c488be30fc46c344b992de12e42898967093a1e44431885d0f5a223439d864d0be21abc33f878b8d0229f4055910712a11cee99b85f18be2256432a897a8c4703b42e845f192ce12e4289879110ba223424e83ad0c461abc2f5868110da29f49ae80ab0e7512e64b385190f22216437e85f1266e19fc32684b912f6) (ReplayFast.packedGroup 6 0x19c407a8c2c858b0a1419382670a2e09ac0a78175070e205c4879097269e15ac95e8c1722ae121c2778c2c850b099c1428a1b01160dcc5164285864e4064133c2db145a079e1938cf9140505fe453828502fe079c0af8a1c83cf05fc0f3815f1801079e0bf8797064e099c0f3815f17d23ddc42b87e3058a302425e84270de21bdc794835d0e3e04445c48943128e1c5c7bb88570fc61d343b48631109e21c4274885b10521c948a391d3029e14d45ff8493108e2fec2fc852b0c3612a4686882a858b057c3c942678aa605fc133815f17d1099e3cb84d683cf057c5eb417f858a05fc19382671eee218c40c81e717aa2dac5c241e7864e079a133c2c502fe2f7c5f88c6d1869079e168880703ce099a162ca2514360c9c7bb886310322dac501417f87de219c50183ef10ce1e5c0998b911eee218c3d6855302220c9c3fb921b067e0b5c0ae80ab220e044438f82cd058a05fc58183811715219e3cb834310ce433c61a486786860c9c45047978a1a146451243ef864e2fc47bb8863103233445c34381853214ac4158d111fbd0a16142808b07de0e0419b803d117d0e0641e83810f2e28621c0c5530a1a0c9c1c087f706a22e1241ec327145a0e045f343ef864e2f7c19b8c01186a219c5124285914e0c9c81b80ab07de0cdc0458c01186a289428c909710c620643d680f316220b3458f8cd105090fbe045883d066e30247bb88590dfa154c1938747262a22ac1f7864d0cbe2ffc0a780f517f922ae2a984e1171120f6453903701563ddc4318819064e0e1c16687ad10b21bf42a9850d0e3e334414288a9107a22ac4f588f9143d22ae3d68819064e2c448838b1a91532c9c16b8a2c907b154c19387470b5a0fbc0a742858e3e0c9c5cc8a030e8e441c41e82851715229e273803d15822ac455d89d10a32155c1938d5d0fed139e01e8abb068a2afc4e88519066e2abc03c8ac109ce1dc40a748a18aa61fda433c2d10c23411c84b43458a2e1c9419383450c22228482290ab10c60d4c40c8fa3070d0d1619b80790a2e1c94193886713a22b04557926b097a007442d865f0dda3a4441487bd156a2bfc1a28ab290cf0cdc388886717f249cc5164867866e01e428b83270aae1d1c935886708aa0c9442d8a1b0dda4a1432f88290f7a2fb457f834517d518465588a1d25ee1842450cac1145a497c62046b58d6a3aba444ce49019e378a30bcefd0c2e3c32441c5c3109121fe3598df30add21f6287830290db16f436a486b8bd208e2434c70908a521962d383f10b9e4cd2429c03d1f16300a12ec3a71db90846108825c9093084480242238422088a134c21104d109861089184816708441304015802a02ca084c1090165179e2f380b28db71b6c05942b3856602ca41dd17f0165167e2cf80b28287050c059483991fe02ca03cc07901651c8e39180b2904708448bd481d842229da405c211168d10e621c80b2831308440c448058422405a3ffc21120391ff61088f788feb402c05945958b2a02ca2c4c589016516162c280b2824b084409247ed968a02ca3f5c2110fd50826108820886c308441b044dd842213723f2c21112550636108818c841b084410647cd84224ffa27fc4ff01651f1e1088fd08c4f084431347c584223d1a3e0c21123491eae9a680b28f17084489e47838422428231ac63501651d8e1088d8a8eb308448de475584224b2a0fcc21103f11cee10890be8e5308447e6471b8422449a384c21123751c1610892408e0708448ba4679842219e237ac2111ed11ae610889128cfb08447ed466b8cd602ca118c2310165060e0c180b2845b08b40594227844e02ca115c22b0165080e10180b284cb084413242078422081a12fc25f016519c633880b28cf7084433d4677842219f2120c241016519ce33980b2830b0614059466f8cde02ca11bc237016519a61088676863b084418e4201840202ca332c2111d9207e41048edc8c83143c3a140cd8422033231ccb21164a041453f411b8c72220c10c8ec7023639e231ccd1b0432354a319cf2d0e523d1230bc21b1d950bee76b8e7b05f626320cccb670331182e50d832d1459181628a8a1e8773191411c4015802a0ee2084c0150211179e00a8aa88b3f0054320459d802a46c209ec01502790f2600a83c88b3700543324599802a41b22cbc0151fad042e00a810a8b2b005474b4593802a33c22c8c0151bd5162e00a88ac8b13005438d4585802a2dca2c0c0150c7115a600a8a808a1f00546a144ff802a19a2278c0150c0913be00a8f8c89bf00547ec44c1802a472a25cc0150ea9111600a8444891b0054930406b802a01aa23bc01510f90f2e00a8762828300540a043b1802a3faa1d7c0151f3d0e8e00a8fa6873b00547d44239802a167a014c0150051088e2c593088443088c11c8221044a36e20c5cf1d1e0608946f240cd831603321cccb8317250e465de8c4b126232121c6c0150b010dae90a88da86b748948cf84de861b0e8c7ce41a98352108211ccea7043e38120c9c525244a420c20483028303064c0c0847d090e32820c9c489092a127464d41819952124c64e417583262514186893d047205d4475812d101625e20bac30d127a0d1c11c88d10a3205d40c0897882eb23440ba82db12e50c3611c830d11d6217c4aa823909e2247a19cc47725750c364bc823911a21d1c28c904510ae))) (q (q (ReplayFast.packedGroup 6 0x22432284fb0a0614141bd855f06ea24cc0a482cb06ae0b3c17681c0821319143d5803d0abe05cc15683af0aa2042434f86db254e007c21d8a8a821305cc01e82ad075e157c26f8185048101ae2558fb708da11c434086950ae21b0435b86bb02c21dbc151837b06a201ac16c82c480d71dbc520843102c20dec01e8173055a0424153806b0a9a052c120848d21f209245968d6f06ed01ae01e82ad02e648ec981872301f201aa153c03d055a1dbc38382a6855b060c12042a7948210c42a6816106f600f40b9814b048245dc0c2859f1476179a084c545007a157c17481090a120ab415342c5a6be410c40787e3275a1da43a38afa8547159414f82a3172e2a5c26c8b988547159414f8b9706f60b6c9798aab0a222a9214fca15139d0a7656282d513ad047608e87c284f343040a54277891a4b0a13ac1bd045a18a2135ca8316721f4c4f8424f885219b426041fb87ca079a0f6c4ff0472184c36a41e78c0e43820e0cded1aea035479741bd8b8621b20d2c079177d00263fd87f104ea09dc004857f03f905060a08322833b175c1dc415187da10a4251880b02a201be02a806e82ff15441278433047105263748752810f0fb404340bf82ea162405f412181a2346a08ec0d3111103de36288da81d719bc27f83a30dd5037e15181a481af06f40e08e8e817f1b7c8cf40a3806e02442fe87a10f3e2ddc3fd8f630aee07ea045c149007a022c55d817f18060c9c1c48b92811700f40a4817f180605d41938a27033a079c61380bf01822e4c13c8be110a6040c1a4837f101e204c3fc87bd1fea30440458c3905d21c4c09082b1053e0a740768069032217dc13880eb00520b14254861f083a012c0f6408b829200f40bf8c0304f2214c5f08b930692028c045826b17e5028e01e814902fe300c513827910a62f840818327033a079c6138b9306920dfc40987bd1fea304429588150f5202ac0ba82c50d4612a430d8cc10e6a0114034859d023a035c06d812301be029c051849f0a2603dc3d88842858b00f40a4817f180609e45f0832717260c240a7427984f2052401e82c518721c7c0bf8c0303ce309c5c98a2702660c9c1a8832517e630ec605874713ea0e0c299814f1642204434082e30dfa1cc4469830b20423072192c27902fe0bc43c94279829200f41628c390e3e079c6138b9302fe300c513832701162fcc61d83430e92302c66889f5029e203c408881316421eac3f186fd10520b8c60e90890aba228c27184e90b5a1bb46088cdb091e09e2162c149007a05fc6018a27046b0b6c5c992711875084e24482351525079e0a4803d02fe300c1938693172506760a4803d02fe300c1938b93033a1a4c613419d82fe079c3c98149007a05fc6018a270426214c08882db18721c7c2b1819d0e4e304428e82d716422e4c0f38c4f17e60c9c3d58c3b183a33442ae848f101e204c89087e310521bb45a48cdb09d209e64238c2e8427052401e81e717e606740bf8c03144e0c9c1098be102224d8419f8b930e9a0dfc40987bd181e1a4c3da8681184e13b47c88ff5182109ae61d8749029200f40bf8c03064e1e92109c149007a05fc6018a2703ce09e45f9419d829200f40f3819d17e5079e0a4803d02fe300c1939037187631c45f0419d829e052401e817f18060c9c6718b9282ff052401e833717e6057c55d803d029201e461d8a27067a2e4a0a4c2130292079c01e826b180e0b14453817f0ac612fc29288bf0b720db4088830b03390b1610981e71812155c16287b714390b160f382131ebe215a135c72503ce084c0a48175064e3024935874710ae0c9480487e31dca4314340826b114e04fc045865f0cae2e245fe814f142626245ff426b829a0d12109c33702930524162826b029201e4109838118820dcc2738919172d0e060a4810505890dce0af81488607216c4148857040a01dc85483dd1dee0ff20a4c1e704262fa40f38c071812145c193926b084e216c3768ee510521ef40a48bfb09320fd450e414982923f9a109c30304260e7c0f391fd1811084e181837300f2079c604803d1712084c5fd88bf03ce287428c832707022c64220829887031c7c453811103ce287434b817f23362ffa109c1e700f230242ab83271f12216437e8149060a084c0bf4373858a1e4a1aed1c31f110c0e0f38be9058a09ae1358a1a858b057c453426b970e2fe42ab87b704cf43cc42b41e783ce229c193847a83cf079c0a68267064e09ac162817f17ee0d1c25b42c584d6079c13384c7058a25c44ba8a2b0df22fda162c30303ce286c1a3826b064e0b143c4430384d6425c42c86fd064e0c14162c6ed0a4a4bb2135ca2d03ce0c9c28c826b0aaa2fe41a387f684d7079c162826b022220f2162c519029a099c193817f17ee30cc1a388a084d7308c1338c41029214642b19225232e20f41d98c170e3e12649a780770606216c1ed90e483cf04cc2b1814d04ce05d413581e7188228b4611817f107a221425f852502221c7c1b68581029248948cb83b3182e0fac85a841e83cf05343a382c502fe14940f383270a32115437692ec858b099c1938a2b212e218c40c8cd1172d09ae045826b145a146441e9037050b02ac1e7426b8776022a133c345050a099c193861102660b141bd8793064e099c28b826b029e2fe41ae886310322dac5cc435d8a2e15ac95e9157090e) (ReplayFast.packedGroup 6 0x13c0a6801503da10c40f7926725223e4436085270d0201a42b2876f06a60f7c0d5916d053e1ee408082b1172d06ae0a6837b26be06ac1ba92b883df00f436786c5043907b61ef84ab007a11ac36081c18d6e08720d5c54d0a96151401e855f06460c848da845a83531dbc0b08abe82ab0d4c16b823d0709013e0b0804e829345f4075c6cb047d013e02784b1085200f442587ed089a1b2c35b80eb27ae45f2075c4b10abe0252027c0eb009e05243b98bbe829303ac02780d70ede058c5738c8d190e1c44087c3670d2214b43b540eb8ede013c06b80eb14f62bec5e98cad020215f48a540eb81ae03ac5cc871106a21a4432d8fc5118e0b6c1e0876d13cd03ae5e78af527ea29b206bc10f2025013e3b980c90ede12c401e855f009e035c33884390566097c15685710fda0904488806b0a8a10ac0ef81c903b62cf405f8ffd08b6223c013802881af0524258804f0ee600f407581a901ae03243a3871102aa0cbc01184831cb63c0408486cb00ee3b7c0eb802a804727740118aa282ab2c74139892515c1035e1f687470e224e9458e8155258e035a0d4c14903564e940d581a902921dcc0e0830d077d07060d581a901d60524258804f019200f430f81ef089604241618aa503da465a0d5c1a901d605240278773019200f458e81ab03822b720d5c03d01d6013c3b981ab0383187c0f741ab8e221d1c0aa92c7176906a63b9832f02922ac45c487470e222cac7c292c70a7213ac3c041498962013c3b980c90ede00f46cd81ab038203ac0d4861f03de0cbc6428a5315ca05245de41ef8d4638d472e8e430d821b2c7308e5f0cba085c70d81d7038a07bc7338e2a83df34dc10d8d3083db079c365845327ae08fa0f3c21d0eb245f20e0c4b1009e1dcc3b7803d0ce210e4159825f0ae21fb41208911085601ac0ef81c903b62cf405f8ffd0d42305422d80270b1e162a0d5c1ab03820cbc15980ed14562c2455f41c19b36032472d8483179a0e2457941ab990a2b945de87470ead06a663b8bc115d20cbc1c441559412293c52587470e2227f20a4c747020211fa06bc0d71539043e51b8cc68213190c3f789ce81af2ee41198bb4811319c4229404f8ae212c406b867108a6226401e84b101ae0acc338845300921fb421584390f5605840b1876f086e1a8c120823f0d9e1b040b980c9041e022408782ef009e0b64084822f02923ccc72a80d11be105262e981b50b520e5c3ec8149101a11820a4c1b5029207bc1fc8e52821f151401e855f258a06a415e8477165a0aec1f5404f82aa013c6968e231c3a0fe4087404f809e34540688d48809f034c02741559a96387c0698ea4829309ac597410f9c2e388469681bb07a5022606b8671007a12c41598453009202248a08a49110104266e08e2901a23ad206bc4b1007a043c0d58155007a12c40878149028a058c3b786cb0d8a070404482d905de358408480d7065e2c9a0e0c03d0d9645f436284b10382079c6db812483cf111c01e86cb22fa244436286670cda12c42af842109f60f847f984df0f81070620e841900b645020aac03d0962043c0aa81ab889e1e2c6d94155896200f40878149028a157c365917d19ee09a46a7414990f2052c09c910f0d960982087c6b910d1042677689ee81d71e2c258844f024a03ac29385211d3103ae258878b089e1b1436586b70ee6049404d863f03f205cc33684c10abe0e3404b844d0ede00f43ff816101da003c08e8d4f065e2c74075889707c210846db81e706ee0e440848a51145e4c2a084c51f02122134139829d2005042628f8101023e1ee43dd80cb0c064354931893481d70f0c5ff8ab117f6233450e40958f161fac23784fb07ce025413440bf9bb639040688ef480d70474035802a802b052400a81610abe12ac04b80eb02124a44232803d017e499c08792450d8a226412040bf821229042af84ab002a025c075814902c205cc01e80c300ba49a423287ab08ce15143b7837b0956157c2b8859b017e0ddc6c785910e4213fc0de8240817f00f43918635165a1b9c8bb803d24760a3405f82408293058400a855f0956025c075810914824d54934929108ca19242a2876f06f600f40b9882104be18d403d8b2d05de15c42cd86cf0dce3a1c7b2828f088a16846ae8d751e623acc7498e9c821312ac00a809702c24f6c360855f0956005404b80eb0f561dbc0b0803d02e619148f281390982030c94885870cde090408485bd23460a32084d1770c6903ae3c5831d09f61faa00ac4ab007a05cc00a878b08da11bc7c783e70e52003c1d886c10d6e2dc476e875522e101ae0908d32802b01ac1f283df07ce05841bd84ab007a05cc3b787ab01d61b0436786cb04be089c23780890a9a10c4520814b091a4f8438382d905de172c00a88f306ee22dc66e40eb895601ac27a876f07ca0f7c1f384fb0a0614140b0837b007a157c0b98109045a1adc36284ff08de15342188a4104f2052c246870701d623cc18782e9235207a40d588dd02aa3372084c06b09561eac3b783e507be0f9c281803d02e6042435d846f0a9619242188a4102920ab40f6856704ee0a0c38386ea829301ac084803d07be12ac35d876f07ca09d4120410989561dbc1f283df07ce13ec281850502c20dec2af86d508c6042435f8089029204e4189855106320b2c16782ed11ba0554779414987be)) (q (ReplayFast.packedGroup 6 0x54c0fc8209089e1f140114153815a2e4c0d9801d10be2a5a056c1b3011602b400e8163009e2e247b8808b015a04e42af814b029e0844313831d22e22e646ae8521103a054a108c4bf198633dc8b88225024a34020d9cb8d0366007454b80ef172608440a781631ee219ec95f42118366007454b80ef172608440b18b88842306cc00e8a9701de00245c941b3811602b61038137041207e465f82110295007600e8161172500760398a03003a2e347ba935710c602ac40c9037015a2e1200eca0300e6007437685190aca04fc04581b3029e08f45c784870ade218c40c87ad015a2e1481b80ab220e2e2c57f93730ba108f60ba84a5234e093c42541b380e612747b7885710c6217440c87ad111a02b45c290370156441c2428b8b21722e3a09ec0891715021612f84ff03660ab409e401d810a00745c5408580e612649a7807710c620643d6808501de036c0568a9701562e1411b9037170d02160398b89269e216c3de882910aa216437e8603093214642b2808b0ba203b47cd8625010a41d426780ff09d604045c282cd05ae2e5c5c88a970e3e2c0c20786ff110a04cc5cc8557108a2e1c1b682a1021d007600e823d048100760398b890a3209645c89197003a03b45c28b99065e2dba12cc0730aca022c31186d6803b14640448073171212fc2918aff232e1bb4076824110aa1ef483a8b9717320cbc00e8455170e1d142dc82328483216c84b8b98811309045c883c301110906852823d80e6159404585d101da280c28c8b890f7a1bec8b18b8501120ecc1e18b910aa61332044c23d095e022211eca03029e12747b7885710ba223485c8b8f090a01cc5c48a031ede215c3f180ab016e2a5c81b8f67170d08de0398b89068e4c7a119c07318a508be0398b8905b614641178b8d0466216c42a913684674af47bb934f090e2e445c5932d171d08be0398b8905b615542498711072502c60a780b10a3246cc43187ad086e40dc05591071716022c2b28133029e40dc05587611606198c034822f00e6233a117c36d022214ac31082e305321ecc77382a10b8a043a058c073171214648d98863103202b45c280ef152e02c419f836d263e2e1a077c073046502c628c813302220a140ae40ad81de2e22039c07302be2a5a039c0730ee208ba039c14f020a2e5c03c8237170a0b845cc871f093a248448e85570cae1d1c5d7885910b6217437e87bd111a1d6c98a8cd90d6615d434286830b4a14942958a0317222e2c08086f106ba3e6c03980ad0162427211bd025140508ce5c4835306722e62117c105172d085628c90ce83f72ccc61141f38b6212fc291919b1b1e1c841e484f1112907be088836d206e0c8418f805504fa04f2038c10106a60e1480a880f102614ec3f187bd00e21d9a0f6c6a910c9028e10a80a2838308547fb41bd82ea1902013c01f004d02ce18c80b283731584393412181a604820d5c1b91f6100fe01f92b2833b05cc0ce41a9a2fa08da06cc49501b1043e98d8594807b02ec348853c802b1a540fd4009801200543b781ef0aca043c1fd8c2b0ede15940f7810f07f62e5c3b78161001200542b281ef021e0fec6cd8353007a1d1c0f98258821f06a401e8009002a05840f78ab70ab22a5a01ec009002a1dbc0b081ef009e1594137803d15f62bd4555871106a23b4a01ec35307f6040451b8cad17a61ebc274810e80473b7412040098ede05840118abf00461dbc62081bd00461dbc117803d00121b3419f81ef0e8e02d4515810108fe30ac0d58c151f86123c18041bd80461dbc5cb402382c207bc2b283fb152e15940f783fb0ede05847d19271158100263b7822f02c207bc027803d0aca1d142a5874f03da002401184ab239a357485b88c9103206f453881c1116a13fc10e41c1a7a209ba0dec0230956152c0f6803d0381008e0b0856503de00241fd8d5d152e06f40118af4837b1c4476981ee801315cc2b8876f045e05840f78d5d03da06f43a280c91b3608f43a7875105e20dec3518e491c8a38cc247847d06220ddc11989b714d6324c71f828f1c8213c400482d71c9621bc300423d916a392423e8cac837b1dbc11781611aba07b43a787510a961d1409c803d037a07060e0846e837b473453884c1037a08742e1917c837b0dec27f81b3030a06f434082d9181d07b60b08d5d0ae21d143b7816103de013c2b281ed07f642dc464881920820e1416d826f139622d412f41ed8da605d436086cb0ede08bc0b081ef007a08f4130803d0ea2152c09c804f246e07b4260800f003e21e411f8dcf030a0f6407e42618192366c7318e591cca38dc23e821b14d62f341308af2847b1b4c360854b0e8a1dbc0b081ef00f611bc1198d9b047a32b45358bcd15e622d4130c33504be0b5c59f423d8da61b04365876f02c207bc027803d0aca11f472d8e531cda38e4737821b0d22097c14f82d7162508ce1bd83770e8a0b34155838507b6203c06582050fc61d9c2768d9b02ae1164579422f82c207bc3b7822f17ee08cc3b781ef045e4e7466f423383de06a4117c56507f6274416d925d0aca0fec557421787460b9c11c420f86ee43ba0f7c161009e083c60d876f042e2bbc57889db05b620dc1a881ee842f013c1078c1b0ede0d4c6108653106e308a107c76f009e058455a8c211442136461141ef8aca0a7c5e38bc91542495426c8c1a8357) (q (ReplayFast.packedGroup 6 0x159407580ef01f21e5c9e087f7025f1394087cc2d06562fba079c4e5184903be0cf8175005203f404f84bf0a4a336c37f87010a9605fa075c04701d606a2017c2cd02224d8415086d905920f44077802f04be07140a4402f843a06a4364802f0bb903be1be80ef043a06a4364802f0e5903be12f86cb1b9d02c604a80ad001622a438f82cd0222158c00e80b113d633e484b832b10c62c5c3d6836d206e0b2421a80ab1972441c2bd852b163502c600e88a90aae1c7c16681110ac60b5c67c832b14360db481b82c9086a02ac65c88f90af614ac50f40ad80160254056801d022205d41a88385101e205c3f1890f269e3ddc9fc8c1703e630d2056c00b003a02b451183510a320e1440b890f208a30b2056c01d09ca002a04ac01d001602540568be506a22d041698384815b00741bd800b012a0d2422d8073070a203c40b87e3121e15ac29787da812b043c00580ad012a03bc5ed849317ce03cc5ef8f7710c6206442d882910ae1f8c28680b1003a0d44844838509d20b3450c8847196e2f6458a852b0c36225412f8ad7220606b2087c00b012a043a077c00b012a043c00580ad012a2f7c7bb886310322f9c09787aa812b002c05693c10f2e0252056c00b015a04c407680ee8263002c0988a2d13ee14648b1852f22bd04c60058131069a490c46388c9121e206490e8f752576288c3d58a20826314646a89096815b04c407680ac8263002c077c56506f6022c2e840ad97ce002c50c909710b61ef442b87e30a321d1c29280ef015a047c67a8069162a454408740ef811603bc5f38bd914321d1c28a934f00ee215c42d87e30f7a03d4076811f015b02b47cb40f58aca0dec2e840ef81de305c51682d10206260a058c00b016243743809145122e03b41d980f501de2f6412b8a1881df0d3407740f5982e095c51640ef8e32209c9c286048163002c3cb800b278215ac42c88630c061bf440c80f501621bb4077809500164f045ef8be7099e2114076863517a9043e5ee84e5003903be077810f065e0c1207ac00b278215ac07a886310321724098800b278215ac4318819027a28640a9825f003a32dc58a41538116008a09ec00b278202562b5886310320252058c00b278215ac07a88631032215c3f1860f0b9604f40c280b117ce4f9c59340b1a4862c540588a18827b218c40c813181de043c097c32f19a20072087cbe705a228b207ac8591062215c3f1800b0c9a19b433780f317ce308c3ed8493014e444a079c3bb065e31c45ed40ef81e60e141a68be6815b0d4400e4095869a209c44e8a2c8017002400583b680ab0d4c828880f25a1002e004801d06a2289c077808b02ea30ec3a389f717c2044438f800b06da015459082e31dce0a8439886d904fa021445a832f183a1a4c2b480f5184d0216099810f030a021202ac009144e04cc045914319cd002e0048c3b0e8e00741a88a2717e60cac3498cd10a6627d4613880f10221a3434787e30dfa422438a800b01de0024590861d06561c944b289610d46022c3d5825f183a3c0c45185a5214d002e0048c3b003a0d445f9832b19a2203c3f190890e2a289c3a389f717c203bc4fa8b2105c6204437e88030a661a3c34686810d26309c38f81330ac625944b0837b011622d40fa8457015a29d460e82fd0ebe4c542d687c5025e04c43e582710b560254005815b00aa0aba077c009144e002411a8c38816332dc00e40ad865207d4332405580aa09e2044c32f06522fe2039c5190a2e28aa02fc2d11ffd00765018b9900be2e1c00e8079171201cc5c983470429017e00e8079171201cc5c9808b0272280c28c8153170a2e6484b80ad10ae216c54b820510aa1ef4088903706da02ac0588089171a04f45c58155171e35641ed84eb19ea2c0c02f8b97045e418407680ee80bf14ac38f82e31fc60b2402f86cc82ab0444045817507be12a40f98b91280e2e5c295861b195e1c7c9db8fe3008a07ba09ec0731726054c5c28a03173202b454b90370156470c84b40898162054c5c280731726280c5cc80ad152e40dc055801d212e146404487ab0ce22e2c5c78399060502c60a98b8500e62e4c5018b99015a2a5c81b80ab003a425c43187ad0162441c09e8b8c82a701cc5c98a03003a01e45c4851901162e6484b885b0f7a188c8b140ef8dda3f9c14c9304815b01cc5c9814d046501ce501801d00f22e240b08a9700e62e342b283fb172e1dbc5cc93c9170e053c8758b8f092a19542ae87470a52040481f8b850e3e18d4076857302aa2c0c17180ad17163e6c3dd87bf0dfa22342e38442815b0f7c14c8621244501ce00e807900e618d409c8b8902c22a5c027855f02ea15c42b980ad171e2dc4214866b0ce6113426f804907ca3edc64c898f0d0226742ef80fd0eee13549a593cc815b007403c8b8902c22a5c02790eb029d01ce00e80791712058454b8b8714064f1c5cc401d80e62e340568b9314063dac431881901de2a5c00e8237170d02b60b18b89015a0cbc5cc40ad82c62e240398b8d014e022c6ee80091ee101ce0398b87003a2a5c0778b93015a022c027813902c6052c7b881e680e701cc5c9804f02c602b40458b891ee20ca40b0821d035221cc02181b280e702b4045856500e6054c0f385d0836749a43c3415380e602b47b886cb1ee2022c11f901b0f8a114a056c08b0f1606cc0568b9300e6) (ReplayFast.packedGroup 6 0x22c76e40158a9204e400a422f83b63a0a10fcf0116523c1a10dd2eb25820e1210ac3171e2e1cec0688e4c821b0dd408682c0842318fc10887e5113508462df8208821b1b8c0868286841318fc334420797d20cb46044205840a36147a683f71ea108161028d8307f23d3a102c3f30be10216042807883f3089468d41f39d9e086c78041ef9b4638cc10c8e4283db3b3c10c8de282bb3bf413f8dde802301e4008800b0ff900460f4807910e600443ac808b05160a241b4815d015e01e20f4c0eb00f207b403c80730c7e0e9c04581e883db0c643e041e999ae056c1b041e78a4a4d220e1c4fb098621aa017c0b9005d06e67028e030d4a381a0d9c5191b31067e0f08264831304e42c941859132188443a414f8016053a0bfc1750dfe1c0443e83e9047103ce0798de2807b0d9c01e415da5a61b3206ec49301ba1ea442e8f7482b7330c67b821f19a9055641f845e8293075c136413d838a09b2098c08b173d04be04f80288237152408d81258116052a08dc4bf098a13e208bc7c703b201e413641158002330c10c8cf6820b03c403c40ef86d603ba07bc32d097903d66ed8ef1043e3a3a079cf01043e3a52078c00b0cf503be0e1847881d7022c1d381a8817b38f471d86a91c7102c64478082812b3d146c081c31e5902163c583130029013e31f85c30ced00563c587c1052e081a005c0850016022c04a804f06360054366874f13f5002e1ca800a809f002c1ca80b1012a002c03c808b009e1c243ac887304c60e9402186c90bba046c305404f817a013c00a8358817b02c404a800b00f2022c36591c48163002c03c80950162022c00a804f06b20e9c30b40b1809e00541bc40af824a003c65540ad96422c5453f902513d502560278015001601e404a8125002e007c08a80ad100a002c1d3804f002a005c00f8115015a002c03c800f10e61dc4027801505d603dc31c40ad801601e40078873002e00540458263074a335c0f48b7f0c3e06b40f585e507c23e948b88878812b002c03c80950312098c005807901161dc41ca80ad1e1a377c1128a9e815b013c00e801514ca0bdc082836315590256005807380f2022c12e404f82be002a00ac00b02be0214057804f002a289c080801d18722d3461d4015803a02bc039804f002a099c822404f809e021455d404f815a02540278a7f00ea2742056c04f14fe274405782dd157d02564e8804f14fe02bc55f8ac10a32155c822884110b603b43de80ad1529013e0428abb009e2742042c1630015013e28c80af009e2afc55c801d1582002c03c871102ea155c93590ab15c6138442b8aaf156e1f8c09c84b921a22ad412a83ce809f00740058263015e2afc7bb885b0f7a215442c86fd10ae1f8c2a984c70e2214640d780790162138455b8085012a047c02780f109922b043838ab30e56434449784a903da3c6a058c6dd15810256005807900d201dc03a8ab314fe187c3978263074a4f5c0f8408581fe2adc0ba8095010a2ae204acabf012a045c3c28ac0815f1dc400540ad820203fc005815f02ea2afc04a8ab9015a2adc042c08503e62aca056c00b0202057c05685550de62ad48cb8ab2812b040404a40ad89c2007204ac553098e002c0af8abf0a3246e442d88551d2244da042c04f003a040405a835d2122441a027c00b02be01e455b934f10c61eb405792e7014e2ad2005c00b015a2ac42b180851806013c00e8175181222fc2ab871f022213845ff809517f614ac30d84a90e6a32bc24881b9008a13142ce4095801600740428c03009e30242ab84e117fe02b455888bf0222025443187ad10b61ef44148133143a146424c8077015e2ff488380ab02ba0cfc9c284ed09d2047c1fe884701da0ecc9128c00815f129488380ab151e1adc4254095801602146018a1d0a320252056c00b010a300c50e8519003a04048a580cb10ae02568228c08810b1dbc027c00b119e300c0b0800b119e300c02782a8805f1a442794015958228b49c18c4080170054265800a802b0dec00585650ef202b416680950222002c04581750e3e02c400e802f002a02bc1b690370e623b9c13e86d9015602142ce9199017a1e9c3d487e310ba4d3c60b835127f102f605e832f19f102f65169107182d02be01780950162007430e871f015a0b341bd800b0aca02f4835889b19b6142c9e080eb0ad6215c42d88630fc620a43de88190f5a02bc5168bf9182e03cc03b8b490932423a057d3a7127e286c49d8beb06a23fa43a384ed09d21c5438b87690d1a02ba05ec02f003a002c37680bd0f2e4f042b5885910c6180c40c80eb07560ecc65780f306a203ba079cbf9169e4e8c3d58c2281df002c86792bb17d61eac4bf8bec81d730d40778bf0817b0254058802f002a007405682cd022204cc2b1800b011605d426384bf03e61bfc3808239085e154432380eb0a2a4d3c43187ad017a28b450d80ef86a2433a05ec71f0aca0dec07a9107017a03ec07c80ab01de0b1a075cc17143e253c4a586f917d500be04a80b1003a1c7c05681330ac60dec0058565011600bc19f836d025e0e0c40b890f1eee03cc25f8cdb01d6290418a855081d7002c2b2837b0162025400e808b015a1c7c017833f06da04bc1c18817121e3ddc0798cdb059a0444099814b017a0b1c04a81110266022c05880ad0e3e00bc40f836d067e00742b1837b0016))))) (q (q (q (ReplayFast.packedGroup 6 0x1dfa0d4c00b0ef9067e3158332831f010c0a94135826a44120b1c139031d057e0088bd682b7004417240f580a21e343e540ef82660492056c175002e003c8b88194810b1534092407980220dba039c07b08d900461d2816300220056005877480230e9c0058073015a00540088079072a07a4059407980f2208c31f87e502b606a404281e9042206b2039c01100e502b600a821f0272002c0088079072a07a405981490a8e150407a815310461f340cf821101de057c056421189ee084210fc00b0485086610c8ed48023058c1d380108117022c10f422581164b720f9c08b03e507be04581ee8443022c43b415b8116056a07ac08b01e904560458114843b022c3cd420f8116083a0a0c08b0281085604586cc841b022c11041ff811624420fdc08b1075050e045814283f3022c41c41f7811616620e3c08b0fe906fe045821c8377022c45241b781163cfa0dac08b264d06ae045931a8353022c66b419f811637320cbc08b21dd065604583b0831f022c1ce418b8116396a0c3c08b1a0905760458f388297022c190414981160c7a09fc08b1e0104f60458df4820b022c68f40f7811635fa075c08b1bb903860458d6281bf022c6d240cd81160c8a059c08b063501b60458d368023022c03c8015027201b49eb8011074a0e54430815f0136011c37a87030b7a02cc59684510016053c38d8775122e4dd49c3818b1bce3c34777821514ca0a449ae8a1917b601a406f40b3808e039407e80b309b9026e045928e80db022c03c875902950046045821d00220e54a004015811601e404d83a7002a057c1ca806d01c21cf40ae406d819a0014036814e81c3022c03c875910f20832066cbf3065a30ea04dc0e1002a0e9c0af8079029e195c04d8005065a2abc95f83648137022c03c814f0cae002c9eb897d0eb21ff41ad818f0f2e0bec07b8bf0802b022c06683a5074e01e40758233041a18fc0ad8cd7001e026c43c800b002a45c43e686792161033604583a700f203340758233041a18fc082815b19ae026c43c800b002a45c43e682090cf2373444285f281c328b48c98bf90a32281c0fd40df9ed6029c40d40c783f235b204acf1701163c041128de280db195c61d406780a21a72031c3e900cd014e21692d480a310a493d404d811606a201dc1371519008e1f4850900c617a2002c08b1e0a0e9c04580231e9200ec6c08197000a3d1201dc08b00463d240268e5f1bee03547a086c327690016045804d1cbe008c7a48005081a031c0eb823e800b022c0268e5f00763ae403680511bee3d0403d8f3b012a3a8401b907d0f9e1f5c5b387a300a6078479681ab000a053c24a80a880a7022c01180531e91025604580231e92075c029406d8116008c7a481af00a71b04136404d811601446fb803b1d72008c7a480d100a6033c7a08d810d86052404580231e921b0c6fb8ea1047e00dc026826d03ca07847a28f2d049e1f3c5b381ab20de3cec14782931e4a0c3c1b840519ee2022c01186c11e91013604580231e9206bc0da826d0d7a3d1201dc08b00463d248fb8d81074e00ec361813d009a397c0678df6809b022c2f18f87047d00ee04580231e9247dc6c08f4101aa37da011c08b00763d040118df700a203547828d8103ae0132028c08b1bee00ec7a080d11cbd00ee0458f05004600ec12082268077022c01d80231dc209540ea81d703b207147968d811e8a3ae475b8051048e01b48f587df0fc21e7440680951e7a169c1fb85ff27b218cc73e87031e9502569eb802280db022c01d8035012237da01dc08b00da397c01d8df701a2095c7a0406d81163c14045813f1b0206bc03681f71d7206dc79683a104c501b6045813f1b02008c6fb802d035e3d1404a81bb1d72061c65c81c701be3b842c18f3b1e4a0c6c76c816b0c6e0244787824b03fe249c73e806d01c21f9a09fc023035e013602192a28077022c7824023811604fc01d81af04aa008a01dc08b1e0a08dc09f804d048200ea026c08b0baa173c12f403b811637dc09f82371d4200ec7a286d103ee3fec75c804d0fba1f448ef404d81163cb411b82611d4100ee04580790076360475081951d3e1a8c026877a832b01e40ca804d809a04fa0cac39b027d013623a8660807704fc369808b027e0e9c026803b1e890136368819480773dc40458ea10b5208dc01d8f2d074e05ec3e78b6704da073c75c8199009a2604770403b874e07840df808b1d4208dc9c68e7d00760e9c0cf813f08460fb420a8f450b52173c47842638d9e09b212fcf4503ee3ae209fc08b04be3d1409f8d8100160974782425f81163d04354814e849f022c0bc8ea0827f022c11b8ea100d200c4782813f04be07dc1278eb91e5a351c0bc808b1d4208dc3e78b6704c30134580425f81163d043408f451e7e16a4183424f81163c143678ffa827f022c11e8d09046e341c3828681012e1e2c9ed813f04d108f6045823e846f022c72f8df7046e08f40458023049e1b4412ec1e504b30e9c136424f8116008c1278257835e0952127c08b1bee08f40458023049e073c12ac3a71f75093e0458ea11e8a37dc01b80231d7247b43ee87d120fa09061d387c4847b033c6c042378116397c6fb80d11e8100560458703035218fc3c186c90b7e19dc0ad8cd70f1600543b1844d0dc2135499d40f3811603ca11ac1750471070e27e81c28467) (ReplayFast.packedGroup 6 0x7449d893f06c9017e02f8bd480130b4c06e830d062a09e402f81130012053c24a8b9b02c203a4561411381ba10dc0a7849505a60c34171831511361dbc38f855f02c20d2c02182bd069a401c08940e986964f1402182bd06d1037650d80dd0f721ef4065885b09162fcc0b080e9252e2b6a074c27905a603743de885b09162fcc074814f05c614a43df888d091e195435985eb058d03a650d80dd0f7a216c2458bf3091e03a206ec2c304f22fe40a780dd0bd60b4c294816d05c60b1e44d86ed0caa15743a3875b11661f8c4128161058e2a6a0b6c48f143603a603b805f17364f140b08ac281bb123c50d80770a3a09e40a780e902da2fcc94080dd10b610f4874416d82da123c50d807717664f1408cc16115b503a62478a1b00ee147416986b310fe221c4488bf3019620b4074840302320ecc1da80ed02c204949128ad5024e0d4c833416d84f2053c32a855d091e286c03b851d05a6125c3598bf3110e224406587e3105a03a4201811907660ed40768161024a4894093816d15a90dae32a814e856f010c15b405f80be286c81f827880bf09e402f8161155d0b4e13c82d3029e286c6df8c7285a7053c13c836b05a6286a1b5c36d06d62b621b6ca1b02c22fcc7b788570fc620945d8436b9436040411f8bb0822704c4092854d026e1424236811301850da6034811086cb1a241a88769196e1d2c9f58b7b0d621abc38b85a30c9e21ea074c0e9105a10021b1c04523920c7c9e9873704510d862ad83fe86bf1b3c12c435d805211dc958434b829e0acc134869d1eaa1a1c3448baa85a30964026405f80be286a10dc21b070a138c45e41b3857a0d32081c5eb069903be15e847080bf2fcc0a7849d00be0d2c0a782d1020606cc07680ee827b12fc09e435b861a0d6618a82b7857a0442144c2b70dce0a22119c47d046502ee73480ba85ab157c16a410f821e0a4a0f3c71f03cd009e09b809e804b0094013404f809e08b21abc3ed07ad04462108110869b10640884349883604421a3c4a102210d161e1811086870f1c08843418812044219ec40702210cee20281108673187c08840818102044219bc60d02210cb61e281108653186408843278c120442192c40b02210c8e20b811086431854088431f8826044218ec41102210c6e291811086330f8c088431787c2044218ac52b02210c4e8f88faa862332f40938124861f1a8c0d6430d8c420442185c4b3022100f6348803c861312b40884307860e34840688d38860f034c06a8da6860b398c6fc80cf1b090c0e089819485fb352475a8edb1e6e26446f742fb8d4e3bea085c10b02c90bde2a1812485e7158c2af816483db07b409f42e9883a044417982f705d235a217bc3f107f2359a179c41d02223c546b583f31e25031e06382e485df033c0dc42d98936053a140cdff1a46380c20e82d883e707cc78b4043894e044200fc7210086007c140822f0b2d02be057822c85db04e41d18f7d17010bae09c80cc840b081405d42b385720aca157c2af029d0ba678883f71e2904f6292863b0919037e06980d501bd03de07b813d03150b9e00581e885cb002c172413d81a6033c09e42e583d20384170c00b05bb15cc13540eb9132054a070c0e1027e035407542079aca377c0678e448113022410342db8676053a01fc29b007d0b661fb811085ab12fc6c842d3a7d60072000c0011a160bd40c342cf82a64aac02642cba4ce044203fc07f02210b261188452858f1d1c32a85b300390b16412814e8587002c13542c19ffe3db215ec3df022105e632b81788577149c088410d82c22dc4064401180220432103c011040d0aa600882a882a300440a8420f8022083a15cc01109750ace0088dba828f00440a342b18022116a157c0111dd10ab60088f7a8557004463d42a7802247e2151c0110a010a860088b30853f004463c429d80222ff214cc01115bd0a5e0088c46852700445ff429180222ee2147c01118b90a360088ae08517004462f42878022321a142c01118fd0a0e0088b1884ff004459a427d8022293213cc01117d109de0088c5a84eb0044177427380223022138c011180109be0088a1c84db00443bb426b80221dea134c01106e9099e0088bbe84cb00445d3426380222eda130c0111739097e0088ad284b7004454e425780222b9a12ac0111561093e0088c6084971c1c28d4243a7ae054a120c52b068105e6197800482ab1f3c0bc40bb883a044201ec03d0a7602ec01e89bb1ec214dc3e484e902a908de2148211a22a04420fac0f71b0a0bcc6b841a98bda07020c8c5c30ce9017e02f8f6c82cb00440b2416785ae01d40384111803a287c108835102ce06a40fa81611822146415c814f0d1208dc1668bd906da40dc088871f1ede0b2405588570322096a11bc38513fe303a0fac14f042207d44128c1683eb231c1e090d71565059e108823702c230441208243068e0e0c25b880f102e2974401890f0a321e447b6856b1eea325c2438531192230340b38bc303ea1eaa121c241042208dc0b08c1118ce33e45d4424197d608441958c16846f2acc11b8bea847f1944412423784224f2460b41a9829e30540d48ab304223e54108926d0fa6282a0d4c161035101ce27d85451a1601cc67e4233816e452c348911a843f2de41af867e842300445fd41a9982a004439281a883d300447b841ad8022)) (q (ReplayFast.packedGroup 6 0x17c03180c5030a0d62031c1ad02c2030a00fc5c9023605bc18e834104da143c1538508800f012c2e4816f032a0d149ba800b029e03f405688990236113c075818310963fc429f842b000e075c0ef81c90682007c031850f063a1422003c14f01fa07340ec830d000e06fc1258fb3056206620e6c14f0d364d6401c802b03630bbc0aa418381d6113c215823482c706fc04b806a82b7126c2fa8f14829314240a1c50f04d904f60b18008824322c442840ff83ea03dc0d182f51b4103ee0b782230479021e137832b145901c6520808680cf45840a44063a1a60ac47d6405f82c20b0a013c0ff0b0603ac090800b04da13442c68183037a19a407d8161028a0b544588023046208b47f781db00be083a011c0eb0242002c13680ff028a0b54458855f0b1a160c33484d1088e05d403181e7004608040a1804d00f6009a011c71d097e123409e80670045018e0758121001609b407f814505aa22c42af858309a216340de871d0cd20d1407d84bf02ea056c03881b1091a04f423b8062830703ac090800b04da1c742c685830cd20d141d980ff01f603b4326858f02ea17ac2ed83cb1fde0b0c7dc814505aa1d14458818308ee06c610082d08307053c359888711161f8c4178a190fb609ba090c0ff122e48ec00a40ff81d6163c8cf873909aa42bc0ba844d0a7e03ac2c7919f091a12fc38e84d3111e10a4011823b05d103ae2c7858301d61c2c887845309aa0492075c453030606c42eb85db0e1a163c07581750b1a0f2c2ec8337029e160c0a981e303ca03fc887823d089e0494520849b0402151429f804906ae1234268863b0c960ac40908dee81ff0b9407f84810419060e0d885d70b1e03ac0ba858d07960cdc0a7858327ae046c0ec81dd030606641ab910f089e0ac4092853f085a134423b9166836306c49eb80eb0306046c227884b0a7e07340e8c00b04d907362c685830e3a09040de81d503b606fc03593590c76082a0d8c2c3001606c413641c1857614841ab41b18abe16342c1871d0a5206f4075800b02ea443c0a9844f109604947e981cd0a8a1a740d840eb8016096407541b18092160c2f48023062e12341ab40eb81d6114a0cccef905f63bd20aace6f1cd61a9473641219aee033c729410584b2054a069c0c9040d03462b98164817b158c0b240658d46096201cc475029e126c2448495093a034c082803901a202f435386a900ca382c12e8de680cb03bc09082591bca330c66285b700ca094c1488bcb161e05845518167021104860d781551bca0c7c19481df1bc201340908db482ab06bc0f481cf045607946e28dd3017f17547e440bd81a2053c6f4825903d2073c0eb81af03ca371c6de8e0d0d560914708822b1bad00e623a814f01a6041424a80391b5e393c12c81e903ae06bc0f28e231cea1aac2d48e77038208ac05e4039829e034c08286a70d5200e47398e4d014707941af4039829e1aa423a849b01a6041424a80a304b2392c6668ccf0b6e01947138039041207ba01ccda3063e391c01c80bf1c3225f471986370122091c31640bf827606c405f874104e9028e0d780a31c960c7c0ef83291c8e013470c8121841204ea051c1af029e07a40e781d70456079405e8e1f1b56028c71740d3829e11d406a80d3023a0ad412c81e90d4e1aa40d78dad1b5608ac11881d11b4236746cf803103320552082c14f020a1a9c35481fb01a204846938d2504b207a4115823103a206bc0fb8d15048a345a0fdc14f0d521a9c24a8d331a2634fc69e825903d208ac11881d1035e07dc6968d2f0147091c05141059a5203446a0406d820a034403641f79a320344698410f801203dc6b88cbb05f215445208d5a81730074087868b01720ad46a041a3860e0c120b6ce631d463b8c1228eba82a30024154801d06564e749cc93f51459046618b811082271a8c0f440ff985a0cbc14940e985e207ea06ec49d183902260058258810f47942354071911e021a02fc2e3034500be38f863b0c95002650d8009005e01d458b402f80122c5c50d827900be2fcc0a7849d005e059202fca1b04f20b5c0b08071155d00be28c82d71eda0b0442d8863067e1ef43d68cf516fa03fc4c2401182d20af4951808308da15144474009829e017c0448265001209dc099812501da286c0088bf31ede2174446885b093a1a2401786af051e1934214884b08a209341a340898022059202fc01d1436053c0088bf31ede215c3f1882517f100460048bed00be0b4c07482e30e3e002c0a78a1b02c2022403b849b056609a41a5801127da128c0e78d84811302240b080dd01d2017c16982e30016053c0898bef09120d2a089c30902c205d416985290abe1c7c2148b71057a11343398fb7022209a41a18345233a18ec0fb80ad06b903a602f82d30a520b8c38f874301bb0b4c0a7830d0936286c03b8161155e4f1400e4089801609ac0a782d300be0b8c0048a1b0a52022412782770e8e195c06e828f02a2128c18682bd069a226c1d983450dda0a2c289836081bb093c10980b702c2097a044c00901ba31a404480e9029e286c1c1880f21e231bc0a884a3057a05843868ce515b503a6377811881bb0b4c294814f00be0cbc0b082510cae0b8c40888150dfa22343ae86ed113617ac1aa830c801309e406e8009029e286c5f985192502217444688631032215c3f184931436) (ReplayFast.packedGroup 6 0x45a087c2f1021d01c6178807081f71a8c07d40b985e202e201cc6a3007105c6351825c80130bac0044163831200220aac6a3059d0546176800882970bc445841498d46064207ac6a301e9051e35182088137026c0044145842e00220a0c6a3110504e6351867a826b1a8c42441318d460bc40a3412f8d46208a090c6a30395046e35187fc82331a8c155410d8d460e2a085c6a30bf50426351818c820b1a8c3f940ff91e6002207cc6a30f9903ae35193a881c706d400440e18c6a002206ec4df0011034e35192a881a31a8c52240cd85e22902062c0090d464ada060c2f10cf902f63a78008816f1a8c34c40b38296002204fc0cd0011027609c800881271a8c13640918d4609aa043c2f104d1006e00d8143111d004e00d801327a501fe00b82c880af0eb434d85d7033a0a9402b845280f308646f4406781e625f40f640638a8a1132030c2bb069100ae015845280af005c11e40378486114a015c01702a500960128161029e10dc170849b005602ac3e5810900ee015c6b48d491a46096401b808f035e4b8c0544057804a01149e9801905c200ec00b80570b820f3411e80fd038d015e00d804500ae0d5a015c14f004a126c0b082e1002e0184015801b02e20084009817301864f4c71c8da91c3a39bc716838f1a7501862e085bb021a0552015c14f004a126c0b0855f05c200ec01580538f961c3421484fb00c20f940618239012e04dc029838d0dd2019c00482b300c500ee33582be80570b8401281610192053c24d8e6f0d120072013c88f27a500960b0855f086e0b8400b834305760cb411b80c90072009402681ff02a618fc0a18e4905c2032467e811d002e35a46f18e95063e223c04780371e2a020c05485a9035e3f72012c175002e00ec11e866b088e05841708237019200e40158259065a0aec1a1855f004a009c033813904d1019e26f8268804b0aec0f081cf03ca01fc1a081c3004900ee12c832d05760d0c2af82e102e608ac2278545085a10ac042803b00fe0d0401480e3029100ee0b082e1046e032401c822b089e0214215842d0a8a05cc196834505760d0c2af814f22ee00a407181430a120cf40aa81b9019e36546c986a51b2d00ae1a2834305c200ac115844f1fe2443c5208067010900ae12c832d05760d0c1708017047a00ec223866b00f207840e7807f0682021c004800102ea00960b0855f0056050c0ca8025034d021e04d80b3027211140cb4079804e03fc00481ab07460852031cf2702ba0be47714035856a36840318035012602446d440639c5a033c6e1405d8a42059202bc1430451013e2e0802e8097035c02580b5016e0a42025c25b05321e64146400b80160412017c4bf22de04c2013c3370231007e24a80dc802f1724025800707aa226400f801721b60ce40d64017803e005c1188007009e05bc02585c9220601741ea88990236002c8e78a45004e00ac18c807f08e612d4035402b875e04ba013c027075e02f43f9402786360c6403f811102ca030425a401f802e08c4003816f0096172488183d51132046c2af801f001605842af831b130e1fcc09c83af028a0acc18c807f03360444017804300f2034a00fc5c900960f5488188990236436c19c92a50fe605149414017803e05bc02585c9000e440c02e83d50636226408d80272036089c0ec81c5002e015c0158eff057a00a4283810a8057053c0b784b50302044408c802b06320ebc18981b080af015c02dc05f0191015e02e859d02c9005e44c802703b2007c00391030b92012c1ea831b02c2005c15b80c8802f001c02585c902de226488183d5003e009c11381d503b2071480d805d00b6005c0ca9007026e05842af831b0236027c77f8433037a018c0a181610636015c2af8565029e141419d85e102a206da031c137013e10cc2a58eff000e012c2e4816f002e0654803910300ba0f5418d8899035e046c0bb81f902820a240318505062e0cec2f08235007223cc15882fc80c746d409a405d803203e40ca405b863600a418c80578ae60442013c01f000e440c2e4804b07aa0c6c44c81bf00ae0c64013805b02c201742b9806a80bb157c00391030b92012c1ea831b023605bc31d80c90632010c03882030285016e18c826b004f0ce4013811080af007c00391030b92012c1ea816f032a12340b182dd004f0c2c161401f800e440c2e4804b07aa226408d816f03ae077c8ea807f068206fc16d8195091a0bcc04e8201012e3efc2368120800f226402585c9000e007c0928133004e01fc02d805702ca0d5c7dc93030e660922013c02700ba08c4224806a80bb007c092813302ca15342b9844e804f007c092813305ee002c00385c90096046c0b7805d02ca070431d802706ae136c36f928902fe19ac08640278612443c3358142803f017c005814f000e45dc1a2849b05e6051426884d50b92226408d816f02ca03440138063005601dc043844f003e08c431d806a810f002c0a780070b92226408d816f085210ac22381430c7601ac189810903b20552031c16f03be08bc114801f085606f4136401f889e03142a840078016012c2e4816f032a001c1ab848d05ba4f4c7e9866b0462053c02f81650abe126c070802700560e3403b80870011001e0058007061209aa003c04b02de06541a293750016001c118866b003e02b403140c58dca1612031c34500d6))) (q (q (ReplayFast.packedGroup 6 0x53a028c001018a053a026d087029d01260a7800123d1011e8f0814e807b1a240a7403b8cb2053a01cc00104f6053a01bc00112ad00d60008952805f0004510402b892a053a014c6ad029d00960008ab48047000460e40158d66053a003c2c30ae600040038015194e053c9f587d302c200045504015802a001e0a780010046001c57840238002053c00890eb02ce327c59d8023278a2f22011c06900ee0d6a010c001029e04e40bc401f80020a72008c14f0002007c0a7800102ea126c244849508ea0584049802304fa0a7c14c8285020200841508075004a00449398c65043e138c3dc8681023e08440768084804b00040a7849500490086000814f0936122424a8023053e0af40b0829908ea0aec049855f02ea0c341ac834d01020084012c2970342098a011c14f0002126c15d809302c2157c0ba8489092a008c52f89db14ce4f2401289f300aa28c4008c09b0002053c38f809d09360af415d855f08ea004403083590b760124803802f064e043407f814508ed00460208010804b053c000849b092a122452f82bd08ea0c341ac834d0102008451881a114190086000871f05c6008444d4023829e000423a849b0576024c0b0855f02ea122424a802315e22bb436382bd15921c7c0128a85061a0b8c1ac834d11360204010d00700420c0c0c94025829e000424a874705ae01d410d83511541008e0a78001092a04040b38023167608fc5864023829e000423a849b0576024c2448495061a0094014871f05c61d0c803802302ed00a6000903f17b50096000814f092a049404d812727921d349e78bc880470af460c40218002239200dc1f103d601649e9400980022652001c9e714da00f450b4001829e0b84000800309360252001c003000f0584048400385c2000c0328de30012392404780010f96001c78a8035086e1e5401185ef077a05940128f108013000c03282e1000233fc01a802b0cd619cc0ff805b00be014a001c03505c20004048802508a60024115808d044a008402d80390abe000c020867300c600ec0d7813b0ae2006c9e940098042016c00080390122157c01a8025000606bc1708009006e01340e48ead1e32392405f8ece80130b84000803501220094112802100b600e42af80030082114c33990af00c62c1401d800901c603940148571003500de00081af0042016c01c82e1006a01fc048855f004a000c0e781610572021c01a82e102d900861708035007600042b087cb046e1c34425805f09360f9c33980c30042014a011c00705c2056a000c09100024782001c035000e0b842298b05089a02ec140854d019e043c17480030456027a000c2e1085211345b88001008a01bc011816127a6030c1a280ac80470b8407a4001808e015c000803505c210a4226801716e219cc00380e10092008c1ab400185c2015c01a8429089a005c023849b000e178c17f805116e203a403e814b00f600dc0008b0b0571015e01a8b710cd602da023c007059500de01a82e10852113400b8007034600dc23482bb022100de00382e1086e126c7a88df91dc606a4751403585ce053c00382e1006e019c01a804d044205043548079011500d61708035006f0b8401b40358c7e1e2c0844007829e001c3a08092800f053c17080070166011c01d803503ca015c02e831f00c6114c11285b70082006c041405d83ca05a202bc169064500d6003814f05c200d4035805f00ca032402b805c80d703dc06f806c806b053c003806500ba00d402bc04700be0b8442585b7029e126c01d80b3012605d41e5810b00a500d602d82e1008e00d40a780570171017618681d0808f0b9c003c047029e01742db8007026a00e41708066808f053c059805d000e011c08a806a8167157c048406b80ba053c2db8007026a0b8407c8133019208dc24d8066800f01742db814f05c200ec0ff81430182013400385af215e018c582844d044a40d429f80bd016601ac02f8fca818301740a782e101821134161899d004903060668034817b15c439f830e816701040a1802700360c942468e9a80bb0b84015803505c206fc060844e806b053c01a805d0bae0b8401d80b6806b00d424d82e1012b08dc02d8038811b0b8400b822d08a5017601a805d008e126c1708453068a472408982e102a6031c03580d50e76379c3538de880bb03ec02e85b7023604bc0898115043a058a02ec23d0f8e06fa01ac2e1006a044c67f8cfd00ba06ec0f9816f0b7a046c097816280bb00d408982e1012a011e2db8146806b05cc023822b01260274170808d01c602cc04f807b01ce01742268429006901762db866b0456027c223805d0b1e1b8c15180dc80bb19ac02e408d8cd602f40ba805d87960192023c173008e16dc170804d00ba2c1405e819d02fd01760b98047009a027417081ff00ba33f481a86b5023a023422382e1086e3c6474a8f111ad239242da9125003a05a40e991c6811b02741708cff0aa10176170805f019210a481a8e510119011e070809d05c205bc1168231000e011c2268063160a42bc29f80b3013e48bc072806b00520a2402f863b00ba4cfa01ac2e100ca05c402b81af006a000a09dc2e1086e3a5409d8f1082e70b842298017047a212c0b9817f804a0b0a0bbc2bb0699006e351801a82e71a8c75740578d46015a033c6a300cd0096351802482871a8c0a141178d46) (ReplayFast.packedGroup 5 0x4e011800102d2004c0f285b703be023a009c095004200d401180010026021429480690abe040400f8025005e1d0c3879273005a1ee47cd80ed013500be003802300d2007c3a3855d0c9a1bb43ad88b3005b41441304025800e1d1c2ae80550c9a226c37680390b7e1d6c31e863f116631940a8813c8043018c1394001800e0214294802b02c20084000830d0ae600940d9804a8003008c03481610002010c016802f051a007c148402f80b2001a016c02d000d0006003802b02c20084042802500020c84024805b0c7a08440254025800e00ac029804a8003001c042852900420004017802302c20d340d98503009a009403c8292800313ec000834c805f058412b8021010a14a4011855f005e140c387834d24e602740284021804200d6011806902c2095c00f8266805f157c058804d112601140d9806e8043001c2b980850a52008c015855f06d6343c010830d0e6e1ce41b180b1247601047ab82708043001c015857302c2012c0038095020200ac1b585731eb602142948725004601a40b082bd03660ecc022802f0d02008429c8425197a11b405592a300fa06bc03180171e6a3a9c16f85a90af205ea010c0070e8e15741b5843f004220cc41a87650f7a22e438784e302462a643ad402f857a11ac74080ee804b01641464023812a009403b8022804b15cc012402d812a0404143823304cd0096003802b03a2009401682cb061a09fc03a8092805b001c01581610095009600381d1005605841b5804b000e0aec01582bd05960d2418680531b2a01d41414023803e0072010c00711822314418888d087e00a41d98102803f004405a83670601001e00f80070042017c0124021802200bc0118037006a007400f8baf10c61eb442b80cb004202d41a7807f14e644fc0ab802d025604a40548107113d00be017804f003e0404046801c80c70b0c0b08063013e00f4017409f80c60b3404f8025007b00f400e409f866a0072031c0630585012e064804b055e011c737406380c602560b0825480c7007c1b5802b00c60072042c56502c2021201cc5bf0071020e0eb8088809b157c44780830082026a01ec03d009a413c16240538b82014c0248210812702246b44007800e00ba027c16100490006000804e8097053c000804a8123045c0a7408f829e00040aa408d847e053a045c14f00020522042c0010551020600080f080ff11740a7407d81b2053a03ccc7d029d01be0a78001026101b62b6814e80d704840a7406780020ab40a74065829e000408c40638b9a053a030c993029d01760a780010209016e00080eb029d01669c4814e80af00047e74055829e0004069405381a2)) (q (ReplayFast.packedGroup 4 0x91c756400d8002001c05a834f005604b489d937d0f92029c3d4888d01b601a400682e901d23c4400285eb00d602bc21e80291d5a091c767400d800e00ac03d82051e9a17ac21e801480170004003800900560d3c05a814d1cc60034003802b1c920b9c005400d800e00ac7248091010602ea004c001000e02d41a7802b029a0ecc03e80170012398c005c087003100260008007076602d403e802b069e01cc0a685610012153c00585c100b900260008007016a0ecc03e834f029a002c2b0800f018600340048052801f003c09b80991efa015a005c0070026005c0158153047a002c03d8097035e3a8c0ae8df91ea6030c05288e107ce1f54038819e8033001c009802b1c92022470e818b00320ccc05181cf101239ac7628e2c8033001c009802b0316392470e8d3b066602240188809035e41ea009c001007a001a002c00724a23c5a000c26f058615cc003801300da008c00081690026157c0428529004a007c0108161000a063c01393d300361ccc38f8019002e00d40af923b04aa03f41884005800e06bc0428725004600ac0b081cf03ae00d41b580051e6a3b047538f5b02b21f54400862b05be0cc414a80871ea5007e003802300d200ac0b08d0f00ca019c1b5801f03490096003816900561cdc39c81e5031e009c0c3803304e5) (q (ReplayFast.packedGroup 3 0x263d380cb21ae0012003c2c30022001c004804700be032400592fa8007004c001400b8026035a004c01300c1001e000804305850006009800100be2b02002c0131581000600e80070002004c0158561069e01cc004800b001a0014007808905ce01ec0d78ea31e9a057414d817c801f001c009802b027e3c4474a80f3007d00160008007069e00ac0078005010200ec78b400f80f602440418204800b001c0158de3000e00040158f110752003405a834f0142029400280af1d9e05ac00787c914e6055c09481070f1e1fa40fe862f0115003e003802b000a02bc7678f11087a1ea444680db00d20ba42f5806b0052) (ReplayFast.packedGroup 0 0x7402f82c3000e0b64000807700090006001857300010016004912f0009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30614 : (runProg 6 (evenMask 217) (s30614,get4 s30614 0) p30614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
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
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h63 h64 h70 h76 h78 h80 h87 h90 h110 h126 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30614 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1076,(R Z4963 u76 76),Z1076,Z1076⟩,⟨Z1862,(R (R Z5611 u26 26) u90 90),Z1862,Z1862⟩,⟨Z2653,(R Z7018 u70 70),Z2653,Z2653⟩⟩,⟨⟨Z183,Z3816,Z183,Z183⟩,⟨Z1296,Z5196,Z1296,Z1296⟩,⟨Z2055,Z5768,Z2055,Z2055⟩,⟨Z2787,(R Z7399 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4262 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1490,Z5319,Z1490,Z1490⟩,⟨(R u107 Z2236 107),(R Z6478 u24 24),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2986,(R Z7654 u24 24),Z2986,Z2986⟩⟩,⟨⟨(R Z908 u26 26),Z4480,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5501 u126 126),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6852,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1113,(R (R (R Z4983 u26 26) u76 76) u90 90),Z1113,Z1113⟩,⟨Z1888,(R (R Z5629 u26 26) u90 90),Z1888,Z1888⟩,⟨Z2674,Z7078,Z2674,Z2674⟩⟩,⟨⟨(R u8 Z251 8),Z3858,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1387,(R Z5227 u87 87),Z1387,Z1387⟩,⟨Z2076,Z5828,Z2076,Z2076⟩,⟨(R (R Z2839 u87 87) u127 127),Z7457,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4371 u26 26) u87 87) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1516,(R (R Z5347 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u107 Z2269 107),(R Z6723 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3041 107),(R Z7682 u24 24),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z971,Z4580,Z971,Z971⟩,⟨(R u80 Z1668 80),(R Z5527 u87 87),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨Z2522,(R Z6888 u70 70),Z2522,Z2522⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1147 u70 70),(R Z5006 u76 76),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1966,(R (R (R Z5650 u26 26) u90 90) u126 126),Z1966,Z1966⟩,⟨(R u113 Z2718 113),(R Z7108 u24 24),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z344,Z3882,Z344,Z344⟩,⟨Z1407,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6050 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z2875 128),Z7553,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4428 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1573,(R Z5410 u126 126),Z1573,Z1573⟩,⟨(R u109 Z2320 109),Z6745,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3096 128),Z7783,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z1005,Z4696,Z1005,Z1005⟩,⟨Z1756,(R Z5556 u87 87),Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R Z6949 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1242,(R Z5031 u76 76),Z1242,Z1242⟩,⟨Z2032,(R Z5715 u126 126),Z2032,Z2032⟩,⟨Z2756,Z7142,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4116 u76 76) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1446,Z5270,Z1446,Z1446⟩,⟨(R u43 Z2212 43),(R Z6404 u24 24),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2924 113),Z7601,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4449 u26 26) u90 90),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1589,(R (R Z5439 u26 26) u90 90),Z1589,Z1589⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6819 u24 24),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3182 u64 64),Z7849,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1032,(R Z4932 u76 76),Z1032,Z1032⟩,⟨(R u107 Z1818 107),(R (R Z5593 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),(R (R Z6975 u24 24) u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3601,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1090 u87 87),(R (R Z4969 u76 76) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1867,(R (R (R Z5615 u26 26) u90 90) u126 126),Z1867,Z1867⟩,⟨Z2662,(R Z7025 u70 70),Z2662,Z2662⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3827,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1304 u90 90),(R (R Z5209 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u8 Z2059 8),(R Z5777 u126 126),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u63 Z2796 63),Z7414,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4319 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1497,(R Z5330 u87 87),Z1497,Z1497⟩,⟨(R u107 Z2241 107),Z6588,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2996 u90 90),(R Z7658 u24 24),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4506 u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1653,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1653,Z1653⟩,⟨(R u113 Z2509 113),Z6859,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1123,(R (R (R Z4987 u26 26) u76 76) u90 90),Z1123,Z1123⟩,⟨(R u109 Z1918 109),(R (R Z5634 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2678,Z7085,Z2678,Z2678⟩⟩,⟨⟨(R Z272 u14 14),Z3862,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1391,(R Z5232 u87 87),Z1391,Z1391⟩,⟨Z2081,Z5843,Z2081,Z2081⟩,⟨Z2846,Z7492,Z2846,Z2846⟩⟩,⟨⟨(R u45 Z631 45),(R Z4384 u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1521,Z5353,Z1521,Z1521⟩,⟨(R u107 Z2274 107),(R Z6728 u70 70),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3067,Z7708,Z3067,Z3067⟩⟩,⟨⟨(R Z985 u87 87),Z4604,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5533 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6895 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1162,(R (R Z5010 u76 76) u126 126),Z1162,Z1162⟩,⟨Z1981,Z5666,Z1981,Z1981⟩,⟨(R u113 Z2726 113),(R Z7112 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3886,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1411,Z5250,Z1411,Z1411⟩,⟨Z2175,(R Z6088 u70 70),Z2175,Z2175⟩,⟨(R u128 Z2880 128),(R Z7569 u24 24),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4432 u26 26) u90 90),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1577,(R Z5425 u87 87),Z1577,Z1577⟩,⟨(R u109 Z2324 109),Z6787,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3115 45),Z7791,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1018,(R Z4716 u126 126),Z1018,Z1018⟩,⟨Z1771,(R (R Z5564 u87 87) u126 126),Z1771,Z1771⟩,⟨(R u113 Z2558 113),(R Z6957 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3464⟩⟩,⟨⟨⟨Z141,Z3769,Z141,Z141⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5037 u76 76),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2041,(R Z5730 u126 126),Z2041,Z2041⟩,⟨Z2764,Z7152,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4201 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1462 u76 76) u90 90),Z5282,(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u43 Z2222 43),Z6418,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2937 113),Z7621,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4453 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1599,Z5454,Z1599,Z1599⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6823 u24 24),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩,⟨⟨Z1036,(R (R Z4938 u76 76) u87 87),Z1036,Z1036⟩,⟨(R u107 Z1830 107),(R (R Z5598 u26 26) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2626,(R (R Z6979 u24 24) u70 70),Z2626,Z2626⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R (R Z4974 u76 76) u87 87),Z1095,Z1095⟩,⟨Z1878,(R (R Z5620 u26 26) u90 90),Z1878,Z1878⟩,⟨Z2666,(R Z7031 u70 70),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z200 1),Z3831,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1361,Z5217,Z1361,Z1361⟩,⟨Z2063,(R Z5794 u126 126),Z2063,Z2063⟩,⟨(R u63 Z2807 63),(R Z7425 u24 24),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u107 Z557 107),Z4337,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1505,(R Z5336 u87 87),Z1505,Z1505⟩,⟨(R u43 Z2245 43),Z6666,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z7667 u24 24),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z936,Z4524,Z936,Z936⟩,⟨(R u80 Z1659 80),(R (R (R Z5515 u26 26) u87 87) u90 90),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2513 113),Z6867,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1134,(R Z4994 u76 76),Z1134,Z1134⟩,⟨(R u109 Z1931 109),(R (R Z5639 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),Z7092,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z305 8),Z3868,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1395,(R (R Z5237 u26 26) u90 90),Z1395,Z1395⟩,⟨Z2089,(R Z5860 u126 126),Z2089,Z2089⟩,⟨(R (R Z2865 u24 24) u64 64),Z7522,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4412 u87 87),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5374,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2301 45),Z6735,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3078 u64 64),Z7743,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z991,Z4636,Z991,Z991⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5539 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z6905 u24 24) u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1166,(R Z5015 u76 76),Z1166,Z1166⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z5685 u126 126),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2743,Z7125,Z2743,Z2743⟩⟩,⟨⟨(R u8 Z357 8),(R (R (R Z4070 u26 26) u76 76) u90 90),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1419,(R Z5256 u126 126),Z1419,Z1419⟩,⟨Z2196,Z6182,Z2196,Z2196⟩,⟨Z2885,(R Z7573 u24 24),Z2885,Z2885⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z4436 u26 26) u90 90),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u63 Z1581 63),(R (R Z5431 u26 26) u90 90),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6800,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u109 Z3151 109),Z7803,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1022,(R (R (R Z4924 u26 26) u76 76) u90 90),Z1022,Z1022⟩,⟨Z1778,(R Z5578 u87 87),Z1778,Z1778⟩,⟨(R u49 Z2578 49),(R Z6965 u70 70),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3794,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1254,(R Z5044 u76 76),Z1254,Z1254⟩,⟨Z2047,Z5739,Z2047,Z2047⟩,⟨Z2776,Z7161,Z2776,Z2776⟩⟩,⟨⟨Z474,Z4220,Z474,Z474⟩,⟨Z1466,(R Z5290 u126 126),Z1466,Z1466⟩,⟨(R u107 Z2226 107),Z6434,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2952,(R Z7643 u24 24),Z2952,Z2952⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4457 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5476,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6833,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,(R u128 Z3308 128)⟩,⟨⟨Z1041,(R Z4943 u76 76),Z1041,Z1041⟩,⟨Z1849,(R (R Z5602 u26 26) u90 90),Z1849,Z1849⟩,⟨Z2645,(R Z6996 u70 70),Z2645,Z2645⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,(R (R (R Z4979 u26 26) u76 76) u90 90),Z1103,Z1103⟩,⟨Z1884,(R (R Z5625 u26 26) u90 90),Z1884,Z1884⟩,⟨Z2670,(R Z7070 u24 24),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z233 65),Z3843,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1369,(R Z5223 u87 87),Z1369,Z1369⟩,⟨(R u8 Z2067 8),(R Z5814 u126 126),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7430 u24 24),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z573,Z4360,Z573,Z573⟩,⟨Z1510,(R (R Z5342 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u43 Z2249 43),(R Z6718 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7675 u24 24),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z959,Z4560,Z959,Z959⟩,⟨(R u128 Z1664 128),(R (R (R (R Z5519 u26 26) u87 87) u90 90) u126 126),(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R u113 Z2517 113),Z6872,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3679,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1143,(R Z5002 u76 76),Z1143,Z1143⟩,⟨Z1949,(R (R Z5644 u26 26) u90 90),Z1949,Z1949⟩,⟨(R u113 Z2708 113),Z7101,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3877,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1400,(R (R Z5241 u26 26) u90 90),Z1400,Z1400⟩,⟨(R Z2101 u72 72),Z6005,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2870,Z7535,Z2870,Z2870⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4424 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u78 Z1553 78),Z5387,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2310 45),Z6740,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3089 128),Z7770,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z998,Z4676,Z998,Z998⟩,⟨Z1748,(R Z5544 u87 87),Z1748,Z1748⟩,⟨(R u113 Z2550 113),(R Z6940 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1172 u24 24),(R Z5024 u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2018 u47 47),(R Z5705 u126 126),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2750,Z7137,Z2750,Z2750⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z4088 u76 76),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1431,Z5265,Z1431,Z1431⟩,⟨(R Z2203 u110 110),Z6316,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u49 Z2898 49),Z7584,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u80 Z752 80),(R (R Z4440 u26 26) u90 90),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u63 Z1585 63),(R (R Z5435 u26 26) u90 90),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u45 Z2334 45),Z6811,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3176,Z7830,Z3176,Z3176⟩⟩,⟨⟨Z1028,(R Z4928 u76 76),Z1028,Z1028⟩,⟨Z1782,(R (R Z5589 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2603 113),(R Z6969 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3800,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1278 u26 26),(R (R Z5049 u76 76) u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2051,Z5761,Z2051,Z2051⟩,⟨Z2783,(R Z7215 u24 24),Z2783,Z2783⟩⟩,⟨⟨(R u78 Z492 78),Z4240,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1471,(R Z5305 u126 126),Z1471,Z1471⟩,⟨(R u107 Z2230 107),(R Z6460 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2970 u26 26),(R Z7648 u24 24),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z904 u26 26),(R (R (R Z4462 u26 26) u90 90) u126 126),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R (R Z1624 u87 87) u127 127),Z5494,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u49 Z2492 49),Z6844,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u128 (R (R Z3313 u126 126) u127 127) 128)⟩,⟨⟨Z1064,(R (R (R Z4953 u26 26) u76 76) u90 90),Z1064,Z1064⟩,⟨Z1856,(R (R (R Z5606 u26 26) u90 90) u126 126),Z1856,Z1856⟩,⟨Z2649,(R Z7010 u70 70),Z2649,Z2649⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1077,(R (R (R (R Z4966 u26 26) u76 76) u87 87) u90 90),Z1077,Z1077⟩,⟨Z1863,(R (R Z5612 u26 26) u90 90),Z1863,Z1863⟩,⟨Z2654,(R Z7022 u70 70),Z2654,Z2654⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3817,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1299,Z5199,Z1299,Z1299⟩,⟨(R u8 Z2056 8),Z5770,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u63 Z2789 63),Z7402,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u43 Z522 43),Z4275,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1493,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1493,Z1493⟩,⟨(R u107 Z2238 107),(R Z6484 u24 24),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2993 u126 126),(R Z7655 u24 24),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z921,Z4484,Z921,Z921⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z5506 u126 126),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),Z6856,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R (R (R Z4984 u26 26) u76 76) u90 90),Z1114,Z1114⟩,⟨Z1889,(R (R (R Z5630 u26 26) u90 90) u126 126),Z1889,Z1889⟩,⟨Z2675,Z7079,Z2675,Z2675⟩⟩,⟨⟨(R u8 Z259 8),Z3859,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1388,(R Z5228 u87 87),Z1388,Z1388⟩,⟨Z2077,(R Z5830 u126 126),Z2077,Z2077⟩,⟨Z2840,Z7462,Z2840,Z2840⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4372 u26 26) u87 87) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1517,(R (R Z5348 u26 26) u90 90),Z1517,Z1517⟩,⟨(R u107 Z2270 107),(R Z6725 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3045 107),(R Z7683 u24 24),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z982,(R Z4584 u126 126),Z982,Z982⟩,⟨(R u128 Z1669 128),(R Z5529 u87 87),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u49 Z2523 49),(R (R Z6889 u24 24) u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1159,(R Z5007 u76 76),Z1159,Z1159⟩,⟨Z1967,Z5653,Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R Z7109 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3883,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1408,Z5247,Z1408,Z1408⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6054 u24 24) u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2876,Z7562,Z2876,Z2876⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4429 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1574,(R (R (R Z5418 u26 26) u87 87) u90 90),Z1574,Z1574⟩,⟨(R u109 Z2321 109),Z6758,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3102,Z7784,Z3102,Z3102⟩⟩,⟨⟨Z1009,Z4700,Z1009,Z1009⟩,⟨Z1768,(R (R Z5557 u87 87) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2555 113),(R Z6953 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1245,(R Z5032 u76 76),Z1245,Z1245⟩,⟨Z2034,Z5721,Z2034,Z2034⟩,⟨Z2757,Z7146,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z434 65),Z4193,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1448,Z5271,Z1448,Z1448⟩,⟨(R u43 Z2213 43),Z6406,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2928 113),Z7606,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4450 u26 26) u90 90),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u63 Z1590 63),(R (R Z5440 u26 26) u90 90),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6820 u24 24),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3184 u64 64)⟩,⟨⟨Z1033,(R Z4933 u76 76),Z1033,Z1033⟩,⟨(R u107 Z1819 107),(R (R Z5594 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R (R Z6976 u24 24) u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3602,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1091 u87 87),(R (R Z4970 u76 76) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1873,(R (R Z5617 u26 26) u90 90),Z1873,Z1873⟩,⟨Z2663,(R Z7027 u70 70),Z2663,Z2663⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3828,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1305 u90 90),Z5211,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2060,(R Z5784 u126 126),Z2060,Z2060⟩,⟨Z2797,Z7419,Z2797,Z2797⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4320 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1499,(R Z5331 u87 87),Z1499,Z1499⟩,⟨Z2242,Z6606,Z2242,Z2242⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7661 u24 24),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z932,(R Z4508 u126 126),Z932,Z932⟩,⟨(R u80 Z1654 80),(R (R (R Z5512 u26 26) u87 87) u90 90),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u113 Z2510 113),Z6860,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3323⟩⟩,⟨⟨⟨Z35,Z3656,Z35,Z35⟩,⟨Z1125,(R (R (R Z4988 u26 26) u76 76) u90 90),Z1125,Z1125⟩,⟨(R u109 Z1924 109),(R (R Z5635 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2679,Z7086,Z2679,Z2679⟩⟩,⟨⟨Z300,Z3863,Z300,Z300⟩,⟨Z1392,(R (R Z5233 u87 87) u126 126),Z1392,Z1392⟩,⟨Z2083,(R Z5848 u126 126),Z2083,Z2083⟩,⟨Z2852,(R Z7502 u24 24),Z2852,Z2852⟩⟩,⟨⟨(R u45 Z633 45),(R Z4392 u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1523,Z5360,Z1523,Z1523⟩,⟨(R u107 Z2276 107),(R Z6729 u70 70),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3073 u64 64),Z7733,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z986,Z4612,Z986,Z986⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5535 u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6896 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1163,(R Z5012 u76 76),Z1163,Z1163⟩,⟨(R Z1990 u110 110),Z5669,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2731,(R Z7113 u24 24),Z2731,Z2731⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4056 u76 76),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1412,Z5251,Z1412,Z1412⟩,⟨Z2176,Z6118,Z2176,Z2176⟩,⟨(R u128 Z2881 128),(R Z7570 u24 24),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R Z4433 u26 26) u90 90),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1578,(R Z5426 u87 87),Z1578,Z1578⟩,⟨(R u109 Z2325 109),Z6788,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u63 (R u45 Z3117 45) 63),Z7792,(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨Z1019,(R Z4921 u76 76),Z1019,Z1019⟩,⟨Z1773,(R Z5567 u87 87),Z1773,Z1773⟩,⟨Z2574,(R (R Z6959 u24 24) u70 70),Z2574,Z2574⟩,Z3465⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3773,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5039 u76 76),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2043,Z5734,Z2043,Z2043⟩,⟨Z2770,Z7158,Z2770,Z2770⟩⟩,⟨⟨Z455,(R (R Z4202 u26 26) u90 90),Z455,Z455⟩,⟨(R (R Z1463 u76 76) u90 90),(R Z5283 u126 126),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u43 Z2223 43),Z6422,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2942,Z7628,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4454 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1601,Z5465,Z1601,Z1601⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6824 u24 24),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩,⟨⟨Z1037,(R (R (R Z4939 u26 26) u76 76) u90 90),Z1037,Z1037⟩,⟨Z1833,(R (R Z5599 u26 26) u90 90),Z1833,Z1833⟩,⟨Z2628,(R (R Z6980 u24 24) u70 70),Z2628,Z2628⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1100,(R (R Z4975 u76 76) u87 87),Z1100,Z1100⟩,⟨Z1879,(R (R Z5621 u26 26) u90 90),Z1879,Z1879⟩,⟨Z2667,(R Z7032 u70 70),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z206 1),Z3835,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1362,Z5219,Z1362,Z1362⟩,⟨(R u8 Z2064 8),Z5799,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2816,(R Z7426 u24 24),Z2816,Z2816⟩⟩,⟨⟨(R u107 Z558 107),Z4338,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1506,(R Z5337 u87 87),Z1506,Z1506⟩,⟨(R u43 Z2246 43),(R Z6713 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3009 43),(R Z7668 u24 24),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z941,Z4532,Z941,Z941⟩,⟨(R u128 Z1660 128),(R (R (R Z5516 u26 26) u87 87) u90 90),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2514 113),Z6869,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3674,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1136,(R Z4997 u76 76),Z1136,Z1136⟩,⟨(R u109 Z1936 109),(R (R Z5640 u26 26) u90 90),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2688 49),(R Z7095 u24 24),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z306 8),Z3873,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1397,(R (R Z5238 u26 26) u90 90),Z1397,Z1397⟩,⟨Z2092,(R Z5866 u126 126),Z2092,Z2092⟩,⟨(R (R Z2866 u24 24) u64 64),Z7523,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4414 u87 87) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5379,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2306 45),(R Z6736 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 Z3079 128),Z7754,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z992,Z4640,Z992,Z992⟩,⟨Z1731,(R (R Z5540 u87 87) u126 126),Z1731,Z1731⟩,⟨(R u49 Z2531 49),(R Z6933 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R Z5018 u76 76),Z1167,Z1167⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z5691 u126 126),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2746,Z7131,Z2746,Z2746⟩⟩,⟨⟨(R u8 Z360 8),(R (R (R Z4071 u26 26) u76 76) u90 90),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1420,Z5258,Z1420,Z1420⟩,⟨Z2197,Z6298,Z2197,Z2197⟩,⟨(R u128 Z2886 128),(R Z7574 u24 24),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z4437 u26 26) u90 90),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u63 Z1582 63),(R (R Z5432 u26 26) u90 90),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u45 Z2330 45),(R Z6806 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3153 u126 126) u127 127),Z7804,(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z1025,(R Z4925 u76 76),Z1025,Z1025⟩,⟨Z1779,(R (R Z5584 u87 87) u126 126),Z1779,Z1779⟩,⟨(R u49 Z2579 49),(R Z6966 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3491⟩⟩,⟨⟨⟨Z156,Z3795,Z156,Z156⟩,⟨Z1273,(R (R Z5045 u76 76) u126 126),Z1273,Z1273⟩,⟨Z2048,(R Z5750 u126 126),Z2048,Z2048⟩,⟨Z2779,Z7163,Z2779,Z2779⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4224,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1467,Z5295,Z1467,Z1467⟩,⟨(R u107 Z2227 107),Z6438,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2957,(R Z7644 u24 24),Z2957,Z2957⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4458 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1621 u127 127),Z5481,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6839,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,(R u128 Z3310 128)⟩,⟨⟨Z1042,(R Z4944 u76 76),Z1042,Z1042⟩,⟨Z1850,(R (R Z5603 u26 26) u90 90),Z1850,Z1850⟩,⟨Z2646,(R Z7001 u70 70),Z2646,Z2646⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1104,(R (R (R Z4980 u26 26) u76 76) u90 90),Z1104,Z1104⟩,⟨Z1885,(R (R Z5626 u26 26) u90 90),Z1885,Z1885⟩,⟨Z2671,Z7073,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z237 65),Z3845,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1371,(R Z5224 u87 87),Z1371,Z1371⟩,⟨(R u8 Z2068 8),Z5818,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2836 u87 87),Z7444,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z579,(R Z4364 u126 126),Z579,Z579⟩,⟨Z1513,(R (R Z5343 u26 26) u90 90),Z1513,Z1513⟩,⟨(R u43 Z2250 43),(R (R Z6719 u24 24) u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3028 107),(R Z7676 u24 24),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z960,Z4568,Z960,Z960⟩,⟨(R u80 Z1665 80),(R Z5521 u87 87),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u113 Z2518 113),Z6879,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1144 u70 70),(R Z5003 u76 76),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1955,(R (R (R Z5645 u26 26) u90 90) u126 126),Z1955,Z1955⟩,⟨(R u113 Z2712 113),Z7102,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z320,Z3878,Z320,Z320⟩,⟨Z1401,(R (R Z5242 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6006,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z2871 128),Z7540,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4425 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u78 Z1559 78),(R Z5395 u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2311 45),Z6742,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3091 128),Z7772,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z999,Z4680,Z999,Z999⟩,⟨Z1749,(R Z5547 u87 87),Z1749,Z1749⟩,⟨(R u113 Z2551 113),(R Z6942 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1173 u24 24),(R Z5026 u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2020 u47 47),Z5709,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2751,Z7139,Z2751,Z2751⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z4092 u76 76),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1432,(R Z5266 u126 126),Z1432,Z1432⟩,⟨(R Z2204 u110 110),Z6336,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u49 Z2902 49),Z7591,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4442 u26 26) u90 90),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1586,(R (R Z5436 u26 26) u90 90),Z1586,Z1586⟩,⟨(R u45 Z2335 45),Z6812,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3179 u64 64),Z7833,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1029,(R Z4929 u76 76),Z1029,Z1029⟩,⟨Z1784,(R (R Z5590 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2604 113),(R (R Z6972 u24 24) u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3498⟩⟩,⟨⟨⟨Z161,Z3810,Z161,Z161⟩,⟨(R Z1279 u26 26),(R (R Z5054 u76 76) u126 126),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2052,Z5764,Z2052,Z2052⟩,⟨(R Z2784 u126 126),(R Z7229 u24 24),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u78 Z503 78),Z4244,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1477,(R Z5310 u126 126),Z1477,Z1477⟩,⟨(R u107 Z2232 107),(R Z6462 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2971 u26 26),(R Z7649 u24 24),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z905 u26 26),(R (R (R Z4464 u26 26) u90 90) u126 126),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1625,Z5496,Z1625,Z1625⟩,⟨(R u49 Z2495 49),Z6846,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u128 (R (R Z3314 u126 126) u127 127) 128)⟩,⟨⟨Z1065,(R Z4960 u76 76),Z1065,Z1065⟩,⟨Z1858,(R (R Z5608 u26 26) u90 90),Z1858,Z1858⟩,⟨Z2650,(R Z7011 u70 70),Z2650,Z2650⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1088,(R (R Z4967 u76 76) u87 87),Z1088,Z1088⟩,⟨Z1864,(R (R Z5613 u26 26) u90 90),Z1864,Z1864⟩,⟨Z2660,(R Z7023 u70 70),Z2660,Z2660⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3823,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1301 u90 90),Z5200,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2057,Z5771,Z2057,Z2057⟩,⟨(R u63 Z2792 63),Z7405,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4317 u26 26) u90 90),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1494,(R Z5328 u87 87),Z1494,Z1494⟩,⟨(R u107 Z2239 107),Z6578,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2994 u90 90) u126 126),(R Z7656 u24 24),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨Z922,Z4498,Z922,Z922⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z5509 u26 26) u87 87) u90 90),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z6857,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,(R (R (R Z4985 u26 26) u76 76) u90 90),Z1115,Z1115⟩,⟨Z1890,(R (R Z5632 u26 26) u90 90),Z1890,Z1890⟩,⟨Z2676,Z7082,Z2676,Z2676⟩⟩,⟨⟨(R u8 Z260 8),Z3860,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1389,(R Z5229 u87 87),Z1389,Z1389⟩,⟨Z2078,(R Z5833 u126 126),Z2078,Z2078⟩,⟨Z2841,Z7474,Z2841,Z2841⟩⟩,⟨⟨(R Z591 u16 16),(R Z4376 u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1518,(R (R Z5349 u26 26) u90 90),Z1518,Z1518⟩,⟨(R u107 Z2271 107),(R Z6726 u70 70),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3052,Z7701,Z3052,Z3052⟩⟩,⟨⟨(R Z983 u87 87),Z4592,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u128 (R u80 Z1670 80) 128),(R (R Z5530 u87 87) u126 126),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u49 Z2524 49),(R Z6892 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1160,(R Z5008 u76 76),Z1160,Z1160⟩,⟨Z1969,Z5660,Z1969,Z1969⟩,⟨(R u113 Z2720 113),(R Z7110 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3884,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1409,Z5248,Z1409,Z1409⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6056 u24 24) u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z2877 128),(R Z7567 u24 24),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z4430 u26 26) u90 90),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1575,(R Z5421 u87 87),Z1575,Z1575⟩,⟨(R u109 Z2322 109),(R Z6781 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,Z7787,Z3105,Z3105⟩⟩,⟨⟨Z1016,(R Z4704 u126 126),Z1016,Z1016⟩,⟨Z1769,(R Z5561 u87 87),Z1769,Z1769⟩,⟨(R u113 Z2556 113),(R Z6954 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5033 u76 76),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2035,Z5722,Z2035,Z2035⟩,⟨Z2759,Z7148,Z2759,Z2759⟩⟩,⟨⟨(R u65 Z440 65),Z4195,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5274,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u43 Z2214 43),Z6410,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2930 113),Z7608,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4451 u26 26) u90 90),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u63 Z1591 63),(R (R (R Z5441 u26 26) u90 90) u126 126),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨Z2435,(R Z6821 u24 24),Z2435,Z2435⟩,(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩,⟨⟨Z1034,(R Z4934 u76 76),Z1034,Z1034⟩,⟨(R u107 Z1827 107),(R (R Z5595 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R (R Z6977 u24 24) u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1093,(R (R Z4971 u76 76) u87 87),Z1093,Z1093⟩,⟨Z1876,(R (R Z5618 u26 26) u90 90),Z1876,Z1876⟩,⟨Z2664,(R Z7028 u70 70),Z2664,Z2664⟩⟩,⟨⟨Z194,Z3829,Z194,Z194⟩,⟨Z1306,Z5212,Z1306,Z1306⟩,⟨Z2061,(R Z5786 u126 126),Z2061,Z2061⟩,⟨(R u63 Z2802 63),(R Z7423 u24 24),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u107 Z554 107),Z4324,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1501,(R Z5332 u87 87),Z1501,Z1501⟩,⟨(R u43 Z2243 43),Z6654,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z2998 u90 90) u126 126),(R Z7663 u24 24),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R Z933 u90 90),Z4516,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u128 Z1655 128),(R (R (R Z5513 u26 26) u87 87) u90 90),(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u113 Z2511 113),Z6863,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3658,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,(R (R (R (R Z4989 u26 26) u76 76) u90 90) u126 126),Z1128,Z1128⟩,⟨(R u109 Z1925 109),(R (R (R Z5636 u26 26) u90 90) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2680,Z7089,Z2680,Z2680⟩⟩,⟨⟨(R u8 Z302 8),Z3864,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1393,(R (R Z5235 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2086,(R Z5850 u126 126),Z2086,Z2086⟩,⟨(R Z2863 u24 24),(R Z7506 u24 24),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4404 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1528,(R Z5361 u126 126),Z1528,Z1528⟩,⟨(R u45 Z2299 45),Z6733,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3075 u64 64),Z7737,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4616 u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5537 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6897 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3399⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3716,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1164,(R Z5013 u76 76),Z1164,Z1164⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z5670 u126 126),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2734,(R Z7114 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R Z352 u87 87),(R Z4064 u76 76),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1413,Z5253,Z1413,Z1413⟩,⟨Z2177,(R Z6122 u24 24),Z2177,Z2177⟩,⟨Z2882,(R Z7571 u24 24),Z2882,Z2882⟩⟩,⟨⟨Z724,(R (R Z4434 u26 26) u90 90),Z724,Z724⟩,⟨(R u63 Z1579 63),(R Z5428 u87 87),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2326 109),(R Z6794 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u63 (R u45 Z3121 45) 63),Z7797,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨Z1020,(R Z4922 u76 76),Z1020,Z1020⟩,⟨Z1774,(R Z5569 u87 87),Z1774,Z1774⟩,⟨Z2575,(R Z6962 u70 70),Z2575,Z2575⟩,Z3467⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3774,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5040 u76 76) u126 126),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2044,Z5735,Z2044,Z2044⟩,⟨Z2772,Z7159,Z2772,Z2772⟩⟩,⟨⟨Z459,(R (R Z4203 u26 26) u90 90),Z459,Z459⟩,⟨(R Z1464 u76 76),Z5285,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u43 Z2224 43),Z6426,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2946,Z7630,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4455 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1610,Z5473,Z1610,Z1610⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6825 u24 24),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,(R u63 (R Z3237 u47 47) 63)⟩,⟨⟨Z1039,(R Z4940 u76 76),Z1039,Z1039⟩,⟨Z1837,(R (R Z5600 u26 26) u90 90),Z1837,Z1837⟩,⟨Z2640,(R Z6993 u70 70),Z2640,Z2640⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,(R (R Z4976 u76 76) u87 87),Z1101,Z1101⟩,⟨Z1882,(R (R Z5622 u26 26) u90 90),Z1882,Z1882⟩,⟨Z2668,(R Z7034 u70 70),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z231 65),Z3840,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1365,(R Z5220 u126 126),Z1365,Z1365⟩,⟨(R u8 Z2065 8),(R Z5809 u126 126),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2819,(R Z7428 u24 24),Z2819,Z2819⟩⟩,⟨⟨(R Z559 u76 76),Z4340,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1507,(R (R Z5340 u26 26) u90 90),Z1507,Z1507⟩,⟨(R u43 Z2247 43),(R Z6716 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7673 u24 24),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z957,(R Z4548 u126 126),Z957,Z957⟩,⟨(R u128 (R u80 Z1661 80) 128),(R (R (R Z5517 u26 26) u87 87) u90 90),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u113 Z2515 113),Z6870,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1139,(R Z4999 u76 76),Z1139,Z1139⟩,⟨Z1939,(R (R (R Z5641 u26 26) u90 90) u126 126),Z1939,Z1939⟩,⟨(R u49 Z2693 49),Z7098,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3874,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1398,(R (R Z5239 u26 26) u90 90),Z1398,Z1398⟩,⟨(R Z2099 u72 72),(R Z5869 u126 126),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2867,Z7525,Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4416 u87 87) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5380 u126 126),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 Z2308 45),Z6738,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3080,Z7755,Z3080,Z3080⟩⟩,⟨⟨Z993,(R Z4644 u126 126),Z993,Z993⟩,⟨Z1742,(R Z5542 u87 87),Z1742,Z1742⟩,⟨(R u49 Z2532 49),(R (R Z6934 u24 24) u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,(R (R Z5019 u76 76) u126 126),Z1168,Z1168⟩,⟨Z1996,Z5699,Z1996,Z1996⟩,⟨Z2748,Z7132,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z366 8),(R (R (R Z4072 u26 26) u76 76) u90 90),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1423,Z5262,Z1423,Z1423⟩,⟨Z2201,(R Z6302 u24 24),Z2201,Z2201⟩,⟨Z2889,(R Z7575 u24 24),Z2889,Z2889⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4438 u26 26) u90 90),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1583,(R (R Z5433 u26 26) u90 90),Z1583,Z1583⟩,⟨(R u45 Z2331 45),Z6809,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3163,Z7805,Z3163,Z3163⟩⟩,⟨⟨Z1026,(R Z4926 u76 76),Z1026,Z1026⟩,⟨Z1780,(R (R Z5587 u26 26) u90 90),Z1780,Z1780⟩,⟨(R u49 Z2588 49),(R Z6967 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3797,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1275 u26 26),(R Z5047 u76 76),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2049,Z5753,Z2049,Z2049⟩,⟨(R Z2781 u126 126),Z7164,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z4232,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1468,(R Z5296 u126 126),Z1468,Z1468⟩,⟨(R u107 Z2228 107),Z6442,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2958,(R Z7646 u24 24),Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4459 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5482,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2490 49),Z6840,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u128 (R (R Z3311 u126 126) u127 127) 128)⟩,⟨⟨Z1044,(R Z4946 u76 76),Z1044,Z1044⟩,⟨Z1851,(R (R Z5604 u26 26) u90 90),Z1851,Z1851⟩,⟨Z2647,(R Z7003 u70 70),Z2647,Z2647⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,(R (R (R Z4981 u26 26) u76 76) u90 90),Z1105,Z1105⟩,⟨Z1886,(R (R Z5627 u26 26) u90 90),Z1886,Z1886⟩,⟨Z2672,Z7076,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1383,(R Z5225 u87 87),Z1383,Z1383⟩,⟨(R u8 Z2069 8),Z5819,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R (R Z2837 u87 87) u127 127),Z7445,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4369 u26 26) u87 87) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1514,(R (R Z5345 u26 26) u90 90),Z1514,Z1514⟩,⟨(R u43 Z2251 43),(R Z6721 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3033 107),(R Z7678 u24 24),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z962,Z4572,Z962,Z962⟩,⟨(R u128 Z1666 128),(R Z5522 u87 87),(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u113 Z2519 113),(R Z6886 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1145 u70 70),(R Z5004 u76 76),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1962,(R (R Z5647 u26 26) u90 90),Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z7104,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z326,Z3880,Z326,Z326⟩,⟨Z1403,(R (R Z5243 u26 26) u90 90),Z1403,Z1403⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6008,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2873,Z7550,Z2873,Z2873⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4426 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5399,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6743,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3093,Z7778,Z3093,Z3093⟩⟩,⟨⟨Z1003,Z4684,Z1003,Z1003⟩,⟨Z1754,(R Z5548 u87 87),Z1754,Z1754⟩,⟨(R u113 Z2552 113),(R Z6943 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1238,(R (R Z5027 u76 76) u126 126),Z1238,Z1238⟩,⟨(R Z2021 u47 47),Z5710,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2752,Z7140,Z2752,Z2752⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z4104 u76 76),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1433,Z5268,Z1433,Z1433⟩,⟨Z2205,Z6350,Z2205,Z2205⟩,⟨Z2916,Z7597,Z2916,Z2916⟩⟩,⟨⟨Z776,(R (R Z4444 u26 26) u90 90),Z776,Z776⟩,⟨(R u63 Z1587 63),(R (R Z5437 u26 26) u90 90),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u45 Z2337 45),Z6815,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3180 u64 64),Z7838,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1030,(R Z4930 u76 76),Z1030,Z1030⟩,⟨(R u43 Z1789 43),(R (R Z5591 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),(R (R Z6973 u24 24) u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3500⟩⟩,⟨⟨⟨Z165,Z3811,Z165,Z165⟩,⟨Z1292,(R Z5194 u87 87),Z1292,Z1292⟩,⟨(R u8 Z2053 8),Z5765,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2785 u126 126),Z7261,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4246 u126 126),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1487,(R (R Z5314 u26 26) u90 90),Z1487,Z1487⟩,⟨(R u107 Z2233 107),(R Z6470 u24 24),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2972 u26 26),(R Z7652 u24 24),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z906,Z4472,Z906,Z906⟩,⟨Z1626,(R Z5497 u126 126),Z1626,Z1626⟩,⟨(R u49 Z2496 49),Z6848,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u128 (R Z3315 u127 127) 128)⟩,⟨⟨Z1067,(R Z4961 u76 76),Z1067,Z1067⟩,⟨Z1859,(R (R Z5609 u26 26) u90 90),Z1859,Z1859⟩,⟨Z2651,(R Z7012 u70 70),Z2651,Z2651⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3598,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1089 u87 87),(R (R Z4968 u76 76) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1866,(R (R Z5614 u26 26) u90 90),Z1866,Z1866⟩,⟨Z2661,(R Z7024 u70 70),Z2661,Z2661⟩⟩,⟨⟨(R Z191 u76 76),Z3826,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1302 u90 90),Z5201,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2058 8),(R Z5772 u126 126),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u63 Z2795 63),(R Z7411 u24 24),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4318 u26 26) u90 90),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1496,(R Z5329 u87 87),Z1496,Z1496⟩,⟨(R u107 Z2240 107),Z6586,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z2995 u90 90) u126 126),(R Z7657 u24 24),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R Z930 u90 90),Z4500,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z5510 u26 26) u87 87) u90 90),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),Z6858,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1122,(R (R (R Z4986 u26 26) u76 76) u90 90),Z1122,Z1122⟩,⟨(R u45 Z1892 45),(R (R Z5633 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2677,(R Z7083 u24 24),Z2677,Z2677⟩⟩,⟨⟨(R u8 Z263 8),Z3861,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1390,(R Z5230 u87 87),Z1390,Z1390⟩,⟨Z2080,(R Z5835 u126 126),Z2080,Z2080⟩,⟨Z2843,Z7475,Z2843,Z2843⟩⟩,⟨⟨Z618,(R Z4379 u87 87),Z618,Z618⟩,⟨Z1519,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1519,Z1519⟩,⟨(R u107 Z2273 107),(R Z6727 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3061,Z7706,Z3061,Z3061⟩⟩,⟨⟨(R Z984 u87 87),Z4600,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u128 (R u80 Z1671 80) 128),(R Z5532 u87 87),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u49 Z2525 49),(R Z6893 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1161,(R Z5009 u76 76),Z1161,Z1161⟩,⟨Z1975,Z5664,Z1975,Z1975⟩,⟨(R u113 Z2725 113),(R Z7111 u24 24),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3885,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1410,Z5249,Z1410,Z1410⟩,⟨Z2155,(R Z6068 u70 70),Z2155,Z2155⟩,⟨Z2879,(R Z7568 u24 24),Z2879,Z2879⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R Z4431 u26 26) u90 90),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u63 Z1576 63),(R Z5423 u87 87),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 Z2323 109),Z6784,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u63 (R u45 Z3108 45) 63),Z7788,(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨Z1017,Z4712,Z1017,Z1017⟩,⟨Z1770,(R Z5563 u87 87),Z1770,Z1770⟩,⟨(R u113 Z2557 113),(R Z6956 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3463⟩⟩,⟨⟨⟨Z139,Z3767,Z139,Z139⟩,⟨(R Z1249 u87 87),(R (R Z5034 u76 76) u126 126),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2038,(R Z5723 u126 126),Z2038,Z2038⟩,⟨Z2763,Z7149,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z446 65),(R Z4200 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1461 u90 90),(R Z5275 u126 126),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u43 Z2218 43),Z6414,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2934 113),Z7616,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4452 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 Z1592 63),Z5446,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6822 u24 24),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩,⟨⟨Z1035,(R (R Z4935 u76 76) u126 126),Z1035,Z1035⟩,⟨(R u107 Z1828 107),(R (R (R Z5596 u26 26) u90 90) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R (R Z6978 u24 24) u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1094 u87 87),(R (R Z4972 u76 76) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1877,(R (R Z5619 u26 26) u90 90),Z1877,Z1877⟩,⟨Z2665,(R Z7029 u70 70),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z195 1),Z3830,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,Z5216,Z1360,Z1360⟩,⟨(R u8 Z2062 8),Z5790,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u63 Z2805 63),(R Z7424 u24 24),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u107 Z556 107),Z4332,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1503,(R Z5333 u87 87),Z1503,Z1503⟩,⟨(R u43 Z2244 43),Z6658,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2999,(R Z7664 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R Z934 u90 90),Z4520,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1656,(R (R (R Z5514 u26 26) u87 87) u90 90),Z1656,Z1656⟩,⟨(R u113 Z2512 113),Z6866,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3671,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1132,(R Z4992 u76 76),Z1132,Z1132⟩,⟨(R u109 Z1930 109),(R (R Z5638 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,Z7090,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z303 8),Z3866,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1394,(R (R Z5236 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2087,Z5854,Z2087,Z2087⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7507 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4408 u87 87),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1534,Z5373,Z1534,Z1534⟩,⟨(R u45 Z2300 45),Z6734,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3077 u64 64),Z7742,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z989,Z4632,Z989,Z989⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5538 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6898 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3412⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨Z1165,(R Z5014 u76 76),Z1165,Z1165⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z5678 u126 126),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2737,(R Z7115 u24 24),Z2737,Z2737⟩⟩,⟨⟨(R u8 Z354 8),(R (R (R Z4069 u26 26) u76 76) u90 90),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1418,Z5255,Z1418,Z1418⟩,⟨Z2178,(R Z6124 u24 24),Z2178,Z2178⟩,⟨(R u128 Z2884 128),(R Z7572 u24 24),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z736,(R (R Z4435 u26 26) u90 90),Z736,Z736⟩,⟨Z1580,(R (R Z5429 u87 87) u126 126),Z1580,Z1580⟩,⟨(R u109 Z2327 109),Z6797,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3150 109),Z7798,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1021,(R (R Z4923 u76 76) u87 87),Z1021,Z1021⟩,⟨Z1775,(R (R Z5570 u87 87) u126 126),Z1775,Z1775⟩,⟨(R u49 Z2576 49),(R Z6963 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3793,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R Z1253 u72 72),(R Z5042 u76 76),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2046,(R Z5736 u126 126),Z2046,Z2046⟩,⟨Z2773,Z7160,Z2773,Z2773⟩⟩,⟨⟨Z463,(R (R Z4204 u26 26) u90 90),Z463,Z463⟩,⟨(R (R Z1465 u76 76) u90 90),Z5289,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R (R u43 Z2225 43) u47 47),Z6430,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2947,(R Z7639 u24 24),Z2947,Z2947⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4456 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1619 u87 87),Z5475,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6830,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,(R u128 Z3307 128)⟩,⟨⟨Z1040,(R Z4942 u76 76),Z1040,Z1040⟩,⟨Z1840,(R (R Z5601 u26 26) u90 90),Z1840,Z1840⟩,⟨Z2641,(R Z6995 u70 70),Z2641,Z2641⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,(R (R (R Z4977 u76 76) u87 87) u126 126),Z1102,Z1102⟩,⟨Z1883,(R (R (R Z5623 u26 26) u90 90) u126 126),Z1883,Z1883⟩,⟨Z2669,Z7068,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1368,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1368,Z1368⟩,⟨Z2066,(R Z5812 u126 126),Z2066,Z2066⟩,⟨(R Z2834 u127 127),(R Z7429 u24 24),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z568,Z4356,Z568,Z568⟩,⟨Z1509,(R (R Z5341 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u43 Z2248 43),(R Z6717 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7674 u24 24),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z958,Z4556,Z958,Z958⟩,⟨Z1662,(R (R (R Z5518 u26 26) u87 87) u90 90),Z1662,Z1662⟩,⟨(R u113 Z2516 113),Z6871,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1142 u70 70),(R (R Z5000 u76 76) u126 126),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1943,(R (R Z5643 u26 26) u90 90),Z1943,Z1943⟩,⟨(R u49 Z2694 49),Z7099,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3875,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1399,(R (R Z5240 u26 26) u90 90),Z1399,Z1399⟩,⟨(R Z2100 u72 72),Z5978,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u128 Z2868 128),Z7534,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4422 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u78 Z1548 78),Z5385,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2309 45),Z6739,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 Z3083 128),Z7756,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z997,Z4662,Z997,Z997⟩,⟨Z1745,(R Z5543 u87 87),Z1745,Z1745⟩,⟨(R u113 Z2549 113),(R Z6937 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1169 u24 24),(R Z5023 u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2017 u47 47),(R Z5700 u126 126),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2749,Z7134,Z2749,Z2749⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R Z4080 u76 76),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1430,Z5263,Z1430,Z1430⟩,⟨(R Z2202 u110 110),(R Z6304 u24 24),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2893,(R Z7576 u24 24),Z2893,Z2893⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R Z4439 u26 26) u90 90),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1584,(R (R Z5434 u26 26) u90 90),Z1584,Z1584⟩,⟨(R u45 Z2332 45),Z6810,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3165,Z7819,Z3165,Z3165⟩⟩,⟨⟨Z1027,(R Z4927 u76 76),Z1027,Z1027⟩,⟨Z1781,(R (R Z5588 u26 26) u90 90),Z1781,Z1781⟩,⟨(R u113 Z2602 113),(R Z6968 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3799,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1276 u26 26),(R Z5048 u76 76),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2050,Z5758,Z2050,Z2050⟩,⟨(R Z2782 u126 126),Z7167,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4236,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1469,Z5304,Z1469,Z1469⟩,⟨(R u107 Z2229 107),(R Z6458 u24 24),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2963,(R Z7647 u24 24),Z2963,Z2963⟩⟩,⟨⟨Z883,(R (R Z4460 u26 26) u90 90),Z883,Z883⟩,⟨(R (R Z1623 u87 87) u127 127),Z5484,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2491 49),Z6842,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u128 (R (R Z3312 u126 126) u127 127) 128)⟩,⟨⟨Z1063,(R Z4949 u76 76),Z1063,Z1063⟩,⟨Z1853,(R (R Z5605 u26 26) u90 90),Z1853,Z1853⟩,⟨Z2648,(R Z7005 u70 70),Z2648,Z2648⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1112,(R (R (R Z4982 u26 26) u76 76) u90 90),Z1112,Z1112⟩,⟨Z1887,(R (R Z5628 u26 26) u90 90),Z1887,Z1887⟩,⟨Z2673,Z7077,Z2673,Z2673⟩⟩,⟨⟨(R Z244 u70 70),Z3854,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1385,(R Z5226 u87 87),Z1385,Z1385⟩,⟨Z2070,(R Z5821 u126 126),Z2070,Z2070⟩,⟨(R (R Z2838 u87 87) u127 127),Z7455,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4370 u26 26) u87 87) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1515,(R (R Z5346 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u43 Z2252 43),(R Z6722 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3035 107),(R Z7679 u24 24),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z970,Z4576,Z970,Z970⟩,⟨(R u128 (R u80 Z1667 80) 128),(R Z5526 u87 87),(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u113 Z2521 113),(R Z6887 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1146 u70 70),(R Z5005 u76 76),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1964,(R (R (R Z5648 u26 26) u90 90) u126 126),Z1964,Z1964⟩,⟨(R u113 Z2714 113),(R Z7107 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z341,Z3881,Z341,Z341⟩,⟨Z1404,(R (R Z5244 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6044 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 Z2874 128),Z7552,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4427 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1572,Z5400,Z1572,Z1572⟩,⟨(R u109 Z2319 109),Z6744,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3095 128),Z7782,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z1004,(R Z4688 u126 126),Z1004,Z1004⟩,⟨Z1755,(R (R Z5549 u87 87) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R (R Z6947 u24 24) u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1240,(R Z5029 u76 76),Z1240,Z1240⟩,⟨(R Z2022 u47 47),Z5711,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2754,Z7141,Z2754,Z2754⟩⟩,⟨⟨Z406,(R Z4112 u76 76),Z406,Z406⟩,⟨(R Z1435 u26 26),Z5269,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R Z2206 u110 110),(R Z6402 u24 24),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u113 Z2921 113),Z7599,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4448 u26 26) u90 90),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u63 Z1588 63),(R (R Z5438 u26 26) u90 90),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6816,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3181 u64 64),Z7844,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1031,(R Z4931 u76 76),Z1031,Z1031⟩,⟨(R u107 Z1815 107),(R (R Z5592 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),(R (R Z6974 u24 24) u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3505⟩⟩,⟨⟨⟨Z177,Z3813,Z177,Z177⟩,⟨Z1293,(R (R Z5195 u26 26) u90 90),Z1293,Z1293⟩,⟨Z2054,(R Z5766 u126 126),Z2054,Z2054⟩,⟨(R Z2786 u126 126),Z7279,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z512,(R Z4248 u126 126),Z512,Z512⟩,⟨Z1488,Z5317,Z1488,Z1488⟩,⟨(R u107 Z2234 107),(R Z6472 u24 24),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2975,(R Z7653 u24 24),Z2975,Z2975⟩⟩,⟨⟨(R Z907 u26 26),Z4476,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R Z1646 u16 16) u24 24),Z5500,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u49 Z2499 49),Z6850,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u128 (R Z3316 u126 126) 128)⟩,⟨⟨Z1068,(R Z4962 u76 76),Z1068,Z1068⟩,⟨Z1861,(R (R Z5610 u26 26) u90 90),Z1861,Z1861⟩,⟨Z2652,(R Z7016 u70 70),Z2652,Z2652⟩,Z3583⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30614 ok30614)
