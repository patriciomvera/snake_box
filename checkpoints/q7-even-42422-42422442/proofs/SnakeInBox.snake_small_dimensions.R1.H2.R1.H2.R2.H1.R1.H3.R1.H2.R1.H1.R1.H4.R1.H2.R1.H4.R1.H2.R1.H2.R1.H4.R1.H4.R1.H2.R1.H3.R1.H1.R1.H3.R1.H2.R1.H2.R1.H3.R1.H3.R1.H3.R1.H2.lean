import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s25532 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (node (lf 125905692598437) (lf 950352989393338382) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874309) (lf 1071947981517602854) (lf 57729796874309) (lf 57729796874309)) (lf 7449927719)) (node (node (lf 84122371432583) (lf 1008913529518686238) (lf 84122371432583) (lf 84122371432583)) (node (lf 8633913990596238000266) (lf 630578717843881992) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092016033906830) (lf 9002812838871671652388) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1958095)) (node (node (lf 10671480967) (lf 9371846792941266337816) (lf 10671480967) (lf 10671480967)) (node (lf 7852204053) (lf 720657313635139596) (lf 7852204053) (lf 7852204053)) (node (lf 1728711) (lf 8707800052675719594040) (lf 1728711) (lf 1728711)) (lf 1711436586065756268)) (node (node (lf 10330573028832560988168) (lf 139652204838996) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823216705567) (lf 8707664921597154050062) (lf 69823216705567) (lf 69823216705567)) (lf 1040479) (lf 3260711))) (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 1368199) (lf 129756533358700) (lf 1368199) (lf 1368199)) (node (lf 8560262142083443769540) (lf 134151156957232) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1049465172316979368)) (node (node (lf 7379454317793297612932) (lf 9371630615761105649680) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739125901) (lf 747685508200841224) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448521) (lf 8560118003799113007142) (lf 14027448521) (lf 14027448521)) (lf 16577880243)) (node (node (lf 88520417992845) (lf 139648580960286) (lf 88520417992845) (lf 88520417992845)) (node (lf 1107989974287270054) (lf 882793497290637324) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 6510288921) (lf 9408965512754617893054)) (node (node (lf 7969822190145161576584) (lf 7822338313941447966760) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325151) (lf 6567779561946705330196) (lf 17114325151) (lf 17114325151)) (lf 843877) (lf 3277107))) (node (node (node (lf 4630814725) (lf 1144021517400522768) (lf 4630814725) (lf 4630814725)) (node (lf 31338833158153) (lf 1099000915631702052) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132458639373) (lf 1098982773421408318) (lf 51132458639373) (lf 51132458639373)) (lf 68726792478797)) (node (node (lf 1155085) (lf 9371657637358869921808) (lf 1155085) (lf 1155085)) (node (lf 104465014505614) (lf 9002749773083725561864) (lf 104465014505614) (lf 104465014505614)) (node (lf 1745107) (lf 8707800044979138199594) (lf 1745107) (lf 1745107)) (lf 138554908639444)) (node (node (lf 12013707411) (lf 123156845821996) (lf 12013707411) (lf 12013707411)) (node (lf 12953526425) (lf 6789167508031340363788) (lf 12953526425) (lf 12953526425)) (lf 104576584825608356753915930) (lf 3547567)) (node (node (lf 105014166282395) (lf 9298113881832055013440) (lf 105014166282395) (lf 105014166282395)) (node (lf 1614019) (lf 1098959680723877908) (lf 1614019) (lf 1614019)) (lf 1990891) (lf 3424585))) (node (node (node (lf 9597689991) (lf 13087801408) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962468516) (lf 950360688390766642) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8707854109071898132676) (lf 8707628904894762926116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16980484301)) (node (node (lf 918828891648401546) (lf 92369177608216) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3959840787) (lf 9002812823478508863496) (lf 3959840787) (lf 3959840787)) (node (lf 9002984002601856041108) (lf 1099005860212703280) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2056315)) (node (node (lf 2080579607) (lf 139650862661696) (lf 2080579607) (lf 2080579607)) (node (lf 16845856947) (lf 9002812825677532119052) (lf 16845856947) (lf 16845856947)) (lf 1810525) (lf 3490073)) (node (node (lf 1008911880453079192) (lf 1004392885984198664) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670172896167502018) (lf 765702107344224292) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7852564517) (lf 3375457)))) (node (node (node (node (lf 155655) (lf 3244399) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 116008409235476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877828) (lf 882798996190953514) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16577781927)) (node (node (lf 110511187370119) (lf 900827140340645946) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416811) (lf 639585917098639368) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523155985) (lf 9002839860469435924516) (lf 44535523155985) (lf 44535523155985)) (lf 1958121)) (node (node (lf 1187857) (lf 9371954879332323426328) (lf 1187857) (lf 1187857)) (node (lf 1387172460662915092) (lf 6567707499954620760076) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 2023647) (lf 8781713129760258621496) (lf 2023647) (lf 2023647)) (lf 16980599021)) (node (node (lf 88520954912905) (lf 6862945487022662680606) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581247) (lf 7674728318260832927758) (lf 1581247) (lf 1581247)) (lf 2089183) (lf 3195179))) (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 1004393987374891044) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769480) (lf 855785095008075832) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449960491)) (node (node (lf 2885787659) (lf 102264245534736) (lf 2885787659) (lf 2885787659)) (node (lf 15906218125) (lf 855771899257929736) (lf 15906218125) (lf 15906218125)) (node (lf 123709085556937) (lf 882798990016774186) (lf 123709085556937) (lf 123709085556937)) (lf 8389566579)) (node (node (lf 114909770817679) (lf 109962437656616) (lf 114909770817679) (lf 114909770817679)) (node (lf 1107989973884518550) (lf 1098966279404814348) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 15101272277) (lf 2089153)) (node (node (lf 10671579283) (lf 7379562422871689527354) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028280) (lf 9002749779680795328532) (lf 175926223028280) (lf 175926223028280)) (lf 942183) (lf 3375425))) (node (node (node (lf 13221568645) (lf 918841536568459288) (lf 13221568645) (lf 13221568645)) (node (lf 57728186064937) (lf 950357389318963242) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912724082829) (lf 1098992669026058320) (lf 114912724082829) (lf 114912724082829)) (lf 13429788191944845590572)) (node (node (lf 9887797121270329483274) (lf 9371702673355143708688) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 130854635749518) (lf 765686706665242632) (lf 130854635749518) (lf 130854635749518)) (node (lf 1744981) (lf 882803388063301680) (lf 1744981) (lf 1744981)) (lf 974951)) (node (node (lf 1220629) (lf 109963645616186) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 8707628891700623392780) (lf 1531963) (lf 1531963)) (lf 2056413) (lf 3293449)) (node (node (lf 8191210140627843104910) (lf 9298077857433082495048) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734412161093) (lf 9002812830075578630164) (lf 46734412161093) (lf 46734412161093)) (lf 1990819) (lf 3408207))) (node (node (node (lf 13355835527) (lf 14228414548) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 1098994319501459506) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 855774093315014692) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104127393965)) (node (node (lf 43432789811215) (lf 112160387203096) (lf 43432789811215) (lf 43432789811215)) (node (lf 16308986035) (lf 9002839845076273135624) (lf 16308986035) (lf 16308986035)) (node (lf 729111) (lf 8781478939281100046386) (lf 729111) (lf 729111)) (lf 8523833403)) (node (node (lf 1253527) (lf 138551887888456) (lf 1253527) (lf 1253527)) (node (lf 12953542829) (lf 9002893890470824935436) (lf 12953542829) (lf 12953542829)) (lf 6241820749) (lf 3440927)) (node (node (lf 319523) (lf 950373879711924232) (lf 319523) (lf 319523)) (node (lf 8412670172895966150788) (lf 855774099891798052) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638241477) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 1324114368224616482) (lf 122606687879206) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 99135754527527676485861384) (lf 97867272699952) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7047258185)) (node (node (lf 110511187370117) (lf 954873085252239432) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055082509) (lf 6272559592575707807752) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 765703199339659302) (lf 53331750395977) (lf 53331750395977)) (lf 1941713)) (node (node (lf 26939175854089) (lf 102265185058846) (lf 26939175854089) (lf 26939175854089)) (node (lf 16577405107) (lf 9002677717688710758412) (lf 16577405107) (lf 16577405107)) (node (lf 2023575) (lf 8781587035567761784900) (lf 2023575) (lf 2023575)) (lf 16980549869)) (node (node (lf 101715631349897) (lf 7084387486198430908456) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564859) (lf 87970862727188) (lf 1564859) (lf 1564859)) (lf 12986944728738600517712) (lf 3178801))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061863) (lf 122606552743972) (lf 31339370061863) (lf 31339370061863)) (node (lf 15772262603) (lf 1062950677867495480) (lf 15772262603) (lf 15772262603)) (lf 15906726059)) (node (node (lf 11476770955) (lf 113259361976336) (lf 11476770955) (lf 11476770955)) (node (lf 16040419495) (lf 1071944681372106760) (lf 16040419495) (lf 16040419495)) (node (lf 123709085556881) (lf 6789203553321033809962) (lf 123709085556881) (lf 123709085556881)) (lf 8389566549)) (node (node (lf 720655664502898824) (lf 138549740404776) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 532537) (lf 6789140486433576091660) (lf 532537) (lf 532537)) (lf 15101272217) (lf 139654889996480)) (node (node (lf 12550627467) (lf 7600959383852160712768) (lf 12550627467) (lf 12550627467)) (node (lf 12953575609) (lf 6789167512429386874900) (lf 12953575609) (lf 12953575609)) (lf 1925349) (lf 3522881))) (node (node (node (lf 11074183301) (lf 13087522846) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 1044951123436044330) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323589) (lf 747687701318516772) (lf 130306155323589) (lf 130306155323589)) (lf 13429788191944442740780)) (node (node (lf 112709673787531) (lf 8265006115321614434320) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416572945) (lf 828737101985349640) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307415701) (lf 1044936275599491120) (lf 119311307415701) (lf 119311307415701)) (lf 2089207)) (node (node (lf 117108257235077) (lf 138550948364346) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751532957909018) (lf 882782497342357516) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1826971) (lf 3244301)) (node (node (lf 106113677910169) (lf 9298113888429124780108) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747322053) (lf 8781478922788425629716) (lf 117111747322053) (lf 117111747322053)) (lf 7315726437) (lf 3375445))) (node (node (node (lf 40133852274697) (lf 15033172035) (lf 40133852274697) (lf 40133852274697)) (node (lf 90068884532266470469812234) (lf 1098994319904112696) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465358) (lf 1098968476816900132) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114718443)) (node (node (lf 87420906365063) (lf 138548666662936) (lf 87420906365063) (lf 87420906365063)) (node (lf 3825623077) (lf 8707800026287440527368) (lf 3825623077) (lf 3825623077)) (node (lf 581655) (lf 9002893911361545863218) (lf 581655) (lf 581655)) (lf 16980598971)) (node (node (lf 1302679) (lf 138552156323916) (lf 1302679) (lf 1302679)) (node (lf 16913006778) (lf 9003056020057410568204) (lf 16913006778) (lf 16913006778)) (lf 15101305037) (lf 3178789)) (node (node (lf 1368227) (lf 1004392886252634124) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 1062939682751217700) (lf 15503794375) (lf 15503794375)) (lf 15906676901) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (node (lf 11342766215) (lf 122607493185586) (lf 11342766215) (lf 11342766215)) (node (lf 114912455598217) (lf 114359947362352) (lf 114912455598217) (lf 114912455598217)) (lf 15638257833)) (node (node (lf 110512261243017) (lf 1135023667417153620) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611234469) (lf 7674512142180183867400) (lf 11611234469) (lf 11611234469)) (node (lf 123709085573325) (lf 1044926379994775590) (lf 123709085573325) (lf 123709085573325)) (lf 7852679219)) (node (node (lf 44531361882121) (lf 113260301500446) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819259559) (lf 87970325856268) (lf 12819259559) (lf 12819259559)) (node (lf 729173) (lf 9003056057440805912656) (lf 729173) (lf 729173)) (lf 14093884496544365527102)) (node (node (lf 6789122479188201341064) (lf 7822284270745919422504) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114325179) (lf 1071944682177413140) (lf 17114325179) (lf 17114325179)) (lf 15101304993) (lf 3326257))) (node (node (node (lf 2483134469) (lf 10939924496) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 1004403882979688484) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 936853186835775550) (lf 1679437) (lf 1679437)) (lf 16846250155)) (node (node (lf 13624270987) (lf 139647641436176) (lf 13624270987) (lf 13624270987)) (node (lf 12819161231) (lf 6567779555349635563528) (lf 12819161231) (lf 12819161231)) (node (lf 14027399313) (lf 9002839863767970807850) (lf 14027399313) (lf 14027399313)) (lf 138554908754148)) (node (node (lf 936836693155217544) (lf 109962706092076) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4362543145) (lf 747674507178983436) (lf 4362543145) (lf 4362543145)) (lf 761883) (lf 3252619)) (node (node (lf 10551960982613777399830) (lf 9371846814931498893376) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581241) (lf 828743699055116308) (lf 1581241) (lf 1581241)) (lf 1925351) (lf 3227973))) (node (node (node (lf 1105927) (lf 13087637548) (lf 1105927) (lf 1105927)) (node (lf 128105521160357) (lf 116010825220144) (lf 128105521160357) (lf 128105521160357)) (node (lf 130306960629957) (lf 765702099828031524) (lf 130306960629957) (lf 130306960629957)) (lf 139104127639757)) (node (node (lf 112711552868493) (lf 9371864802941729341456) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369129474381414416) (lf 1098953083654111240) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 134704470204565) (lf 1044942872669356080) (lf 134704470204565) (lf 134704470204565)) (lf 1693418338862825528)) (node (node (lf 954846693886673028) (lf 113262583201856) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819325083) (lf 1098955282677366796) (lf 12819325083) (lf 12819325083)) (lf 2056395) (lf 3375385)) (node (node (lf 106113677861009) (lf 9372081013107238862932) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111478853765) (lf 8707800032884510294036) (lf 117111478853765) (lf 117111478853765)) (lf 7852630117) (lf 3424599))) (node (node (node (lf 79791760605864921497911300) (lf 17046683683) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15772000427) (lf 5239505895649074839560) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092566125297862) (lf 7674647265562168016932) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16040911055)) (node (node (lf 113810124972175) (lf 8264979098121896673304) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852154917) (lf 720654015100207116) (lf 7852154917) (lf 7852154917)) (node (lf 1827033) (lf 9003074055346641010738) (lf 1827033) (lf 1827033)) (lf 16846315707)) (node (node (lf 31337759285257) (lf 138552290541646) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 855771899660582926) (lf 1564735) (lf 1564735)) (lf 16980353229) (lf 3326245)) (node (node (lf 3020234789) (lf 950360685840629772) (lf 3020234789) (lf 3020234789)) (node (lf 15503777927) (lf 91270202916902) (lf 15503777927) (lf 15503777927)) (lf 9003074085041038983332) (lf 3228009))))) (node (node (node (node (node (lf 90117) (lf 3244397) (lf 90117) (lf 90117)) (node (lf 125905424130181) (lf 950349691261059092) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535120437257) (lf 93469226172458) (lf 44535120437257) (lf 44535120437257)) (lf 16577798375)) (node (node (lf 92918464454791) (lf 864783498371137576) (lf 92918464454791) (lf 92918464454791)) (node (lf 1417261) (lf 7674476113383164837896) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 7674674287159932289060) (lf 1712209) (lf 1712209)) (lf 17114718439)) (node (node (lf 13892706439) (lf 9298077831044803428376) (lf 13892706439) (lf 13892706439)) (node (lf 7852040213) (lf 6051198665889813790732) (lf 7852040213) (lf 7852040213)) (node (lf 2023635) (lf 9002947957855609290808) (lf 2023635) (lf 2023635)) (lf 1711436586065756252)) (node (node (lf 10330573028832560971784) (lf 138553498501216) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575611) (lf 9002812826777043746830) (lf 12953575611) (lf 12953575611)) (lf 778271) (lf 3309863))) (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 1892519) (lf 129757338665068) (lf 1892519) (lf 1892519)) (node (lf 7969930299079227113608) (lf 828760198708920370) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1925227)) (node (node (lf 7379454317793767399558) (lf 86871082516496) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11611185293) (lf 765699906710355976) (lf 11611185293) (lf 11611185293)) (node (lf 114912858284177) (lf 9002839861568947552294) (lf 114912858284177) (lf 114912858284177)) (lf 16846315699)) (node (node (lf 114908697059469) (lf 94569274638376) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107989974287270038) (lf 936836692819181580) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 729161) (lf 2089213)) (node (node (lf 7969822190145161560200) (lf 9298077839840896450600) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325151) (lf 6789140490831622602772) (lf 17114325151) (lf 17114325151)) (lf 876645) (lf 3391797))) (node (node (node (lf 9463472261) (lf 10939990040) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999397) (lf 950352991003951142) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551661581) (lf 936856485370658884) (lf 59928551661581) (lf 59928551661581)) (lf 59930564993069)) (node (node (lf 42334217707533) (lf 6346436645261274316816) (lf 42334217707533) (lf 42334217707533)) (node (lf 130854635782310) (lf 747672308155727880) (lf 130854635782310) (lf 130854635782310)) (node (lf 1728707) (lf 8707908131370195288106) (lf 1728707) (lf 1728707)) (lf 2023543)) (node (node (lf 12013723795) (lf 138550008840236) (lf 12013723795) (lf 12013723795)) (node (lf 12416524441) (lf 7231889365801174908940) (lf 12416524441) (lf 12416524441)) (lf 1827037) (lf 3178761)) (node (node (lf 105014166282383) (lf 9371900858127027437632) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630403) (lf 6789203541226405904404) (lf 1630403) (lf 1630403)) (lf 1925315) (lf 3457353))) (node (node (node (lf 11208302727) (lf 13423370312) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 1004403883919212594) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8117504253868195217548) (lf 9002776810074652622884) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16980484269)) (node (node (lf 918828891447050372) (lf 102264782405656) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7718002739) (lf 7674674271766769500168) (lf 7718002739) (lf 7718002739)) (node (lf 9003002017000365523092) (lf 1099008059235991600) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523849851)) (node (node (lf 10268893331) (lf 112163608428616) (lf 10268893331) (lf 10268893331)) (node (lf 12550758555) (lf 8707691942095406694412) (lf 12550758555) (lf 12550758555)) (lf 6510321749) (lf 3522841)) (node (node (lf 1008911880453079184) (lf 1004393985495842824) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7822338331541218279556) (lf 90170691289124) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 6778560549) (lf 3408225)))) (node (node (node (node (lf 155659) (lf 3342703) (lf 155659) (lf 155659)) (node (lf 1026913085091496068) (lf 1062965520469164052) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99135164195684672269221896) (lf 1044928582776586282) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15503777959)) (node (node (lf 84122371432581) (lf 954870335869190202) (lf 84122371432581) (lf 84122371432581)) (node (lf 24741897609229) (lf 7674485120582419595272) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 8707745998485074772004) (lf 53331750412361) (lf 53331750412361)) (lf 16040927441)) (node (node (lf 9346855575561) (lf 9372080980121890029592) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819308723) (lf 6789068428839538032652) (lf 12819308723) (lf 12819308723)) (node (lf 1826967) (lf 9003074058645175894072) (lf 1826967) (lf 1826967)) (lf 2072821)) (node (node (lf 101715631349909) (lf 7084306415907579953182) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953575583) (lf 9003074035555431710734) (lf 12953575583) (lf 12953575583)) (lf 1826975) (lf 3244331))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 950352990869733412) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443753096) (lf 882806692772347960) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040960235)) (node (node (lf 2885804043) (lf 105562780467216) (lf 2885804043) (lf 2885804043)) (node (lf 1062944631225090188) (lf 936836692550746120) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432137) (lf 1044928579018031146) (lf 14027432137) (lf 14027432137)) (lf 8389566549)) (node (node (lf 88520417976457) (lf 112161460944936) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515577) (lf 6272631652368769122316) (lf 1515577) (lf 1515577)) (lf 14564368585) (lf 2072801)) (node (node (lf 10671579275) (lf 7822284280641524072506) (lf 10671579275) (lf 10671579275)) (node (lf 175926223028272) (lf 747678905225494548) (lf 175926223028272) (lf 175926223028272)) (lf 942187) (lf 3408193))) (node (node (node (lf 10000375941) (lf 954870333587488792) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 950360687853895722) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871749) (lf 1062977066146562152) (lf 130305886871749) (lf 130305886871749)) (lf 13429720636300764741676)) (node (node (lf 9887797121270128132100) (lf 7084324422609508073488) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737416605737) (lf 7674611221371986198536) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327135043605) (lf 1044932977064558640) (lf 64327135043605) (lf 64327135043605)) (lf 17114783987)) (node (node (lf 5704458261) (lf 112162668904506) (lf 5704458261) (lf 5704458261)) (node (lf 34638576115755) (lf 9002776796880513089548) (lf 34638576115755) (lf 34638576115755)) (lf 1810587) (lf 3326217)) (node (node (lf 8191210140627843072142) (lf 8265096218100487585864) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 97926681079912863791333380) (lf 7231952420594004721684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1597603) (lf 3440975))) (node (node (node (lf 7305658333200028598407) (lf 14228676692) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994520700901422022666) (lf 1099000916571226162) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8707854109071898083468) (lf 882795691481890852) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298226494919463764140)) (node (node (lf 9961376916589078724614) (lf 113259898847256) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16308920467) (lf 7674701293364533772296) (lf 16308920467) (lf 16308920467)) (node (lf 679959) (lf 9002839868166017318962) (lf 679959) (lf 679959)) (lf 17114833147)) (node (node (lf 10671546515) (lf 139651399532616) (lf 10671546515) (lf 10671546515)) (node (lf 16980074669) (lf 8707800028486463782924) (lf 16980074669) (lf 16980074669)) (lf 8389369941) (lf 3473695)) (node (node (lf 352291) (lf 1004417075240370184) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 882795697656070180) (lf 1630279) (lf 1630279)) (lf 15638241445) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 10847144904496058220550) (lf 116009886548010) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595147973) (lf 101165807632432) (lf 128106595147973) (lf 128106595147973)) (lf 7047028777)) (node (node (lf 92919001391241) (lf 1135017070347386952) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926672416805) (lf 666607514862911496) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388905489) (lf 8707628905994274553894) (lf 44535388905489) (lf 44535388905489)) (lf 1908945)) (node (node (lf 44531361898505) (lf 105563719991326) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819308711) (lf 738678309214519308) (lf 12819308711) (lf 12819308711)) (node (lf 9076798002143725928598) (lf 9002947964452679057476) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16980484317)) (node (node (lf 119307817394313) (lf 9371783751342576058408) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819325087) (lf 801728704534691860) (lf 12819325087) (lf 12819325087)) (lf 1585320401457348696) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 950357388916310052) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980235) (lf 1071957877122252856) (lf 13758980235) (lf 13758980235)) (lf 16846282987)) (node (node (lf 13624254603) (lf 116557896908816) (lf 13624254603) (lf 13624254603)) (node (lf 12819193999) (lf 1098966279136378888) (lf 12819193999) (lf 12819193999)) (node (lf 14027432081) (lf 8707664936990316838954) (lf 14027432081) (lf 14027432081)) (lf 139104664576213)) (node (node (lf 936828446616682632) (lf 139649252048936) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3825541145) (lf 8707601870102859120652) (lf 3825541145) (lf 3825541145)) (lf 14564270233) (lf 3187075)) (node (node (lf 837756402512576650) (lf 7822320312737077985344) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575585) (lf 8707628896098669903892) (lf 12953575585) (lf 12953575585)) (lf 1990885) (lf 3547567))) (node (node (node (lf 13221666949) (lf 11275624488) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335497) (lf 1062965521945559082) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724033677) (lf 6567788577942053109796) (lf 114912724033677) (lf 114912724033677)) (lf 16980484331)) (node (node (lf 112711552835723) (lf 9371810759746200797200) (lf 112711552835723) (lf 112711552835723)) (node (lf 11215908654132547092496) (lf 936823494652854280) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 134704738771093) (lf 1062950674377408560) (lf 134704738771093) (lf 134704738771093)) (lf 2023655)) (node (node (lf 83572884127876) (lf 139650460008506) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957843482) (lf 936825693676109836) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1728715) (lf 3293453)) (node (node (lf 123705863954585) (lf 9372081008709192351820) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907840344261) (lf 9002839851673342902292) (lf 125907840344261) (lf 125907840344261)) (lf 7852597349) (lf 3391829))) (node (node (node (lf 40134926016521) (lf 15033983072) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994736881380117200906) (lf 1099000916973879352) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644900102929432590) (lf 6789203550022498926628) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16040943823)) (node (node (lf 9731956871) (lf 139648178307096) (lf 9731956871) (lf 9731956871)) (node (lf 3825623061) (lf 8781587002582412951560) (lf 3825623061) (lf 3825623061)) (node (lf 974871) (lf 9002947954557074407474) (lf 974871) (lf 974871)) (lf 17114816755)) (node (node (lf 1237127) (lf 139651667968076) (lf 1237127) (lf 1237127)) (node (lf 138551351525548) (lf 9003074034455920082956) (lf 138551351525548) (lf 138551351525548)) (lf 16980386013) (lf 3195173)) (node (node (lf 1400995) (lf 950350790235832332) (lf 1400995) (lf 1400995)) (node (lf 13490512007) (lf 1071946882005975076) (lf 13490512007) (lf 13490512007)) (lf 16443547845) (lf 3342691)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 11342766215) (lf 122607895838776) (lf 11342766215) (lf 11342766215)) (node (lf 128107668906181) (lf 127554087092272) (lf 128107668906181) (lf 128107668906181)) (lf 15638241481)) (node (node (lf 6198790635083801870468) (lf 1144037463741677664) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 95119232770189) (lf 8707529810309797806088) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448525) (lf 1062940778772693030) (lf 14027448525) (lf 14027448525)) (lf 16577896691)) (node (node (lf 44533509398541) (lf 116558836432926) (lf 44533509398541) (lf 44533509398541)) (node (lf 16577454259) (lf 801728703997820940) (lf 16577454259) (lf 16577454259)) (node (lf 5973385241) (lf 9003074071839315427408) (lf 5973385241) (lf 5973385241)) (lf 14093884494345342271550)) (node (node (lf 7969714099905612644488) (lf 8265006128515753967656) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200551866527) (lf 1098966279941685268) (lf 140200551866527) (lf 140200551866527)) (lf 15101272225) (lf 3162419))) (node (node (node (lf 4630618117) (lf 13087408144) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061861) (lf 1062965521542905892) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928820162629) (lf 1044939577892864062) (lf 59928820162629) (lf 59928820162629)) (lf 15772246187)) (node (node (lf 11476885643) (lf 6198817656675055681552) (lf 11476885643) (lf 11476885643)) (node (lf 16040583335) (lf 6789140484234552836104) (lf 16040583335) (lf 16040583335)) (node (lf 15101206673) (lf 7674728333653995716650) (lf 15101206673) (lf 15101206673)) (lf 138554908754132)) (node (node (lf 3422724115) (lf 112161729380396) (lf 3422724115) (lf 3422724115)) (node (lf 4362543129) (lf 8707610877302113878028) (lf 4362543129) (lf 4362543129)) (lf 1007691) (lf 3285391)) (node (node (lf 10551960982613777399822) (lf 9298077853035035983936) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581217) (lf 882786895388868628) (lf 1581217) (lf 1581217)) (lf 1990887) (lf 3293509))) (node (node (node (lf 1006706695) (lf 12483584058) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 116011630624816) (lf 128104447385737) (lf 128104447385737)) (node (lf 121509793800333) (lf 6567806592340562624548) (lf 121509793800333) (lf 121509793800333)) (lf 16980484325)) (node (node (lf 774698310208405636) (lf 9371900831738748370960) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1369129474381381648) (lf 6789203534629336137736) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 9003002018649834406084) (lf 1062957271447273520) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1693418338862694456)) (node (node (lf 116558232961156) (lf 116561118134336) (lf 116558232961156) (lf 116558232961156)) (node (lf 16845889723) (lf 6789203536828359393292) (lf 16845889723) (lf 16845889723)) (lf 1663131) (lf 3408153)) (node (node (lf 123705863905425) (lf 950336496316022792) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377247941) (lf 9002947938064399990804) (lf 125908377247941) (lf 125908377247941)) (lf 7315693637) (lf 3359067))) (node (node (node (lf 79791760605869319544422404) (lf 17046986878) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 129205167038635) (lf 5460866824533992112136) (lf 129205167038635) (lf 129205167038635)) (node (lf 8191291231262545068174) (lf 8560090981101837107236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1958119)) (node (node (lf 13892722831) (lf 9297996766251510611992) (lf 13892722831) (lf 13892722831)) (node (lf 7852154901) (lf 639588116121894924) (lf 7852154901) (lf 7852154901)) (node (lf 1777863) (lf 8707746009480191049784) (lf 1777863) (lf 1777863)) (lf 16846250171)) (node (node (lf 10330428896601853558792) (lf 139651802185806) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356244511) (lf 936836692953399310) (lf 35738356244511) (lf 35738356244511)) (lf 1135030266232471756) (lf 3162407)) (node (node (lf 2751766533) (lf 950367282910494732) (lf 2751766533) (lf 2751766533)) (node (lf 8486430125394151096454) (lf 855775199403425830) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1892455) (lf 3309929))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 155653) (lf 155653)) (node (lf 774711505958748292) (lf 1004392886789505044) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 57729259970569) (lf 801734202898137130) (lf 57729259970569) (lf 57729259970569)) (lf 15638257863)) (node (node (lf 110510650499207) (lf 918828887084204067) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941055131685) (lf 8707493781512778776584) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523156041) (lf 8560118002699601379364) (lf 44535523156041) (lf 44535523156041)) (lf 17114718415)) (node (node (lf 13892837519) (lf 9371873814539030609944) (lf 13892837519) (lf 13892837519)) (node (lf 1387139474911428628) (lf 6272559594774731063308) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1728663) (lf 8707908139066776682552) (lf 1728663) (lf 1728663)) (lf 1711436585663037532)) (node (node (lf 101715094462613) (lf 139653010145376) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575611) (lf 8707691943194918322190) (lf 12953575611) (lf 12953575611)) (lf 1843423) (lf 3326247))) (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 15503515783) (lf 134154579869812) (lf 15503515783) (lf 15503515783)) (node (lf 8560226109437932765320) (lf 1062947379332612146) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449976939)) (node (node (lf 7379454317793767399556) (lf 92368640737296) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15906218149) (lf 87970057420808) (lf 15906218149) (lf 15906218149)) (node (lf 15101206735) (lf 801734195516145706) (lf 15101206735) (lf 15101206735)) (lf 9224480056519836713138)) (node (node (lf 88520417992841) (lf 102265856147496) (lf 88520417992841) (lf 88520417992841)) (node (lf 1107986675349635222) (lf 1044923083876270092) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 5973286937) (lf 17114833089)) (node (node (lf 1269787) (lf 9371900844932887904296) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 7674584206371291693076) (lf 1581121) (lf 1581121)) (lf 827459) (lf 3391803))) (node (node (node (lf 10000343173) (lf 13087473688) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 122606686961702) (lf 57727112224777) (lf 57727112224777)) (node (lf 59929625468941) (lf 1062957274937262148) (lf 59929625468941) (lf 59929625468941)) (lf 68726792429645)) (node (node (lf 9887652990688889487364) (lf 7084306408210998558736) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130853293572238) (lf 7674593206973476683784) (lf 130853293572238) (lf 130853293572238)) (node (lf 1990867) (lf 9003074050948594499626) (lf 1990867) (lf 1990867)) (lf 974963)) (node (node (lf 12013756563) (lf 139649520484396) (lf 12013756563) (lf 12013756563)) (node (lf 106115288604825) (lf 7674611223571009454092) (lf 106115288604825) (lf 106115288604825)) (lf 1810643) (lf 3211529)) (node (node (lf 8191075032088930599054) (lf 9298167925027583557696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663171) (lf 7674647256766074994708) (lf 1663171) (lf 1663171)) (lf 1925283) (lf 3391821))) (node (node (node (lf 13355786375) (lf 13691805772) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962468488) (lf 1062965522482430002) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8707800064226900869260) (lf 801730896981262372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906480301)) (node (node (lf 918828891648401540) (lf 105563317338136) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11289920815357025861650) (lf 8560117987306438590472) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 729159) (lf 7674674294856513683506) (lf 729159) (lf 729159)) (lf 8389615731)) (node (node (lf 10671562903) (lf 116561655005256) (lf 10671562903) (lf 10671562903)) (node (lf 16845856939) (lf 9002839847275296391180) (lf 16845856939) (lf 16845856939)) (lf 6510321741) (lf 3359007)) (node (node (lf 1008911880453030032) (lf 950352988990685192) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8412634141899923931268) (lf 801730904363253796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906709733) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 116009483894820) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527523827993837576) (lf 1062942981286101034) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1908841)) (node (node (lf 92918464454789) (lf 927847087293972544) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403964965) (lf 720657313366704136) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523123217) (lf 9002947946860493013028) (lf 44535523123217) (lf 44535523123217)) (lf 1958097)) (node (node (lf 26939175854093) (lf 92369580261406) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416606375) (lf 7674512144379207122956) (lf 12416606375) (lf 12416606375)) (node (lf 2023623) (lf 9003083065844430651448) (lf 2023623) (lf 2023623)) (lf 2072813)) (node (node (lf 101715094446217) (lf 9371702681051725103134) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114341567) (lf 738678309751390228) (lf 17114341567) (lf 17114341567)) (lf 1843297) (lf 3309867))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 1004396186398179364) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302231115) (lf 936849888300892216) (lf 5302231115) (lf 5302231115)) (lf 16846266603)) (node (node (lf 9597722763) (lf 109960827043856) (lf 9597722763) (lf 9597722763)) (node (lf 12819194023) (lf 1044923083607834632) (lf 12819194023) (lf 12819194023)) (node (lf 114912724066449) (lf 1062942977795948586) (lf 114912724066449) (lf 114912724066449)) (lf 1024117)) (node (node (lf 114909770817677) (lf 116559507521576) (lf 114909770817677) (lf 114909770817677)) (node (lf 4362543145) (lf 738667307924226060) (lf 4362543145) (lf 4362543145)) (lf 14564368537) (lf 2072769)) (node (node (lf 12550660251) (lf 9298077849736501100602) (lf 12550660251) (lf 12550660251)) (node (lf 1441187619047669808) (lf 765693303735009300) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 106994141370981130044981282) (lf 3440961))) (node (node (node (lf 11074117765) (lf 1135014318682636312) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335525) (lf 950367284923760682) (lf 101716168335525) (lf 101716168335525)) (node (lf 112713566560397) (lf 1071984265401319528) (lf 112713566560397) (lf 112713566560397)) (lf 13429788191944845393964)) (node (node (lf 9887797121270329483268) (lf 7527046280379342618640) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941055115281) (lf 8707628889501600137224) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400632900) (lf 1062947375842476080) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023667)) (node (node (lf 5704425477) (lf 116560715481146) (lf 5704425477) (lf 5704425477)) (node (lf 34638576115739) (lf 801717702841729036) (lf 34638576115739) (lf 34638576115739)) (lf 1827019) (lf 3178765)) (node (node (lf 8191210140077751713934) (lf 9371900862525073948744) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 7674674278363839266836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8929278100447367282850) (lf 3457359))) (node (node (node (lf 1122313) (lf 15033172003) (lf 1122313) (lf 1122313)) (node (lf 10994736881380184383522) (lf 1062965522885083192) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100949364644900102929465414) (lf 1044925280483147812) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1957999)) (node (node (lf 87420906365067) (lf 116558433779736) (lf 87420906365067) (lf 87420906365067)) (node (lf 133603213598867) (lf 7674728314962298044424) (lf 133603213598867) (lf 133603213598867)) (node (lf 778263) (lf 9002866889763781591090) (lf 778263) (lf 778263)) (lf 16980599027)) (node (node (lf 1237139) (lf 116561923440716) (lf 1237139) (lf 1237139)) (node (lf 12886425772) (lf 9002947933666353479692) (lf 12886425772) (lf 12886425772)) (lf 8389369933) (lf 3490079)) (node (node (lf 417827) (lf 950340894631034892) (lf 417827) (lf 417827)) (node (lf 5302198343) (lf 936838893184614436) (lf 5302198343) (lf 5302198343)) (lf 16443613413) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 10847144904496058220550) (lf 122606956314666) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595147913) (lf 104464342564912) (lf 128106595147913) (lf 128106595147913)) (lf 13282128667113555558440)) (node (node (lf 110511187435657) (lf 954875284275494988) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416781) (lf 6567707497755597504520) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750395921) (lf 801731996492890150) (lf 53331750395921) (lf 53331750395921)) (lf 130857723298000)) (node (node (lf 44533509398543) (lf 109961766567966) (lf 44533509398543) (lf 44533509398543)) (node (lf 12416508055) (lf 747685508469276684) (lf 12416508055) (lf 12416508055)) (node (lf 6510288981) (lf 9003074065242245660740) (lf 6510288981) (lf 6510288981)) (lf 14093884496544902529118)) (node (node (lf 119309428072601) (lf 7527136365566029725736) (lf 119309428072601) (lf 119309428072601)) (node (lf 17114325179) (lf 828750302298963988) (lf 17114325179) (lf 17114325179)) (lf 1585320401457348688) (lf 3244337))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128487) (lf 1004400584444756004) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772278987) (lf 1098979474886524984) (lf 15772278987) (lf 15772278987)) (lf 16040943819)) (node (node (lf 10403045515) (lf 123154966773776) (lf 10403045515) (lf 10403045515)) (node (lf 16040583339) (lf 6125057697579801018376) (lf 16040583339) (lf 16040583339)) (node (lf 15101206729) (lf 9002812842170206535722) (lf 15101206729) (lf 15101206729)) (lf 139104664461525)) (node (node (lf 936836693155233932) (lf 102266124582956) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 466985) (lf 9002749775282748817420) (lf 466985) (lf 466985)) (lf 761931) (lf 3195139)) (node (node (lf 1302559) (lf 8265042170506912530496) (lf 1302559) (lf 1302559)) (node (lf 1581247) (lf 9002776801278559600660) (lf 1581247) (lf 1581247)) (lf 1876163) (lf 3178821))) (node (node (node (lf 13221798021) (lf 13087604776) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160359) (lf 1071972721200316458) (lf 128105521160359) (lf 128105521160359)) (node (lf 121510062301325) (lf 6789149506826970382372) (lf 121510062301325) (lf 121510062301325)) (lf 15906726093)) (node (node (lf 95117487743109) (lf 7527172381168909221904) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369129474381414440) (lf 1044909887320358920) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 121510330671253) (lf 1098979471933243440) (lf 121510330671253) (lf 121510330671253)) (lf 7852597305)) (node (node (lf 954846693886673028) (lf 109964048269376) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819325107) (lf 1044912086343614476) (lf 12819325107) (lf 12819325107)) (lf 2056403) (lf 3326221)) (node (node (lf 106113677910161) (lf 8265096221399022469198) (lf 106113677910161) (lf 106113677910161)) (node (lf 112713432342661) (lf 8707745989688981749780) (lf 112713432342661) (lf 112713432342661)) (lf 7047258181) (lf 3424597))) (node (node (node (lf 40134926082057) (lf 16912769148) (lf 40134926082057) (lf 40134926082057)) (node (lf 12550774955) (lf 1099008065611399276) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644899552838074382) (lf 7010564478907416199204) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1958123)) (node (node (lf 113809185431687) (lf 7084306412609045069848) (lf 113809185431687) (lf 113809185431687)) (node (lf 7852204083) (lf 9002947931467330224136) (lf 7852204083) (lf 7852204083)) (node (lf 103367511432038938879508502) (lf 8707908135768241799218) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114816747)) (node (node (lf 1253401) (lf 116562057658446) (lf 1253401) (lf 1253401)) (node (lf 16912957612) (lf 765699907113009166) (lf 16912957612) (lf 16912957612)) (lf 14832804045) (lf 3227941)) (node (node (lf 1466531) (lf 950352989259120652) (lf 1466531) (lf 1466531)) (node (lf 15503843527) (lf 1098968479770247204) (lf 15503843527) (lf 15503843527)) (lf 16443547813) (lf 3178857)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (node (lf 15503532199) (lf 122608298491966) (lf 15503532199) (lf 15503532199)) (node (lf 128106595131529) (lf 129753110380592) (lf 128106595131529) (lf 128106595131529)) (lf 15638241449)) (node (node (lf 7379382255801213173892) (lf 1144052856904466556) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234445) (lf 9002677715489687502856) (lf 11611234445) (lf 11611234445)) (node (lf 114912858316945) (lf 1098969576328527910) (lf 114912858316945) (lf 114912858316945)) (lf 16846332147)) (node (node (lf 44533509398537) (lf 123155906297886) (lf 44533509398537) (lf 44533509398537)) (node (lf 16577355943) (lf 828750301762093068) (lf 16577355943) (lf 16577355943)) (node (lf 6510288969) (lf 9003074085033454960744) (lf 6510288969) (lf 6510288969)) (lf 17114816703)) (node (node (lf 7969822190145161576596) (lf 9371810772940340330536) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564831) (lf 6272631656766815633428) (lf 1564831) (lf 1564831)) (lf 15101206689) (lf 3195187))) (node (node (node (lf 2483200005) (lf 900827137522073616) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 1062972118612672548) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 1062953976402378814) (lf 44535388872717) (lf 44535388872717)) (lf 9224444023324234301610)) (node (node (lf 13624500363) (lf 6346391609265000529936) (lf 13624500363) (lf 13624500363)) (node (lf 16040386703) (lf 7674584199774221926408) (lf 16040386703) (lf 16040386703)) (node (lf 8265082710607389065360) (lf 8707746001783609655338) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 134706416615636)) (node (node (lf 10134659219) (lf 113261241024556) (lf 10134659219) (lf 10134659219)) (node (lf 3825541145) (lf 765688905688498188) (lf 3825541145) (lf 3825541145)) (lf 614427) (lf 3318163)) (node (node (lf 10551960982613777367054) (lf 7822347334334842257472) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953526433) (lf 1044916484390125588) (lf 12953526433) (lf 12953526433)) (lf 1892547) (lf 3342661))) (node (node (node (lf 2617319431) (lf 13087752250) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160329) (lf 129756532932656) (lf 128105521160329) (lf 128105521160329)) (node (lf 130305886822541) (lf 6789167521225479897124) (lf 130305886822541) (lf 130305886822541)) (lf 15906676941)) (node (node (lf 918813498284261508) (lf 9372080975723843518480) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215908654132547092496) (lf 7674647250169005228040) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8117540287063797563540) (lf 1098986069003108400) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1693418338057388088)) (node (node (lf 116558434312324) (lf 123158187999296) (lf 116558434312324) (lf 116558434312324)) (node (lf 12550824107) (lf 7674647252368028483596) (lf 12550824107) (lf 12550824107)) (lf 2056347) (lf 3424537)) (node (node (lf 864779649745617040) (lf 1004379691844468744) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111747289221) (lf 9003074038853966594068) (lf 117111747289221) (lf 117111747289221)) (lf 7315693605) (lf 3391835))) (node (node (node (lf 79791760605869320014209030) (lf 17046683715) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12550758539) (lf 720652915320127496) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297806) (lf 8707664933691781955620) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17114718415)) (node (node (lf 10671480971) (lf 7379562404179991855128) (lf 10671480971) (lf 10671480971)) (node (lf 3825508373) (lf 7674485122781442850828) (lf 3825508373) (lf 3825508373)) (node (lf 2023641) (lf 9002893914660080746552) (lf 2023641) (lf 2023641)) (lf 9372081034555501134010)) (node (node (lf 10330573011789929414664) (lf 123159530176596) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956091) (lf 6567779558648170446862) (lf 69823350956091) (lf 69823350956091)) (lf 794719) (lf 3211559)) (node (node (lf 88255274378863047984037892) (lf 1044951121422778380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 1044926383753330726) (lf 1646665) (lf 1646665)) (lf 7449944167) (lf 3342697))))) (node (node (node (node (node (lf 90119) (lf 3342701) (lf 90119) (lf 90119)) (node (lf 1026915284316102818) (lf 950352989795991572) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729796874249) (lf 828755800662409258) (lf 57729796874249) (lf 57729796874249)) (lf 15638257831)) (node (node (lf 92919001325703) (lf 918828892922937388) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055131661) (lf 720654014831771656) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 8707691955289546227748) (lf 53331750412365) (lf 53331750412365)) (lf 1958125)) (node (node (lf 7600770206283894702214) (lf 9298113859841822457880) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1387172460663029796) (lf 666609713886167052) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 1827015) (lf 9003056044246666379320) (lf 1827015) (lf 1827015)) (lf 2072827)) (node (node (lf 88520954929289) (lf 139654889193596) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691405471) (lf 9002839848374808018958) (lf 106115691405471) (lf 106115691405471)) (lf 1827023) (lf 3162411))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 134155385176180) (lf 1384489) (lf 1384489)) (node (lf 8560262138234951729288) (lf 1098976176351641650) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7315742763)) (node (node (lf 1006739467) (lf 94567664025616) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 828750301493657608) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448465) (lf 828755793683021866) (lf 14027448465) (lf 14027448465)) (lf 2007157)) (node (node (lf 114908697059465) (lf 105564391079976) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989974287171734) (lf 1062937482385784844) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 729113) (lf 2089185)) (node (node (lf 3959676955) (lf 7527172396562072010796) (lf 3959676955) (lf 3959676955)) (node (lf 35738356228145) (lf 8707601874500905631764) (lf 35738356228145) (lf 35738356228145)) (lf 876647) (lf 3350935))) (node (node (node (lf 11074084997) (lf 900827138058944536) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061833) (lf 116009885630506) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344237589254090412032012) (lf 1062963872007028816) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68726792233005)) (node (node (lf 81000834017446539126980612) (lf 7527028265980833103888) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130854635782286) (lf 8560036922513145774088) (lf 130854635782286) (lf 130854635782286)) (node (lf 1728659) (lf 828760191729549360) (lf 1728659) (lf 1728659)) (lf 1040503)) (node (node (lf 7748434236364146507923) (lf 105565599039546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565532782744) (lf 8560054939110678544396) (lf 105565532782744) (lf 105565532782744)) (lf 1810635) (lf 3227913)) (node (node (lf 8191210140627843104918) (lf 9372081002112122585152) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 8707664924895688933396) (lf 1613893) (lf 1613893)) (lf 1990851) (lf 3359055))) (node (node (node (lf 10134610055) (lf 13826023502) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962452104) (lf 1062972119552196658) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8707854109071898132620) (lf 828752495148138532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104127590605)) (node (node (lf 1171471) (lf 109961363914776) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 8707691939896383438856) (lf 12550824083) (lf 12550824083)) (node (lf 974937) (lf 8707691962986127622194) (lf 974937) (lf 974937)) (lf 8389615675)) (node (node (lf 10268893319) (lf 123158724870216) (lf 10268893319) (lf 10268893319)) (node (lf 9224227823600260169882) (lf 8707745985290935238668) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8389402717) (lf 3408159)) (node (node (lf 303139) (lf 122604673695752) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 828752502127525924) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443580645) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 1324080283297005574) (lf 122606553661476) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 99135754527527676485877768) (lf 1098971778305130538) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7047274569)) (node (node (lf 92919001325701) (lf 918844288233209928) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403964941) (lf 6051198663690790535176) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412305) (lf 9003074047650059616292) (lf 53331750412305) (lf 53331750412305)) (lf 1941737)) (node (node (lf 44531361898509) (lf 94568603549726) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416606359) (lf 8707529812508821061644) (lf 12416606359) (lf 12416606359)) (node (lf 1630359) (lf 8707800059272789360708) (lf 1630359) (lf 1630359)) (lf 2072797)) (node (node (lf 119309428007061) (lf 7527046293573482151976) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575583) (lf 765699907515662356) (lf 12953575583) (lf 12953575583)) (lf 12986944728738600517712) (lf 3326251))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 116009482977316) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893214411) (lf 1044936279357980728) (lf 13893214411) (lf 13893214411)) (lf 15906726091)) (node (node (lf 10403029131) (lf 112159850332176) (lf 10403029131) (lf 10403029131)) (node (lf 11476983951) (lf 1062937482117349384) (lf 11476983951) (lf 11476983951)) (node (lf 15101206733) (lf 1098971775351783466) (lf 15101206733) (lf 15101206733)) (lf 958549)) (node (node (lf 114909770817673) (lf 123156577386536) (lf 114909770817673) (lf 114909770817673)) (node (lf 4362543129) (lf 6567779557548658819084) (lf 4362543129) (lf 4362543129)) (lf 15101272265) (lf 1843393)) (node (node (lf 12550627475) (lf 9371954898024021098554) (lf 12550627475) (lf 12550627475)) (node (lf 175926222979120) (lf 6567806583544469602324) (lf 175926222979120) (lf 175926222979120)) (lf 1892581) (lf 3506497))) (node (node (node (lf 13221601413) (lf 10940039198) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 950373881993625642) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886871693) (lf 1099008062188847212) (lf 130305886871693) (lf 130305886871693)) (lf 110016824868412175078228012)) (node (node (lf 95117487743115) (lf 7379562399781945344016) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416605713) (lf 801715503818473480) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632852) (lf 1098976173398310960) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114783975)) (node (node (lf 117108257235091) (lf 123157785346106) (lf 117108257235091) (lf 117108257235091)) (node (lf 67624193450035) (lf 828739301008605196) (lf 67624193450035) (lf 67624193450035)) (lf 2056415) (lf 3195149)) (node (node (lf 88521357598865) (lf 9372081006510169096264) (lf 88521357598865) (lf 88521357598865)) (node (lf 97926681115943859833552900) (lf 8707691946493453205524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1876069) (lf 3539279))) (node (node (node (lf 22541666230281) (lf 15033720928) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994736873683535806474) (lf 1062972119954849848) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100948774286038799349235726) (lf 1062939679261065252) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1648386740300103782)) (node (node (lf 9731956875) (lf 123155503644696) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376418857106) (lf 8560226073697495678984) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 974919) (lf 8707746006181656166450) (lf 974919) (lf 974919)) (lf 16980599019)) (node (node (lf 10671546503) (lf 123158993305676) (lf 10671546503) (lf 10671546503)) (node (lf 138551351525548) (lf 8707908114877520871436) (lf 138551351525548) (lf 138551351525548)) (lf 15101305045) (lf 3522847)) (node (node (lf 1351843) (lf 950349690724188172) (lf 1351843) (lf 1351843)) (node (lf 13893181639) (lf 1044925284241702948) (lf 13893181639) (lf 13893181639)) (lf 15906676933) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 1384615) (lf 14966587440) (lf 1384615) (lf 1384615)) (node (lf 128107132035269) (lf 107762877497392) (lf 128107132035269) (lf 128107132035269)) (lf 15638257865)) (node (node (lf 110512261177481) (lf 1008918479804039244) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926403915789) (lf 6789068426640514777096) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750363153) (lf 828753594659766310) (lf 53331750363153) (lf 53331750363153)) (lf 1990771)) (node (node (lf 26939175837705) (lf 112160789856286) (lf 26939175837705) (lf 26939175837705)) (node (lf 16577405095) (lf 765699906978791436) (lf 16577405095) (lf 16577405095)) (node (lf 5973385289) (lf 9003083072441500418116) (lf 5973385289) (lf 5973385289)) (lf 14093884496544902398014)) (node (node (lf 119309428007049) (lf 7600923341861002149928) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819325087) (lf 1062937482922655764) (lf 12819325087) (lf 12819325087)) (lf 1585320401457315920) (lf 3309873))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999399) (lf 950360687451242532) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634004080183119200394) (lf 882809991307231294) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040943787)) (node (node (lf 11476787339) (lf 138548129792016) (lf 11476787339) (lf 11476787339)) (node (lf 16040419471) (lf 738665108900970504) (lf 16040419471) (lf 16040419471)) (node (lf 123709085524113) (lf 8707691958588081111082) (lf 123709085524113) (lf 123709085524113)) (lf 1135041812513980628)) (node (node (lf 936836693155233928) (lf 105564659515436) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 466969) (lf 6272640659568023879692) (lf 466969) (lf 466969)) (lf 1007709) (lf 3219847)) (node (node (lf 10551960965571011592206) (lf 9298059838636526469184) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953526433) (lf 801722100888240148) (lf 12953526433) (lf 12953526433)) (lf 1876131) (lf 3195205))) (node (node (node (lf 7231862348606289805445) (lf 11544059948) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168319113) (lf 1098994318964588586) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323533) (lf 8560036937906308562980) (lf 130306155323533) (lf 130306155323533)) (lf 15906726061)) (node (node (lf 112709673787525) (lf 9298077826646756917264) (lf 112709673787525) (lf 112709673787525)) (node (lf 1369121227708629008) (lf 1062924286098276360) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 134705007206549) (lf 936856480001851440) (lf 134705007206549) (lf 134705007206549)) (lf 1693418338862825560)) (node (node (lf 116558434312338) (lf 112163071557696) (lf 116558434312338) (lf 116558434312338)) (node (lf 12819325099) (lf 1062926485121531916) (lf 12819325099) (lf 12819325099)) (lf 1728667) (lf 3293455)) (node (node (lf 123705863954577) (lf 9371900865823608832078) (lf 123705863954577) (lf 123705863954577)) (node (lf 125908377215173) (lf 9002893894868871446548) (lf 125908377215173) (lf 125908377215173)) (lf 7047258149) (lf 3490133))) (node (node (node (lf 79790579942186610048679940) (lf 16913031292) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11611234443) (lf 1099008066416705644) (lf 11611234443) (lf 11611234443)) (node (lf 131405532717199) (lf 7231925407792333471780) (lf 131405532717199) (lf 131405532717199)) (lf 17114718439)) (node (node (lf 10671497359) (lf 7527028270378879615000) (lf 10671497359) (lf 10671497359)) (node (lf 3422855189) (lf 9003074032256896827400) (lf 3422855189) (lf 3422855189)) (node (lf 1777875) (lf 8781713126461723738162) (lf 1777875) (lf 1777875)) (lf 17114816699)) (node (node (lf 31337759301641) (lf 123159127523406) (lf 31337759301641) (lf 31337759301641)) (node (lf 16913006764) (lf 87970460073998) (lf 16913006764) (lf 16913006764)) (lf 16980353237) (lf 3309861)) (node (node (lf 1351717) (lf 950357387305697292) (lf 1351717) (lf 1351717)) (node (lf 13893165191) (lf 765703206855852070) (lf 13893165191) (lf 13893165191)) (lf 15369543845) (lf 3211625)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 127004935774343) (lf 114359947386960) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107668906121) (lf 130852622024752) (lf 128107668906121) (lf 128107668906121)) (lf 15638012073)) (node (node (lf 7379454313395251101828) (lf 83572547584016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906218155) (lf 738678308946083848) (lf 15906218155) (lf 15906218155)) (node (lf 123709085573321) (lf 9002812839971183280166) (lf 123709085573321) (lf 123709085573321)) (lf 16443662515)) (node (node (lf 79724190736521) (lf 138549069316126) (lf 79724190736521) (lf 79724190736521)) (node (lf 855785096216887446) (lf 855771899526365196) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 794713) (lf 9003083094431732973676) (lf 794713) (lf 794713)) (lf 17114783935)) (node (node (lf 7969822186296669536392) (lf 7822320299542938452008) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2089151) (lf 738671705970737172) (lf 2089151) (lf 2089151)) (lf 8302034753247350751392) (lf 3227955))) (node (node (node (lf 4630683653) (lf 1008913528579162128) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 1098994318561935396) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162573) (lf 1071961175657136190) (lf 59928820162573) (lf 59928820162573)) (lf 1941613)) (node (node (lf 7453250302387237781643) (lf 7526983229984559317008) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583311) (lf 8560027915313891016712) (lf 16040583311) (lf 16040583311)) (node (lf 696403) (lf 9002893906963499352106) (lf 696403) (lf 696403)) (lf 1135041812513980628)) (node (node (lf 10403094675) (lf 116559775957036) (lf 10403094675) (lf 10403094675)) (node (lf 12953526441) (lf 6567806579146423091212) (lf 12953526441) (lf 12953526441)) (lf 1007643) (lf 3350935)) (node (node (lf 88521357615247) (lf 8265069192104676802624) (lf 88521357615247) (lf 88521357615247)) (node (lf 565315) (lf 1062930883168043028) (lf 565315) (lf 565315)) (lf 1892515) (lf 3408201))) (node (node (node (lf 2617368583) (lf 12886237248) (lf 2617368583) (lf 2617368583)) (node (lf 828755251310133384) (lf 134154579509296) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130306960629901) (lf 7231889378995314442276) (lf 130306960629901) (lf 130306960629901)) (lf 15906676909)) (node (node (lf 7527046280383705464964) (lf 86871619387416) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 8707664918298619166728) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 1062977062656868400) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1693417238545760312)) (node (node (lf 1237015) (lf 138551351017536) (lf 1237015) (lf 1237015)) (node (lf 12550824091) (lf 8707664920497642422284) (lf 12550824091) (lf 12550824091)) (lf 9224371956932425629850) (lf 3473689)) (node (node (lf 1008894837821472912) (lf 122606285029384) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377182341) (lf 747687708834709540) (lf 125908377182341) (lf 125908377182341)) (lf 7852564549) (lf 3318163))) (node (node (node (lf 79791760605869320014209028) (lf 17047249022) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15772115115) (lf 6272523563778688778248) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125265038) (lf 8781451909986754379812) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2089199)) (node (node (lf 13892706443) (lf 7822320290746845429784) (lf 13892706443) (lf 13892706443)) (node (lf 7852204069) (lf 8707502790911056789516) (lf 7852204069) (lf 7852204069)) (node (lf 1777815) (lf 8560226100085774745656) (lf 1777815) (lf 1777815)) (lf 2072701)) (node (node (lf 10330573028832560988180) (lf 138552693194836) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823350956063) (lf 936826793187737614) (lf 69823350956063) (lf 69823350956063)) (lf 778319) (lf 3227943)) (node (node (lf 95119098552453) (lf 1098994316951322636) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259986953) (lf 1062940782262845478) (lf 57729259986953) (lf 57729259986953)) (lf 7047274535) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p25532 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cf209dcad303de04ec18c8283040e08142f8804d15e21e5614a8a82863304ec0f783190be20a94103431982760c6457a873d05322b2c3218af10bb21e0457687950fdf0a8c54147958152110c6b182708f0307bc02a85f704151d4e2ec83bf0076110c1e786b10c9d1cf65788ad303de35bc103820515da17ac0268aef1506119422188cd110a0af434a464395e22b4c0f786250c4e2bcc56582991ade0814576804d1506119415b844311990c6657881ef0bea081c105802d009a01545418aed0c86189c18c464395e2176c221864b100a1cf43a980cb01520c6614c8aca8277089c18c8add02762b8c17982f51b1e18b454c8af515960a0c0ff82a3054a366c5418af10f0e1e2431387330e6e1ffc3be8da70c9616842e8821115de0944562400985ca0024107413b82760a6432146998ffe192a321cd9d0277190c12c8aef049a2b1418c8add044e1a64016804d00aa080c0288a9905f62bd409d8d93159504ee09d8aed0baa0efc2ff87810c621c44335843904221dec3be87330e6e1ed43ce83cf05ca132434b86bc8f032bb45418af108ca110c44346998c860964577824d158a17fc18c8add044e2b4c0f7820d0b9e17c42fb85f515e22bb457a83bf0d321cec56587810162036c08482d70f2a084439cc7390efd1e060f7820d0bee2bb42f88af115a62a0c23284431ace233239dc62f0c4e1e3c2d6873f0fe5190e56981ef0506190c6cc8aca8c870a0c12c8aef049a2b142ff831915ba089c0f7864315e61cec10685cf0be217dc2fa8af115da2bd431283bf0d3216b46c587ee8e770964577824d158a17fc18c8add044e2b4c026820300a22a0c54c829505f604ec5788af50e221ae410886970f021cec172464385060934562831915ba089c0f782b71516017c107877b0efa1ccc39b87b50e6a1e743f78643041a00b4026805500a22a0c5768a99014e0efc09d800c8c870964577824d158a17fc18c8add0b9e17c42fb85f515e22bb457a83bf0d3216b417286af0c8600141e7462d83de0bcc17a8a990c5a2bd26d3c4390886352c5764d8f83de0bcc17a8a9915ea0a64316c0510bea083218ccad303de363c54c805102820c6410685b30be20bbc578862d1b4e0a246d24da7844e0b543c887330f0e18bc6d2c35d159518be313826c8c5b363c54c81ef00a20c6410685b302820bbc569835d06aa2b2c5758d93074e2b8a18cc2990632367457143b38c5a18bc2af431985322b2c6cd87870e661e4418c8283044e2b4c1aa83b29b370a0c6cd8ad286330a6456582831b1e2a646ce82a3054a2a0c57880a90c4e09c402cc7870f121ccc39b87910efa2b8c0a081ef05de1a8c35085c700a2089c569805906320ece57583a705a901664f489eb158a083c02c805f00562a2c05c80b50abe054c0ad81690a5a15dc19381a107660dc26cecacb0506089c6ce8ad29b471dec40f8790844b173401582250b9a00ac3698173064d363e6c78acb1b430a646cfc1ef1b3e16c42d9835d05de00841404d9f83de0834008801306ba0bbc2e082809b070d746c14d99850e0a245418af1009a17c41064d8f844e2b4c6c782831b322b8c6cec24d04b22b1457785ff04221df439b87891b3736441368a830c4e0a9c5784d9984020c0457a8d978d3e365638586b89b1f364c57183011b1e2bd26c9c22715a607bc1268259158a2bbc2ff82110efa1cdc3c48d911506013410685f115e2189c144826c9b2302a4143826a9b1f089c56981ef0bea1a7c1068017005a013402a8a8315da02a4143826b0f0e1e2439987370efa363c10b8ac49b1f08442fd86011aca173457984430c562bc26c6c77d0f4320843c4473b8e761e826c5c7370efa08426c4cd7d0e99361e1e080550bee0f926c2c3c100aa17dc1f34d838c620a026c0c5ff1aff07a41084d7d903e1e1a235c4ff064d1196235854708c935ee4028d798fbe1d4a6bbc7511aeb203c3dc4d738d3e0bba6b8c1ef040935be0f780550bee08226b6c80f0ee9221e44382f305ee2b8c55e820d040e2b4c12c824d110a2bba6b5c63b017a0a026b4c5f50d3e0bbc009820c9acf1834443820d0be2263e15b8694910b2b143068235131e17fc442802d009a080c54188cd1ace2b2c15b86950c621c343354d6781523594399877b042135963a680ca8fe31ce43f885ac9ac7192c3c3881f0ffd23365418a8b026604344664d618ade14a42cf4d5f83d6017c1094d5d905e1d92215c05d0855356e05e855e9ab31b1c36e83ad102a205c3d64d579032355640687c2896f161429784b70b3d354e11a8229157d2a3e5478a9d05ee2b02547c2fb05f22a3a20dc585093210bc23d44138836104c2894d518df61be42e64d4f9a5a07346a6c1ab005510ae2ff8214884b10ac27d84249a970f0426c85f307d118ce31a86330abd352634d872d0d71351e299819e9a8b14cc0d04d438fc6350641387d29a7f209c3f14447885a111a276c4f309da1c5a69ec275058d34ee1f7847e9a7310bc2304d378eca20bc3ac4d358b06069c37481bb0edb1c5c3b687e9106d34ce36985cc834718ec2af4199834613fc0cc4d3186c602ec1404d2f8c4e1922696c16b03520732333c3310751196632c86670b9934ae0d681c69a5315f428a85630b25349e0e381a902a5163e290858e816702bc059855e9a4b01441064d2383ce07f2690c04b01b9) (q (ReplayFast.packedGroup 6 0x2b741a58acb03e627ac318829f1a620c540e688bd06f60ee446542e195a60394575806915ba0d2c565800d055e2a2c0538a83021a016455e8039052204cc0f382e103fa17742eb82f115e22bbc571829f04aa230a170cad301ca2bac0348add06962b2c00682af1516029c541810d00b22af4148877310421e4c16b40a781ca2bac0348add06962b2c1a487410b8216c402c8abd00d22b7417c8d9515e900360728aeb00d22b741a58acb03e60d245698059157a079c5628229001a2a2c15b8af30c0208443bd881f0ffe1dc40538a8304da1d0457886230bba0a4c1ad40a780b22af4114806915ba079c148803903fa0bdc17c85cf0bc6177454c836f15e900365698059157a2b14114806915ba0394575834b15960d240f380e700be0b2410786370ef61df440f88210ee21cd41d882e10e822a0c01c80a703fa1694006474183e602c414e8280876307cc02c8abd052236740588a82855b079c1a5828d0c5d03960728059157a2b4c11d822915c60c4c56242a985521d02072c06915ba016455e81e701ca2b1415682bb05722b4c5658af315160a143148dbf0f161e3c40787a70eea201c17b82f915322bd41ad85cf0bc617741b7caed15e213646b4435b80d22b7402c8abd05f22bd417b8a9903ce07f4016804107d22bb45788d4b05a710e432540e580b22af40f382d31596039457885dd0c4e0a34109880f0f1609bc001800703fa36d4107421383ce1dd43bf81fd0002083a072c2d31596016455e80e5050a2b4a072c36f06b60d641a482d3159601a456e8059157a079c10982f705f2207c54c8af50ee203941f481fc86df01a456e8059157a0be41788af515c61c441d8837085a7016455e81f3056a2b4c57986011afe1dec40f87ff0ee20b4c148829315062bc41ab826c85a72bcc0348add00b22af40f382f905e22bd4571835707620b4c57885dd0c4a192c0fe84390082359a169c29f0e220dba034c0691ae509b631880b105420a0209dc2d302761dca034cda506920d841af8ad300b22af4142806915c608ec0f389e913d60bf417f8a9915ea36a407281fd0ee2207c3c38d910c5e09b45418af10c4636cc1548dc58e2217b433540e580b22af44f489eb1b890386070801101c937162f185dd15da2bc4029844b1a95370e0a081529ae701a45718059157a0bf417f8a9915ea07d46b94dc18be61ae26dfc6291b7d35ce0a08d729b7f02ac1374dbd8ade137a6ddc439018d1d0602580e30e820dda6dcc55f016611340714db78fbe1eea6dac7f30ee136ce227845f0abd36c60c583469b5f05046d6c04b02a536ae226855e9b33189c3274d978c0617326c1c3f3005501a602c8abd15a601a41148d9684d70efc26583cc80d30c34034418f8156366a034cac515a607d402c8abd03ce27a44f58d99103e1dc46c18dab03fa00b40008003008200f401c8aed15322a0c1e0814102a6056c0c781850316135413585b30d461a84059851300560fcc03483e5089a157c1af81b30616072a135c14103ea016455e81e705de0d241ae820f15961df43d0826a9b57016455e85e115ea1a7c6d54d8383ea016455e828305220a141498a8315962bc40588d829b57016455e85cf0bba2bc438886b89b53016455e802d008200f45768a9909b205040ad43e98bda016455e802d008200f401c8aed15322a0c1e084d907d136665628d9915a5369e31286489b3f029c08680c49b331e1c3bd8059157a079c6cc820f0b4e1804003805f15e62a2c6d3826f1b3d369e02c8abd050a367e15b8aca84271e1c3bd826d04d6169c00382129b3b016455e8283050a0a045654d9b83ce0a141354d9980b22af40f3830d158a08a41084d97861a2b126c9c05309b2056a6c7c6570b99362e37f86270bba19226b4c7110d81359e5768d2580b22af417b82f915322bd40298d4a919b06c40d7802a8e9f20843a748878bd60832442c1e90c0208423f7c10d05a51e5610b82648f13203c4014763809a08360f7820c8e831c4c38480b287d311741f4473d877e177c26583ce88b307bc692444b88b2112c2af47338302190e3a087628c5b01a4289431987820fa215fc13b100108160f7804d054608120f6c62703d60afa09dc8210f25016602c81ef0632082c0268a83005a04ec141878115da07b414c82a515962bc432180a9088609bc6be8d64863304ec3f7813b050601642f8831915962bc432185cf0f022bb40f682bf8152110c399413b80b22b4c0f78207040a17c40268af10f2a1cf202cc1ed02760d240f78059057e2b8c3168add110a2bd41808788910b07bc6b44789953201440a0820d0b660bba15fc05903da04ec1a4833f06d901660f6828305322b2c02c8ae305460a945418af10152189c442405980b20a94578405986560afc56e829915960a0c0f6813b0692189c1518a8301521e2457a8301153201641374789857e2b741008d96857f0a64565828303da0a8c1528a8315e202a4313888515c60bd457a82f3153207b4141829902762b2c1518a8301520a94578862706962bac0ff8da7057e094457785d10e67192c3ff87330f0e09ba39bc3fd07cd0afe5658627044e2b1413787890e6e1df4108820f0c02017c57982bf151522165658227049a09645628aef0bfe08446c6826e8e7f1cfc40347f3903e1dea0f6c1eb15960a640f68add03d6367c56543198532) (ReplayFast.packedGroup 6 0x66a69dc6811a7538c607b81369baf16043748dd69c5f1b1c374837d1c5b1b74408882d905e160441687169c57073c0b2858b01ee04dc0e28081011606a46a6460b8a3e1ba41c0860a9c53162c1d181c69a77162c69d4e2781ae00aa69dc1051a75389670283ae9c471abc34b43ab8b060eaa3b2c583075a1ea43d6882f102e1d9440a81b91c4313cc36e4c3b872230ea70fc339075938761f6840e9a4b160c6924e1b865a0ea270cc16102fd137e260857709bd16962c185a49c2f025470ac4b9026d169636184f30b4a0c8a709c06f0301384619a86dc9c1f05a46a24e0d82d2144a705c169033538262998095027204dc05680e3009e012c6fec4230a1e066a3ebc815102e37f23e3c7e90fad060e41787c682f7060c274817a95d716140e98aea9c0f12ac2324e0582fe2bc43d64acb89822b2a108c4c10421380e309852300e60fb4246840e9c03013c06d4dff87ae136a6fec7ad075d37ee15783269bf31b9c3638df2879f160c1e74df785ca1e1e36d8321864220921b7c37b02c20ea41b787869beb1e6c3d54df387021db62c0876c9bc7149c6f14df19ba61b6a3ddc5810f7537be158831e9bd71b8c6f54ded8b1605c40d681cc9bd71ab46e44de98a1e14341914de78da223662c488d89bcb10bc2af48d9872a2362209c51f1a521abc2094de382fe378600486da8643209c409431f863e1444190476d8eda06e26efc1690a5a06726eec6e71bb71ab43814dd9897e1aac2674dd78d8e0df43dd43ab83720dbc1d6435b86b60eaa46cc6f70cfe1c822a1c54b0a8623626eac0951a89374e6a088129ba3022c040802a9b9f0cc46e6c6af0db5359e1a08d669b971b1c39a4dc98afa147c2b386088f4b209c3d24dc7900e20423d9c6cb0d9e173226fc52d09bd1ec63d987b08f9b20343e64dbf8cc212cc2334dbd8d5a1b6a6d4c4c50abd369603880049b3b02cc0154d9b80e22a926c8c4a708fd35ce1e48c429ad317ac1034d67833a06840228d60870f162c1c34d618b160e2c6b08061039535862c5838b13d2084c0d4802a9a57147424b8590870f0e1c6954d4b81ee0792541c7a90f5e20bc3f487650fce2a0c0dc4d3f898236f2692c7bf02c21fac0dc876f8f661dba57ac5710962167a579c7e515e3205c3ae4aef8f521ebc41787e90eca1f9c0dc85390b250f3e1e781b886b70d6c4164aed8b160e5c6954aeb872e0b4a545c5210afa069c54581b895c7012c0a9802101c51bce26286f30d492b76260857509bd2b4e26084de95970f4426d4ac58982136a54cc7e90fcd2a2e69b817e814b05bc1f985128147028c00780a4950713a42c94317873e0c5a4f5c6e70e0519de33886770b99182e2c0860a93d3162c1c588d982e2071a305c5930fc220bc3b2882d0c15232e0d580ed03891a5e28d84bf0d2d230e69488bf87521f9c3f487ae917b1f84403c82f10591f561c9858b0fa91fe613f85cc8fab05c469547d384460ca23dfc5210b251eee38b882d105e1e7e3d483a88f3b0fbc214479b904e20923c3c58306f6069c0dc477f8fae1fa441587028ef71f4c41387be8eeb205c3ea4737897e14542678d431a511cd62c086e305ca1c5c412882710611a5e267817f0c6f1f4c413875a8c1706e427987168c131c0c2c985ab9a7e20922d4c6a70e0516961bc81b888271b6c1f4c7e70fd2206a1e7c3a906df1d941adc82f0f510c5e0b486d106450b96371870285a7059469542ad8b0a3582109c1ab038d07f602081fc842315d41e884dc81cb0cec2938180814f01e43bd881f0e8501a630586090a2500362e085c5028a0bba002c06915ba016455e89e913d62b4c0028283050a0a4c1488acb15e22a0c0f9863104da02c469883651b66002c17b8a988017012c071400990361fa43b0400580122b140348add00b22af41788ae305f22bd417b8a99001a2b4c0f3800507d21c442f680a715de08fc2eb81fd0ee21ddc40f87df0f0e1e6c3dd82e10d721b0457685c10d2e13241df82e5079e002c21c8d9b0cd60a7c56540a781ca27ac053400580122b140348add00b22af41788ae3000a095455583b7062d029e38583b9014d001602c8abd15e217740348add05f22bd417b8a99001a2b4c0f38aef047e084440787750f3e1fe40fe802d000a01041728aed0b520f042f984d90e6e1852108caf100b22af40048ac500d22b740728aeb0f160ab456582b10d2900260348add00b22af417c8af5001a2b4c0f3822900122bbc2eb85ff04260844407877b0efa200c40f88210ee21e740fe800500820fa41728aed15e216ac1698d24801301a456e8059157a0be457a85e715a608a417b8a99001a079c3858d9505c21a5c57685e3008207f43b8881f0ef61e6c004431780d22b7402c8abd05ee0d1c0c58a9885c317cc26c86c0814f09542f383470d821ae418b818b0d12358434e87210e6100365698059157a0b8411d8ae307720394575806915ba0d2c565800d05622bcc15780a702662b4c02c8abd15060a44545810d05c208ec571835b15e218942ee834906de0b643c988211002192437f837086df016455e80e5001a2bac0348add06962b2c15780a702662b4c541829115160434170822704762b8c11f8aef06b60ac41bd837d15e2181c54189e913d60c5418b83b115da119422188bf06de23621d8c5e9082618821b7c7210aba07321adcaeb00d2))) (q (ReplayFast.packedGroup 6 0x144a77ec0e91d193bee2668dd30dad3be62b88ed1895e167a20dced1036d040e1fb810308353bde411837910593bd62dd86b89de7206c778ca990b251a7634e86b88cb703a45bd43e58cc2196c1f24eef815a036a776c7dd0db53bae37b87209dd305a40d04ee787de11e23dcc09906861ee22a0c42d0a813b9602783e28a2314440ce4ee38ab6119a770c1cd1d0303f4080802a9a73126c2178e808d33126c69c45ad8b5a1a6276fc6810ff93a2e200860d080a3a2a76ec09303313b6e04981a09daf162c28685011dad3b6617486a49daf1c840e0855e9dab13ec287819e9da717dc18c4ed189e211ba236c48708d914f629e81b69d4f14ac2bb8661095608441e88ea69d9f0cdc36d4ecd81d22002765cdf1099d3b26363866d0e293b1e1c08e369d8b013c1f24ec38d0211e2760cd41099d3afe0b8839d038d3a562b5814b1bb1104629286a709c60f1c2088e9508153af627881809d771b441d087209d73018404e4eb7813a3ad600d81529d671f343b54eb18dda157a757c521029639da756c33702fe3aae27986da9d53012402184649c0302b47004ea788c211942198ea58096036a31bc63702f53a8e29f85809d4302cc06f4e9f866e1abc0a58de29d3b1734339c4350ce611e274dc6e30d8e1c5274cc04501393a5e01081528ef71dec2664e9589e21b540c04e938dd218ce363858088ef18cc23b84369d230f2473f4e8f8866118a746c3ed08dd3a2e02c82669d1310c42af482182e62082743c66d0c1a18fc34a4e8581f611f2741c0fb026d3a06340847c9cff158c3558d291a87350c26647098e12157a73ecd5d036d39ee45e85929cf315743904e778ac61abc7334e7582d600aa739c6c70dc61602738c5f307c939be6e984cc8d8310bc23c46bb8d8216cc35d413b8276348a736c53d08dd39ae2eb8d229cd3158c3558e678b22350c2674e6582d6051a731c5e907c939862958ad29cbf049404688149cbb085c1644e4f842e0c9a6fcc0b101c51e5630687949b630f1c35384e29ac335840c04da780aa36462fb820c9ac32bc43f283ca9aa71f841e5446d885a11b26a7cac51a6b014c1f24d2b81ee1bca693c0f702652bbe1bc8a83842e0c7a417c04500921372032c0650a25209e02884e0904305b4015480d8afe393a39dc52d101907ae0f5873a903f05c46b0457d8afa2bba40bc57d150520562c58d4e901f162c693480b834e37e2305c1a70c151cde2b1873683db0a3c0f64801870234d23fec5871b211fb62be8d2a83fb178c0fe40a58b16029238bc5d11b4d0ede1db8db08c5f08cc6a9442b847210aa2cbc1eb0c5d06ee2c181ba841f07a410743cb8afa165a137c1eb04dd09c60f5827084e707ac13943bf877e0f2a1e6c3bf079911be2bf846e899f12fc26744cd897e13322cac57d0b2916062c08716836f160c0db41bd8b0606f238cc5810e311c562c0871488eb15fc23a44738afe11ca236c57f08d911c62bf84708e8f203c3a347b790421eda3b9c8210ee51f7e410880089eb205c27a47dd902e20523ecc8270fb11f1641387c48f47209c3d14541905e15023d3c7a710151f6e3d387fc8f7b1e9c3de47578fbe1d5a3a4c7df0e9116b640f87ed0b5915063ed85408fb31f742a044f58fb213d272dc6c71be71ba40d38df29cb317fc10ac1e9042936562f38d948373160c0dc4e578a4216462be8590959714ac2ba8aca9c6705940e3471b8b021c6a6ffc5771bfd2bd62c28af49bdb14cc7194d3b894234ea109c58b04251cf601f873c841707bc10543e187820f821f3c3c107cd1a9626286a49a6307cc6984147898e051a103c1ef040d08260f782088b3f16142cf44e38982138a26ec4c109b9138626084e0886f0f1421b43e387820f8a1f2c3c107c911ee2c3847a87f70f0c1fd428183e60a0223ec58708f911e62c3847888ff161c23f44818b0e1202390c5890e412af602c8abc85df07d417741cb8b16072a0e2c58b0389071e2c581c68393162c0e444a98a5e12a2379c3931bd91b2e36586f284db07cc1364d6b83e635aa696c58b1a5939560b1819a839b162c0e64e539a16132c67d4e5187e2144a727c1b70a7a11ba726c3ef094610a20acc01b02b1163e290857d03022bcc2c74e4b885e119a399c7330fd52a2e0b08a8a9c93371c36d4e3b8ace1b8c3638e3a9bff130435a8dfe9c47052c71144db8c26136a721c6030c41232e2c383ef0a251d9e3d28766901b06740d0814f1ba11fa62c588ca8fcf0e4c0b883228f87132c52f47bf8c1a1082254c5850ae212a42cf47b982d2351a3c4c7890f711d863e3882a8c1315f4304475f82d2067a3aec57d0f7e1f9c3f287e9102e206c3ae8e2089b7130403a8527067a390c27984ef03021d7c3b0880d0fd21f0c40d840d0dbe0f1c35384da9c8f03b4078802a9c43149c19e80750c2638822c9c57d0b2538ee28f8e3a9c8b1b9c6e44df982c237e2721c4c10a4e0cf430980090dba13c440c881b101a1fa43e18761081a05ec1e3814909b90026293833d00ea184c0c080090db939062b8849908c138fe2ad863c85a716140e982d29c7b14643558e3b8db620964098827104a1c0a71cc8130dad38de2c18161037138762458e1c9ad30ce41d746ef83de35a2376c6ef0dda17323e0c8170f81194e32d86529c6b1eb41d44e219c420602329c6530b9938ce0b281cf012a) (q (ReplayFast.packedGroup 6 0x8d42d34f438d8e3e02358c51f1e851a5e35886969c27149c7094e918a3a3a4273bc51f1ced3ede1218fd29ccf158c7334e7f8a2a39fa74ac1651f6d2b0e0588ac291ff149c47f4e2982e238a20fec51b1d29079e0f381fc870f05941c34fff8a523ffa6ffc52b1bfd11de374837d0c650e1e0e883868173157c05c84769bef1b1c6fb501d835a162c37885790abd406e27e8324a03316f42da8ab50c4129de35786ad1131299e5338a3d05f229da720c3c1078a390280bc5290ade2b12803c4ad200d2ea61e085c70b6a14b435c8ac48dfb1bf42af4ad58d8e3dd2563cba117a60bc45d44ab58972401a317cab515aa18bc62b823d158d40561e083c30a66109a2c0c581037313cc0dc501389660572808d00f196e0a4c653500f850a0a34669500d8b12130c1e18e0d8da23832805c6f10abd402624d815d87820f140ae500787820f0c04a8533084540165a78b6305122d0256acab515aa31b41168c98a007052c435500197260be45c64fff8ade1372382c21707220c9a380c7010a6e1c12734c51f1cd1349629b853f1a493ff624989b49e13020c7844ffb8cf619d42e6442b8c7a17320f4c1e90855285e031809a942b283c50b828514293fe62f5804d04113fde5078a230526285a7fac66d0d293f360d38e369e5f17ac12d804704113c3e04981e0934f0a1c7e6499b8886269a2a7c54f0a9a266a522c18b03c128a60318061058909de13b8f0e83db176c0f649e78c4e09ba4f1c6291e5d27864f08a4513ce08b451849e193c608a411989e093c7278c11e8a289fe718943254ff1808a027a7f7c05b00f13fb610b825e933b0ac4194498d8ace182a4c5c5630c1526262c4858b131216242c5898d13160e044ce498d8b12162c1bd837d13193fae02e86009fd302ac1374fe780ba08527f2c62904dd264e2fe86149323047416b4989932226241bf89929fc71fcc10746018c0208527f0c05f1cb13f7e2ca83cb0a6a13942374fdd8d8e20027edc51f07953c4e28a8f12933719d431e49978b0a162c0f149959336265c24389949fb318543ed87849faf01840834fd59912341c11f8cd49fa708fc1228ad09fa300cc6914fcd81523f327e7c0391a453f3631482d70f4209ba2d3c05f0bfe0b5c6d182148b4316842d3864a9f971ef43a54f61871e3d827e4c53103b62bd27e3c3ed091611ba7b0c1d51ec13f1608286f29f33010c08f8f989f870bf41798c648cf319e41fa84789f8315d4217849b0cba0f6c2304eb18af23ac27dfc41d0bd201241f34fbd8a3a122c2c840b5827e02d40154fab8a3a0f2a6e3c52d011605440cd4ac3853601340714ab78d8e371a55acab7047e08d41258ab4956f2adc122822f15852ade7d58ab69f7701140504fb9804a005c0714e678a2a399a7dbc1d1038d3ed62fa82069f6702cc7524fb198c6323c1448c709f5f2cd4647829518e13eb6047808700553eae11c8c5097872f0c7d58ccd050a31f27d5c289051a31925e4c02102b52f0e6598ca50526316a5d0cbc3179232041808ba097930bfc17e8bc8978733ac5e1830318e53ea67d48b2f050a2d327d4c28b050e31927d3cb3f194a0a4462d4fa58be2081a7d1c04b02b53e86210825d08453e7e28f85929f3b14d42c84f9b8aca16427ccc0ad01b93e5e0f881ef04c53e5602884e29f27014402a84dc9f2316dc00a85c902a61ae45694f8f87a23d427c6c52702fd3e2e0e5855b0a1e12027c4c69f1f0f17b435c4f83958a3e0c5694f8595a62b140a08f8380a6054a7c0c6e31b8f1b6c6e387148ddb1bb434e447f88fe11f4287855b0399084629582109eff183436e4f7d8096013c26e4e47810603cc0984d4d9ed6391c0e4cf6b039607240b78d4c9ef703bc079802a9ef30234041802a854f01341534f778a42164a7afc1d51ebd3dd63748f2a9ee706b40e44f7189fe143c2134f6f895a10927b6c3f701ea11ea7a8c0971ea13d0e3638f428ecf1d9c1a84f6b835205ac0e34f039e060efa7b4c4b9027139960d48e649ecf1d243fd4f658352157a7b1c04301b91a5e0a586969ceb05bc73a4f6181ee072247fc5190a4623fa7afc38f01ee072a7aec6ab1be13d6e3ee86dc9eb304140e44df19be213327abc4370abd3d563568e449ea7159c3c346978ad61a5a3bfc6ab0efe133a7a8c61f097210923c3c6ad0f0d3d3e3568e3a82b3003c0ac4f4d80a23d2e2fa820c95170e045454f4980a60c627a3c5370b253d1630286030a251af62fa86bc9e573cac2c842a78be20a9c1064f438ac63b2a7a0c6af0ad23b2a3b0c76105c93cfe19082e49e7b1ab4724c6e31c92160279dc6db07d2164279cc5270fba2bc436e84f302fd3cde13d85cc9e6b1464355856b1d95241e35786ad120d1e1e3c38ddc8f431e843c94f3395f22a1c08b8b7687df0fbc25084289e6315f41d44e0f81320d0c7074f2f9afa09ba796c6610d313cae41687e082bb15e4330846082af057400981569e531aac36d4f278d561c0a792c4b302653c8e02680da9e4302dc0154f1f855e073278ec10509013c6e3638f19866e104a709c33d1c253c5e1e2855e9d9f1ab47674f1587d234a2789c5630b213c4635889ea9e1f08840154f0d8d8e1b6a785c21704c13c2610c825e9aef35dc1df4f078d0a1c8229ec0e90a7a11c2782c79b0ad61c0a763c1a71d8d3c0e3de87789e0312bc1564eff87f6) (ReplayFast.packedGroup 6 0x1ec486e89509ab30cc42b686ad1fc642fc1bc894f0a3e164c6e487e50dc21f746ac86da892713746e08ad287e7379c1d283f30b1a1cc21f9cde7203e15b4356902307e6261415685290ade428c3ec88b9094a25ac249897aa0b709d41554fe38d5a0cc47f183a90f5a13a4859501fa1be260c1f9856f0a520cc439390a3130e1f6445b879f06fe25a486788f1126237c61c8834318513566361909e87e70fcc687c3a506e10fce86f83f31a1e37c42b6897d12ca148c198901f1ab137c64bf8d0f9a1e1aec6f883f30d5615a428c8331203e30d4873872712d60d0c82d89329be30fcc4b48983066237c436390e287e70fcc4bf90e7066226946acc72713010fce1f98d0f9a1e15a428c879d0662407c477872711e5343e3ce88f0934b1b1c1bf86e30f750fce6ac83f321ce0e9435d86ad0662343c1bb87271c1e269487088db012a2acc6108f69047a0a8c5fa50e185a230826acc97f07e7438435d83a506ee439c0b486ab066230d42b48519203e28945138533096a1c9c2cf8c4910fe21ec2a385490a9635641bc827509420d9c4bd82e70622122428988b907e640547b44d5986621aac2b485191fc63564279843b1eb9439e1d290d8a1c31abc87050e587223102870c98321c2438e3938986a1c30cc46874e7f8b1a433473f50df874a163486c50dd86f6199a86dc33905a20eb273fc58d0d5639fc624843b0e62313c36883950d0e3baa86ccde70e61417e1bc905ea1031b441ca9080a1af0f2486a4efd885a3bf286ac5190ad21332869c81d0f620ea2868c3911cb9433e1688613105939463698e50a16f03a421690b69d430a0c75050cd8e621a34865c6d121930e5477550c7847e1b621f0c5ef07c13bb60b48343033d343e1bf86c71a1e0ea42748eed0f5943161a18edca18715b44f550c181ce40e285fc331034e0dec85f84e9079d42fe1bd81a70662199c1e790b30f593b363638ecc9df7146477d50bd8d8e069c1c086e9212218cc41888330f4a1f7436b82f506a142ee1988dd6a173085c13150b7837a3acc77e50b58c7610da3e5cd510abd1f261bf8e7289270cc4291856d01d2124c3e587c921671f7475550b18cda3baa77ec48908dd124e249842d1df934fe2948d3e9b070f0c6c150af86ba0b0a856c6c71a1d42ae2f785e5084142a6368839f0e4137d66fa88128f931f243e7879b0ede376c29f81b6a14f1a9c80b50a58c3e1a523bfc14b0efd428e25d82aca14307a402e80a69ab335641d440f581ea00aa84fc67f0e413f8e2b68e228e8701f402e8fe30e8503d6410821b010603d41fb806a9c2719f4709509d8b6e172435c4ef58b5e3bd284dc33b06dd42662da85c70d711bf62e385c3078a1bf284bc5191d954256240868d08f5424e193831f0d9a0bba7b4c0951ed13b4e02a8ed2a1231b1c37483811c593a0e028820a8947128c741508f80a2419a846c14105dd3ffe2948d3f1ce23ffa845cd6b0abd42263188280a10f201c319508589fa13fc1924e63882e398a841c5f1041542063428eeaa0ff13f427f83229bc705846f1507d8432098a83dc5b10b821ae283cc0e908dd41de0b083370d8e378a83ac061013541ce18f832702da0bba838c5891ad602c42af86f5050141be10b82c0a0db1a7c82749cb8a32148c4e5506b83f20cd46445069890e3e6a833c5f1041941962fa820a9e7b1b1c79e4e13894e11f23b4c76915e2384a831c6c71be541863408e849bc30cdc6f0505f842e417613a82c29bc31ab46f08180a0b7184c2b483c91cdd41662fb8762a0af0cd436d5055842e0b0a829c51f0aca1abc6a145ab8b5627aa828c7dd1e194136826882288d713f42354ee787023a4a13bc2c904ee0b1a250c4a11dcd3ab628f85930fca1f745788eac9e9317bc7a44d4389220f246a18590a09f17d435c504d900e39ca825c6470e011e7619b879ca0931abc267504784fe09f411250458aca3dda7bac3811ee9410e70c8af31eed410619f87049e8313f427f870486430c8436c4df382c237ca711c3a9079e1eac29f8df58f36376a6accdf50e011e767a084f31c45127e297849f0f3920b61bf882d09d2356281fcdf5075d1e7e1bf879f20773574403903aa07b0b3c1d74d0f86fe0f3c29f87ba8757069c1bd83aa97b3346c5ec84cb1a1d1e7e19d879e9c4715a4711482d8d8e0dfc1d683ab0f5214fc416503b86fe18cc29f8e369a6f0dec0b08fcd1a6e039281ccd5d100e06ec29f8632a06f1ab435789c0a06b32dc36a8cc4a0670a042d8820ca0630f0c2618512a02b033c06a802a9cab14b40a78e549cdf14647374fb181e6088480a4cd99f623364149828519893366671828d195d335e66b8b5119b210fc3478cdaa05f2d642658b06995332a414a8287197932a666d828f195140b62d885b90c4140ae0b181468a2313f4288501b894e3a0a80cc1692036068280ac3f300d5373604a9019202921a628c8dcc8fb312d42cf477b897e15a43ec46df90d221ac015407f8ef6102203ec07d000201fa36cc6d909ce1b7a773c6811dcd1cd6363856d0d5a1cd2814c811204f201c23b4e6f9cde1b7a812c16901260d0c0d04e4f873e1b440b483431c9d37c6291856907921abc6f84f73872e3dca810c37d2041408e363837f0e69408636385690d561cd280fc6ad1bed3d06293814b1e813f4e0b8839d03953e0627d859e8b4f)))) (q (q (ReplayFast.packedGroup 6 0xcc423689491bae25aa04bc097018215cc25b83d2812f025c3a188ee8f9f1acc76c4743812e11b42a4c79f1309025e3e7854907a611b43a183910662025a3a1c37f11e5025e6148109068e089c04b821715521d0c5fd47cf8a92238c2368759a17623ca042c0850b4b05cc7d8454987a611b428f833b0eda15247bb904507961dd42b0853912e6120c2958acb04220f4435381491bc638643ac86431aba207436c860d084a108404b882f0a1e0d1c0a981410b49152628f833b0eda1f945788e190a921f160a589808a93147c19d80c10a921f945788e19029215dc29584dd07b208440b0818100da12e409b8139015a0dac07147759a5226022a4c33b06de1db44a9846d8e460302223c0e720dd0f4e06088e70f3e1c8c4b5417581f63b7a060c0c102b2257a060c0c102ea3f242a4846d0992056425983d312aa1aec2238613124e024c09c80d906ed111e25985190d56111c4a387750d861b1c4b086f7072a1c8433e868912b2122c68c47759e2a1b5a223c5190d5615ac22388130fc61b5c7de8959085e03ec3638e1312c1111e3738f0487a7030425981751f9215240ac886110be11b428c86ab0ad6132404a853302d237540cd86bb065605246208dd90d621b0c6a0877512c2204c41486d913d618344a384250dee3b641e9844688db05d4236815912b511b60b48dc70a5a409406084b30aea2ea42608fc902b2152442f89270ace1ab423689550932204c40d879b153227ac7de894712b2161c2178fc10cf235442af879d9eda2332236c52d0aea130410883d1012a42cc0a784230a0e360c0598433139103060ac8957018205d429887270ada11b40ac8169204a1e743e287cf12a91f1604a8dd503360cac0a4895b0f8a3cd23e7c95b124e25841e486130d8e3bea3cec46d02b240da0bac15902ea23922c7cde9084111b685180c18a920304236815912ae05a42b3851f02b21aec81b8fe3144a39143f187311a821b442c784b9012a14cc624819b1196121c0a48dd91379163e2c790cd1cfe274c624458f93563a444d4446d82ea05642a488e512ae147c7f187e10fc61f940c1879b0fba14b42b3851f0d5a37744a39025124e415c3e284ef0d860e54775866d0cfa11b44ac417582b2163c0ba89c50e4e163c0ac89c70d8e163c0ac8175138a1e7457a85291382058474f476f8f9e1dbc0db479d8b1e05640ba89c5137612ec156879d1381163e19b81750a9212ec156816102b21a5c4ad454982b225721b9c28306e505d60ac895f0b1a43642938fe30fc235740ac858d02ea03042b38161128e3f340d3860b06f206dc4b080e70da2427c2a485550aba19fc25982c7026a036483840c18182159c0ac895711ca3ddc3f1879b066e37744a390cd185a1cc424386f7072a1b4478389588183163c1a380970d5a0cac2b3851f02b2255c4728f77135a1e743f087e50292256c0c187dd0a56030436c86db128e183436184ef0d8e39344b08959072a42c423647c58d8e2582223c6d1072a3492060c52b0ace05644728f770fc61f143f08d5d02c2069c72d81b712c2039c7ad84a30a9204c409b895909ba0304223458f86561ab42b3815912ae23944aa849102c23ddc2c787e30fca01b43cd87dd1bba412c36c8947126e101486681391892310c06a8e709a4b19dc7754c418a66159c28f8f351eba3cec0a483c7090637f24ecc0930271126619a84988643184c19a832093af18c469849d3892226ca4e8cf7b0261273e31f9005051e0a5465349cd8d5639123bfc56b0efd272625683d108c5111e1e38483088d26b62b39042934b018401549a38a323ca2485c4b302710d6e1ad8476920f3d1c319490588a63b92481c04502a912c625882ac9203379c4c348ff8ad63c4247dc4b308c923761ed84e291b710bc24e846691af039c09b48a19efa03723ecc3d9105e3df47c98056873f085c368839f064d1db628f837f0d8e058481d8d250fc243843b646c18a3e3f8a254c2ab0f0211920acd0df074a056439844998c261b621f9c3d1012a3dba0acc3f30ae21b0486f83f31e021aec2548499120e23ec3cf89d9139e2374357814b00e22e6c55981591d310fce24c89070662437c1f988d713a60dfc3cf8dd7120626b43ec86bb13a21abc87247d98a620fcc86f89d306fe15bc3ec89c9219e37c44d14499920e437c4d285711e021aec24c86c18a623b4224cc4a91e0223fc36086ad066212bc62488a102c21a5c46d89cd091a12644eb48a189522284480848d120a12663408498920f437c7c090eb1f9243b247dc6bb0662437c485890706fe375c620839111f543b6478879f130d43ae7c083f312e13e0685183310d5a26942588fc91f011b0619886c09f031aec1d28c3506ee0dc41a3866501b204e412b905a934b437c1f98331134a25ca360c37f1e7912662b884991f021b027c8c0271f2143a61ed9016a1cf06840ce83271fe308847f850e38b9a1954218827f0c79438629c8592a0471aec2ac85490d3a0f6c81150df9bce343a859c5590a922b2c1e8869d204717b4230501f8a7614d46ed4fe38ace164a79dc51f1e753d6e33f90a89d571abc36c4e238d5a0cc41d487ad0fba3aac7118539079d3aae2748eaa9b831a148544d5989e63d6a1f9cd5906620fcc6e089871bae25426e0c3310d5a269485f89529ab30fcc3938d591306147c2b285930fd6) (q (ReplayFast.packedGroup 6 0x15341e084c107d60fb444687d28ecb002442980930ec9214e1f780091f920234429895c87d31abc78983e90931214e00483ef10a612cc4ec80d701b20d0c10b809690a70fbc259876502711f4e0b4852d07b6144c3668d328ecb03041f784b302ba13d42918579011a036406880d70e46217c49389371ae2258430981f9217a251c37887d312b2161c2178f6d005623343b247d389162fb2251c4a3106113d63e9800907de3f2404680c102d213d404a85331baa066c19581490e461ac6358895c8fa7023400483ef018215e4259866102d2371c29684f5012a0f4472a842308c210cc42f8d828f2b14140b38d9c87eb0fd428943ef818202341f7872b12b90fbe0468957011a00242c683ef0f2a147c06084910aca414c2c887e50fba1c8c4e186c71eea1e7c4d589c513311e7e3098e108f2b02344ab8565011a00242c683ef018214b4812872312c21b1c2488795066a249a3cac51f0b221f943ee86dd08db184c49343ef811a257423684f507de002404a853302d2066c0a48dd506560234358c95b12c2160e35786b087df02344ab80c100120254299808d12c2217c1f78853128d0fbe36385650a3e3dd41f790bc89eb02344aa43ef8c1a121c1f7895887a70e443e940f58166038a004c0c107a615e404688e50a4e058400485830e5619844ae872312c21b1c72d89470de203d43b6895a81eb12cc430885f1f1e255407a895909160fb47d58a1f09ea1f9207ac4c10966161c217869908ce157c1ee80d1035e03d21e9c08d08da2584363895711ca149c0b0800901820f4c4ae90450fca1f745788217066e3c6c70c81810dba1b6c4ad814900da1834353857704c61dd656984e30a56361a3b6c56302961abc75644a38f4a0d4a004c08d0c220d1c23680c111ca249c4b081610e561b1c4ae8009082625544ad84b9185a128c4ab8211159605243538de28c230cdc19a88f48947149c0b0808d01821cac4ae9045090e1f944ac8af1030201b425145a78a5a085c1a1901904be111e0a0840980a2056a1d6c2971839025e132825f0c3a0832046c331012e02344e283ac87ff17dc1f3409781821cac04b846d129e0f966eb8984812f02341d6846d0126025c29190250686431429681490eea0dfc3ca8a24811b11b41d680c10e56025c1f2808d130a1e7c477408d88120ffc22386110722085c614808d18723eac34687e121820b22223c40907fe148c47981611e610ffe1bf83790c1a148c47981610eda1f843f28d5d03062bc4072806d07fe101c80d85a712f609d4223880c8edb0f2c8228483091625cc4bd842f20c1169e10b8263203625ec1f6848b1f561f846ae8183101a039c8378131026e09f402684b301c510262d38c3b0a46169c51283910811169e1bc837f081230bc60d836b0e1a25146258289052a0a4c6058b2517de2b0c12b84b3131e04da204c21708120c7c34490ae8813148c12e901b11e625ec1f6848b1f563abc3f289810fba1f0479c85770db210240a48db087cb11b4060872b07ca169c3cf8dd711f1169e4d7836f12110f9623689c90eda375c471408d982a089c1fe86ff021210042038491186e2aa4046825304ae0f945fd8be9187a0a4c32885a710062de46b6811f1f9e2c7a4e4c95306de23ca416cda3041d1d96263855e875b03041d6846d06621cac49787650b4a24ca3b2c37f0e4624ca3a1c0e70cda199e1c88d3c875b030423680970cce1cac19c8613075a261441682cb06d625021d6c7650672184c2918a250e860eb23b2c72b06fe26141bf86130eca306c34986891832122c248897b12e610bc742476586fe1d0e165836b1289199e060872b08da0ce404b86130a46272433389852122253a1d6c7650e860eb2333c5230c260ce45128953034e0f3e33383cf1ab21eb2512c6c713a61b7429b8ef293a71b1c71649c988da271e1bd837f12a527062bc80d90cd2236a494c0511ae1239e1bf85a5920e0ea204bc09707a71cac0604097812e24a41e9846d1c1e02542998e0b0292239c06089850d8e0dfc2d2897d0a321abc4348ecb102214dc8434853897214cc04a8577127239547b48e17015a360c21183d106d638222d2c5771272025472a8dcd10de169401580ef1c290f4e49483d3012e11b4299809502d2383c6ea819b06560524429877506fe2702483c51f120d2706363851f07222aa470a80e7182a40e440887e10dba34a4125892c8eeb147c3ba89810fc6158c3578ec090a705a47078dcd012a03046ff8e551b8e082c2d283911c2a03bc01581f103e6214c3178689058526ee13a82c0927314cc0a887d89253259c23680971376024c1e980c10a3e25ac494837f1272241e3d487af100e2a6448349399c3e0b2c1b58938937711b44dd89c0938b40941a18f40938325944b58331137b1b1c20949bb812e05a423683d30a5a40940d0832b0a3e25ac49486c706fe26ec2c985370f7526ee36387e50fd61f743d886dd075a092c1c88aa893530b9c0ad43f38aee1304378870b06be36ac56243d3812e0f4c1f9894f08da26144738dd687e7025c1e9846d07e605a46ea832b11ae158c2b290bf1bae1a9c4c08acb12e5235e1bd81a7102e43721f9c51f012a0cc44a986c706fe104c4a688d70a6e1594319894b10660fcc3ee8f7e91af0dfc28f85930fc240e425c88d691cf0cac0b48dd48e871ebc29c8ef087a7) (ReplayFast.packedGroup 6 0x132c45980c312d93cae14180e09e530a0c78b80e11e291a8e1b086a305dd3c5e78b8295051e300a78bcc0d050e307278acb19164e0a2458b4f1383b602326dfc2211b7d3c1e0eb86329c6b3ce471a4f059d02205275dcd6f09c138a60e78632906b075c3ea470582d21c120dcc37f03711f3602a8f948abb38a42ae8eba8c6703dc7e9453b8a3e122c29d8fc703061f343f088350b2214dc3194e8d891e378a29dc51f0d8e14ec29a8f2a9c931aac3638e4880130784004441181ee35347be882f026105f62468e8c82ef10440a4817b02fa1b540bb47e9835a05940e781c6824f05940e787e9024e374231ac635086d3c0607b8f729dff07d40f8831e9ac317546b04ef38aea0f442304ef18746041439085590aba120428781cc9dcb0cc436386af212d372e2b586ab1b953b7e3578337212d02be05780dc9db30bc467c4ed183ea07cc1b34ecb898a0bba760c16921cd355e6ab8e029d672c640858aa49c1b1624706406582ce0192757ceaf17c531661478c589d5f300c1458b188f2b07c40f982c482c7058c3ca4ead8d8e21a2751c0331fce36d46914e9f86ba0bba747c4e71de13a2610b82c49d0b1b8c1bf86c706621eea73dce890b99205e28f8e7b08ed15f63d4857d102e201c2738ea28d331b1c19d87ba8cf3126c34c86730cf239fe32e85cc9cfb15bc4178ffe9ce305c47334e6d890e3e6c2a087e09ccf071c6a581cc870b0e14140442b898613142a985550855396e3138fe89cab10ec20183be8b2f35f42cb4e4d85ee0bec5fa4e458c4e09c24dfc66508c9107620e8e1e91a33ff446849b5936a12344df4e378032004404f4197821e2c62051c197083e028a10ac7850f1e0854003826e9c5b05c46d5855d0399387e2f48620811314cc6c1802b0112108a70bc38f1eb1049e0938e158352071249cc10503ca3f4a31bc14b0c6e07f2256c0950a6615d41e88211095a24e4211814f1b0603447474d99851a3662709c5e70d71384609f81b288e305a42384dd58ac615944b6447183b211c225bc1d7096d16a62d48d3e9b9b37346ea4e098baa101403e8fcb077d381e4158a991e2502d60d0819d00c2011405a4dfd808e082e2f5820a9be3131c260815a8e131c4c3844de58b8e005c177815b0a220c8a278c1651ebd103e2ea81e9077e1edc3be41778a4a13c40bb840e8fb314ac3ec46398c720a026f1cfdb117b22f423b40a18a4e0cec36d406380c6093c0504dd998ce321411a8c549bab2f8c5f3824917dd2e8e5d182fb191137366e6823f047630ba6e6cc1b0486304a6dfc0691dfd03060c18d5d018116562b284950b2915062bf85650a8136f609f81528d7f130426286be9b6312ac1ea846108c61a3c02184249b571b44390476f85ce0c3401581ff04c511f6340847c88e30d046ea43cb891e11c43f0876f079536a62f38ef50c41368e009801106ba0a641408d9d8b820bba38dc4430e35359601785d10886358620283be9aa7147c7a94d3783b240921d5c37b034e147c69b8e370756357408e8d52903f07440b483411a8a024440f447386fe40e2238c1831aba11ca1e5c595079614d42384d5986fe06ee24781bd0fc206ea4d5c1af1355242628a89089a7b1b3476c49cb8a3e272a38dc03b1ac916ae218863c89d3159c2d58fe2837703a4247871b079614e429a84e503763acc83c447189d211c23b7c5390b2911c6074876f08e134ce24b8faa901b0b2c6b4471b891e16540de87e08e331a4c3478464884312ac23343f187e2108229fc14b1ccd11be24780e90a3a1fb41f687e108de060c40641b99aba201c38c871b0a7e06e22bec37f0f521ebc2be8807153213b67a384ec9a4b17ac22c4d1986aa0c9a67fc3bd18cd23767a588dd04192dfe57e811716fd02fe13e80be988714e473e4c419ef604ca0dec1831aba03a40de81bb09e239b24ccc51f13312de604c8c408c37186c5bc4c418a663dc40cf46b18a3e1ac261dc391042e3dec12f831f04ca0b0417485eb208d30e627f8328986f159c6ee4b798c2e173257ac22105812b7621980be943f130c78b43ab82c20cec1d549c9831209924d8c48f136127162b382e48e0b0d0c38249c38cc2381a4d7c661095611824d5c2e7205511f607d849d085e11f24ccc563209124262b184cc91f30cc46de48f5885e126c233488d91b21cc2441c3371e9d214e30f842088db13042c3842f093619e423647d38b0e379226ec48f01d2106e0c18d5d0a7e14ec20d43dd87ba13723e5c49700e235823b5c05104bd1d9611182c88a7b1edc3fb447381d214f427884728d630cdc70c446f8ed635743e687e11f3a11ba1f5c48f0aca16443f08d5d03060faa236cfc10f950fbe2e68d511b510fae21680c181d2106a046c08d00120fbc0608fc912b903061f5800910a6024c06083ef011a11b40a48fc90e46249c19a86b088db1d941f5800910a613d41fe80c107de05a4049808b09661984206815d08ca156c2198fbf0f020f9c2db8dd1028e0b9c1b68135131e0aaa1f5c00910a6024c27a80c107de02340b483eb031a11b41fe84b30cc210340ae8465085e10cc39d83db0b7e220c44686210c260cd42458cfe88db0344430885f0e750fae060808d00120fbc27a8853012614b403685791bbe2b7426e832b0d4e0fac3b2840d8af236fa1f5c3c707d611b429186d91aae10321f5c431085e))) (q (q (ReplayFast.packedGroup 6 0x12c41b783ab0a56163400b8029004a007c36f85631eca205c415887f0e463c4443b43ab8b1a0ff4422833b0a5e1b4470e81e110a20eac27a883a8a5f147c1e083c310fe3a341be8a2509721efa25bc3c1002e0f0c00f852f10a612d47bf436f8782005c1e1801f10e621142978853096a0cec211809b06de214425b85711c9112c626183c30a662ad47068e8d10e621fc3958ba310ee12c44324e8d90763a3443f44ed86fa13b20aec8611f62218c0ae8ba31c9321943938e4882bb1c9c0ae8e4990fe12c43958876896311dc418879b0782005c0148025003e40842b682e5214e1b7a0aec1090b0a0d2400b84c30052009400f8f69108a1494432887f0ae2057419d837d0dfa21dc72481b309621b7a5d1c3c1002e0f140128ba29f63218c433886110e6122c6f1887f1eaa1c8c43b49bf896603644df4f9d8aea2ea27cac37d13a53dfe04d84229c7312ac3328ef28963075c2584e2d8b1a07826a1c3a11c591c0e381879b1c712e8e2b884af08c22e8c231485387820f0c29784b510a52e8e33280da974314546a14ac7958e2e8417a82f917453dce17e8c229ee3069c4284f6990ca3f2441d489d8dd21b9c44e4f65953234a44394a1f8de2287a3bfc51b0efd0576257815c943f162c0d68a1e9bfb15bc5d44ac797422b1c17982f71911096e12d8dfc9e5b07543194e1d8b1605c4818451d8a3a38725a0cb3116820a345b14d8f8aee2b122e9c65f1b1d00fe2e98405007d381e14c835d2065360e2b38e071e212d3e0868a7c8ffb2d3c5988285168103e607c87fc89db14841d487a90f5a1ebc4038af1153213b40bf43d5885210941ea8d829e2f1cac4a14f15820a34e2115c22b19a13b6e2ad84609d6f1b3417483229ad30b446b44e638a62074c77c4e1980a6398a6dcc165039e2bb26b0cd611fd50d6e1be835a9b2304147b94d619b6a3f426afc32f0296386228bcf931e9501fe28b83c9090a0fb403f4ca1898e3d920d1c1a306cd325e2bc8f2c8ff31fe41634c0b808a3ada604c0ad1a41203e01a8d608f07076476d46718ce218f23abc09303c51c4e650823f192d0f8e02983e288db15d423646238b7618821ecc52b158a2b4c1ec880e84e73ed43e68d7081d7017c6af80eb0eae1e0a03ec04f1b7101ee139807b051e0a2403e828317c6305c82c8b1884e701ec03e871304e601ec144862318353016443815a8c4701ec147863f1e2a0a0c7ce427380f60a3c144807d050609cc202862317c630141028d71008e29f2602c25715492fde0ad8be182a6221e2968ac48c47188c03e807b0e270a245f1462380f60a2431f8f690e2509ce03d828f051201f41398be3040a2c621ffc23904d509ce03d807d04e600b401a828905062f8c5528f4b04ae1c4a139c07b051e0a2403e828304e617fc443427380f60a3c144807d050609cc1ff888684e7089c31185db00f6357c5f087f70ff61edc3a483bf0872089c03d828900fa2f8c5fc8273049e04247f78aa497c3089c2ed8614910f2f8c58c8bf9009a09347a5871398261b5461046238bb63f621ffc22704d601ec147828900fa2a941418be316322ddc0238f7084d717fc20285db1fb207a2103c04d050635c203dc26b180e2fdc60485db07fe01f45f0863f05063da4103825704b22a8c78b8c0b00f63c543118f94840f303c2ed83fd1ae2081c02880470bd62e3c5518c0b007e1ed43f987128c471fdc5c7804d110d09ae03e8be10c7e0a0c78b8f15009a3d2c60787630bd6188a01fc03f04d52fde03e8be111bb01541418d90910f1edc443471385f6301418681e917ed0ffe03e8be10c7e0a0c78b8f15009a35c4141807d17c218fc78b8f15009a3d2c60785d91efe2a8c1ff84590bd617dc6058c09110e36dc3fd8f950e25221e01a8405079a3584264843902b6008400543ff850601f45f0863f1e2e3c540268f7f15462e3c03d8c091b0e0ffc22d88dc80f700c4113828300fa2f8431f8f171e2a01347a58c0f0bb2221c6db87bd0ff61d2c7ca8c0702f201ec2028c0b1f3b17ac3b14f95844e093412c8bf718163e3e2ff8f81880a1852443c031050601f45f0863f1e2e3c540268f4b181e17641358405110e302a7bfc07d17c20a0c0238f2f18163d2c6078f6f04ae1c4a7b8c11f1ddd3dbe1418b75808e35c203ec293051a300a03dc07b00fa016c0848eef16e93da614185f50ec63d4e78b8f149e531fcc0f44c1f9896101462247138daa301a315c2831e523cac1398e610be2307c22c8055008e18ac1438b8f18122a8c08b8f53181e132c45987cd0e263d6635688b69ea717c47a3462b9e5609cc7308f290be20a0c3158f47165118ae79582731cc2307c0238a7d00aa2c841418f290be2116458084cb1ea622cc08e862a9ea73e9435385f108b201543e684e10e260ddc1ba84fd09fe4102730ce61162e0a145894e6185220a1c5f04c1f8506419c794462b8d222c8a311c6d5181509ce7958f290506300c58c828b17c63984139805520cd09ce141828b17c617c4389866b20f618ac60f86231842305c1458be3050617c422c8b910e2600dc0549067008e2a942ef85f108b22e447d28375044e0d24139878b0e7235d47f5826b17f210141288c1a9cc32c641458be30be20a0c7308f478e221ae479cc5c10cd5398614185f108b22e4479c906686330c647308d869e7330843e68055182e) (ReplayFast.packedGroup 6 0x5544e78a5682ab291c0aa829113ea0c0c50f8a0682ab291c0aa89230082292c2608303140e0d0c0ab41558082292c114823d148627941868a4905f6284c0aa8a06920b0ff42028407149a2414527405b80b6044403c49cf8e161aea121c6d514a1010617e82ff140e295c4eb8a510486287c4fa84c71b26273c526804113c9287e0258df080831afc52989d714a2101414b80408d7f1c4435f49d7898a36524e7c4c1098e01140ad41558982131c0228154935f26bc50944c38086130c26389a5815a26924d7c4c1098e05560c4815491ab100c21e88c70c3e23524d6c28305121164582489d939e40141438cb69137273c6694897912e0a4414a828718c1225e44a8b33050a2d2244ac28905262caa449c291052a28ea3fac2ff1db100063fa87f70fe61d3c72c800101951afe2f686be91231f745788e2091031ce4401404188860102435c6291fd6363413748678d9a365a431d02f16a11ff63fe886318ce0a1c62e486385220a2c65348599cc23aba3e5c6ab21ad0f3620283cc8afb0dfc2be440f806a103a3e4c0351c111bd629287ca83cf15ac3e440418082079a2b4c1b51c5901fe2b4807e8ce31bd433848558a5239f2429c5db1ca921362ee8d98909715945d048498512396a423cda31c0d028e12e80a280c7011c03148418d36384a3bdc6f90ef5056637f8158907f0a7c4eb47ed817a42d23e7ce4101391e56804809c84ef1e5413b42259dfe08923e4c5191eb91e7e291879e8f7f149c76747838af226ba3bdc6cd0f9d0f4e36983d28c230cc4308475d80a2054a392c0431ddd1c4e37c8d3c8bc73ed475d41e78bc63c0c0f347038bba348a1eec293052a2c4a11bc57507b908ae381822b1bb208c411b8c6c8e071c0c389823b04863262381cc5518a2092462b422b845208bc11546fd89fa30e2373c6311b891ae66798bdb05e6340a358cae9153a0bcc570465b96162c4417a8b08897b11a425e457f8a6602440cd453f85ee3dca297c171212513d607b82c889e3171c17744b78d0a3bc2242ca991a6511be0ad802b02ce1cea20dc6ab138906061a081690a5a1e0a04ec4b7013a1cbc439409d896e121404e886510ce13d443b86ad0a3e41a43f1879b20960da442c409d890a21dc04e81b510ce009400f84f110e6159c20d884502c20604083883b03be03a4247846f16f612ac4314181890a21dc2788873013a106c36087e515e21f7442281610a3e219c1e080170052009400f852f0906122c4318f5110aa0cf44d68181029201b410884250dbe183435586d88a5f121425b887709e221cc04e841b09ea14fc35386ab10d62b2c29788628a7f121425b84f110e6027420d884509ea14bc43185c70b6a14fc35c8aca8a7f005c0148025003e14fc36f452f90ee1b043f28af1108a159c3ae8855067e3d042b990030d61106e24284b710ee13c4439856710ce005c0148025003e3e7436f86ab0836401c0ec886309163ef473487e502921f741a08edd0932215220dc48510ee007c0128029002e1b7c3558873013a219c41d86c101d2123c3f0841b1b9113c639784b790c2121404e8877096e3a1443f44b7896e1c9c43944b7890a13d404e851f10c221dc7f187e1100e1f246f3887e890b12143968860890b1cac04e872310e621fc220c37f01830cc42d2409d818221742788851035a15fc22087d503ae02742948572813b219c5d184b7002e007c04e85c70b6a1adc2ce852f090a22cc44a889109123692242c865090a218a2bfc85109ea2bac278c87310a213c4060885d0af70eec3ea45738782005c014815321321382278c85109e213d6060885c89e316346f384f10e6215dc50f44f19bce21fc36380170052009400f88610dbe0cc420944bf89ea2242220c585078a130c2b9900a885b02546a343eb82421bca1b7c3bb189105762ae82bd03950306381887302ba03042b3842c818303040ae886706de20ec24783eb085b1cb443b43eb908a0fac72b436f9e5a2144305872910fd03060ae886701822ad41b7851f10c6122c394887f0d8e10b47ba84f110a110b62b2856710ca404c43b43eb8fc61e6c61b436f8e0621ca060c0c10e060dbc44b815d069200a41f5816503a20e3c1a0872d1f3a37921f5c70306de20fc0ae8867110203a43948fdd11350dbe0ae886710760dbc39488511d9a21fa1b7c8671076123c0ae836f1d2a152c3968ba910d6360c43b40c18e06219c0608533085a069c439851f0aca182c1f5900d108110b63818873088203042998017004a219c216815d0afe0f0401485b5003e147c83487e310a2162c0b29031097e27a42a581a50ef61b7c6a48ac4897f1ba4373887f0e4a21da220c15d03a22142060c4390e0605744338025003e12f425f81d11ee2041c4288017004a10e406e842d078220ec24480e901822bf45c487e10882218c3f68872897f10e438184bd10ce0f04012801f0f7e12fc0da81070cb620fc41e84871ae512fe3df870302ba219c3968729113a132421c857b0a3212fc1a484c310a2162c37e81a51cda21ca3dfc4390e0612f40ae886b0f7e1cb45d4854b13d221423dfc867004a007c0da81071076196e244865a8e071cbc0ae4485878212141e48d130d5621da297c3c11092211c426884b090a1aac1e48d1289eb1aac44944b184b23a0a1b7c38f02bb0574430836f10cd0eae355870286df)) (q (ReplayFast.packedGroup 6 0x11ee1e2847a9a3310144cd4cd1995e0b0a23cc3c3078a11e404e44a787860f1404e84a71d852f260588bc888f70f0c23d809c995f1a0404e8ffa994f2a0459c823916a93266010801301c52c465888b9e98df0c045fa4c6d8b921b3401582eb0d492c4e1028d71008e04c223dc4a708f5292e5898a4a98c30f7405883ac98b3331c639829319cd315e03d8c3083933a040e44a4b9496319a62ac2af0a5d3146025804d158d311e10b852e976b14b45da4c3982d22a0c10b9093064e050428843dd80f626bc1ee8c1c9793010c07149af80f630321eec28517e10eb61d683dd17e20a4459343ad97c60eb458c4897912e26ba5dac5771b4e145c6c74bb18aee138a5d7c29519492e8e5d18bb119720bec6584ba397462ed41798cb497470c0417a8bae97430bd45c4ccaf16960a546624b07960e0a1c1478bbe960f2c1c1448b0e913b2a0c0288dc29137227444d4b3d8a2e2b124d7c9af165b2cb414b8c58965b2cb41468b3c962740445894b2b966a0a1c6314b1398ba0a246434b1194920a245d347678dd2069c1c087671d8d2c2e7a2862096132c245858bb905ee331a585c2fd05e22eda584cc671f862e7a57ec0210026036a55ac01117912a76058800a950f0bd45194a598312295e022815294ab0a5452c4a53852a321a528c5f50ec5293e10b8b74949b0a345df4a4ba01e329a524cbb3175a0a4c5ce4a47823a04445bf46cf989631142008c468d071a0c36790c882bb1b440b8815d064d022e0ec808b033109065238241048e31b2523ccd1047a3212521c537156d28ae1a28fad0331285e37b8366935f225c6378cad05162d5a3c4c56b0dc60cec3638e3c8c9f176c4d787890c9d284e698908a940f04fc0ad4a0196820a3c14b8c5c93eb02cc00549d793ae27d466782f118e127d617f82f518c927965a682f516b1275e66a8c6705f2331a4e7c6af0e6d14960b8839d1dc1102e29287c115e23af420549af8bb600ec1df49a19342045408e8a8693432a940898b76933f306455581171645266e11c899a88cf15e4233499b805e4282203c07b164e30341458bf0814f01740f484070062029a152c5f1054a11624c8c289022221243d0c7a105ad24167c1815692070eec61448f78a523e0a402c00f1d691f2633280d908cd087610e83268f4f004474b46bd82d236fc194406980d20ca2210c72908421af437b89470e4e3d544ae4773867e3c2a39ec14b12b50e7e19f839e8d7b1bac210872912bd18a619b814b0d5e2f4a2fec685079625e22ebc5e90bce2b122d0c3371f19027e009809e8a0b1e043dc8d848a03052c47744c38a52124a228cdc912f910a62968492884f05c407b81cc88431bac37b8d0e88330b4445b4409898e3b2a1f0c6e906fa0ea43dd8e8f0f5d094e0e1812903c5090e2b18f3a845f176c31284430c9500f63148fe50bfa1e3c3d3866e806700cc515824304b600cc5158243008e291c2a984c10a8a29441178a4d07c227d42048a57007a240c12b8a072106132c52984690886268411a8252807b00cc5158409007a295a204c4c509821af21f0c0331456090c02382a31e96295c528820504ae1b54525422f806628ac2fb822f098200cc5158d850486106476985530a8a119c1528da684a70bec521830d1491090e0198a2b0486292c4f28a4704a617ac4eb825902aa295c10286ef0f023a0c01689f505060a945268a07022e294c221873d0f7a1d540664253806628ac4f28a4714a2092c12989f507c20a0c1528a530ba2102452684051aca110c6db88050ff6168430a4409806628ac2a984c10a8a3b4c2108d8487c3294412980331456279428084f71b4e2934213840508121afc8478a5707c2281a204ca4d13ea291c2a9854514a611a414a899a87c327940198a2b0486292c6d38a4d080a291c12584c1099600fc4cf87b5049a273a129ca4713ca092c0198a2b0486292c02682a3120a081450f820d1e96369c1268a070b9e295c5268a43007e17fc29e8614848700cc5158041140e090c4fa804d05463d2c1808a568487090c0198a2b09ee130428082531da63614255842884a7291c4f28117048629440198a2b0082281c0bc8247149a1f242218a5306021afc52b424393ca00cc515832b0082281c0bc84f70a0a067c52382470486094c12889f5006628ac2a985450dde1e041528a4d08d2294c22188f684a70cac12982f31491094e26284c70a06141468c82ee848700cc51585eb045f0134151820c82ab096410540418982131c204403d8486292a019c03307c2281a019ca130082292c0198191045e28041818a57007a1144528815503ee291c2eb823f008604ac54e87710fe63f845218253142d08be1818a57007a1144528803302aa010452581f70ee6284c0c88a47047e2a743bc87db0bae010c2618eb903e20ff41178a428ee7047c2ebc6bf055508be2eb822f0bfe1852228c3e1140e275c1818a5687c300cc02289ae8067291c4f2803302aa0a0c11e8a9d0ee61e4c1f08991149d0f864f2845107c22952228c9e508a229563498a5088a308f40198a9d0eee1d2402d8a010ef21f6c3b887f30bae264c52a82bd03d2290a1f0c15503ee241415584c107fa1014526845107c12a760aa82831a4617842eb8a5713ae2942482c4c11209240e26084c7031a240a207c405081d28961cb8366939f3ca452141558982) (ReplayFast.packedGroup 6 0x35434486810cea19ec1108347126618d44668fd509b60fbc4b585f3084912a619d85270d8e1b8c6eb869906f20dfc48882750d5a1efc55b88130cda1e6c161866705ca1c0410b81210ada18fc25489169e7723c44798f279d0a237a78bc33b130e3c5c48f4a79822a046c53c4afb82322bea78bc16121591f2e4ab87cb12a93b1657583709c2b15ac79349b3917222dc44f8789116523f630989b3067a23f26fbc07b155d26e621f8ec4936f3c5c0ac890e936726cc4dc89b7105b15ac35585191bed1e5e3cb82da879b00d41e647ef9a5a0782328c2a7027119360b58e1480bf017c41687ee8b4719342d186509e7304ac7b1429b81620a6c7914f33808e419206dc28301b53b6e2a58eda80f3017403c4ee38a963b8a0e6c1650399064e479807112d5061e0c981870a25106620c895e9e3b15d42eb4f119cea0732316c3290d9a32ba066c8210649032606480030199019e05b810700ce18b203cc02f00f135de457895705a224aa03fc95712aa256403f895a80cf019c0834d61880a35da116c22d1ac114f6200853d077d303e1419066932702a460780ca8a7b14f44c94417882e361a6bbc0350baa016c7b38992807700ec08d843d1aee0332762c0cd1af63fca6afc5ef1d89146e28d8d5e9e0b42ec4904f03922e24541e4891a9de325cc1e4896a801b00342af4edf938e251c1c089609b1322ac0748958981f36247f24b11852a2e421d5c6c70dc60eaa526cc0f18420a1c5944a49962229241428a4c9db301ec5cb4ed1809601144854ecf9ed6311a766c2951639294e1488a529d972dd46b8805103313b0e2d98f389d7714b42284eb583f20b345f145178a5a369c28b88868f3b1274217879d0fa52cce59982f916bd3ac60a08fa29d1b1dbc7464ea386ba2a0a6b3c1d102ca359a2d4c6e31a7e16a4353905110513a562968ebb15a539b62608eb486b30d641af83229aaf18343eb47e78d9a0ba43f344999aae126270bc52d02d210a456986cd0d3e0c8a623c38f067e311a5d4c38f1c2e04147c540b58a5a2ea405a421d8da60872733c16b0352399a6efc08703311d5e1a1852d0eae377a3b5c34307221daa716c121025a0b1412886949c570d745254e098bde3a52413cfb51ae214b441349c983162722277c4b30cc21a5223ac7a90f561eb40c1879b0fba407c23a84e509de23e23ebce091df11b6e3eb86da87eb10bc1fa8eb090ab302c42a4b2d845a3a8a1d0c6f71c5505761d0815c953b2cb444ac29511291c960908eee879b17541e645e39252178a37bc3c31c590e6e37b839a8dcf0a7454e411f823e1c92213c39d084d0a7e14f86e690a700d4429495b88a2256a3b7c52d1cd919e67cb876e82ef148c0bb42a9885e19e20b1c50b02c503ae50f82a8815702ac0754ebd8bda3d1a759c14b1dbd2d3e7998eb302222d3a74bc6d31d2d38263328e089d771a7c2144eb5816622823b2ccaf0eca1fe274ecd511ff6438a74bc50d0d9a3a72034ce7b0da601a20d8c1b108660fba47bc56f11ee06bc0b68e969cc339d4730441181ee07c42084eaf83b6428a74bc56f0a5213042c290e91f0a39f204bc3910e0a0d0c10b86cd085205440c4809704ca1a2482e44b78da212da74ac5f720b511fe0828681094a11fa1fbc14f1355083e10783f7119937660a88169073a37640b28151029e062c782822121253a3e3308e8d895602260448ef29d070ea419581a087eb161c36983f49cff3df47c982aa811310cc10883d10956053c0444e2d8b6a171c716448187860f142404e7d8e260e441e98e7b9aa2068c2e64103820623341074e7185ea30426a7cc1118420be45f145478c7a16ac2a38d4f15a51fe665787f88f9312cc3e44e6d82a208da734c49b0d2939860d683971cc119de3658676917f22fc2ca4e619da23b82702cd511cf5139e19787bb075213cc2738e049cb736f43b04e57829e40aa72acd5106cd209e6d3882683e307c40f982c08eff1b8c3bf4e49813a3dea3abc7571dd939061ab835d064538f60498eec9c5b32bc1e28f1d0139389e22480e08ec30e7473844cf8ec2133a710c1ad072e399a70ec1cf1db9384e12883a387460b221cdc39b035a0d9a342c44908aa157a33bc685013a19da706c4391f3138262ce869481e303c403549a98722024c3828343042e13f4541825f13523bb2703c2170686024c1324df1836a07740ac4435886a18f2228c72d12fe1ca44c086e30e5e1ab4228416782ce06826f2c28306e937667b58e810395372615b81329b8b10847ad439f82e20e7a61dc11718251dae10b8f411506024c1738c3b0ed63bb205fc0d1086606c407780be9b87195473f408f811e097a6dfcd7d0e353696336905c8903120404e49a980a226a26ccc4ab2149365e7fa87149b2703447134d8d820a0b1a6c1c36506c61fb42af4d738a62074c0b2819a841f15c43e94007800e083a39ec73d11c935962488faa968304dc021813488f711ec7bc813694032ee466a82fb198d0a2e5008cb716820a2c6434d3d99323e8a653cc0f17ea0a146104b5596aa2d4414987f496ab0bc417a8fae94670c0c6674a03940628cc17d8a3e940b28d450282fb14812d465978c65052a31f2311c5b30c450d160ec83451db92ce67d48fa696571ff44eb82f105ea2caa135ca8116722d445aa8ca704d534c65b982fb16bd038e007801901c5))))) (q (q (q (ReplayFast.packedGroup 6 0x226397872712c2244c37f807306ee0dc43568f13115614c4430885f0dfe0eac4ad856f105e01944ab856d05ca208c4148183100e1f747398e9b06f219b41fb827520ba199c514821701ce00ac49380ff066a256478684e51df901962b78531105e13042c284af1df219940c48089085234fc2dd86f90d3601940c3820f07f50eae29886e30a3215ac41683ab1c2a0cd430688231056249c40387c701323a6c3e5866d0fad11d67828910884b41b454143ed9c9a309c1818be487332a9460d824517c50c2660a8b1f022e2aa2176c6e9094508465538c3b1639074e31488f083933dac0e440f38732285a050c9731bae252a039c0a10e4e1cbc4b080730e5e1cac76281d301e6028439780e883a70284397815f8e56257a079c0a10e4e1cbc4b084af0e561cbc39380a100e6398c0af895f01e6040e472852710be12bc29486e30ae20dc41bb81ad0cca0cdc3568f3d156e0de4336869504ea417478e8e7f058e181c7408e9d1aa20bb41b340f38dc61b1c4ad85190d5615ac70a83ab105620a430687c70fba13344d183c70656109447e860d078e10944aa8e8b124d01ce05087270e5e1cac03989610206257c0798eaf0d8e0dc41bb895711561ab42b682e5104620a40c188070fba3a6c739866d06f2199c82e80e7042e249c19a879f1e1a1b644aa84e50c1a127c77e8958820725844af80e98d8e23940e9895680e70284393872f12c21cac3978727014215c40af80e90a623f2477c821112be12bc1b8837710be22ac33286ad1d1a040c0c5809712aa249c19a861300e62ba46d48ae48207217c3b784c10a6215c42c28d3f09263a54811869b02060e4435e421181d203ce298895f12b620b40c9832b02921d7a074c96111ca12bc074895f12b60ab407981dc82bf12bc3e7868708f103ce363852706ee244c06c83370d5a41dc3df81610266052440880e7188616a2074c77f12bd0286393872f0e5603a405080f302b2057c762892082bf1cac397872701d2028407985311df2057c25a8ec502b2245c48a856d0a4606f637186c71bea23e20afc531055a167c2a5815f1c660de4108415f82b2246c0c981491c1503ce2988ef9130e25c40798483096a12ec252896912f20fb40af8ec5123d057e45b837f037a42dc3d4815f1d0503ce4c380f30a62167c2b082ad12fe35cc0a48ee481e7261c1b880ef81e60dda050c0e90e4e1cbc395830901de21e443e88f308ea25cc2b684c3096a12ec34686910d2625ac45c8071155e2ac455686450c82183c33788090fe21aa436286e5104a0282261c30902b2248415689810d56130c71888b889871aec0ed447582b211d449040ef8e561cbc39380e9061203bc3ea837081df1b8c0ac88df07de0cec15685290ade12d425d868d122a228c0778dd709b61a644db891120be243223fc159095e0ab41f784759df213fc576837087df237c3c4891a8613261c4788f1704430cec6eb87d512a108466e5873512d9076e6248c21023a2aca0e9c6ad0f7e15b479f40ef859e366a074c7270e5e1cac2ce859b0b3203bc0ed81d301d1064e28c86ab02f715ac26740e986e20ddc0bd88b91242261c19880e9075e0b4449980971dda1c144c081490d863cd2074c3310d5a1eac3d6879b0fba1c0436c863f0c1a1a54336868112f603a423a417b81e6040419886e30d8e1eec1bf86ad105a246c04b890d05a20ebc3d487ab0f5a201c3cd87dd1d361c0474386d882033a1445140f3923e0dfc19883a90f5211cc3a181b881df05ec079872b0e5e1c9c2ce859b0b3203bc1bb81d70b0a0dc40d681a5117221ec43f86f30726064c16881011265064e356833b0a4e0ebc36d87ab0f5a13cc3cd87dd15e2389407287010db205243e281930c7e183424984c104221a5437c80b8834b166c39585990a4e0cec39783710f121b8c34c83790b3a06b40b881a504420b441848f910ae61bcc36381d701fa0f5c35380a1156e204c336879b20ba1c0410b863f068e1a543f38d9487af13042c288f71f0a405c4508e091cf90c26371892d0d5a085c6d28ab684431674397872b06e21c9c0d286e30d320de4363833b0a4e075c41c89b310763d643df8ab7102619b43cd905d05ca1c0410b856d0c7e0d1c6bb86950fce365447b41a58d8e0cec29386ad0db505ee079833b0e561cbc393859b0b3203bc1bb81d710ea261c45b88770d8e375c4a881ad02e21bcc1c98069083224c4080c27501fa04040d2406990ee21d419d85270b0a0ebc36d87ad0d4e1abc578871312fe130c2608f85202e052403483d702f601c44b440f381de1cac39381d711e623c41ce847f11d61b1c44f884510861cbc2cd837706e206b413a86f301ce03f408080f305a223840d2c21720ba1a2433d826504c619e41f740f386621ab41d786db0f521eb423a84e503061f743368efd0db2355c47440ef8b32166c2ce87270e5e1cac2c281dd06ee3cec293833b1e2e12a443d892110fe426c0b089530d5a388c34b8379130209d411080e7024203cc07d80ef034a0c24499821720ba1a1c344867b1cfe0aac1328679119a0fbe1008e54861321fc43d84db12d606dc0a485a10eb6190c3d1881d218e0c220dbc4c10b0a34fc24987d9042241ec37c88cd1ead06960b083af1c4a1ea40a48d5d092606dc37c82e9034a0d9a110c27510fe21ec0998667137641bc06c80cf0546) (q (ReplayFast.packedGroup 6 0x201c3ee832721261b0c366802903ce1b8c38a86ad0cda1b5c161860d04f20804785423f91c214847f187e50fba08fc49940b5877602d21ecc8b707b222e224cc8a90a5222e21ecc8b51106227a0f3cf5512a502d603080b506d214c205ac72f0e5202d4267853706d213cc1c581710a8627a477f8f6b0396156c0f3849d1d02149c1ec88b51306253c4c289770d8e0cd43568787093215b44b38db112dd0f6626684db130e0cd41ec44cd899a22da279c3690a6e1ca42a3806f067a13cc2b4891d129e418c4c244f3930e13cc4a845698ace130c7aa89108a8f22a445188b7116a263445c45378e5202d447888f311de083e19a8f4e82bb24c44928933131a243205ac0b506d2018429840b58e5e05a41b484cf041e05741c5854313d23bfc7b581cb016a424c22882bd1752127440f83990a6e27344c28335105914de45b896912f21abc24c43998732253a107c389041d146619a8f3c841f14643948537123e260c45b820f130d14de2678537123a248429cc6c7066a354a29bcf55130a0e0419a8902899b0cd4266451986d2253c3948399866a0e62272c51913a5133e397872d09ca3cb41a084cf0e5213c44c1898511de202c48e44f19eaa13c2267c369129e0da44a8834111c61ca426744e58e5e139429b833f125d14de19f84e506d224947aa872d126114c649289311eaa24ba272c72d09c914a644f9063114513ce48f8ec702c21da2272c72f09c913c6080898689cb13941b4832b130622d44a7834111de1ab42938729130a1b1c416880b1e1a1e1c228891d103215b46aa896f1e2a25dc70189671c72156c1de8ebe89cb0da419583410e5213944a88987116e23c43638df3123e0ef41ecc17111e21b1c20984510a3e0e242a181e712f2123c7ed87e50fba224478689690d4e0f62272c34106d2136e7aa88e3099f220c4a944cd91723d6471d439992a23d3c4a9423d873208f454f824b17dd08fe36387be847b0e6411f823d1559130e29081610e663dda257cf9d095e3a3225dcbe505e62f9a04fc01b013d12d617f8b8c895f4274565400f801e006c237447d945613c483f420184021732138c6271ac609c21efc3df0bf10e3e09281e481d307541c78f5f01d23d821ebc47d07ad12a6143899288531e542144411852a1042251c24b1ac108be14a822e893f11746af449d8b961bda237c46f02a507c60f88764890307c43fc447f8b62151a0d8c0230361116e0418e5e8233046446a4277890209da214c76f1d1d10661a18c3883471bec0d14411935a2252205c5c718d90fee221864e814f08e405343ef820a027474043d78cc215e469c849b192e380472543ab88161f9219cc5150a4223b2172ce2912250b4e24888ce84eb10bc24e88db1eda364a081c37f0205088645b891f041f0e04363860b037620042b2897901ce34e44b841eb8cca03642598ee283cf1a045d440e5874a03920dbc0e70cda434449141a588b601f20afc0091225040e3d4857d1aba201c29c85370b0104064789063123d03fe08288b081fb2efc66d84cb19c503be2b3860881d3152c27f841081cb15a40ac4009836a002204bc64716e50226357895a80e71b8c374895080db23cc85d88e280d30cc41bf90d31d59018e12b8063064901960b4834303390186397807300da0224395872701fe0d24032887d130e0184034892102b23c4c095812511e60cec293816101ca1d6c57886430f361eb440e83a906f20ddc14182750cce1ab447c906f0d0e1c0436c86c90d8a0d1c07440699e0e018604487270e5601944c3887b10fe03fc39780731172018449081591be216742cc819103121ab41988e2306f2385c4d586bb1a06335408d811516ca2e1c02189a480c30224032872b01fe1cbc039837715d61c9c3958987066206b443d887f00da23cc31b89810a5215bc41787d507261bcc0b890751d721674030815e80cb1cac044872f00e61b1c03284bb00d2025c07e837701de0ab42548f2681df0fbc07784a902b103f67898093012a3f247578102812f3c1c032406980ca03fc393872b01121cbc41a891f1e263c5c47840658d8e03fc393872b01121cbc0398065012e21d443b88b711e20cec2938f17035a08842cd859907261bcc0b8837700d21064498827501fa085c82e866d020225fc41783d70a4a1a9c1738ab70dc20d9a080c5270d8e3acc3578a42812f019407f80970faa0404397872b06ee01cc07f80970de601843ea85990b3616740b88393035a019441785731f2241d40af8eb882031cbc395837701120694077c8ed066220b204bc06501121cbc6f8872b00e607741f7847f055a12d442a406581fe1cac044872f00ca2bac077406581fe1cac044872f00e62bac1bb8101012e372c0f3856f1bfa07ac4278065036d07ae0ac819103120e4470b41e79c46246a04bcaeb0dc61cac1bf884f10a20cc4416891b00ca025c48b890d0ada0b4481f8dda836f1cd448b415f9a76085c07e8e8107ae06dc17384d915060ca42868fa0812f15bc1c8872b012e085c156868d20b9040e4868f0312360ce40f340ff8e561cbc1b840e98ba207ac82d8f3319710226397815f0e5e1bfc04488610e4e258407f88e501d21dfc081895a81ff1cbc39389610dc61b1c04486ff1cc6255c2b683710d5a0b4c77b82e481131cbc489808911ca0584293872712c21b1c039806d1bc1) (ReplayFast.packedGroup 6 0x1be04587290e5a019403780b5067e01cc0708383042603ba071cb11160101be03980b5067e0384077806f024a02d419f807300ca047c4a140b5877201cc0708065128603bc0718d711f4a178c02684fd09fe0eec05a40e380e60384077893100de01944a183bb07063bfc0328dcd03be0574349868f1f72038c64c8c6107ba00ac1ae819316810386037838300e60d040ec84711dfe03840c08d37068a114483f8ab510ee25a4173846f20a63b444b840e180de01cc0b68451130e0384498416d80ca250c1a081d91d960e0c77f816907ee371c0b981e707b903be22881570d76074a037c7290e5a01ba070c335137901be03780e1077601cc478833f00ca250c1c1876d1e82047c114845081c30eec039833f00ca250c1c18e0f12d21c1410b8a83023e1444857835d1b4e3494847868d00f61b3a037c073116e261c0328943126207e416680e111e201bc19980ef19fe2dd41de8ad081df01cc498898701c223c419988b700de01944a187d5123e130c3b6856108a209cc75a40e180ca01cc4a188b712620b340fc834101c2019419a86c7082633fc413845081c301944a1893103f23b2c19a8be6816b39047a940738e52019405a807302da2512039c72901de1bfc039808b80ca0dd2039c0e108e207641a080b508a21bfc03283830d761aac0458073096605ec69b834513b23ac483f417b92663b2c835408b81c2076437f80b508a20e0c35586bb06823bfc0b4851500ca05ec0a4808b1dba26ac2888d711c8233640f3c68703a20b1a070c7290dfe03840f380ef816a03bc22841e780ca0e1c1ba40e180ca03840f387291289079e05a816d88a234a43f1879b0835038605a84510e520384077cd290fc635043cd841b03cd03860708729016a114437f86bb0d561cdc0a487b91a521f8c6a089090f361f8428a89c501de22e4490896b1de2137424b897b09360dba070c3410e5202d422886ff1a521f8c3cd86bb0d56271445c8933066a0b3466a40b580ca1ca407080b4824b060419f83831e822a0c3b98fed0ae60ba430e8619024a1202070c6ff00ca0dd42bd838300ca038419f820502da1bfc109cf410451083e3488650840b0eec070833f023f0e0c08f821282db0eec1c180e1067e05a42968d3700ca0674774816d0a2e293c2ba831f06ba18aa0b6c11f02030eb408083dc823f1a3c78540e187720eec1c18065040a1ca437f838301c2047c032816d02ba08fc0ef83dd1b9a0d745e48693063e0abc09b416d8d1e373411f411f81c20e0c03281d91d9605cc1ee81691b8e14b477483f71dfe1a44343816d023e0b1a102c5e31ae23e94102907f1b463d4a0efc383075a2164348835d026a064e157831e82e705a477f84a704fa1cea0b6c1d1026905761c184c102da13e427e84ff20fe0d6472082e306c205720b6c57509660e0c77f8573032605cc0b68d93027204d441781d0832715cc2ba84b307063bfc2608eb709263b440a98dbd02820c8c28486d31c0a370c78e83dd03261a52070c3bb0e52077c19080e083bf1bfc2c681df047e0f64107833d059a304a190c3bb0dfe0c82070c0650a5a178c07086ff1dd205a40ce838300ca18ac1d6835d0c621a446f4831f0cd642ac7f8432187063bfc03281690a5a3b2c7ce8eb706423a347c38aca86430e0c0b48eb71dd2067477f80651d8238dc3698ea51b860eb2171c3bb1c820f72107c20f11e508a66d38425113a1382110cda71679084e75183dc83270d746f7415d9b662162080c0b11d4902d66f5894480e725ac425897280cb0404032872f0e5a260a032c2130e520da403281010e5e26143978221123a253c1c080b480cb0194080872f11dd0196114807300ca0d140a4819302b908a639481010e5e26120aecebb1a6d04060ae80650e5a0da411489510e52261c796872d020108a61b4872909b60576032807301d3076404983450b4e34da039c0730e5e01943968873130624bc1108729066a1ab44c28f0d1022201c1b4894f105a3b9c22880e9123901ce039836900ca3cb4396872902ba13c44a8415d80e60da439484da80e71cbc1b480651e5a1cb4394847102ba0e641148987123e0e0403942298ace14e44b58ddd0d5a0c82110c0650a4e148c477847112cd08066518cd5045208cc11a8c8915d2096c683407380e6088449882011249088628f83350a32274c309896884273cb403241fd8aea221a0f3c1fd11e503360098029028203320e8c0fb1c9105f629687811f26419444340658e5a019205ac3371e7901963978065130601941b4895103a202d40be838b188e0eec7b541d180ca260c1c684211b5602d4032839f116e19b42fe891e82fb08844c3406580c201920b3c08702cd01960f38729016a133c1718873116a21bc4c286c70d5a0e2c1b4894f00ca23bc29383370f7e1e1c7a188110a6a15b4336818312de39743328f151b32039c4bb817d12cd01961c5817103a2359c1098f6b0a5a0194228814903250b8e39481e706d20b8c0e884da85c70da40f3838b1d9e02d2100d04d186d019677f847d00c9079e394828303ce24744368871130a1b8c36386ad06d2253c1c081a710163b9c477883110661e943cd87dd06a20d4c4f588ff0e020b8c313856d08a218fc4b784af12ce148c36b85d10c1e16b20f3c3890e520da426d81690a3e02d42678eff043a1b043f087e5042e))) (q (q (ReplayFast.packedGroup 6 0xa0c1bb436d85060db2067c0cf02b1035606a8158897719a40ac40d981b2056225bcea5143e2ad42ba80b2896b3ca43da410180ca04040ac44af81ae0f121c0c38118b6318c17a8c5c894f0bd45fa4193834e064a156c3bb07b90a5e14b82ac830720147dd4017802e060a0b9c01702e509d600b82748393005c0e444a5802e1e72250c0171e21127600b8e8c8937005c3b54493802e3a5a0f8c01703e106c600b81b08903005c73d43f5802e0fd223ec0171bb111e600b8e9c88e7005c6c94471802e370a22dc01708b511be00b852488db005c7704467802e219a228c01708dd10ce00b85d2884b005c329441b802e3de2093c017024d104600b8e7482c7005c0b142a9802e0aa21fcc0170c350fde00b8c4087df005c23643d9802e27421ebc01720290f5600b88208797005c37643c5802e35321e1c0171ba10f0600b87b2877b005c40a4375802e19620ecc0170b9900ae00b802a81d303a40ec434199b2292c17a8bc283b31cbc0ec806f125d0766396806506ea01bc1a0847102d21cbc396822703b201940ac83831d963adc4c1896703f2184c19a86ad190a3654644405382a6055c0298d8e8117022c1de82fd18dd0ef661a830317cd0ede1db853f09750ede5c98b9505e22e32045c08b17350eae1cf8a3714e20be4530439f873e2a1c51f439f85e20bfc534439987760e1e0328386871b0e345b282f916b50e3617882ff16c10e2e52d87c314110e1e42c815886df2ce458487fd05e20bcc1b7400d881200321c0c38119720bc465a438185fe0be4658436f973a0a1c581436b91360d4c144828f13c90da61ab807a86c33b34609435985f630d21a8c35106a60bcc2088bac86a72ebc59f4351960e0a2414782f316990d161a2889a8667226c19f82f306650c86190835119ce0bec685435186420c041798cf8868b0cfc17a8ce316e60a1c662433f999a2d7c1438cb2867b0abc0984333960e2eca190cbdd178e0bd45e742ed86023362174c2ff06062f3a171ca2d147a0a2451842cd945e224c4f7429785220a5c67182f919990ab61568b3305f20a4c5a642ad96e60a4c5ac422593ae2d5462c8a5316ca0be4598422398f2323417a8c82840b2cac59c41f599220a5459b41dd99522d0a0decc9b19b6103c66f40278cc60562011c0270046217a04ec5670a3e06f2013c09d004e37146f5887a813b027443a40df9a522bcc28d409d813a009c42780df0e4621ea06fc33103e607d485d885b0de206b41b383790b4902760138723088221ea04bc1690651009e030886e8047005c2e280270772005401185b70b920ed4112402989b2118a012c36b02b1007e00b81f31e41007600e80810332003e00b8019001d005e012870b003e00942bb83c1002e00a45f08bb0804b21dc04b88730a3e009442e86ad09d1009604e9081004a1cc404bc4a7004a007c04e83c5078637f425282ad212a04140ee402580de0184439401f840a025c1118865003e009404e8681078a1284166873110e6037c28f8479090616443f1879b21860b8c42590cb11150b8e865888881bf007c2b185671131025e00f8a76804b21cc16684a7013a0f142508223004a11447488864804b01940ac85c70b6a007c35b80170b86009441e84bf0446037c335888f0186025a166c877003f081416680170052009400f887f0dbe21cc28f8d290fca01bc3ee81b710c1081604e84a504090b363758dc101390a86221896c84fb29245e182fb19b109ce032815907760eb211fcc6518e20bec5cf4223813a126c102c68108f1074e1508df882ef10c41d9846080e3148403884971a661f943ee87c115e205dc78641b98a3e2b520dbc6c71b9d064e1c082ed1d2505660c981b7126e0564487837f06f606e44a2415982b234ac0ac81b7126e064c49a837d128a03dc33f8d428373379c49a4193832606de397806f1281064e0c980611281064e49b8193018225120c9c1930dfe0dda0acc061128208140ac806f126e078c0e9893f0ac612dc7e28945102e24d20acc0611282088c0ac80611282229c11f893b092a147c7cd87eb0f621f8439189451bc624d4139890f06fe11cc0dc90db036d09ce6c8820482b301841d2820512861cc413981590aba243a11fc23f074a0ddc1eb820484e719f4398423f80c2088c4a042299d520f52102c06112820814111c06f126d08164538941127a123c7ed87e1100e37144a2820508ee24d2102c93d1b8a25144538941040a243c2478fdb0fca1f743ea86c7066221a40e9893e842710848544205879635640dd866d128a0dec865893483cf07940e541df80e234cc24b83aa83a725040378941126e07940e9885706ee0fdc37980ef07dd074e49a90bb1eaa25140c9c7231285060e13e8e6083031ea43d7818315323f7a0bdc5770d6a175c1ed85f882e707cc79b416d8faa0bba0aec0d10866119a092c6d30b760c9c19283552119038629684c102d21b4c2df85bd0b5e03bc2bb80e106820d0c0be81251ca2144c1fc870b09be221c0a78d35005610cc2df85bd0aee1304383870d0166157c46680bb05560db2092c70b0aee03841a1817d09be0edc0c6870d0bf6088c5078a1113be289c7fb85e11659038611186d302d20c9c2dd832506aa4234070411f91021c5a077c15101c31c2c26f40b5924a24cc85d8926811712d45ca406f8e5a01ba039c2f917cd) (ReplayFast.packedGroup 6 0xbc450c444199822d142218cba882314b44438d3515a5102e59782f51669092655f824915750fb60c481e487b305c41c98328879f06340c58138807710042ea803a822725b4459849509122752087c115021e2a02085c11302150e8e5bf811d15f50dee1bd88ba847f08fc1d18bb705f22f021d1c2f7146505b61858f6b02d90e5e1f6900117350dfe4868009124d0dee00488c4848b2aec54b830315d109061208219048a319a1bac409075501ce61a807318450cfe350908c85fb42e41a342d380c22912163c30d06160b0a013c687004d0af615e8ba5191a0c0464142bd857a2f6c17f8bcc857b0bf41818d02833713e4285819a81bf037c16342758da20ca210cc24b048105ee0bd8c8d18f20bec5d2417b82f633cc17b8bda83f30af431641ef8d0236320ebc06506e1043660c8b23021a2dea0d3c47d09bd05ee17c830317890586468849505a5009e0328027099e12fc01180610e62040c1b8415d92b2002448c410387824322040ca8f157100260048081213607e2040c00906920e941b8816100121c8c0d381ef0432020413a856321762602040c57702fa03bc070852d004e0584004837b074a008c13a8565020612b406c85290afa12cc0ae817b1c3e156421884ef03b21c2c0eb8081081508660f78027034e05840da83a5004601841a180931c0e3fb430f81ff05320a8c10c8275067e053c3ab433f9b0a23ec6ea427582c2235c004421987ee07443458e8883770c0476c41a78e46086445c83a500120d241b6802702c20dec0dd897b0d02058400481a706f60cc428f83cf117e18347348972843342ec00441f980121d6439180090692343a0f7c009069208620b0cdc50012018485d898481bf0c4c1624069a1961b440f78a168013039406f8009036a0e940118061066201a449783431c9e0e4424d898503c60dfc614406981be379c06f839101ca0184004898506fe388c034898312fa00942b981f9059631a2072c0df01ca0cfc1ba802504ea00242208933101a1ebc54c816086eb11044c3433f9bce037a13ac0091c9e039406f800900460cc42208987004a05843f587b1207a126c45c41618a3e0e940118d291fb6164c4c0856501c21dec4b98375093a25ac2458d3312f609d445c40e581be379c1d286ff00c21cc206fc397074611044a94009867e0024072816101be0f620b0c0e511da0cbc4738de71301039603088ef12fa0cbc28d8af10f5a0ea41bf816080130cfc072837f001205860308de71309039619f800901ca018400488ee81cb388c03089830e461522004c0e500120f6419788e71201002601283d9065e239c0b083a500c2002439188b90dea40f44b587af09c22a64822897287b31104479872301ca23c21d9c3b30bde130a19fc397138e0cfa1d1c061129d0cfe030894f067e238a1cbc7231a1d0cfe2908161065e3cc2127c14f0055087e04983d884330e941b6420980c21d820f7c1691339075e6e482aa83ab17442ff82390c29042e5238b7f02162d4a0e0c41101e200aa0d5c55b084d02fe5c48ce3051e2d62041cca5067e0a3c5a6406b80d607ac213406b896601ac33080f7041207bc0ae84110106073c395872d1c420db2041c4b301ee08240f78083038a136c2668eda80d702fc03584b301ee08240f782b10356104415d84a1077a152c2ad821909b6133423041ab81a206ac56e40bf896607bc07b8209017e00840d5846e817f01ac33a80bf01ee0a041ce82c0817f12cc07b820903de06b41cb80bf094101ae07b81ef096608240e0808303aa01aa041c4b3026a0344041406b896607bc07b8209038201ac10f80d103ae020a10fc4b301ee01ac09a81d783ae1cc2104c04d008e04ca0e0c4cd041217ac34a40838c9a11ea035c4b301ee0e8c035867f0d2a384c288406b81ae034422f844f0d0e07bc2f886550782133420880f70a2a070438e80f7096607bc231801b010601ac76b847a838303dc25981ef0b16093c09b81c10e3a118c2af821f098a11c228ace7909410e8e07b84b30266011c28a867f07461a5412784cd8be2082426644b792ba25544ac853b12c1118e2c58ca103de00ac239805508c512962ea853c885f2abc6188b2704b209346258c1f13362ffa081c06112de255c4b9892b0206386a206c1351e1e04ca13ac023085e151c2bc8661081a0db413a80d70de2131c2524283850612da0b9c2831d8505660b9815884430a0c110457d8f920562032c06502b1069614181a483d707ac0ac457b8506389a22cc28308b115ce1418bb48ae30a0c75240f5850603d22b7c2831a7915b61418b128ad70a0c4fa456985063eca2b3c2831a4915861418a508abb0a0c7914547938205622a1c28315f914fe1418a128a730a0c392453785064222219c43302b114d614189288a630a0c3774529937e0562293c2831d7901f6141807c8a4b0a0c7da452385061d8a1c2c2830709146614186388a2f0a0c7a5427784ee05621ebc3d702b114561418f2e8a230a0c7fc44f385063bba278c2831f4913a61418f4c89c30a0c75344dd85062b8a005c2830015136e1418d6e89b30a0c6b541ff83fe0562106c28304190a8e1518158853b0a740ac42998532056213cc27902b109ee13d815881a7034c0ac420985060822267c65702b11336332815889870a0c335428185060a02155c2ab02b112fe32f815886ef)) (q (ReplayFast.packedGroup 6 0x125424888ac823305cc08c838682e701946078047041e18aa08cc2a70e5a009c6f28f2b01d213741dc811906ba0a7c5634119854e00a206bc5ed1f0e1a746d98172805301941dd885901ae03a401483b90776019450a8ca70116012c0a9814100e60bd400340d780520ab41dc83bb00ca0e64795854308be117404585711f46221c3d3402980ca1cb46f282ad07721a441dd83b50bda3e2435f86bb1dea046411b828506ce156c0d780d7056a00a41b742b58aa215a41db40d780ca03a442c83b701ae054a156c2ad00c90a461e88acb0f0637fc359843103b10926379838f0fa9086610c824880d30e54034401783e6005a066c021019905be1dc8c1281e305bc078428580460f2a141c897055508de29380268453161c1fa41f1804611420cbc39103e100560088015002608a208ac27908cd04464ba848d12c9043e5948c4902363082086c10d021e2be408d8b76821f04540cb410b934230645bd8111155501660858059046e043c5444271811a237a0d2cdd7130100160858005021e0694544410b82160e8a137c43303b2187434a426d89761192129ca91050e29ea11bc1a5148e0162102ccf515be33bc6668cf709462e02075c20501d60cac2b085250a2e13a4385906d0d7641ec1bb8de504a6149c11b838320fd094e1bb832b00220ccc1c28a82840b081412985f50c7e03ac274856106a21cb4836425381d6145c008884706561494541835707120db2075c0eb040908ee0f487850fb617fc2ea8f80837b2b5c66d8c9b19be06f40618d1884632eec5d583ff177908be1ff89f28447276c4ee855e83eb1edc1e640eb877208141dd856101d607d2102c70b06ed07d61b08c3083bb27e452a8a6c838b34242518b8481d71c44075904f0d3601841dd873111b20dca0d2ca4714f1046638885270aea1aea075c7110a4a089c28b802d11ba1584827817306ee10e4343869107721c646168c2b1866129461740d1851207d40ee8b4707fe29fa02fc1ad06d9016e12b8f6e807311c42b5400f85063caa003c00306562b1c003800f00b600e40958be480b7034402d800f000e000c030832b158e0e7c1028b5100be0d5c18f8be5055e1fbc52c405f907e017c1b9405b8656000c007805b158d017e26c870880b706245f2400f8656000c00782231572001c6408ac7073e275c123811d01d60464628805b18fa2f0c37380d106ee0db4378835706c6069463a8c77074e017c42940d180060eec5f2405b80b6034426e405b848e10e422e8c770bbe00d420183bf0f7a1d2c02d8b7d0a722f9209dc26d0dcd046619582231572275c08e8247040a2d4409982af016e0adc629853718fe017430083570fe631d43c883a705b503ae1958003001e088c55c89d7023a091c0038c81158e0e7c01c838d040a2d4441f80eb023231dc7a484d50e1a0eca08cc43d0232099c46340eb907e00bc08e84390cc20ddc6f283a506ca112c63b85df08060efc02fcdb70f2d00e62b88f2b156a1e9c0588acb03fa127c5e1400f80060cac1cf8ac7000e003c3488b50801f008c01c812d001e017c37384dd1786034607480ea80bf034422a844908ae11cc5e1813f0abe0d9428c40398ae23cac55a87a708a607f2003c32b00720e3414e838113ae2b1c0018c81004e31f42ec806500c2001c1968247157204ec16c810900bd04ee31387910f2635f43ef88490c9638345be400786560a741c089d71902009c63e85d9158e001c629802718fa04ec3ff873f1afa1e6442482d516fa0e9c15c8c74800f009c63e862702761ffc3f98d7d000e09ba09dc02718fa0194697813b0dfe04241b882d70692165c3c8413b804e31f4313806500c2192c21c8c0916fa264409d418f8bb210fc7f980af93c61ffa01cc003190200e436a8c7a80bf0fb45f240398656000c0138c7d00720e04054862704de32042ec8ac70f161e3c6ba873f0c961d4c02f40398006009c63e8065190201841958ac713ae00e463f86d518f60cc4057873f0f320b64084811702772f941f68ab8815f189464085d9158e192c117805f887210fc63b8e19044500e619589d7000600e411882b118a500e615b8b7d056a0ac463a8c53074e017a001c32b00060e340e980270fea0bc417f8ac7199e00e42ee806504763f3c3bb8d79015e063c09d8d9f1705063e0308117184e0fb4570413b8bba08ec7e787771af200e4032806102760e9c0648c2719da10fc1298cf2815f177411d8fcf0eee35e401c81090192367c613843f170604a4679400383a6009c3fa806505e20bfc030832b158e0a7462889d7070208ec001827106e20d240578109031e2e0c0908c26831f1e840c740af98123484057828517061e9c0b28991038a0624570427185fe0bc40e980270fea0cac4eb829d070208ec0018d8b0bba1ffc4018d7d1ada21247e88b831f322b82001c1d3004e1fd4195829d0702189c4eb823b0bba019421c800306e21bfc231884c80070cac21c80270fea0a741c0862713ae08ec2ee83490c9609c440180031ada1c0a142c1e3184d074e17882ff06560e7c1488c5113ae0a4c1428cf9196a074c136c83f04da0d946d944718aee15ba148c2f105fe0cac1488cce8817102c17f82f114d5102e52082f514690e361c6840a88df29cc17c8a3885230a441c644638ffe200c6be8d6d1a46000c137446184f20b0a227ca0f1436) (ReplayFast.packedGroup 6 0x35e439f807702f22a5c5e98bb9005e045c3a980c7179610e421f8417179905e6013832105322e8c15182750152096c196817905ea2a54017828682f31ac40178117018e10e421f84430d72105c5eb407785322e8c15182750152009c190825b0e3600dc174832d06020bcc5708cf1048e045c0bc878100ee094402e8c9e85d30a8c13a8037004e0c8414c8ba30152096c17486b119aa33f408b80c7087210fc20b86b885d300dc054825b05f6331c56d8287822e0312106c16f00ea0a1c1bb8567041a148c075870d00220aa442382bd864209d414a832d140105be03a806507721cb40eb868f02de0d740f885670a460aa6075889b01a20ba20f8c72d03ae0d7401441af85da29220b7c68f0e5a075c1da83b9077601940b78d9501d606bc01480b1076e012c2b881f1027a3ada0d7c06501d609ca0b7c68f07720eec0328075035e159c291832104ea0a54196816e84eb09d432d41af877206ba06dc40b06e501d62f585e50bce0e1403a80650e5a0ed40eb802906ba2b1c112907f0dce31440588f1d01b603a40ab424983c201ce039820f17ea0bc4205800680eb092403a82a906620e142f485e70bca17ac2d985b10046018430686930d120fe415e83830e462ec41a986af1d5633541998811103600944038a991a52261423b894e86a70024030896512fa246c1c084971b7222ca124c07505520cc400483850bd2179c2f285eb0b6616c401180610c1a0524124873107f21c3c4438317070e36e40128e2b06a50e1e198806107023aac1c38811130a409c4a743818702260445e894c870f3aac6e98998862f0184490891d0b06246a124c075070a16cc122908d062d091634490ca83f701840f0808a80eb0aa419883850bd2179c2f285eb0b9e16cc2d880230d261a241fc861d07061c8c1c38157057a01d435786291a16322466a8cfd1a1a0ccc470843b03f60b444dc889f11d203645b2407582ae0cc4004806112ca24b44768981123601d46eb8245049225321c3c0091762363c27e84ff070e0c8c1c8839d08e90e1e8468daf1c820a0a154c5e90bce16cc2d8802300c218344ae851f070e239419b868907f218741c18955124e1c3c391807512c21b1c36e8f191032206c4ad8d551532363c28e8d6509f625641548956870f01844ae85e90bce1a2430e8383124e1c3c3918335110e25844de895a870b17a42d985b10046018430683b9070a0e1c1a1868907f20e0c3918389124e25544ae83e90d5e212c2458957192e25621c4c32b068601847558811103620744038a990f6234a4497898508ee253c4068024870f0ee41c3438587720cac2f485e70b6616c401180610c1a0e1434483f90c3a0e0c1a3870f0e46221c4e586dd0d8e26021c2c3b910362a641c283878c3a0d1a1c2c3b90bd2179c2d985b100461a241fc83830e1e221c1c0438380c20dc48658730870301844b2895b12fa35940048d3312da246c4598db906da14a20d7c065077606ba1b9c46f14c50dbe09c813301ee07821a9c2251496314405880da86a30cac35c830105ea2f12199cc890526342a107c2ff05ea083a196c32d06020bcc667432d97820bd45db42e9817e0c04173cb07175908862ba822085b7226c1a289e505122e841a9427584ea2d841798b6484eb0c0417d8b5a846309d417d8231152509d66648c95159e0ffc665423399c62efc17d8ccc81a32374075827501a22c1c1448d3116ce2dcc180889b00b62a141868b3b046608ec5b7828784b214c2068c0eb04ea23745a48b89160a0bec1808b3f1136016c1438531061a0342143c259049a034213ac287052a331416d8bb30a6a159c661903511ba32f402d827515990b6e46e8cbd06020bec65b8cb300b62b3413a853119860c3401f84b5192509d61138259049a330c11d8c92816f1c8c1bb40ad816e02b4141422f87aa09d205dc0bb1ab504fe09f813d02820ca41e985090901027604e8009045d0b66733815285af3714398428b969e087201cc6f114de29b4643870b0e1e342c17482f919ce0d740a0835f051601f401c8fa303fa36b20ebcde503ad0b564f0898883e725ec45c848912e5040e0f9827f02050ae627e850d0846390a14fc29f11550ad6492861312910ab61ae836c84871b1c121429f936a125c4d84285801a14fa11bcd31161d027604e88d2812f025c1a3422f813a230210ec09d119103fe0308f2b06ee0db40f1857b2039039604e88b8818710143fb87fb0f6e1d2440780c300f102761178237013a01bc03081e50faa0a14451409d813a08bc03788aa813b08bc072809d116d039611782370692039445186f301fe08dc117834901ca228c37980e7004a008c14f880d043a229214fc7af03022a64243848b1a5222bc4568429116508761a480e511460e4c0b281ad00461c141a18217043a2a0c36186cd06ba0b9c198841319a2109423688b30406187435a83de846f08dc45441b7a05206da11bc237217622aa142c009115508de037822f80c222d2111c5570aaa154c2a289fb046e088c4fe830d045d07760ee829f050a27b418089fe853f0774505830114e90a1631f829503ba28241808a5e846f27b44ff82fb13ed074e5058a7505f6299208cc3bb00ca0464318872d098617c42f681d2841f31cc51a800683a701946f283b906ba06be039844f03a6129c003417382e6258c24b88ae82e7)))) (q (q (ReplayFast.packedGroup 6 0x334383870f000e01d484682ef00fe0084009814502ea00c421684df001218841f386070a5203e41bf891b0d5e080207cc58b01f2157a0bac007024a0bbc0a28011211a05bc21381fa81f316e430280f9086d0496066870d000e00440924115819a1c340038011022a04967158024822b1c1c387870d000e00440b7802300c20db41ba8f09024a04540fd858b1fda05d41eb841b017702ec1554175828a1d82092c01102490336008816f019a063c092c0931fd904560a08a571fd903360b783310c2200c6383870f0e1a001c008816f00ea008c3498689006200941ae835f0e2605ac1418a1f1d62221c070807d03b2153431e40318c1a0db404a86230c420bbc30280e100260f9c2948175006102561b68169085a025419f80cd055604cc1598dfa819b05a4216814106da008c013c08507ad001e008816f00ea008c03080270e1a1c2c38787070756036c0668115004a275c1418c5101661a4c3448723024a06cc06c8179205a18f421a855b035e083c00383310c220bc404a8c8d1582091c4ca41af80463144563814900c2109c0d780850056395c18b80090387251c063895c83670a0c6288ac7004634842d5817988ce0f5419286a50c0e0762092c0270d121c1c008870b0756036c38780cd0e1a0a0c0598ac700ea008c30c81251a4216ac0bc4125804e1c2c06680110e1a0454383870f024905e60ec815588ce1a92092c28300e603641d580db01663ce47f64115804e1c2c00880cd0e1a0d02079c6cb0d0619dc0798e3f03b1040e33b8102819b05bc066836d004e1c3c008870b01b61c1c13f8357158e1c3403a802300c208940078c51002e06bc0aa84670645005e3f48e67002d033600880270e161c1c387816f00ea04543528ac7004609e40ec8607024a0334842816900b2059208ac0230229009e0b78075004601841b883770e621a24210802704f60d5c1e08720804f05bc1b880610e6210841bb802700ea008c0bc88d8803b008c00e83d6835f018412441a18a6614ac0ab41798e3e0f041b3855b0ce105ae0d78a4a82cb014c0fd4161828601fc0b4805282b301840f2808a82ab008c6288162819701840f18a27141e0bfc50d407f82e205a40fd405982d60594482402f82b20d74365401180fe1e04017820d04b605bc03a80610d261a2415c8011004a0d5477587308023096c03f80750f020834017869305720a8c38c80cb0416004c35180510022075c20482ef0e1e1c8c0b485c10c4615fc29988cb084610dc283855f036637b40df8058819705bc065820d0546096c030869306dd032e03f8781041a0a8c14c816f00c2079401383470c22301c58e8c31185602a46df89e680ff01840b7807f041a07fc12c8251005e0a8c12d8731004a1a4c0aa816102f2063c0658d2703c9032e09c80ca831f0cc419b88e482f33bb40cc8e1d08d6070c02cc05901c9058601181410eba11f40ad415580c205bc349820d03fe096401782a304b6008c0aa81410eba056c0b4852d03420fdc0f1415580c205bc03f86890d26083439880250e1e1c2c30f825904a20a8c013829904b605540f0813902c21dd456988f508d60de416280e7093212dc198821082c30834151806102de01fc349825b02aa096439880250c3e361438c806103c204e424c8211133e0cc40b0895682ab01840b7825b04b201fc349820d0e62009430f82a30c1a3b54776852d033236140f1871902ea00c4198807680ff1a24109402f841a05bc030802f00a2082c03f83710e621a4c344861902aa210446c41558532008c01386cb04de19c42ad80f2823704a4160407f841a1c1c385802f00a2082c12880750962009c14c802300fe1d740ab813d0d12187c842832508fe119a065c21101c901fe10680250e0e1c2c01780510416094403a84b1004e0a640b786930d121c8c30f8149004618340b49085064a124c233847f0b560f8c1c3803192b61abc03f402f82de1a241c1870b02de00bc12c83470e460554077832b00c200c4057c96112b626f44ae403182de00bc12c83470e460554077820d004a1e0415187190d260cac14c825b0c1a02bc018807701ca032c4a6892505a2218a065c06107ca125445f8b5d06962d1203bc00900c204e40e7891d124224446ea83e080631834017832b04b21e0410682a302de0d1c38c802502aa03bc39180af0dfe1a4c01680270532096c018806100ee254c4a6894f0d8e1abc2b18bd9087a3bea03bc0611bae26044c286af0ac62f6421e8e6e80631a4c01880a900ed02be4a5897312da0df437484e480ef10fc220403180621d343aa8d7d0e7e1a4c34485a3088610fc65d8fe51a2100c60fb860d018a032c221843f0d26335c08b8abc805f00c41068027005e075c385832105322e8c31382a304ea02a437f825b00ea1a4c344811b04a2181c3c0862106620ff403b83fb015e33f208dc3310152009c1908077015e1ac41008ca310d63432063c91312c2262c4ad4031841a0a6401781d70e162e8c0138321054609d437f825b0d261a24018832d06a20cd408d843f05ba0afc2d140318152009c19086ff00ee02bc35886b917a633546868031087e12a2057c6270bb20bec32480af17a101de0548ceb19ca063c674402f841a05bc0308349004a00bc420888c805f0a8c013829904b609d41908ba30152189c722878b0f1a1e3c6be8d750e8e) (q (ReplayFast.packedGroup 6 0x313a043c085040e3dbc29a88dd0e5a1c34385823700ea02041908d1917fe0c54576823301a2092c157856d06f50216396836c810334545ea82fb19dd01d657b8a9b05f62b7a02fc07b080e37dc6258b2717fe237460f899a80af002446f814b123501161ae84d90509009e2558026806300bc45480610aea14ac296894911c61c8c4a7895300e20cec0378946805f1cb44a3836d001207ac2138910804f14ac14883d10c2e0fc2010c3490e46075a00fc331124d006e0a8824e803335ec06440118422304c6198c07134e2c72007c01900363674140400798d6322c1448c5e800b0014007830b000e1a24007800502de183400881d70e460c3416384f504d20cac03080130012248448e89110a3e38ba009c961128e064c48940118d12003c0178004800f1a240108007084236aa003c021003e004c34786890d26003c0038005002205bc03a8027005f0d7416340278b1610240b880270c460d1c585819502d9009e186817106da0394030825d068607940e381db004e0b1c49c829d133e3b8c14f81f302e60df44a74027987a2fec5f48c3f155217641164021801e0c2c002401f82de004c34786890d26003c002801100ea0e0c187830d06161c3c39182c301ca0d741b68409053a0b24056801f0b0e23d4010825d01462c2a010c06103c6267c18481731dbe247200fc06103c63f5c072815d133e1234247896680271a3c3448693001e001c002801102de01d4030861f0c2e0d1c0b4853307060c34188830b0e1e1c1c391801f1196004c0f182c306ba0b240568fd700ce0b5450e40138c3e0c441a381690a66232c30f834702d2162c18885330a26105430b83b1110e0c2c18680130abe1e0c161805f01ca018414e82c9037e043c4cf86af0225007e01184c7098a3a7c21540138b160c440b4855307620b1c1ae87ed0c761d04232400f8d1e001c0b780750046003c210872306e20ddc341802f01e5003e013868f0d121a4c00f800f0026001c002801102de01d403087310e1e1c1c04e806103c60e5c0c2818d1a9e042c05680450062008c01081d8808b15c41d6402184f2153c01040318c320dfc07083d305a2015a013c68f0d121a4c0078013000e0014008816f00ea018401387310e1e1c1c07280310c32181c301839d012d00c62c5802303b200841b6805f04fe2892010c02304f20aac21585ab01be02cc7b18c09004208fc08e817a804f1c8c1b883770d0600bc1cd402181022a3c57083031529007e0078013000e0014008816f00ea008c030834703ca09541cb88050f4e1a4c344868f0c320e0c0ec8707003e1f541b6839d08c1007e011801f020e19cc21a850f0566124c194401f81be065c1b68278801f05bc344800f0e460e0a007c68f0d121a4c0098007000a0cac008816f00ea018430687310e1e1c1c00f800f068e078412a825d02720e5c50f8dad004201840af4021829201840f08023001209c44908e3521760de409f8910801f01d40b78011000a001c00986930d121a3c03087310e1e1c1c00f832b004600c40228149031a0f3c0c5804b026e009c0078020808b009411f84df008a01fe03080ae808b008c030860d00120b2c490891d1236243436386af0ac6187c30c84791e063bea018c07502de001400380130d261a2434780610e621c3c383801f06561834022803109be015c004891112421ba44e58f9480af01840e1403186da0184398870f065605241e7818b01b21044018404582de0db403a8011000a004c34986890d1e0184398870f0e0e007c195802307f205a413c80df010a0aac31e83d70242156c0a3814f029200c60108027811a244a010c009062d007e2c58023003e0d1c12a825d0c32076401081ad07260f6428181a28043018401081331a9604e2010c36d053a06ac31e401f80460e82009c00702de01d401180610b821b2c398870702a9003e0a781d0800f05bc0308d950e161a6c4468370800b001c002869f1b2900160b78061000a0dc41228730800b1c1c3868007002205bc00f8045000a00941ae816b001e0a0a002c0050c3e0014008837502de0db400f80450e0e1c3c38680070046018400982eb0062015c0158021004e079202bc0b3017501162c580ca804300c40118021005603bc0ac8e991fd900c610d825f010e302c0ac40218042009c0ab8158804f085c04740218046056c0158ddf02b1004e002801106ea05bc1b6801f000e01d484682ef02b2137c0108013028a0f9c04587070e1e1c34008816f00ea008c4cb855f0d2618640ec81770c7603741554005803e1c1c387870d000e00440b7807500c21a4c391800502820bac0ac80270c42390c04f8607033241cc1ce81e2804f05bc00880070e1a1c3c38386930e4600140a08159028605141ba807500460fe4013819d00ae265c18e831b0abe18ec668400586ea0db403082ef0b761a84311802702c2232c0188057008a35144cb81e30762221c0728eb10556270c3f6855f037e0012022c045083a301202bcd47033a10544cb8186806303340ac4027834214cc0ac401f8e1e1c34003801102de008c08a812506da0dd434980310b761a8431182eb012a01fc2c581710762033400f841f004e035402b402786da008c01383f6803f162c28980a5082a0f5c155813300ae007a066c1a1120901fe0fd81a102c900c608a81250d1200441ba816f06da) (ReplayFast.packedGroup 6 0xc045b1800516de1cb4030830d167608d42ff8d7f0efa1edc0038b670f02095c1a18a8503c207940da8109014e02ac5b5812915fd001e01f8a850322095c1a340038006002c396870d0e0e1c3c385800506da005c00682830066001c13e804b05a614e437940078e161c3c383870d0e5a000c002800b002e00340198cd905060db403c8355006a2924181803909be00ac1818283000e132c00a891b0012256a00ac195065601840e681cf01ce13cc05b80ff1e56039400a87d312b625f40888975030240f201cc0030e1a003400582830e5a0db403081e107d6079201ac18b1b5d00ce66c828302d60d04525807900be0bfc015c2e300f90036396800300161c34383870f0e1623740158051006a00cc01c804103160032020c36d0eba0504512403980c20b4c0f0800d8ae6111c0068344806700ac385870f11ba1cb41b68051010e00d429a80050e1a002c00180170e0e15c402f812b06ce00e41698265057638b2015c0050e161c3c386872d0016000c00b8707004601840158207009a00e40f181e10256058c019819f0e5a3d041b64039809a162c05980f500d61572019c72d00c2002c1a181e08057237404180d1055202fc02d830d005609ac2ec828f195232446558ac90472030c7c7402b837a2d5a00bc01703ee010401580d100ae2972015c04109ee0db40308207009a14e437981e31c7a078200bc0330506336450f8a49060628ec1448a2e80071cb4386870b00720db41ae8003143e010414b82cc80071cb4005803906da0d5c1ae870d0e0e1c3c38580050006005c29a802b03162a0a00bc36d06ae0d74030802b0312062c11280db18a2099c4eb85690526086400b837e805701840f08e6700a63882001c72d001600e41b6835d0e1a1c3c385800500c2011400182d3031600ac710404586da0d5c1ae88dd0a6a014402c818913920abc158820500c6062c17a804480c7338c68e8d1517162bdc2518d1e808b011467d405980c20b640f040459a0a334c0c489c915ce0abc15881c480731cb41b680391b4207dc386870f0e160014022805900ae074a02cc0390e161c346d08045057a0d8c1ab872d0e0e1c3c01180590b12157c05e810300c60934101822e80c701a41a3405980721c2c3868da1008a0af446e8bb100161cb4002836306ae368446e832b00b6016403f8209039e073407282af059e08cc1188ce119ba2b641ff8c9c80b3018403f8009123a24844de891a808b0d8c1ab870b007223745d8800b0e5a008c03080b1040e013414d8539094226a40f040398e5a1c34383870f0e1600141b6835d06c608fc01c8293052a280c502804500fa17e41b1835700161cb4386870b00460014030805903c604b434a8713195d01660308761039e073407f898e80a713fc029402b89fe0162006c36b11360b6c17a8295017d002e396836d001a0274005870d0e1e1c2c002802b00af154c26082cd11ba11a402081dd00b6088c14a838b0542296a015c00d013e002c386870f0e16008c056807b06ba015c1d688dd0a6a116402880871c8e00ac09e80a502ae2b146ff84fd00c60cf437e40a580ae1c3404f800d075a14d4011849a80af1c2c383870d0016003403d835d013a1c3c02b823f052a011202bc0a5001a002c396870b11ba2ec405780e300ae1cf2057c8dd0e1a002c006807b013e1c3c0578131033603ec47d8d82815f024c7b740ad86d2002a041c0d1017e020c17d82e6814b3c0404f408d922a00244aa400d8e5a0db4387870700160274006807b013e1cb4386870b004600141ab8363014a2fbc5068a0f072e01cc2b5807d0d0a12bc2fc8beb17da1004046834702d21c4c27781f9032d02363968f51011a2452052c00b00f60d5c3878707013a003404f8005040e2b0c25984ef05620adc09b8257063d028e61183591729027e005870b013e028c03d80b10ae215741cb40a3813e027400587070e1e003603d8da106ba1d0450784d90019027e38683ad01460014385870f0e0e1c34005809d013e237429a8227014a36845928b2916362c8417a836100b6093453e823b1629029603d800a81470014385870f0e0e1c34005809d013e028c03d8535044e237414a8da11822308460d8c1705ea0d8402d824d154a08ec5fc40a38e1a0eb204fc09f075a0a5403d8da11622308417d8c10813f011403d8da116522c6c17d8b00808b2cd44f882cd153a2c0c17d8045165d0276396800b05260a340fb870d0e16353c1b6835d135d01e61af836c807300e403c8cf905ee2f7203cc30305f22f1a01ccc8f174e0bec63e40038e1a1c2c533872d06da00e4001820f191d00d66de8887140d002e01a872d0e1a1c1c387870b189e288c5108bf106060be45cb8c2500f2101c0598eb100be002c1b684d107e501e639682ac80bf3ac44438dae801f050401183ad18c20f74025802b06ba003a01ac70d0e0e1c3c385800511ba017c1138c4b189e288c5108c45013a30c412b824d155e2ffc03c804d006a04247508439081d01e65578b27010a01e204ecc4f11ba0c0417a8b97184a01440a08bf680f3101403c86af03ea1d1204bc0b90d2902565738af706022a6a01ac035080a4282043c7a70ae62ad202fc70d000a021c02f8c4a810f081c7b78085983a2c9c08b8aae80bf02141038f6f0a6a1c343858005010e0d7404a830d00bd025644d808f8376))) (q (q (ReplayFast.packedGroup 6 0x24001802512220084385802306621b1c20981a7002d00be2c584c7005d007606c81cf0b160a8c1ba801d005f06a43268123012d0086001802500170184003c9852176253a000c003004a1c2c0118061000e008400487230002253c4c2891d06fa002c1988e9310661f7475681a712f9002e0018061130a00944a786e906fa139c47740018e460084003870d00060aac012872d0e1e1c2c37f800500620cc4000802f0a3e0cc40fb80a10aca164c3f087e30fca1fac3d18af10f620c141d4806d06f2147c198800902fe13ac005892112a607bc1a6834f0a8225ea005c379001201841be89111cce3c6c3ae800a805f0024035802f11be13b449040358aca3e7a000c331055601840f280e5006a0144402875d028200e41138037075e304c60d8b19180630743d7824d04ae02a454c8bf9154a34cc2ca800103a900e61a3809b042100de1688157006e2bbc01940378556093412b80850072045c58b8b25165200dc58a403995662ab45518aa1006f176469786270bfe1cfc10a403597222c045ca8117068e095c546403180121cb4387870b066200d40118031062e03dc0e783a1024e04c2018c02300c2221c26f814f02fa1f342fb81d1012600c42068f250972104201ac33100060094396870f0e16008c03080e5139e005c26f817d00660de420c847d03c500ce45f83a90f5e241c54c89731a662b2c4b54031839e087a010c0070e1a000c15580210006009439689470e462584374806112ba1c34387870b000a1b1c018895b133239dc3e88483100e365a018c06112ba009401184df02fa00ac41b8a990686008c703821708fa039413280991a660232015c961128e3b9c23e89128043001c386800305561c8c006872d11ca01844ae870f0e1625843638f1912b61f340108e5b17610086387870b0e5a01844ae88e512c21b1c78c895b0f9a0f1c0158e5b0ee90036001872d11ca00944a3806112ba244c0068961031e2a2a006c0030e5a00940108946800f1c3400182ab0e5a1c3c3858149000e003439e84e30eea0f1c015c70b15961cb4030895d11ca063c4aa81df115601ac0af400d80c20034280814b0006009447184c9067206dc39188f2801b052400180250e1e1c2c005800d0e461d62006c32f0e161c3c00180250292002c39181a5065e01842718775078e2b2c1f2832f0012375c490896b00d6077c072400b929a1dd40188ad2800f000c391870b0292137c012872d00c2001c00580e512b625844ae894713160b92005c0070e16052426f895b00061cb4385814909be001c38682ab0e460094030896112ba251c2b1807f066a249c3dc8d8512aa414c24b8957037209b41bc868d20a9001e38680030556001c391870b0292137c012872d00c2002c00680170032253c4c2892f05a20d6a00cc3311a521fac3d88d69002b24cc6eb8924801b1c3400182ab0e161cb40128149000e137c391800b0f020024072800d123637b41c0400d8e1a000c15580070e161cb4012814909be1c8c005814d00061c3415587810e4603942948331004a1c2c37f800500c21abc0068b6916962dc42ed8d2f100635d400a892b0c260efa00ac43b07922db425c8ef10486259a006c00d088610fc2228e6f1a26435465f868d09721f440548d17056a201c23b803c801b00642d1400b86861ee46c2838106621abc5b28cb903da33f2003c70b0292003426f80070e1a000c1558c4f060230c40058c450996005c4ad400d800e1c3400182ab0e5a1c2c0028c0d164e312c6278037060230c41a3800d04ae0212006cc31164e02a41a3822704ae09345578bff00ba3964850842f0efa0ff43a78dbb1b0d001e0a4870d00060aac003800d0e5a000c03081e11cca0794386870b0642008c1a38257049a07fc1ce8171065214340e080f101da0ef2006c1490e1a1c2c1908d310466064403a8117001a1c8c072400d8e16052438683210322073c385870d02920c8419583430f020204391870b0292137c00180250e5a14a403f800900ee12e478140078e1a000c155800716ae0034386870b19c60c04669819115ae052426f800519be1cb4186834319361e0411c80fd002e249a006c72d00c20794084870d0e16338c1808cd3195a02a401b800519be000c39680c50ea21ce41a38257049a2b5c0f48c9a800f1c3400182ab0e5a1c3c385800500c2001c006801503ca07840a4802b00d61dd2015c109006e052439e8331196e342c68280a9018a1d446ba806b1da633ec01d803f1a0204bc04a401582921c2c26f85050e16052426f8005002a2de4015895b006e1cb4386870b000a1abc4aa8cc51a3a34541e484010952346c3468d1e80571c2c0a484df0e1a005c1988e52802f000c012894d217600aa00ac70b0292137c00180250e1a0014030801500120cc400b8d0b19f63414265803b129a378c015c72313010056396870d0e16256c49386af066a342a006c70d00060aac16f814903ee1cb43858061065600345d88015068600cc4ad802b12b900ce3858149176201840048017005624b448d872305a2073c072402b9a521f8c3d186af060d005e497891d05a2073c45a4015802e0c341858014802f1cb41a340158e5a000c03081e103ca1c341558257023604cc0df8208801b1cb4387870b00c201542fb800b03c20794035831880170d0c3c040078e1a2d24386870b16e6) (ReplayFast.packedGroup 5 0xac413b801d01de073c072800b0042006400b401d801200041588015044e001c386872d00060a640b88f1f037e001403081e7068e063c34a8241025e2b947db8aba802b1cb400180250e46002410b80b4801b0abc696400982e2000c0008299004a1cb4385800500c20024006852f064e098418f81a90d860cfc00f8927125e1d8420984df002d003600480070e46000c012872d00c20cac00681e506860054493400d800e05c4001800105321cb40118005039e0d1c22d82628013001c001800105321cb400282270c5e08ac0c88346800f05c40018001053a0a64012872d0e1a1c3c37f8023000a01840e581c7056e156c34a80070c6607241578105005a0024113823d068e012404884bc801300246258bef189a2ff43818db5110900260048e6b17e22f7c5f9811f110900263b887f30012360460040098ef21cfc3b887f3110a1c5c5ff400782e2072c7b58c548003009c0068009000e000c00082a3004a1cb438687070e1e1c2c00287230039009e0068e2900110076030858b12ba008c455800b110e137c2968e6d0056114c2268ef3106e12144aa400b80c225744ad808900fe002c39b8335003e125c0a487b912a90036396800700060024000870f0e161c8c0b48913004a251c030895d00462584063860b1fba130444384df0a5a15944ab80d901a60f6c6c48e110451002e4b0806112ba256c044824306560cd4785801e80131c8c003872d00c22574003872d11ca1cb40018025000e2584000870d000a018429089470dd200240f2812d01b2255c2b285930fc2201c76486948013000c00082a3000e1cb44b080090c660004003872d00060a8c4b080091156162c383870f0046063c03f807112aa14ac0138e6c8013000c012872d128e1c2c03081e1122600347268766800f000400180250e5a1c2c011806100120074391800703ca0394005802f124223cc197876d130200cc1bc8f6b039236b40278bb0805f1cb400180250e4601840f2800905461c2c0118005005e0de41be89111ed607246d6804305fa0562017c003004a030400540078002000c06a8023003a033c1ea80d90e460a8c012872d0e1a1c1c387870b000a01841988031005e0484050803707521ebc54c8035000d00de1bc8af5077900c60048474805f036406a80cf004600bc0a983d700620d1c0454031883641f200ec7230012000c00082a3004a1c34383870f0e16008c0028031124200dc07281cf019e035406c801d005e0f141a18313078618bc4994037800600c400280010012248401082a3006e0de40f7897b091e3f6c3f587b11ad224cc1a18f0a806f0084198870b0066230c00b4031a176)) (q (ReplayFast.packedGroup 4 0x3cac3d381fd1569001e03280e91b5e004c26e400581d63d4c6d0800a80030004001802907720ed41dd8065000a0024007827302021b9c2598def0d2900060018007036a00a4000800507760ee439481190d22195441f801103ae0d941ae80e90cba0194011800900e6373422786bf0d76135c2698ef51a92035c3e981b100ce0034086821c8023000c348800700521ca41dc83b507760004002800903ae0d740ab84c10022113c09d4011823220fc01181d702ae0fbc3d3880506ba06d40088017055e098403982e10029005e09a810d01c900560c181a10b1d0046133890b020e3734145400780060eec00387d50021004e0ab907f04410046001806100de2472006c01b0a5a059a004c00307720eec032800100261a44343801501d60a9c2788c0f001a089c0238da1149a00441808b9116022e3c5cc82530012269a00ac08b1f120eda009c00307720eec032801303e20eda009c0eb001a368403d808f18ad0036051800d17360bcc613400d85ea0c045c9400b8016003414a836116360bd4594400d984a313c17a8c30801730847388c128013047408b8b0c800f00040eb40038002018416b40018e46001c0008269000600943968013000e000c0128030800f0e7400a8227000e1cb4001802500020a64391817100123c7c0df800d000a) (ReplayFast.packedGroup 0 0x60ee41da83bb00ca000446e80eb00120a9400280070ae2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25532 : (runProg 6 (evenMask 217) (s25532,get4 s25532 0) p25532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h14 h16 h26 h30 h60 h64 h78 h87 h88 h90 h91 h94 h120 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s25532 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z922,Z6118,Z922,Z922⟩,⟨Z1849,(R Z7317 u16 16),Z1849,Z1849⟩,(R u49 Z2588 49)⟩,⟨⟨Z172,Z4236,Z172,Z172⟩,⟨Z1093,(R Z6719 u88 88),Z1093,Z1093⟩,⟨Z2048,Z7442,Z2048,Z2048⟩,(R u120 (R u87 Z2823 87) 120)⟩,⟨⟨(R u87 Z343 87),Z5028,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1323 26),(R Z6901 u16 16),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2232 107),Z7755,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z590 u16 16),(R (R Z5182 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1588,Z7124,Z1588,Z1588⟩,(R u45 (R u43 Z2394 43) 45),Z3503⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 (R u87 Z979 87) 91),(R Z6278 u16 16),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1884,(R (R Z7341 u16 16) u88 88),Z1884,Z1884⟩,(R Z2678 u124 124)⟩,⟨⟨Z191,Z4750,Z191,Z191⟩,⟨Z1131,(R Z6765 u16 16),Z1131,Z1131⟩,⟨(R u120 Z2081 120),Z7526,(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u113 Z2934 113)⟩,⟨⟨Z381,(R (R Z5072 u14 14) u78 78),Z381,Z381⟩,⟨(R u91 Z1408 91),(R Z6925 u16 16),(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u43 Z2249 43),Z3263⟩,⟨⟨Z616,Z5391,Z616,Z616⟩,⟨(R u91 Z1617 91),Z7191,(R u91 Z1617 91),(R u91 Z1617 91)⟩,(R u49 Z2490 49),Z3559⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4048,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1003,Z6344,Z1003,Z1003⟩,⟨Z1961,(R Z7375 u16 16),Z1961,Z1961⟩,Z2742⟩,⟨⟨Z247,Z4783,Z247,Z247⟩,⟨(R (R u87 Z1195 87) u88 88),Z6791,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7619,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨(R u65 Z440 65),(R (R Z5097 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1445 91),Z6961,(R u91 Z1445 91),(R u91 Z1445 91)⟩,(R u45 Z2312 45),Z3339⟩,⟨⟨Z753,Z5777,Z753,Z753⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7236 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2515 113),Z3654⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4152 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1037 u88 88),Z6494,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1990,Z7419,Z1990,Z1990⟩,(R u120 Z2774 120)⟩,⟨⟨(R Z297 u78 78),(R (R Z4905 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u26 Z1260 26),Z6837,(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2205,(R Z7680 u88 88),Z2205,Z2205⟩,Z3105⟩,⟨⟨(R u43 Z519 43),(R (R Z5156 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u94 Z1499 94),Z6990,(R u94 Z1499 94),(R u94 Z1499 94)⟩,Z2329,Z3437⟩,⟨⟨(R Z826 u78 78),Z5972,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1778,(R Z7294 u16 16),Z1778,Z1778⟩,(R u49 Z2531 49),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3821,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z932,(R Z6186 u88 88),Z932,Z932⟩,⟨Z1858,(R Z7325 u16 16),Z1858,Z1858⟩,(R u113 Z2616 113)⟩,⟨⟨Z176,Z4520,Z176,Z176⟩,⟨Z1099,(R Z6736 u88 88),Z1099,Z1099⟩,⟨Z2053,Z7451,Z2053,Z2053⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z353,Z5050,Z353,Z353⟩,⟨(R (R u26 Z1333 26) u30 30),Z6906,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u107 Z2236 107),Z7763,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u94 Z3193 94)⟩,⟨⟨Z602,Z5197,Z602,Z602⟩,⟨(R u91 (R u87 Z1603 87) 91),Z7152,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,(R u109 (R u107 Z2420 107) 109),Z3519⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,Z6296,Z990,Z990⟩,⟨Z1888,(R Z7354 u16 16),Z1888,Z1888⟩,(R u49 Z2694 49)⟩,⟨⟨(R u1 Z200 1),(R (R Z4757 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 Z1141 94),(R Z6771 u16 16),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2086,(R Z7571 u88 88),Z2086,Z2086⟩,(R u60 Z2947 60)⟩,⟨⟨Z388,(R (R Z5079 u14 14) u78 78),Z388,Z388⟩,⟨(R u91 Z1412 91),(R Z6930 u16 16),(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R u107 Z2269 107),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨(R u109 Z657 109),Z5708,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z7200,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2496 49),Z3614⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4092,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1007,Z6406,Z1007,Z1007⟩,⟨Z1973,(R Z7386 u16 16),Z1973,Z1973⟩,(R Z2756 u56 56)⟩,⟨⟨(R Z271 u14 14),Z4798,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z6806 u88 88),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2155,(R Z7636 u88 88),Z2155,Z2155⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z459,(R (R Z5139 u14 14) u78 78),Z459,Z459⟩,⟨Z1466,Z6967,Z1466,Z1466⟩,(R u109 Z2316 109),Z3357⟩,⟨⟨Z774,Z5794,Z774,Z774⟩,⟨Z1742,Z7246,Z1742,Z1742⟩,(R u113 Z2519 113),Z3682⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4166 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,Z6526,Z1042,Z1042⟩,⟨Z1994,(R Z7426 u88 88),Z1994,Z1994⟩,Z2780⟩,⟨⟨Z309,(R (R Z4913 u14 14) u78 78),Z309,Z309⟩,⟨(R u91 Z1293 91),Z6846,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u43 Z2214 43),Z7694,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z5163 u14 14) u78 78),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u94 Z1547 94),Z7020,(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R u45 Z2334 45),Z3463⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6006,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1782,(R Z7299 u16 16),Z1782,Z1782⟩,(R u113 Z2551 113),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R Z6240 u16 16),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1863,(R (R Z7332 u16 16) u88 88),Z1863,Z1863⟩,(R u60 Z2642 60)⟩,⟨⟨Z182,Z4600,Z182,Z182⟩,⟨Z1107,Z6751,Z1107,Z1107⟩,⟨Z2060,(R Z7489 u88 88),Z2060,Z2060⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z359,(R (R Z5062 u14 14) u78 78),Z359,Z359⟩,⟨(R u91 Z1390 91),Z6915,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u107 Z2240 107),Z7820,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u94 Z3202 94)⟩,⟨⟨Z608,Z5363,Z608,Z608⟩,⟨(R u91 (R u87 Z1609 87) 91),(R (R Z7176 u16 16) u88 88),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,(R Z2457 u16 16),Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z994,(R Z6304 u88 88),Z994,Z994⟩,⟨(R u109 Z1924 109),(R Z7358 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4761 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1187 87),(R Z6776 u16 16),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2090,Z7578,Z2090,Z2090⟩,(R u26 Z2965 26)⟩,⟨⟨(R Z400 u88 88),(R (R Z5086 u14 14) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u60 (R u26 Z1426 26) 60),Z6936,(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,(R u107 Z2275 107),(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R u109 Z664 109),Z5754,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u94 Z1652 94),Z7217,(R u94 Z1652 94),(R u94 Z1652 94)⟩,(R u113 Z2507 113),Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4124 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1019,Z6430,Z1019,Z1019⟩,⟨Z1981,(R Z7399 u88 88),Z1981,Z1981⟩,(R Z2760 u56 56)⟩,⟨⟨Z277,Z4863,Z277,Z277⟩,⟨Z1218,(R Z6819 u88 88),Z1218,Z1218⟩,⟨Z2196,(R Z7647 u88 88),Z2196,Z2196⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z500,(R (R Z5146 u14 14) u78 78),Z500,Z500⟩,⟨(R Z1489 u30 30),(R Z6975 u88 88),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 Z2321 109),Z3375⟩,⟨⟨Z809,Z5826,Z809,Z809⟩,⟨Z1768,Z7254,Z1768,Z1768⟩,(R u49 Z2523 49),Z3707⟩⟩,⟨⟨⟨Z159,(R (R Z4171 u14 14) u78 78),Z159,Z159⟩,⟨Z1067,Z6562,Z1067,Z1067⟩,⟨Z2020,(R Z7432 u88 88),Z2020,Z2020⟩,(R u120 Z2815 120)⟩,⟨⟨Z331,(R (R Z4919 u14 14) u78 78),Z331,Z331⟩,⟨(R u26 Z1309 26),Z6870,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2223 43),Z7716,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z5170 u14 14) u78 78),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u94 (R (R Z1568 u78 78) u90 90) 94),Z7029,(R u94 (R (R Z1568 u78 78) u90 90) 94),(R u94 (R (R Z1568 u78 78) u90 90) 94)⟩,(R u109 Z2357 109),Z3488⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6044,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1818 107),(R Z7303 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2555 113),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z968 87),(R Z6252 u16 16),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1876,(R (R Z7337 u16 16) u88 88),Z1876,Z1876⟩,(R u120 Z2661 120)⟩,⟨⟨Z187,Z4688,Z187,Z187⟩,⟨(R u94 Z1126 94),Z6758,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2077,(R Z7507 u88 88),Z2077,Z2077⟩,(R u49 Z2902 49)⟩,⟨⟨Z366,(R (R Z5066 u14 14) u78 78),Z366,Z366⟩,⟨(R u91 Z1397 91),(R (R Z6920 u16 16) u88 88),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7835,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R Z3235 u64 64)⟩,⟨⟨Z612,Z5376,Z612,Z612⟩,⟨(R u87 Z1613 87),(R Z7185 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u128 Z2477 128),Z3551⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3978 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,Z6312,Z999,Z999⟩,⟨Z1943,(R Z7371 u16 16),Z1943,Z1943⟩,(R u113 Z2725 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4767 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1191 87),Z6782,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u120 Z2094 120),Z7595,(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R (R Z2994 u90 90) u124 124)⟩,⟨⟨(R Z405 u88 88),(R (R Z5093 u14 14) u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u60 Z1431 60),(R Z6947 u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u45 Z2301 45),Z3322⟩,⟨⟨(R Z747 u16 16),Z5760,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u128 (R u94 Z1664 94) 128),(R Z7228 u88 88),(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,(R u113 Z2511 113),Z3635⟩⟩,⟨⟨⟨Z88,(R (R Z4132 u14 14) u78 78),Z88,Z88⟩,⟨Z1030,(R Z6454 u88 88),Z1030,Z1030⟩,⟨Z1986,(R Z7411 u88 88),Z1986,Z1986⟩,Z2768⟩,⟨⟨Z289,Z4882,Z289,Z289⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z6827 u88 88),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2201,(R Z7668 u88 88),Z2201,Z2201⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z509 u90 90),(R (R Z5150 u14 14) u78 78),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u94 Z1495 94),(R Z6980 u88 88),(R u94 Z1495 94),(R u94 Z1495 94)⟩,(R u109 Z2325 109),Z3432⟩,⟨⟨Z820,Z5862,Z820,Z820⟩,⟨Z1772,Z7279,Z1772,Z1772⟩,(R u49 Z2527 49),Z3719⟩⟩,⟨⟨⟨Z164,(R (R Z4185 u14 14) u78 78),Z164,Z164⟩,⟨(R u87 Z1072 87),Z6713,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2043,Z7438,Z2043,Z2043⟩,(R u120 Z2819 120)⟩,⟨⟨Z335,Z5007,Z335,Z335⟩,⟨(R u26 Z1316 26),(R Z6885 u16 16),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2227 107),Z7728,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3150 109)⟩,⟨⟨Z579,(R (R Z5176 u14 14) u78 78),Z579,Z579⟩,⟨Z1572,(R Z7060 u16 16),Z1572,Z1572⟩,(R u109 Z2363 109),Z3496⟩,⟨⟨(R u26 Z894 26),Z6062,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u107 Z1830 107),(R (R Z7308 u16 16) u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2574,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z925,Z6174,Z925,Z925⟩,⟨Z1850,(R (R Z7320 u16 16) u88 88),Z1850,Z1850⟩,(R u113 Z2603 113)⟩,⟨⟨Z173,Z4274,Z173,Z173⟩,⟨Z1095,Z6725,Z1095,Z1095⟩,⟨Z2049,Z7447,Z2049,Z2049⟩,(R u87 Z2831 87)⟩,⟨⟨(R u87 Z345 87),Z5034,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u26 Z1327 26),Z6902,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2233 107),Z7757,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z591 u16 16),(R (R Z5185 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u91 Z1599 91),Z7126,(R u91 Z1599 91),(R u91 Z1599 91)⟩,(R u45 (R u43 Z2395 43) 45),Z3505⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z6280 u16 16),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1885,(R Z7343 u16 16),Z1885,Z1885⟩,Z2681⟩,⟨⟨Z192,(R (R Z4751 u14 14) u78 78),Z192,Z192⟩,⟨(R u94 Z1138 94),(R Z6766 u16 16),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2082,Z7529,Z2082,Z2082⟩,(R u113 Z2937 113)⟩,⟨⟨Z383,(R (R Z5073 u14 14) u78 78),Z383,Z383⟩,⟨(R u91 Z1409 91),(R Z6926 u16 16),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u60 (R u43 Z2250 43) 60),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z617,Z5395,Z617,Z617⟩,⟨(R u87 Z1618 87),Z7192,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u49 Z2491 49),Z3564⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4050 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1004,Z6350,Z1004,Z1004⟩,⟨Z1962,(R Z7377 u16 16),Z1962,Z1962⟩,Z2744⟩,⟨⟨Z263,Z4784,Z263,Z263⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z6794 u88 88),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7623,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2999⟩,⟨⟨(R u65 Z446 65),(R (R Z5100 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u91 Z1447 91),Z6964,(R u91 Z1447 91),(R u91 Z1447 91)⟩,(R u109 Z2313 109),Z3351⟩,⟨⟨Z758,Z5778,Z758,Z758⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7238,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2516 113),Z3656⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4156 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1038 u88 88),Z6496,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1991,Z7421,Z1991,Z1991⟩,(R u120 Z2775 120)⟩,⟨⟨(R Z298 u78 78),(R (R Z4910 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u26 Z1261 26),Z6842,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2206,(R Z7683 u88 88),Z2206,Z2206⟩,(R u45 Z3108 45)⟩,⟨⟨(R u107 Z542 107),(R (R Z5157 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u94 Z1500 94),Z6997,(R u94 Z1500 94),(R u94 Z1500 94)⟩,(R u45 Z2330 45),Z3439⟩,⟨⟨(R Z827 u78 78),Z5976,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1779,(R (R Z7295 u16 16) u88 88),Z1779,Z1779⟩,(R u49 Z2532 49),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3825,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z933 u90 90),Z6218,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1859,(R Z7327 u16 16),Z1859,Z1859⟩,(R u113 Z2617 113)⟩,⟨⟨Z178,Z4532,Z178,Z178⟩,⟨Z1101,Z6742,Z1101,Z1101⟩,⟨Z2054,Z7470,Z2054,Z2054⟩,(R u120 Z2872 120)⟩,⟨⟨Z354,Z5056,Z354,Z354⟩,⟨(R u91 Z1387 91),Z6907,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u107 Z2237 107),Z7764,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u128 (R u94 Z3197 94) 128)⟩,⟨⟨Z603,Z5198,Z603,Z603⟩,⟨(R u91 Z1604 91),Z7168,(R u91 Z1604 91),(R u91 Z1604 91)⟩,(R u109 (R u107 Z2421 107) 109),Z3521⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z991,Z6298,Z991,Z991⟩,⟨Z1889,(R Z7355 u16 16),Z1889,Z1889⟩,(R u113 Z2708 113)⟩,⟨⟨(R u1 Z206 1),(R (R Z4758 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1144 u88 88),(R Z6773 u16 16),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 Z2087 120),(R Z7573 u88 88),(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R u60 Z2958 60)⟩,⟨⟨Z390,(R (R Z5080 u14 14) u78 78),Z390,Z390⟩,⟨Z1413,Z6933,Z1413,Z1413⟩,(R u107 Z2270 107),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R u109 Z659 109),Z5711,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z7203 u88 88),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2499 49),Z3615⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4100,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1008,Z6410,Z1008,Z1008⟩,⟨Z1975,(R Z7388 u16 16),Z1975,Z1975⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z272 u14 14),Z4803,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1212,Z6812,Z1212,Z1212⟩,⟨Z2175,(R Z7638 u88 88),Z2175,Z2175⟩,(R u107 Z3037 107)⟩,⟨⟨(R u26 Z475 26),(R (R Z5140 u14 14) u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1477,Z6969,Z1477,Z1477⟩,(R u109 Z2317 109),Z3359⟩,⟨⟨Z775,Z5802,Z775,Z775⟩,⟨Z1754,Z7250,Z1754,Z1754⟩,(R u113 Z2520 113),Z3683⟩⟩,⟨⟨⟨Z139,(R (R Z4168 u14 14) u78 78),Z139,Z139⟩,⟨(R Z1063 u23 23),Z6528,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1995,(R Z7427 u88 88),Z1995,Z1995⟩,Z2785⟩,⟨⟨(R Z321 u23 23),(R (R Z4914 u14 14) u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u91 Z1296 91),Z6857,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u43 Z2218 43),Z7695,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u107 Z551 107),(R (R Z5164 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u94 Z1554 94),Z7023,(R u94 Z1554 94),(R u94 Z1554 94)⟩,(R u45 Z2335 45),Z3464⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6008,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1784,(R Z7300 u16 16),Z1784,Z1784⟩,(R u113 Z2552 113),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z959 u23 23),(R Z6242 u16 16),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1866,(R (R Z7333 u16 16) u88 88),Z1866,Z1866⟩,(R u60 Z2648 60)⟩,⟨⟨Z184,Z4616,Z184,Z184⟩,⟨Z1108,(R Z6752 u88 88),Z1108,Z1108⟩,⟨Z2062,Z7497,Z2062,Z2062⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨Z360,(R (R Z5063 u14 14) u78 78),Z360,Z360⟩,⟨(R u91 Z1391 91),(R Z6917 u16 16),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u107 Z2241 107),Z7821,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u94 Z3204 94)⟩,⟨⟨Z609,Z5372,Z609,Z609⟩,⟨(R u91 Z1610 91),(R Z7177 u16 16),(R u91 Z1610 91),(R u91 Z1610 91)⟩,(R (R Z2458 u16 16) u64 64),Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z995,Z6306,Z995,Z995⟩,⟨(R u109 Z1925 109),(R Z7359 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2718 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4762 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1188 87),(R Z6777 u16 16),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u120 Z2091 120),Z7584,(R u120 Z2091 120),(R u120 Z2091 120)⟩,Z2978⟩,⟨⟨(R Z402 u88 88),(R (R Z5087 u14 14) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1427 26),Z6942,(R u26 Z1427 26),(R u26 Z1427 26)⟩,(R u107 Z2277 107),Z3318⟩,⟨⟨(R Z665 u78 78),Z5755,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u94 Z1654 94),Z7223,(R u94 Z1654 94),(R u94 Z1654 94)⟩,(R u113 Z2508 113),Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4126 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z6434,Z1023,Z1023⟩,⟨Z1982,Z7400,Z1982,Z1982⟩,(R u120 Z2762 120)⟩,⟨⟨Z283,Z4867,Z283,Z283⟩,⟨(R Z1222 u23 23),(R Z6823 u88 88),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2197,(R Z7648 u88 88),Z2197,Z2197⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z5147 u14 14) u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1490 u30 30),(R Z6976 u88 88),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u109 Z2322 109),Z3378⟩,⟨⟨Z810,Z5837,Z810,Z810⟩,⟨Z1769,Z7255,Z1769,Z1769⟩,(R u49 Z2524 49),Z3708⟩⟩,⟨⟨⟨Z160,(R (R Z4172 u14 14) u78 78),Z160,Z160⟩,⟨(R Z1068 u23 23),Z6564,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2021,Z7434,Z2021,Z2021⟩,(R u120 Z2816 120)⟩,⟨⟨(R u87 Z332 87),(R (R Z4920 u14 14) u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u26 Z1310 26),Z6871,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2224 43),Z7721,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z5171 u14 14) u78 78),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u94 (R Z1569 u78 78) 94),Z7032,(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,(R u109 Z2358 109),Z3489⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6046,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1819 107),(R Z7304 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2556 113),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z970 91),(R Z6256 u16 16),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1877,(R (R Z7338 u16 16) u88 88),Z1877,Z1877⟩,(R u120 Z2666 120)⟩,⟨⟨Z188,Z4708,Z188,Z188⟩,⟨Z1127,Z6760,Z1127,Z1127⟩,⟨(R u120 Z2078 120),(R Z7508 u88 88),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u113 Z2921 113)⟩,⟨⟨Z369,(R (R Z5067 u14 14) u78 78),Z369,Z369⟩,⟨(R u91 Z1399 91),(R Z6921 u16 16),(R u91 Z1399 91),(R u91 Z1399 91)⟩,⟨(R u43 Z2246 43),Z7838,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3236 u64 64)⟩,⟨⟨Z613,Z5377,Z613,Z613⟩,⟨Z1614,(R Z7186 u16 16),Z1614,Z1614⟩,(R u128 Z2480 128),Z3553⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3980 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1000,Z6334,Z1000,Z1000⟩,⟨Z1955,(R Z7372 u16 16),Z1955,Z1955⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z237 65),Z4768,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1192 87),Z6783,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u120 Z2095 120),Z7612,(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R (R Z2995 u90 90) u124 124)⟩,⟨⟨(R u1 Z414 1),(R (R Z5094 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u60 Z1432 60),Z6955,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 Z2309 45),Z3324⟩,⟨⟨(R Z748 u16 16),Z5766,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u128 (R u94 Z1667 94) 128),(R Z7231 u88 88),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,(R u113 Z2512 113),Z3639⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4146 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,(R Z6466 u88 88),Z1031,Z1031⟩,⟨Z1987,Z7412,Z1987,Z1987⟩,(R u120 Z2771 120)⟩,⟨⟨(R Z294 u78 78),Z4893,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1226 u23 23) u56 56),Z6829,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2202,(R Z7669 u88 88),Z2202,Z2202⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5151 u14 14) u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u94 Z1496 94),Z6982,(R u94 Z1496 94),(R u94 Z1496 94)⟩,(R u109 Z2326 109),Z3433⟩,⟨⟨Z821,Z5954,Z821,Z821⟩,⟨Z1774,Z7281,Z1774,Z1774⟩,(R u49 Z2528 49),Z3733⟩⟩,⟨⟨⟨Z165,(R (R Z4186 u14 14) u78 78),Z165,Z165⟩,⟨Z1077,Z6714,Z1077,Z1077⟩,⟨Z2044,Z7439,Z2044,Z2044⟩,(R u120 (R u87 Z2820 87) 120)⟩,⟨⟨(R u87 Z336 87),Z5010,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u26 Z1317 26),(R Z6889 u88 88),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2228 107),Z7750,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z586 u16 16),(R (R Z5177 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1575,(R Z7062 u16 16),Z1575,Z1575⟩,(R Z2381 u78 78),Z3498⟩,⟨⟨(R u26 Z897 26),Z6074,(R u26 Z897 26),(R u26 Z897 26)⟩,⟨Z1833,(R Z7312 u16 16),Z1833,Z1833⟩,Z2575,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z930 u90 90),Z6176,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1853,(R Z7321 u16 16),Z1853,Z1853⟩,(R u113 Z2604 113)⟩,⟨⟨Z174,Z4337,Z174,Z174⟩,⟨Z1096,Z6727,Z1096,Z1096⟩,⟨Z2050,Z7448,Z2050,Z2050⟩,(R u87 Z2833 87)⟩,⟨⟨(R u87 Z346 87),Z5041,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R u26 Z1328 26) u30 30),Z6904,(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u107 Z2234 107),Z7759,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z594,(R (R Z5186 u14 14) u78 78),Z594,Z594⟩,⟨(R u87 Z1600 87),Z7133,(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u109 (R u107 Z2409 107) 109),Z3506⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z982 91),(R Z6286 u16 16),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1886,(R Z7349 u16 16),Z1886,Z1886⟩,(R u49 Z2682 49)⟩,⟨⟨Z193,(R (R Z4752 u14 14) u78 78),Z193,Z193⟩,⟨(R u94 Z1139 94),(R (R Z6767 u16 16) u88 88),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u120 Z2083 120),(R Z7567 u88 88),(R u120 Z2083 120),(R u120 Z2083 120)⟩,Z2942⟩,⟨⟨Z384,(R (R Z5077 u14 14) u78 78),Z384,Z384⟩,⟨(R u91 Z1410 91),(R Z6927 u16 16),(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u43 Z2251 43),(R u128 Z3294 128)⟩,⟨⟨Z618,Z5407,Z618,Z618⟩,⟨Z1625,Z7196,Z1625,Z1625⟩,(R u49 Z2493 49),Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4052 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,(R Z6356 u88 88),Z1005,Z1005⟩,⟨Z1963,(R Z7379 u16 16),Z1963,Z1963⟩,Z2751⟩,⟨⟨(R Z268 u14 14),Z4789,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R u87 Z1197 87) u88 88),Z6800,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7628,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R u65 Z449 65),(R (R Z5101 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1456,Z6965,Z1456,Z1456⟩,(R u109 Z2314 109),Z3352⟩,⟨⟨Z772,Z5781,Z772,Z772⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7242,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2517 113),Z3672⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4160 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1040 u88 88),Z6518,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1992,(R Z7423 u88 88),Z1992,Z1992⟩,(R u120 Z2776 120)⟩,⟨⟨(R Z299 u78 78),(R (R Z4911 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1280 u27 27),Z6843,(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨(R u43 Z2212 43),Z7691,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u107 Z545 107),(R (R Z5159 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u94 Z1501 94),Z6999,(R u94 Z1501 94),(R u94 Z1501 94)⟩,(R u45 Z2331 45),Z3460⟩,⟨⟨(R Z829 u78 78),Z5978,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1780,(R Z7296 u16 16),Z1780,Z1780⟩,(R u113 Z2549 113),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z934 u90 90),(R Z6234 u16 16),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1861,(R Z7328 u16 16),Z1861,Z1861⟩,Z2628⟩,⟨⟨Z179,Z4562,Z179,Z179⟩,⟨Z1102,(R Z6748 u16 16),Z1102,Z1102⟩,⟨Z2056,Z7477,Z2056,Z2056⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨Z356,(R (R Z5057 u14 14) u78 78),Z356,Z356⟩,⟨(R u91 Z1388 91),Z6911,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u107 Z2238 107),Z7766,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 (R u94 Z3199 94) 128)⟩,⟨⟨Z605,Z5207,Z605,Z605⟩,⟨(R u91 Z1605 91),(R Z7173 u16 16),(R u91 Z1605 91),(R u91 Z1605 91)⟩,Z2435,Z3524⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z992,Z6300,Z992,Z992⟩,⟨(R u45 Z1892 45),(R Z7356 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4759 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1185 87),(R Z6774 u16 16),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2088,(R Z7574 u88 88),Z2088,Z2088⟩,(R u60 (R u26 Z2959 26) 60)⟩,⟨⟨Z394,(R (R Z5082 u14 14) u78 78),Z394,Z394⟩,⟨(R u26 Z1424 26),(R Z6934 u88 88),(R u26 Z1424 26),(R u26 Z1424 26)⟩,(R u107 Z2272 107),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R u109 Z660 109),Z5730,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7215 u88 88),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2505 49),Z3616⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1017,Z6422,Z1017,Z1017⟩,⟨Z1976,(R Z7389 u16 16),Z1976,Z1976⟩,(R Z2758 u56 56)⟩,⟨⟨(R Z273 u14 14),Z4805,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1213,Z6814,Z1213,Z1213⟩,⟨Z2176,(R Z7639 u88 88),Z2176,Z2176⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨(R u26 Z479 26),(R (R Z5142 u14 14) u78 78),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1478,(R Z6971 u88 88),Z1478,Z1478⟩,(R u109 Z2319 109),Z3372⟩,⟨⟨Z776,Z5806,Z776,Z776⟩,⟨Z1755,Z7251,Z1755,Z1755⟩,(R u113 Z2521 113),Z3684⟩⟩,⟨⟨⟨Z141,(R (R Z4169 u14 14) u78 78),Z141,Z141⟩,⟨(R Z1064 u23 23),Z6554,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2017,(R Z7429 u88 88),Z2017,Z2017⟩,Z2787⟩,⟨⟨Z328,(R (R Z4915 u14 14) u78 78),Z328,Z328⟩,⟨Z1299,Z6863,Z1299,Z1299⟩,⟨(R u43 Z2221 43),Z7710,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z5166 u14 14) u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u94 (R (R Z1566 u78 78) u90 90) 94),Z7025,(R u94 (R (R Z1566 u78 78) u90 90) 94),(R u94 (R (R Z1566 u78 78) u90 90) 94)⟩,(R u45 Z2337 45),Z3465⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6034,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1789 43),(R Z7301 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2553 113),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z960 u27 27),(R Z6244 u16 16),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1873,(R (R Z7335 u16 16) u88 88),Z1873,Z1873⟩,(R Z2651 u56 56)⟩,⟨⟨Z185,Z4628,Z185,Z185⟩,⟨Z1111,Z6753,Z1111,Z1111⟩,⟨Z2064,(R Z7501 u88 88),Z2064,Z2064⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z363,(R (R Z5064 u14 14) u78 78),Z363,Z363⟩,⟨(R u91 Z1394 91),(R Z6918 u16 16),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u43 Z2243 43),Z7828,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3232 u64 64)⟩,⟨⟨Z610,Z5374,Z610,Z610⟩,⟨(R u91 Z1611 91),(R Z7178 u16 16),(R u91 Z1611 91),(R u91 Z1611 91)⟩,(R (R Z2459 u16 16) u64 64),Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z996,Z6308,Z996,Z996⟩,⟨(R u109 Z1930 109),(R Z7360 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z231 65),(R (R Z4763 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1189 87),Z6779,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u120 Z2092 120),Z7586,(R u120 Z2092 120),(R u120 Z2092 120)⟩,Z2989⟩,⟨⟨(R Z403 u88 88),(R (R Z5091 u14 14) u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u60 (R u26 Z1428 26) 60),Z6944,(R u60 (R u26 Z1428 26) 60),(R u60 (R u26 Z1428 26) 60)⟩,(R u45 Z2299 45),Z3319⟩,⟨⟨Z724,Z5756,Z724,Z724⟩,⟨(R u128 (R u94 Z1655 94) 128),Z7225,(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,(R u113 Z2509 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4128 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1024,Z6438,Z1024,Z1024⟩,⟨Z1984,Z7401,Z1984,Z1984⟩,(R u120 Z2763 120)⟩,⟨⟨Z285,Z4868,Z285,Z285⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z6824 u88 88),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2199,(R Z7650 u88 88),Z2199,Z2199⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z507 u78 78),(R (R Z5148 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u94 Z1493 94),(R Z6977 u88 88),(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u109 Z2323 109),Z3380⟩,⟨⟨Z811,Z5838,Z811,Z811⟩,⟨Z1770,Z7274,Z1770,Z1770⟩,(R u49 Z2525 49),Z3710⟩⟩,⟨⟨⟨Z161,(R (R Z4182 u14 14) u78 78),Z161,Z161⟩,⟨(R u87 Z1070 87),Z6694,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2022,Z7436,Z2022,Z2022⟩,(R u120 (R u87 Z2817 87) 120)⟩,⟨⟨Z333,Z4942,Z333,Z333⟩,⟨(R u26 Z1311 26),Z6872,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2225 43),Z7723,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3145 109)⟩,⟨⟨Z565,(R (R Z5172 u14 14) u78 78),Z565,Z565⟩,⟨(R u94 (R (R Z1570 u78 78) u90 90) 94),(R Z7055 u16 16),(R u94 (R (R Z1570 u78 78) u90 90) 94),(R u94 (R (R Z1570 u78 78) u90 90) 94)⟩,(R u109 Z2360 109),Z3491⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6050,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1827 107),(R Z7305 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2557 113),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z971 91),(R Z6264 u16 16),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1879,(R (R Z7339 u16 16) u88 88),Z1879,Z1879⟩,(R u120 Z2667 120)⟩,⟨⟨Z189,Z4732,Z189,Z189⟩,⟨(R u94 Z1129 94),Z6762,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2079,(R Z7510 u88 88),Z2079,Z2079⟩,(R u113 Z2924 113)⟩,⟨⟨Z372,(R (R Z5068 u14 14) u78 78),Z372,Z372⟩,⟨(R u91 Z1401 91),(R Z6922 u16 16),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u43 Z2247 43),Z7844,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u128 Z3241 128)⟩,⟨⟨Z614,Z5381,Z614,Z614⟩,⟨(R u91 (R u87 Z1615 87) 91),Z7189,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,(R u128 Z2481 128),Z3555⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4016,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1001,Z6336,Z1001,Z1001⟩,⟨Z1956,(R Z7373 u16 16),Z1956,Z1956⟩,Z2731⟩,⟨⟨(R u65 Z239 65),Z4769,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1193 87),Z6787,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2097,Z7614,Z2097,Z2097⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z5095 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1433 60),(R Z6959 u88 88),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u45 Z2310 45),Z3326⟩,⟨⟨(R Z749 u16 16),Z5768,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u128 Z1670 128),(R Z7233 u88 88),(R u128 Z1670 128),(R u128 Z1670 128)⟩,(R u113 Z2513 113),Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4148 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1035,(R Z6478 u88 88),Z1035,Z1035⟩,⟨Z1988,Z7413,Z1988,Z1988⟩,(R u120 Z2772 120)⟩,⟨⟨(R Z295 u78 78),Z4903,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1227 u56 56),Z6833,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2203,(R Z7671 u88 88),Z2203,Z2203⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z5152 u14 14) u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u94 Z1497 94),Z6986,(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u109 Z2327 109),Z3434⟩,⟨⟨(R Z824 u78 78),Z5956,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1775,Z7288,Z1775,Z1775⟩,(R u49 Z2529 49),Z3735⟩⟩,⟨⟨⟨Z166,(R (R Z4187 u14 14) u78 78),Z166,Z166⟩,⟨(R u87 Z1082 87),(R Z6715 u16 16),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2046,Z7440,Z2046,Z2046⟩,(R u120 Z2821 120)⟩,⟨⟨(R u87 Z340 87),Z5012,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1321 26),Z6895,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2229 107),Z7752,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3153⟩,⟨⟨(R Z587 u16 16),(R (R Z5178 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1576,Z7071,Z1576,Z1576⟩,(R u45 (R u43 Z2383 43) 45),Z3500⟩,⟨⟨Z906,Z6082,Z906,Z906⟩,⟨Z1837,(R Z7315 u16 16),Z1837,Z1837⟩,(R u49 Z2576 49),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3817,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z931 u90 90),Z6182,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1856,(R Z7322 u16 16),Z1856,Z1856⟩,(R u113 Z2605 113)⟩,⟨⟨Z175,Z4338,Z175,Z175⟩,⟨Z1098,(R Z6732 u16 16),Z1098,Z1098⟩,⟨Z2051,Z7449,Z2051,Z2051⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z348,Z5045,Z348,Z348⟩,⟨(R (R u26 Z1329 26) u30 30),(R Z6905 u88 88),(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨(R u107 Z2235 107),Z7761,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u128 (R u94 Z3188 94) 128)⟩,⟨⟨Z596,(R (R Z5192 u14 14) u78 78),Z596,Z596⟩,⟨Z1601,Z7135,Z1601,Z1601⟩,(R u109 (R u107 Z2419 107) 109),Z3517⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,(R Z6288 u16 16),Z989,Z989⟩,⟨Z1887,(R Z7351 u16 16),Z1887,Z1887⟩,(R u49 Z2688 49)⟩,⟨⟨(R u1 Z195 1),(R (R Z4753 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,(R Z6769 u16 16),Z1140,Z1140⟩,⟨(R u120 Z2085 120),(R Z7568 u88 88),(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z2946⟩,⟨⟨Z386,(R (R Z5078 u14 14) u78 78),Z386,Z386⟩,⟨(R u91 Z1411 91),(R Z6928 u16 16),(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u60 (R u43 Z2252 43) 60),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨(R u45 Z634 45),Z5473,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1630,Z7198,Z1630,Z1630⟩,(R u49 Z2495 49),Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4088,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1006,(R Z6402 u88 88),Z1006,Z1006⟩,⟨Z1965,(R Z7384 u16 16),Z1965,Z1965⟩,Z2754⟩,⟨⟨Z270,Z4791,Z270,Z270⟩,⟨(R (R u87 Z1198 87) u88 88),Z6801,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7633 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z455,(R (R Z5138 u14 14) u78 78),Z455,Z455⟩,⟨(R (R Z1465 u90 90) u124 124),Z6966,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u109 Z2315 109),Z3353⟩,⟨⟨Z773,Z5788,Z773,Z773⟩,⟨Z1731,Z7244,Z1731,Z1731⟩,(R u113 Z2518 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4164 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1041 u88 88),Z6520,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1993,(R Z7424 u88 88),Z1993,Z1993⟩,Z2777⟩,⟨⟨Z300,(R (R Z4912 u14 14) u78 78),Z300,Z300⟩,⟨(R u91 Z1292 91),Z6844,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u43 Z2213 43),Z7693,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u107 Z547 107),(R (R Z5160 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1518,Z7018,Z1518,Z1518⟩,(R u45 Z2332 45),Z3462⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5984 u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1781,(R Z7297 u16 16),Z1781,Z1781⟩,(R u113 Z2550 113),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R Z6236 u16 16),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1862,(R Z7330 u16 16),Z1862,Z1862⟩,(R u60 Z2636 60)⟩,⟨⟨Z181,Z4592,Z181,Z181⟩,⟨Z1105,Z6749,Z1105,Z1105⟩,⟨Z2058,Z7484,Z2058,Z2058⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨Z357,(R (R Z5058 u14 14) u78 78),Z357,Z357⟩,⟨(R u91 Z1389 91),Z6913,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u107 Z2239 107),Z7819,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 (R u94 Z3200 94) 128)⟩,⟨⟨Z607,Z5319,Z607,Z607⟩,⟨(R u87 Z1606 87),(R Z7175 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R Z2456 u64 64),Z3525⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z993,(R Z6302 u88 88),Z993,Z993⟩,⟨(R u109 Z1918 109),(R Z7357 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z225 65),(R (R Z4760 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1186 87),(R Z6775 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u120 Z2089 120),(R Z7576 u88 88),(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R u60 (R u26 Z2962 26) 60)⟩,⟨⟨Z397,(R (R Z5083 u14 14) u78 78),Z397,Z397⟩,⟨(R u26 Z1425 26),Z6935,(R u26 Z1425 26),(R u26 Z1425 26)⟩,(R u107 Z2273 107),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R u109 Z663 109),Z5746,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z7216,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2506 113),Z3618⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4122 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1018,Z6426,Z1018,Z1018⟩,⟨Z1979,(R Z7393 u16 16),Z1979,Z1979⟩,Z2759⟩,⟨⟨Z276,Z4859,Z276,Z276⟩,⟨Z1215,(R Z6818 u88 88),Z1215,Z1215⟩,⟨Z2178,(R Z7641 u88 88),Z2178,Z2178⟩,(R u107 Z3042 107)⟩,⟨⟨Z489,(R (R Z5143 u14 14) u78 78),Z489,Z489⟩,⟨Z1479,(R Z6972 u88 88),Z1479,Z1479⟩,(R u109 Z2320 109),Z3373⟩,⟨⟨Z808,Z5816,Z808,Z808⟩,⟨Z1756,Z7253,Z1756,Z1756⟩,Z2522,Z3688⟩⟩,⟨⟨⟨Z158,(R (R Z4170 u14 14) u78 78),Z158,Z158⟩,⟨(R Z1065 u23 23),Z6556,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2018,(R Z7430 u88 88),Z2018,Z2018⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨(R u87 Z329 87),(R (R Z4916 u14 14) u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1305 u90 90),Z6869,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2222 43),Z7714,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u107 Z556 107),(R (R Z5167 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u94 (R Z1567 u90 90) 94),Z7027,(R u94 (R Z1567 u90 90) 94),(R u94 (R Z1567 u90 90) 94)⟩,(R u109 Z2356 109),Z3467⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6042,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1815 107),(R Z7302 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2554 113),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 (R u87 Z967 87) 91),(R (R Z6248 u16 16) u88 88),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1875,(R (R Z7336 u16 16) u88 88),Z1875,Z1875⟩,(R u120 Z2660 120)⟩,⟨⟨Z186,Z4632,Z186,Z186⟩,⟨Z1114,Z6754,Z1114,Z1114⟩,⟨Z2067,(R Z7502 u88 88),Z2067,Z2067⟩,Z2893⟩,⟨⟨Z365,(R (R Z5065 u14 14) u78 78),Z365,Z365⟩,⟨(R u91 Z1395 91),(R Z6919 u16 16),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u43 Z2244 43),Z7830,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3234 u64 64)⟩,⟨⟨Z611,Z5375,Z611,Z611⟩,⟨(R u87 Z1612 87),(R Z7184 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R (R Z2460 u16 16) u64 64),Z3550⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z998,Z6310,Z998,Z998⟩,⟨Z1939,(R Z7370 u16 16),Z1939,Z1939⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4766 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1190 87),(R Z6781 u88 88),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2093,Z7593,Z2093,Z2093⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z404 u88 88),(R (R Z5092 u14 14) u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u60 (R u26 Z1429 26) 60),Z6946,(R u60 (R u26 Z1429 26) 60),(R u60 (R u26 Z1429 26) 60)⟩,(R u45 Z2300 45),Z3320⟩,⟨⟨(R Z746 u16 16),Z5759,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u94 Z1663 94),(R Z7227 u88 88),(R u94 Z1663 94),(R u94 Z1663 94)⟩,(R u113 Z2510 113),Z3633⟩⟩,⟨⟨⟨Z87,(R (R Z4130 u14 14) u78 78),Z87,Z87⟩,⟨Z1029,Z6442,Z1029,Z1029⟩,⟨Z1985,Z7406,Z1985,Z1985⟩,(R u120 Z2764 120)⟩,⟨⟨Z286,Z4881,Z286,Z286⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z6825 u88 88),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2200,(R Z7667 u88 88),Z2200,Z2200⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z5149 u14 14) u78 78),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u94 Z1494 94),(R Z6978 u88 88),(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u109 Z2324 109),Z3388⟩,⟨⟨Z812,Z5842,Z812,Z812⟩,⟨Z1771,Z7276,Z1771,Z1771⟩,(R u49 Z2526 49),Z3713⟩⟩,⟨⟨⟨Z162,(R (R Z4184 u14 14) u78 78),Z162,Z162⟩,⟨(R u87 Z1071 87),Z6696,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2038,Z7437,Z2038,Z2038⟩,(R u120 Z2818 120)⟩,⟨⟨(R u87 Z334 87),Z4944,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u26 Z1315 26),Z6879,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2226 107),Z7727,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3147 109)⟩,⟨⟨Z573,(R (R Z5173 u14 14) u78 78),Z573,Z573⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),(R (R Z7056 u16 16) u88 88),(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,(R u109 Z2361 109),Z3495⟩,⟨⟨Z883,Z6058,Z883,Z883⟩,⟨(R u107 Z1828 107),(R Z7307 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2558 113),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,(R Z6269 u16 16),Z972,Z972⟩,⟨Z1883,(R (R Z7340 u16 16) u88 88),Z1883,Z1883⟩,(R u120 Z2673 120)⟩,⟨⟨Z190,(R (R Z4733 u14 14) u78 78),Z190,Z190⟩,⟨(R u94 Z1130 94),(R Z6764 u16 16),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2080,Z7520,Z2080,Z2080⟩,(R u113 Z2928 113)⟩,⟨⟨Z380,(R (R Z5071 u14 14) u78 78),Z380,Z380⟩,⟨(R u91 Z1407 91),(R Z6924 u16 16),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7849,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u128 Z3244 128)⟩,⟨⟨Z615,Z5384,Z615,Z615⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z7190 u88 88),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,Z2483,Z3557⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4032,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1002,Z6342,Z1002,Z1002⟩,⟨Z1959,(R Z7374 u16 16),Z1959,Z1959⟩,Z2734⟩,⟨⟨Z244,Z4776,Z244,Z244⟩,⟨(R u87 Z1194 87),Z6788,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7616,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2997 u90 90)⟩,⟨⟨(R u65 Z437 65),(R (R Z5096 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1444 91),Z6960,(R u91 Z1444 91),(R u91 Z1444 91)⟩,(R u45 Z2311 45),Z3328⟩,⟨⟨Z752,Z5769,Z752,Z752⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7234 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2514 113),Z3653⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4150 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1036 u88 88),(R Z6486 u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1989,Z7416,Z1989,Z1989⟩,(R u120 Z2773 120)⟩,⟨⟨Z296,(R (R Z4904 u14 14) u78 78),Z296,Z296⟩,⟨Z1254,Z6835,Z1254,Z1254⟩,⟨Z2204,(R Z7678 u88 88),Z2204,Z2204⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z512,(R (R Z5155 u14 14) u78 78),Z512,Z512⟩,⟨(R u94 Z1498 94),Z6988,(R u94 Z1498 94),(R u94 Z1498 94)⟩,(R u109 Z2328 109),Z3436⟩,⟨⟨(R Z825 u78 78),(R Z5968 u16 16),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1777,(R Z7293 u16 16),Z1777,Z1777⟩,(R u49 Z2530 49),Z3756⟩⟩,⟨⟨⟨Z167,(R (R Z4188 u14 14) u78 78),Z167,Z167⟩,⟨(R u87 Z1083 87),Z6718,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2047,Z7441,Z2047,Z2047⟩,(R u120 (R u87 Z2822 87) 120)⟩,⟨⟨(R u87 Z342 87),Z5023,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1322 26),Z6897,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2230 107),Z7754,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3158⟩,⟨⟨(R Z588 u16 16),(R (R Z5181 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1582,(R Z7112 u88 88),Z1582,Z1582⟩,(R u45 (R u43 Z2393 43) 45),Z3501⟩,⟨⟨Z921,Z6094,Z921,Z921⟩,⟨Z1847,(R Z7316 u16 16),Z1847,Z1847⟩,(R u49 Z2579 49),Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25532 ok25532)
