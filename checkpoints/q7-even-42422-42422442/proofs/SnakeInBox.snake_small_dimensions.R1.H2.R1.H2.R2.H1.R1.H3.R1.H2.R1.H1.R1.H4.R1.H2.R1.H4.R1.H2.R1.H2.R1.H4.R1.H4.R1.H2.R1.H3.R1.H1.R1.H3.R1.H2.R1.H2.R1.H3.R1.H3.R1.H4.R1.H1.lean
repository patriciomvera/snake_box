import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s43857 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980385985) (lf 129755526299716) (lf 57349)) (node (lf 12550627475) (lf 900827139401121836) (lf 12550627475) (lf 12550627475)) (node (lf 12819325087) (lf 7084387486198430908456) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956932425629850) (lf 87970325856268) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 79790579942186610048679940) (lf 3211569) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1324114368157466630) (lf 1008922871206674467) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128106595147913) (lf 7822320309438543102010) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693637) (lf 9529851918) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 59926403964965) (lf 8265042144118633463824) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532684431) (lf 9371954912317672259668) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127639757) (lf 114359947362352) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5704458261) (lf 1008913528579162128) (lf 5704458261) (lf 5704458261)) (node (lf 12416606375) (lf 7822347312344609701912) (lf 12416606375) (lf 12416606375)) (node (lf 974937) (lf 16376291444) (lf 974937) (lf 974937)) (node (lf 1040503) (lf 101166210285606) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1335443) (lf 3195149) (lf 1335443) (lf 1335443)) (node (lf 88521357615247) (lf 1008908582051905594) (lf 88521357615247) (lf 88521357615247)) (node (lf 1597507) (lf 9371864816135868874792) (lf 1597507) (lf 1597507)) (node (lf 16980353237) (lf 747674507178983436) (lf 16980353237) (lf 16980353237))) (node (node (lf 110511187370117) (lf 3375425) (lf 110511187370117) (lf 110511187370117)) (node (lf 26940786663433) (lf 1144052856904466556) (lf 26940786663433) (lf 26940786663433)) (node (lf 7181295691) (lf 9371954898024021098554) (lf 7181295691) (lf 7181295691)) (node (lf 7449927751) (lf 9002749779680795328532) (lf 7449927751) (lf 7449927751))) (node (node (lf 113810124955787) (lf 3244397) (lf 113810124955787) (lf 113810124955787)) (node (lf 1062944631225090188) (lf 6346391613663047041048) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750363153) (lf 1098994316951322636) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438291535) (lf 15570567272) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1677910023) (lf 1008895936929988632) (lf 1677910023) (lf 1677910023)) (node (lf 4362543145) (lf 9297915704756752678942) (lf 4362543145) (lf 4362543145)) (node (lf 1728711) (lf 738678308946083848) (lf 1728711) (lf 1728711)) (node (lf 8523849851) (lf 8707691958588081111082) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11074084997) (lf 3473689) (lf 11074084997) (lf 11074084997)) (node (lf 123708011454617) (lf 1008911876090232867) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907571875973) (lf 9371783753541599313964) (lf 125907571875973) (lf 125907571875973)) (node (lf 1585320401457315920) (lf 1062926485121531916) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9597722763) (lf 3490121) (lf 9597722763) (lf 9597722763)) (node (lf 101716168335525) (lf 7822131135164449013776) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114947140) (lf 9371873836529263165504) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257865) (lf 114359142055956) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398541) (lf 3187075) (lf 44533509398541) (lf 44533509398541)) (node (lf 130854635749518) (lf 9371702677753190219800) (lf 130854635749518) (lf 130854635749518)) (node (lf 14027432137) (lf 129757338665068) (lf 14027432137) (lf 14027432137)) (node (lf 1958121) (lf 8560036937906308562980) (lf 1958121) (lf 1958121))) (node (node (lf 10330573011789929414664) (lf 900827138461597726) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11585104751532957909018) (lf 9297996769550045495326) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 729161) (lf 8560036922513145774088) (lf 729161) (lf 729161)) (node (lf 9372081034555501134010) (lf 1098979471933243440) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 9597689991) (lf 3195173) (lf 9597689991) (lf 9597689991)) (node (lf 1351717) (lf 1144024269602144328) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 7822347323339725979692) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990887) (lf 8707800028486463782924) (lf 1990887) (lf 1990887))) (node (node (lf 42334217707533) (lf 3375445) (lf 42334217707533) (lf 42334217707533)) (node (lf 10994736881380184383522) (lf 9297933711458680799248) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130306960629901) (lf 9372081006510169096264) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726091) (lf 11141382182) (lf 15906726091) (lf 15906726091))) (node (node (lf 720655664502898824) (lf 123158389325859) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825623077) (lf 9371783742546483036184) (lf 3825623077) (lf 3825623077)) (node (lf 64327135043605) (lf 14966669354) (lf 64327135043605) (lf 64327135043605)) (node (lf 958579) (lf 114360215797796) (lf 958579) (lf 958579))) (node (node (lf 6789122479188201341064) (lf 878304193193394216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823350956091) (lf 8265069173412979130398) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007643) (lf 130851011411976) (lf 1007643) (lf 1007643)) (node (lf 14093884496544902529118) (lf 9003074055346641010738) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 129756331606096) (lf 77978150488493595035746308)) (node (lf 1279072873453092876) (lf 1135001675037114412) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 17114325151) (lf 9371783751342576058408) (lf 17114325151) (lf 17114325151)) (node (lf 8389402717) (lf 1062937482385784844) (lf 8389402717) (lf 8389402717))) (node (node (lf 79791760605869320014209030) (lf 3309875) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11342766215) (lf 1135023662652096579) (lf 11342766215) (lf 11342766215)) (node (lf 128106595131529) (lf 7822338323837052616762) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 114358739402766) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961593089371192508422) (lf 3514795) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 59926672416781) (lf 8265060158517142978576) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125265038) (lf 1004393985495842824) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676941) (lf 11946688562) (lf 15906676941) (lf 15906676941))) (node (node (lf 696341) (lf 878288798956634136) (lf 696341) (lf 696341)) (node (lf 12416508055) (lf 8265096191712208519192) (lf 12416508055) (lf 12416508055)) (node (lf 679959) (lf 720652915320127496) (lf 679959) (lf 679959)) (node (lf 2023667) (lf 114360350015526) (lf 2023667) (lf 2023667)))) (node (node (node (lf 872488965) (lf 3244303) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843104918) (lf 1144016570873266234) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630403) (lf 8265096200508301541416) (lf 1630403) (lf 1630403)) (node (lf 778319) (lf 765688905688498188) (lf 778319) (lf 778319))) (node (node (lf 110512261177481) (lf 3506497) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727112241161) (lf 6862873421732043227152) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 7822320312737077985344) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 7674611227969055965204) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892706439) (lf 3244399) (lf 13892706439) (lf 13892706439)) (node (lf 16040419495) (lf 7526983234382605828120) (lf 16040419495) (lf 16040419495)) (node (lf 12396644407632368042000) (lf 122606553661476) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1648386740300070990) (lf 1098982773421408318) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 10671562903) (lf 1135014318682636312) (lf 10671562903) (lf 10671562903)) (node (lf 466985) (lf 7379472335485979164702) (lf 466985) (lf 466985)) (node (lf 1826967) (lf 855771899257929736) (lf 1826967) (lf 1826967)) (node (lf 8523833459) (lf 129753781469226) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 13221601413) (lf 3391773) (lf 13221601413) (lf 13221601413)) (node (lf 1008911880453079192) (lf 1135012670153392192) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7822338331541218279556) (lf 7822284272944942678060) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843877) (lf 8707664920497642422284) (lf 843877) (lf 843877))) (node (node (lf 10403045515) (lf 3457357) (lf 10403045515) (lf 10403045515)) (node (lf 128105521160359) (lf 6346436645261274316816) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912724082885) (lf 9298167925027583557696) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241449) (lf 9002947938064399990804) (lf 15638241449) (lf 15638241449))) (node (node (lf 10035389090457605750796) (lf 3416479) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737416572945) (lf 7527046284777389129752) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027432081) (lf 90165523906596) (lf 14027432081) (lf 14027432081)) (node (lf 1941713) (lf 8707628904894762926116) (lf 1941713) (lf 1941713))) (node (node (lf 84122774184073) (lf 1008893184392323102) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911211163) (lf 7822284265248361283614) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368585) (lf 828737101985349640) (lf 14564368585) (lf 14564368585)) (node (lf 1711436586065756252) (lf 15570108464) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 11208351879) (lf 11208351879)) (node (lf 125905692598437) (lf 954875276826345539) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120437257) (lf 9298113870836938735660) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925315) (lf 87970460073998) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787531) (lf 3490133) (lf 112709673787531) (lf 112709673787531)) (node (lf 11611234443) (lf 7822257235954015617040) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132620) (lf 9298113888429124780108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943787) (lf 93469226172458) (lf 16040943787) (lf 16040943787))) (node (node (lf 936836693155233928) (lf 878294295977984016) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 7852154917) (lf 7822284261949826400280) (lf 7852154917) (lf 7852154917)) (node (lf 134704738771093) (lf 1826864) (lf 134704738771093) (lf 134704738771093)) (node (lf 958565) (lf 134151425392676) (lf 958565) (lf 958565))) (node (node (lf 7969822190145161576584) (lf 1008898681950502947) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953575611) (lf 9298113863140357341214) (lf 12953575611) (lf 12953575611)) (node (lf 1810635) (lf 6272532573176966791180) (lf 1810635) (lf 1810635)) (node (lf 17114816759) (lf 127555697705016) (lf 17114816759) (lf 17114816759))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 130857722298476) (lf 1335429)) (node (lf 156136825323532) (lf 1144021519279570988) (lf 156136825323532) (lf 156136825323532)) (node (lf 175926223028280) (lf 7822284270745919422504) (lf 175926223028280) (lf 175926223028280)) (node (lf 761941) (lf 6272631652368769122316) (lf 761941) (lf 761941))) (node (node (lf 110510650499207) (lf 3522869) (lf 110510650499207) (lf 110510650499207)) (node (lf 1892519) (lf 1144030866671910996) (lf 1892519) (lf 1892519)) (node (lf 8560262142083443769540) (lf 7822347331036307374138) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 8707745986390446866446) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731956875) (lf 3342691) (lf 9731956875) (lf 9731956875)) (node (lf 95119232770189) (lf 9371873810140984098832) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 14966390792) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906480301) (lf 936849888300892216) (lf 15906480301) (lf 15906480301))) (node (node (lf 954846693886673028) (lf 878304192119652376) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16577454247) (lf 9371954879332323426328) (lf 16577454247) (lf 16577454247)) (node (lf 581655) (lf 76974940848136) (lf 581655) (lf 581655)) (node (lf 7986913385) (lf 8707745999584586399782) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1409392645) (lf 3408145) (lf 1409392645) (lf 1409392645)) (node (lf 88521357598865) (lf 918839888039215168) (lf 88521357598865) (lf 88521357598865)) (node (lf 97926681115943860034904130) (lf 9371954888128416448552) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1827023) (lf 7674611223571009454092) (lf 1827023) (lf 1827023))) (node (node (lf 7379454313395251101828) (lf 3195205) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833158153) (lf 8264825971336519286800) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634004080183119200394) (lf 7600977398250670227520) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 9932505108) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 3252619) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819161231) (lf 9297870665461944008728) (lf 12819161231) (lf 12819161231)) (node (lf 114912858316945) (lf 101165807853624) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718439) (lf 1062977066146562152) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237139) (lf 1144021517937393688) (lf 1237139) (lf 1237139)) (node (lf 3825541145) (lf 8264916051025648255006) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002143725928598) (lf 1098966279136378888) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980599027) (lf 8707800044979138199594) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 7231862348606289805445) (lf 3522845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 303139) (lf 918844288233209928) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 7527172396562072010796) (lf 1630279) (lf 1630279)) (node (lf 843811) (lf 9002839847275296391180) (lf 843811) (lf 843811))) (node (node (lf 7453250302387237781643) (lf 3440975) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128105521160329) (lf 7822176171160722800656) (lf 128105521160329) (lf 128105521160329)) (node (lf 130305886871693) (lf 9298077857433082495048) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 828752502127525924) (lf 1925227) (lf 1925227))) (node (node (lf 114908697059469) (lf 3359103) (lf 114908697059469) (lf 114908697059469)) (node (lf 1369129474381381648) (lf 9371720692151699734552) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 15101206673) (lf 14966620196) (lf 15101206673) (lf 15101206673)) (node (lf 16577896691) (lf 1044925280483147812) (lf 16577896691) (lf 16577896691))) (node (node (lf 88520954912905) (lf 1134996726899245086) (lf 88520954912905) (lf 88520954912905)) (node (lf 855786745484361882) (lf 7822320294045380313118) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564270233) (lf 97865662087176) (lf 14564270233) (lf 14564270233)) (node (lf 16980599021) (lf 936856480001851440) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 7305658333200028598407) (lf 3408169) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1026915284316102818) (lf 1144026463994478627) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 99135164195684672269221896) (lf 9372080991117006307372) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1597603) (lf 1044923084010487822) (lf 1597603) (lf 1597603))) (node (node (lf 112711552868493) (lf 3490135) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550758539) (lf 7379562399781945344016) (lf 12550758539) (lf 12550758539)) (node (lf 61028331806795) (lf 9372081008709192351820) (lf 61028331806795) (lf 61028331806795)) (node (lf 1941613) (lf 882798996190953514) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 864780748316999696) (lf 10134659219) (lf 10134659219)) (node (lf 7852204053) (lf 7822320290746845429784) (lf 7852204053) (lf 7852204053)) (node (lf 134704470204565) (lf 12348710968) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 765703199339659302) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 221203) (lf 1134999476013858856) (lf 221203) (lf 221203)) (node (lf 12953575583) (lf 9372080983420424912926) (lf 12953575583) (lf 12953575583)) (node (lf 2056415) (lf 6272559594774731063308) (lf 2056415) (lf 2056415)) (node (lf 2089213) (lf 8560226100085774745656) (lf 2089213) (lf 2089213))))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 8781713136357328388164) (lf 1597575)) (node (lf 10551960982613777399830) (lf 918841538850160698) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575609) (lf 9371846801737359360040) (lf 12953575609) (lf 12953575609)) (node (lf 15101305045) (lf 8707601870102859120652) (lf 15101305045) (lf 15101305045))) (node (node (lf 84122371432581) (lf 3522875) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833174565) (lf 1135030264486920288) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 8265096210403906191418) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 882793497827508244) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671497359) (lf 3309929) (lf 10671497359) (lf 10671497359)) (node (lf 95119165653132) (lf 9298167898639304491024) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750412305) (lf 950360685840629772) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127393965) (lf 1098979474886524984) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 116558434312324) (lf 918841536568459288) (lf 116558434312324) (lf 116558434312324)) (node (lf 1107986675349635222) (lf 7084306415907579953182) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1827033) (lf 720654014831771656) (lf 1827033) (lf 1827033)) (node (lf 1693418338862694456) (lf 936842186350526506) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 4630683653) (lf 3522833) (lf 4630683653) (lf 4630683653)) (node (lf 123705863954577) (lf 954868679756480547) (lf 123705863954577) (lf 123705863954577)) (node (lf 117111747322053) (lf 7600896322462261133356) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 9395634188) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 3375433) (lf 1006739467) (lf 1006739467)) (node (lf 57728186064937) (lf 6346391609265000529936) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928820162629) (lf 9371864829330008408128) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047258185) (lf 101165002326036) (lf 7047258185) (lf 7047258185))) (node (node (lf 44531361898505) (lf 3449251) (lf 44531361898505) (lf 44531361898505)) (node (lf 104465014505614) (lf 7084306412609045069848) (lf 104465014505614) (lf 104465014505614)) (node (lf 15101206735) (lf 1826976) (lf 15101206735) (lf 15101206735)) (node (lf 2089199) (lf 747687701318516772) (lf 2089199) (lf 2089199))) (node (node (lf 1253401) (lf 837759151492251678) (lf 1253401) (lf 1253401)) (node (lf 106115288604825) (lf 7379535385880762466334) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973385241) (lf 8560027915313891016712) (lf 5973385241) (lf 5973385241)) (node (lf 17114816747) (lf 1098976173398310960) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4764803079) (lf 3473695) (lf 4764803079) (lf 4764803079)) (node (lf 1351843) (lf 1135017065582231587) (lf 1351843) (lf 1351843)) (node (lf 13490512007) (lf 7822338316140471222316) (lf 13490512007) (lf 13490512007)) (node (lf 1990885) (lf 129751768203276) (lf 1990885) (lf 1990885))) (node (node (lf 5167489035) (lf 3211601) (lf 5167489035) (lf 5167489035)) (node (lf 8560118005452542083208) (lf 6862963493724590800912) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306155323533) (lf 9298113886230101524552) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960523) (lf 1062939682751217700) (lf 7449960523) (lf 7449960523))) (node (node (lf 88520417976457) (lf 3473791) (lf 88520417976457) (lf 88520417976457)) (node (lf 12550824083) (lf 7600896311467144855576) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 1004403883113906214) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 101166076067876) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715631349897) (lf 1144021518340046878) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126002723126591642) (lf 7822338308443889827870) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761883) (lf 107761266884616) (lf 761883) (lf 761883)) (node (lf 16980484317) (lf 101167015591986) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 22541666230281) (lf 3309867) (lf 22541666230281) (lf 22541666230281)) (node (lf 1368103) (lf 954876383787122766) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 7822284280641524072506) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852597349) (lf 8707601871202370748430) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046280383705464964) (lf 3490139) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 8265006115321614434320) (lf 26941055131685) (lf 26941055131685)) (node (lf 100948774286038799349235726) (lf 9298167932724164952142) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429720636300764741676) (lf 97867272699952) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7748434236364146507923) (lf 918841536031588368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460663029780) (lf 7822338305145354944536) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 9002984002601856041108) (lf 14161576004) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 138554908754132) (lf 11140464678) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 3959644171) (lf 837764093187670060) (lf 3959644171) (lf 3959644171)) (node (lf 140200686117023) (lf 7822194198753371848744) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728667) (lf 81373255860236) (lf 1728667) (lf 1728667)) (node (lf 2089153) (lf 127556100358206) (lf 2089153) (lf 2089153)))))) (node (node (node (node (node (lf 90117) (lf 1843393) (lf 130855037943876) (lf 90117)) (node (lf 12550627467) (lf 954870334929666092) (lf 12550627467) (lf 12550627467)) (node (lf 140200551866527) (lf 7822257249148155150376) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810525) (lf 10738565132) (lf 1810525) (lf 1810525))) (node (node (lf 79791760533807327459983364) (lf 3244337) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384615) (lf 1008922871206674499) (lf 1384615) (lf 1384615)) (node (lf 128107132035269) (lf 8265042167208377647162) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693605) (lf 1062927584633159694) (lf 7315693605) (lf 7315693605))) (node (node (lf 43432789811215) (lf 3440993) (lf 43432789811215) (lf 43432789811215)) (node (lf 59926403964941) (lf 9298059812248247402512) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297862) (lf 9372081013107238862932) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127639725) (lf 127554087092272) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46730922074117) (lf 1135014318145765392) (lf 46730922074117) (lf 46730922074117)) (node (lf 16577405107) (lf 8265069170114444247064) (lf 16577405107) (lf 16577405107)) (node (lf 729111) (lf 16375513183) (lf 729111) (lf 729111)) (node (lf 974951) (lf 7674674288259443916838) (lf 974951) (lf 974951)))) (node (node (node (lf 1597587) (lf 3326221) (lf 1597587) (lf 1597587)) (node (lf 105014166282395) (lf 1008913531397734458) (lf 105014166282395) (lf 105014166282395)) (node (lf 565315) (lf 8265069178910537269288) (lf 565315) (lf 565315)) (node (lf 16980353229) (lf 91268860657676) (lf 16980353229) (lf 16980353229))) (node (node (lf 110512261111941) (lf 3408193) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727649128487) (lf 5829855753602429288464) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214667) (lf 9372080998813587701818) (lf 5302214667) (lf 5302214667)) (node (lf 7449927719) (lf 91269397528596) (lf 7449927719) (lf 7449927719))) (node (node (lf 13892706443) (lf 3342701) (lf 13892706443) (lf 13892706443)) (node (lf 129753983254668) (lf 6862900447727854010392) (lf 129753983254668) (lf 129753983254668)) (node (lf 12396576851988690042896) (lf 116008409235476) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1648386740300103782) (lf 15839002732) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 2080563219) (lf 1008889885857701912) (lf 2080563219) (lf 2080563219)) (node (lf 4362543129) (lf 9371702681051725103134) (lf 4362543129) (lf 4362543129)) (node (lf 2023635) (lf 765699906710355976) (lf 2023635) (lf 2023635)) (node (lf 8389615731) (lf 107763548586026) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 13221568645) (lf 3490073) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454609) (lf 1008911880586788928) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377247941) (lf 7379562415175108132908) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101304993) (lf 1071933684510490636) (lf 15101304993) (lf 15101304993))) (node (node (lf 10403029131) (lf 3162443) (lf 10403029131) (lf 10403029131)) (node (lf 92919941079177) (lf 8264852992934283558928) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344237589254090412032012) (lf 8265096213702441074752) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257833) (lf 129752305074196) (lf 15638257833) (lf 15638257833))) (node (node (lf 44533509398537) (lf 3219847) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416605737) (lf 6862963498122637312024) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724066449) (lf 130856850292846) (lf 114912724066449) (lf 114912724066449)) (node (lf 1958097) (lf 8707610890496253411364) (lf 1958097) (lf 1958097))) (node (node (lf 10330573028832560988180) (lf 918841536971112478) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11585104751532957843482) (lf 9371783745845017919518) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 5973286937) (lf 765686706665242632) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 12751192112) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134560903) (lf 3227941) (lf 10134560903) (lf 10134560903)) (node (lf 3020234789) (lf 927853686511222860) (lf 3020234789) (lf 3020234789)) (node (lf 1646665) (lf 8265069181109560524844) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 9002947933666353479692) (lf 1892547) (lf 1892547))) (node (node (lf 5167751181) (lf 3391829) (lf 5167751181) (lf 5167751181)) (node (lf 10994736873683535806474) (lf 9371720687753653223440) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707854109071898132676) (lf 7822347340931912024140) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 855775199403425830) (lf 15906726059) (lf 15906726059))) (node (node (lf 7674566190327676371080) (lf 878285499884830736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825623061) (lf 7379562404179991855128) (lf 3825623061) (lf 3825623061)) (node (lf 102762974726248130400632900) (lf 116010825220144) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566579) (lf 127554355527716) (lf 8389566579) (lf 8389566579))) (node (node (lf 7969714099905612644488) (lf 864783498371137576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823350956063) (lf 9298086841542593069086) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825608356753915930) (lf 134149546344456) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544902398014) (lf 104465953177656) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 130855843250256) (lf 1106053)) (node (lf 156136825372692) (lf 1135001672419401772) (lf 156136825372692) (lf 156136825372692)) (node (lf 17114325151) (lf 7379562412976084877352) (lf 17114325151) (lf 17114325151)) (node (lf 794717) (lf 1071944681640542220) (lf 794717) (lf 794717))) (node (node (lf 79791760605869320014209028) (lf 3391797) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15503532199) (lf 1135023667417153620) (lf 15503532199) (lf 15503532199)) (node (lf 119311039013001) (lf 8265060181606887161914) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241477) (lf 127552879132686) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961593097067841052682) (lf 3539297) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 59926403915789) (lf 9298077826646756917264) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092016033906830) (lf 74772361117704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676909) (lf 936846589766008882) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108257235091) (lf 837753097467224088) (lf 117108257235091) (lf 117108257235091)) (node (lf 16577405095) (lf 9298113859841822457880) (lf 16577405095) (lf 16577405095)) (node (lf 778311) (lf 6124949611188743929864) (lf 778311) (lf 778311)) (node (lf 17114783975) (lf 127554489745446) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1409359877) (lf 3293455) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140627843104910) (lf 1144021520219095098) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663171) (lf 9298113868637915480104) (lf 1663171) (lf 1663171)) (node (lf 1040479) (lf 6789167508031340363788) (lf 1040479) (lf 1040479))) (node (node (lf 110512261243017) (lf 3522881) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339370061861) (lf 7084234350616960499728) (lf 31339370061861) (lf 31339370061861)) (node (lf 13758980235) (lf 8265042170506912530496) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 8707628896098669903892) (lf 16577847527) (lf 16577847527))) (node (node (lf 13892837519) (lf 3309935) (lf 13892837519) (lf 13892837519)) (node (lf 12819193999) (lf 7600770210677578252312) (lf 12819193999) (lf 12819193999)) (node (lf 114912858317001) (lf 122606687879206) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718443) (lf 936856485370658884) (lf 17114718443) (lf 17114718443))) (node (node (lf 10268893319) (lf 1143997876691820568) (lf 10268893319) (lf 10268893319)) (node (lf 466969) (lf 7527046288075924013086) (lf 466969) (lf 466969)) (node (lf 2023623) (lf 936836692550746120) (lf 2023623) (lf 2023623)) (node (lf 8523833451) (lf 130853293113386) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 11074183301) (lf 3440925) (lf 11074183301) (lf 11074183301)) (node (lf 1008911880453079184) (lf 1135014321366990912) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412634141899923931268) (lf 8265006130714777223212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 9002812825677532119052) (lf 876645) (lf 876645))) (node (node (lf 11476787339) (lf 3490125) (lf 11476787339) (lf 11476787339)) (node (lf 101716168319113) (lf 7084306408210998558736) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724082829) (lf 9371954901322555981888) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108474212521) (lf 9003074038853966594068) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10035389090457605750792) (lf 3441021) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11215908654132547092496) (lf 7822194189957278826520) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101206729) (lf 122606552743972) (lf 15101206729) (lf 15101206729)) (node (lf 1908945) (lf 828752495148138532) (lf 1908945) (lf 1908945))) (node (node (lf 88520954929289) (lf 1008895937332641822) (lf 88520954929289) (lf 88520954929289)) (node (lf 138001528610987) (lf 8265006123018195828766) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368537) (lf 9127198728) (lf 14564368537) (lf 14564368537)) (node (lf 1711436586065690716) (lf 15838576688) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 13355835527) (lf 3227943) (lf 13355835527) (lf 13355835527)) (node (lf 125905424130181) (lf 954875284275494988) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259970569) (lf 9371900847131911159852) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 10738581518) (lf 1925283) (lf 1925283))) (node (node (lf 112711552835723) (lf 3539285) (lf 112711552835723) (lf 112711552835723)) (node (lf 15772000427) (lf 8264979093723850162192) (lf 15772000427) (lf 15772000427)) (node (lf 8707854107422429315212) (lf 9371900864724097204300) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846250155) (lf 801734202898137130) (lf 16846250155) (lf 16846250155))) (node (node (lf 936836693155217544) (lf 878296495001272336) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7852154901) (lf 8265006119719660945432) (lf 7852154901) (lf 7852154901)) (node (lf 134705007206597) (lf 127558314950704) (lf 134705007206597) (lf 134705007206597)) (node (lf 958549) (lf 8707800041680603316260) (lf 958549) (lf 958549))) (node (node (lf 7969822190145161560200) (lf 1008898686447255592) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953575611) (lf 9371900839435329765406) (lf 12953575611) (lf 12953575611)) (node (lf 2056413) (lf 78074720927756) (lf 2056413) (lf 2056413)) (node (lf 17114816703) (lf 129754720993336) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 134156257230956) (lf 1597573)) (node (lf 1302559) (lf 864793393975787578) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 8265006128515753967656) (lf 175926223028272) (lf 175926223028272)) (node (lf 8389369933) (lf 738667307924226060) (lf 8389369933) (lf 8389369933))) (node (node (lf 92919001325703) (lf 3359035) (lf 92919001325703) (lf 92919001325703)) (node (lf 15503515783) (lf 1135030259721961507) (lf 15503515783) (lf 15503515783)) (node (lf 7969930299079227113608) (lf 8265069188806141919290) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 9002947934765865107470) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365063) (lf 3178857) (lf 87420906365063) (lf 87420906365063)) (node (lf 130303739125925) (lf 8265096187314162008080) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523155985) (lf 950340894631034892) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127590605) (lf 1044936279357980728) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 116558434312338) (lf 864780748853870616) (lf 116558434312338) (lf 116558434312338)) (node (lf 855785096216887446) (lf 9372080980121890029592) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 974871) (lf 7674476113383164837896) (lf 974871) (lf 974871)) (node (lf 7852597305) (lf 828755793683021866) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2483134469) (lf 3440913) (lf 2483134469) (lf 2483134469)) (node (lf 106113677910169) (lf 918841539252813888) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681079912863791333380) (lf 9372080988917983051816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2089183) (lf 8707628891700623392780) (lf 2089183) (lf 2089183))) (node (node (lf 7379454317793297612932) (lf 3227973) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57728185999397) (lf 9297843639466133225488) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679437) (lf 7822338327135587500096) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 1098959680723877908) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175854093) (lf 3375481) (lf 26939175854093) (lf 26939175854093)) (node (lf 16040583335) (lf 9371657641756916432920) (lf 16040583335) (lf 16040583335)) (node (lf 123709085573321) (lf 1310803) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911055) (lf 1071984265401319528) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671546503) (lf 756694358199435294) (lf 10671546503) (lf 10671546503)) (node (lf 12953526441) (lf 9297933719155262193694) (lf 12953526441) (lf 12953526441)) (node (lf 1777753) (lf 6125057697579801018376) (lf 1777753) (lf 1777753)) (node (lf 16980599019) (lf 8781713122063677227050) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1105927) (lf 3359007) (lf 1105927) (lf 1105927)) (node (lf 319523) (lf 927851487487967304) (lf 319523) (lf 319523)) (node (lf 5302198343) (lf 8265042159511796252716) (lf 5302198343) (lf 5302198343)) (node (lf 106994141370981130044981282) (lf 107761535320076) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 3457359) (lf 1155085) (lf 1155085)) (node (lf 828755251310133384) (lf 8264898028930557345808) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130306155323589) (lf 9371864833728054919240) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 11007164452) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520417992841) (lf 3383707) (lf 88520417992841) (lf 88520417992841)) (node (lf 11215908654132547092496) (lf 7084387477402337886232) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8265082710607389065360) (lf 1044957720103157796) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16846332147) (lf 1062939679261065252) (lf 16846332147) (lf 16846332147))) (node (node (lf 101715631349909) (lf 1134993975838007326) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126004372998078634) (lf 8265042151815214858270) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1008925627771322520) (lf 101164197019656) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 139105067245805) (lf 1062957271447273520) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1122313) (lf 3457321) (lf 1122313) (lf 1122313)) (node (lf 8412490009117514285188) (lf 1144026466477916236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527523827993837576) (lf 7379562422871689527354) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 8929278100447367282850) (lf 1062937482520002574) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552835717) (lf 3539287) (lf 112711552835717) (lf 112711552835717)) (node (lf 15772115115) (lf 7527136352371890192400) (lf 15772115115) (lf 15772115115)) (node (lf 61028331806735) (lf 8265096221399022469198) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792233005) (lf 1044928582776586282) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10403094675) (lf 864770297789153296) (lf 10403094675) (lf 10403094675)) (node (lf 7852040213) (lf 8265042148516679974936) (lf 7852040213) (lf 7852040213)) (node (lf 9003002018649834406084) (lf 14161477688) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461525) (lf 93469628776486) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 221195) (lf 1144006675268616232) (lf 221195) (lf 221195)) (node (lf 17114341567) (lf 6862963506918730334248) (lf 17114341567) (lf 17114341567)) (node (lf 1826971) (lf 666609713886167052) (lf 1826971) (lf 1826971)) (node (lf 17114833121) (lf 9002947957855609290808) (lf 17114833121) (lf 17114833121))))) (node (node (node (node (lf 1204363) (lf 3293449) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399822) (lf 927848738104918074) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575585) (lf 7822338313941447966760) (lf 12953575585) (lf 12953575585)) (node (lf 15101305037) (lf 8781388846397831544844) (lf 15101305037) (lf 15101305037))) (node (node (lf 92918464454789) (lf 3211583) (lf 92918464454789) (lf 92918464454789)) (node (lf 22542605918217) (lf 1144037461594194016) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 9298113878533520130106) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449944167) (lf 1062937482922655764) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124972175) (lf 3342697) (lf 113810124972175) (lf 113810124972175)) (node (lf 129753983303844) (lf 9371954874934276915216) (lf 129753983303844) (lf 129753983303844)) (node (lf 53331750395977) (lf 9395920908) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 12751994942) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 927848735823216664) (lf 1237015) (lf 1237015)) (node (lf 1107989974287171734) (lf 7527028273677414498334) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1777863) (lf 78074452492296) (lf 1777863) (lf 1777863)) (node (lf 1693418338057388088) (lf 1062942977795948586) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4630814725) (lf 3375385) (lf 4630814725) (lf 4630814725)) (node (lf 123708011454623) (lf 954868685058244672) (lf 123708011454623) (lf 123708011454623)) (node (lf 112713432342661) (lf 7822257251347178405932) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 882782497342357516) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2885787659) (lf 3408201) (lf 2885787659) (lf 2885787659)) (node (lf 57727649128457) (lf 6862900443329807499280) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388872717) (lf 7822347334334842257472) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047258153) (lf 7674674278363839266836) (lf 7047258153) (lf 7047258153))) (node (node (lf 44533509398543) (lf 3473785) (lf 44533509398543) (lf 44533509398543)) (node (lf 130854635782310) (lf 7527028270378879615000) (lf 130854635782310) (lf 130854635782310)) (node (lf 123709085573265) (lf 104464342736958) (lf 123709085573265) (lf 123709085573265)) (node (lf 1958095) (lf 6789149506826970382372) (lf 1958095) (lf 1958095))) (node (node (lf 31337759301641) (lf 878304192522305566) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565532782744) (lf 7600896314765679738910) (lf 105565532782744) (lf 105565532782744)) (node (lf 6510288969) (lf 747672308155727880) (lf 6510288969) (lf 6510288969)) (node (lf 17114816699) (lf 12348489776) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1543626759) (lf 3490079) (lf 1543626759) (lf 1543626759)) (node (lf 1368227) (lf 1135017065582231619) (lf 1368227) (lf 1368227)) (node (lf 15503843527) (lf 8265060173910305767468) (lf 15503843527) (lf 15503843527)) (node (lf 1876163) (lf 130851279847436) (lf 1876163) (lf 1876163))) (node (node (lf 1140957189) (lf 3244369) (lf 1140957189) (lf 1140957189)) (node (lf 1044936279962468488) (lf 7084324422609508073488) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130306960629957) (lf 9371900862525073948744) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960491) (lf 1098968479770247204) (lf 7449960491) (lf 7449960491))) (node (node (lf 114908697043081) (lf 3506559) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308986035) (lf 7822257240352062128152) (lf 16308986035) (lf 16308986035)) (node (lf 1990867) (lf 1044957720237375526) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 7674674287159932289060) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119307817394313) (lf 774711505823563816) (lf 119307817394313) (lf 119307817394313)) (node (lf 9224227823600260169882) (lf 8265060166213724373022) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007699) (lf 114358336749576) (lf 1007699) (lf 1007699)) (node (lf 1139548161054703836) (lf 8707691962986127622194) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 40133852274697) (lf 3326251) (lf 40133852274697) (lf 40133852274697)) (node (lf 1324080283297005574) (lf 1008919579315667022) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 128106595147973) (lf 8265006138411358617658) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 91268994875406) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891648401546) (lf 3539291) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941055131661) (lf 9298023783451228373008) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929465358) (lf 9371954909019137376334) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484331) (lf 101165807632432) (lf 16980484331) (lf 16980484331))) (node (node (lf 1220629) (lf 954852740864573456) (lf 1220629) (lf 1220629)) (node (lf 1387172460260261908) (lf 8265060162915189489688) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 9003002017000365523092) (lf 15839420524) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706416615636) (lf 936839987327270950) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10671579283) (lf 878304193461829676) (lf 10671579283) (lf 10671579283)) (node (lf 1564859) (lf 8264916056523206393896) (lf 1564859) (lf 1564859)) (node (lf 2056395) (lf 8707529812508821061644) (lf 2056395) (lf 2056395)) (node (lf 17114603713) (lf 129755123646526) (lf 17114603713) (lf 17114603713)))))) (node (node (node (node (node (lf 90119) (lf 139654889996480) (lf 134153572876356) (lf 90119)) (node (lf 837756402512576650) (lf 1008913530458210348) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1564831) (lf 8264979106917989695528) (lf 1564831) (lf 1564831)) (node (lf 6510321749) (lf 936836692819181580) (lf 6510321749) (lf 6510321749))) (node (node (lf 79791760605864921497911300) (lf 3309873) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11342766215) (lf 1008922877850550356) (lf 11342766215) (lf 11342766215)) (node (lf 114912455598217) (lf 9298059835337991585850) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564549) (lf 101164599672846) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789794827) (lf 3473761) (lf 43432789794827) (lf 43432789794827)) (node (lf 26941055082509) (lf 9371846788543219826704) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191291231262545068174) (lf 9372081019704308629600) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307900154029) (lf 129753110380592) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5704458261) (lf 1144003925214478352) (lf 5704458261) (lf 5704458261)) (node (lf 12819308711) (lf 9298086838244058185752) (lf 12819308711) (lf 12819308711)) (node (lf 680007) (lf 1044942872669478980) (lf 680007) (lf 680007)) (node (lf 8523800691) (lf 8560118003799113007142) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105014166282383) (lf 1135009371618508858) (lf 105014166282383) (lf 105014166282383)) (node (lf 614467) (lf 9298086847040151207976) (lf 614467) (lf 614467)) (node (lf 1135030266232471756) (lf 8560036924712169029644) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 92919001391241) (lf 3440961) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833174537) (lf 6198790635077291409424) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291179273090748661770) (lf 7527172407557188288576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577798375) (lf 765693303735009300) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480967) (lf 3162479) (lf 10671480967) (lf 10671480967)) (node (lf 12819194023) (lf 7084261376612771282968) (lf 12819194023) (lf 12819194023)) (node (lf 12396644407632502292496) (lf 14161182740) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1648378493627318350) (lf 15973220462) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 2080563207) (lf 1008913529116033048) (lf 2080563207) (lf 2080563207)) (node (lf 532537) (lf 6862963501421172195358) (lf 532537) (lf 532537)) (node (lf 1728663) (lf 87970057420808) (lf 1728663) (lf 1728663)) (node (lf 8389615723) (lf 114360618450986) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 10000375941) (lf 3522841) (lf 10000375941) (lf 10000375941)) (node (lf 864779649745617040) (lf 1008911876090257472) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111747289221) (lf 7527136367765052981292) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101206689) (lf 6789203536828359393292) (lf 15101206689) (lf 15101206689))) (node (node (lf 11476770955) (lf 3195211) (lf 11476770955) (lf 11476770955)) (node (lf 128104447402149) (lf 9297870661063897497616) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947084) (lf 9298113881832055013440) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608430249) (lf 134150351650836) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10035244958226898321416) (lf 3375485) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 26941055115281) (lf 7084324427007554584600) (lf 26941055115281) (lf 26941055115281)) (node (lf 15101206733) (lf 134154579869812) (lf 15101206733) (lf 15101206733)) (node (lf 1941737) (lf 765702099828031524) (lf 1941737) (lf 1941737))) (node (node (lf 10330573028832560988168) (lf 927848736225869854) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11585104749883086422042) (lf 7379562407478526738462) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 729113) (lf 93467615510536) (lf 729113) (lf 729113)) (node (lf 14020088513050675347548) (lf 13153894448) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11208302727) (lf 3326245) (lf 11208302727) (lf 11208302727)) (node (lf 88255274378863047984037892) (lf 954875276826345507) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 9298086849239174463532) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892515) (lf 8781713105571002810380) (lf 1892515) (lf 1892515))) (node (node (lf 81000834017446539126980612) (lf 3424597) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532266470469812234) (lf 7084387473004291375120) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8117504253868195217548) (lf 9371873843126332932172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846282987) (lf 1044926383753330726) (lf 16846282987) (lf 16846282987))) (node (node (lf 936828446616682632) (lf 734173610343907344) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7852204083) (lf 7527136356769936703512) (lf 7852204083) (lf 7852204083)) (node (lf 102762089264516544363790356) (lf 122607894986800) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566549) (lf 129753378816036) (lf 8389566549) (lf 8389566549))) (node (node (lf 7969822190145161576596) (lf 878307491728326696) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216705567) (lf 9371873817837565493278) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827037) (lf 720654015100207116) (lf 1827037) (lf 1827037)) (node (lf 14093884496544365527102) (lf 107764488110136) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 129757942218856) (lf 1138821)) (node (lf 156136825372684) (lf 1135014320024813612) (lf 156136825372684) (lf 156136825372684)) (node (lf 1581121) (lf 7527136365566029725736) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 1098966279404814348) (lf 6241820749) (lf 6241820749))) (node (node (lf 84122371432583) (lf 3424565) (lf 84122371432583) (lf 84122371432583)) (node (lf 127004935774343) (lf 1144030862041055267) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035209) (lf 9298077849736501100602) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241445) (lf 129751902421006) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961593097067841052678) (lf 3162467) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 11068262641749675245580) (lf 9371864802941729341456) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712209) (lf 122604673695752) (lf 1712209) (lf 1712209)) (node (lf 16980484301) (lf 12349341752) (lf 16980484301) (lf 16980484301))) (node (node (lf 117108257235077) (lf 837759151089598488) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819259559) (lf 9371900836136794882072) (lf 12819259559) (lf 12819259559)) (node (lf 778263) (lf 6272523563778688778248) (lf 778263) (lf 778263)) (node (lf 2089207) (lf 129753513033766) (lf 2089207) (lf 2089207)))) (node (node (node (lf 2483101701) (lf 3326223) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140627843072142) (lf 900825489529700416) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1613893) (lf 9371900844932887904296) (lf 1613893) (lf 1613893)) (node (lf 778271) (lf 93467883945996) (lf 778271) (lf 778271))) (node (node (lf 6198790635083801870468) (lf 3547567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 7379382255796850196496) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772278987) (lf 9298059838636526469184) (lf 15772278987) (lf 15772278987)) (node (lf 16040911047) (lf 801722100888240148) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600770206283894702214) (lf 3342703) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16040583339) (lf 7822131139562495524888) (lf 16040583339) (lf 16040583339)) (node (lf 123709085573325) (lf 14161281072) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040943823) (lf 1044949473497514064) (lf 16040943823) (lf 16040943823))) (node (node (lf 1253527) (lf 1144003925751349272) (lf 1253527) (lf 1253527)) (node (lf 4362543145) (lf 7600833264370896437278) (lf 4362543145) (lf 4362543145)) (node (lf 1630359) (lf 1044923083607834632) (lf 1630359) (lf 1630359)) (node (lf 8523833403) (lf 134151828045866) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221666949) (lf 3473693) (lf 13221666949) (lf 13221666949)) (node (lf 8265006124671624741008) (lf 1144019869408149568) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8412670170696942895236) (lf 9298023798844391161900) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876647) (lf 101164465455116) (lf 876647) (lf 876647))) (node (node (lf 11476885643) (lf 3359055) (lf 11476885643) (lf 11476885643)) (node (lf 128105521160357) (lf 7527028265980833103888) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871749) (lf 9372081002112122585152) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638012073) (lf 765702107344224292) (lf 15638012073) (lf 15638012073))) (node (node (lf 79724190736521) (lf 3506557) (lf 79724190736521) (lf 79724190736521)) (node (lf 1369129474381414440) (lf 8264916047727113371672) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 123709085524113) (lf 1004403882979688484) (lf 123709085524113) (lf 123709085524113)) (node (lf 130857723298000) (lf 11006246948) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 101715631349911) (lf 1008893184392585246) (lf 101715631349911) (lf 101715631349911)) (node (lf 102816351084699) (lf 9298023791147809767454) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272265) (lf 1044909887320358920) (lf 15101272265) (lf 15101272265)) (node (lf 1711436585663037532) (lf 15972810800) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 11208417415) (lf 3309863) (lf 11208417415) (lf 11208417415)) (node (lf 125905692565637) (lf 1008918479804039244) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874249) (lf 9298167914032467279916) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990851) (lf 882793497424855054) (lf 1990851) (lf 1990851))) (node (node (lf 95117487743109) (lf 3359063) (lf 95117487743109) (lf 95117487743109)) (node (lf 102815948431499) (lf 9297996761853464100880) (lf 102815948431499) (lf 102815948431499)) (node (lf 8707854109071898083468) (lf 9298167931624653324364) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15772246187) (lf 828755800662409258) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422724115) (lf 837759150552727568) (lf 3422724115) (lf 3422724115)) (node (lf 3825508373) (lf 9298023787849274884120) (lf 3825508373) (lf 3825508373)) (node (lf 121510330671253) (lf 134154579509296) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566565) (lf 8781713118765142343716) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 1008898681950724136) (lf 1269787) (lf 1269787)) (node (lf 106115691405471) (lf 9298167906335885885470) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810587) (lf 7674485122781442850828) (lf 1810587) (lf 1810587)) (node (lf 17114718399) (lf 134152767569976) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 8707800055974254477374) (lf 1138823)) (node (lf 34636696838159) (lf 878307492936286266) (lf 34636696838159) (lf 34636696838159)) (node (lf 1441187619047669808) (lf 9298023796645367906344) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 761933) (lf 90169349013516) (lf 761933) (lf 761933))) (node (node (lf 110511187370119) (lf 3391803) (lf 110511187370119) (lf 110511187370119)) (node (lf 1384489) (lf 1135030262339436640) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 9298086856935755857978) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 765699907515662356) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956871) (lf 3211625) (lf 9731956871) (lf 9731956871)) (node (lf 130303739125901) (lf 9298113855443775946768) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412361) (lf 87970326142988) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590573) (lf 1062950677867495480) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954846693886673028) (lf 878307490654584856) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974287270054) (lf 6346436652957855711262) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 103367511432038938879508502) (lf 8559919828922833928200) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1693418338862825560) (lf 11408900138) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 4630618117) (lf 4630618117)) (node (lf 123705863954585) (lf 927847087293972544) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926681115941660810297348) (lf 7084387488397454164012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826975) (lf 8781415867995595816972) (lf 1826975) (lf 1826975))) (node (node (lf 7379454317793767399558) (lf 3293509) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57727112224777) (lf 9371630615761105649680) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 8265060184905422045248) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908841) (lf 97866467393556) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898509) (lf 3408249) (lf 44531361898509) (lf 44531361898509)) (node (lf 16040386703) (lf 6346436649659320827928) (lf 16040386703) (lf 16040386703)) (node (lf 14027448521) (lf 1728672) (lf 14027448521) (lf 14027448521)) (node (lf 1958119) (lf 1099005863165591656) (lf 1958119) (lf 1958119))) (node (node (lf 1302679) (lf 756691603313459230) (lf 1302679) (lf 1302679)) (node (lf 12953526425) (lf 9371720695450234617886) (lf 12953526425) (lf 12953526425)) (node (lf 6510288981) (lf 738665108900970504) (lf 6510288981) (lf 6510288981)) (node (lf 16980598971) (lf 828760191729549360) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1006706695) (lf 3408159) (lf 1006706695) (lf 1006706695)) (node (lf 352291) (lf 954873085252239432) (lf 352291) (lf 352291)) (node (lf 13893181639) (lf 9298059827641410191404) (lf 13893181639) (lf 13893181639)) (node (lf 1892581) (lf 114358605185036) (lf 1892581) (lf 1892581))) (node (node (lf 1140957195) (lf 3539279) (lf 1140957195) (lf 1140957195)) (node (lf 1044936279962468516) (lf 9297915697060171284496) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912724033677) (lf 9371873840927309676616) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255283307) (lf 936838893184614436) (lf 8255283307) (lf 8255283307))) (node (node (lf 114908697059465) (lf 3408255) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 7379535382582227583000) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 91265035534374) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 1098968476816900132) (lf 16443662515) (lf 16443662515))) (node (node (lf 119307817394325) (lf 1135014319085289502) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126004372998078618) (lf 9298059819944828796958) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761931) (lf 8560117987306438590472) (lf 761931) (lf 761931)) (node (lf 16980549869) (lf 1062963868517138480) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13745036271621) (lf 3162411) (lf 13745036271621) (lf 13745036271621)) (node (lf 1026913085091496068) (lf 1144026463994478659) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99135754527527676485877768) (lf 7527136375461634375738) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876069) (lf 1098966279539032078) (lf 1876069) (lf 1876069))) (node (node (lf 774698310208405636) (lf 3359067) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8633913990596238000266) (lf 7600923328666862616592) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 61028197556295) (lf 9298113889528636407886) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788191944845590604) (lf 1062942981286101034) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12013707411) (lf 878307490117713936) (lf 12013707411) (lf 12013707411)) (node (lf 1387139474911428628) (lf 9298059816646293913624) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 8117540287063797563540) (lf 1062965522885083192) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513980628) (lf 8707628905994274553894) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 483355) (lf 1144021519011135528) (lf 483355) (lf 483355)) (node (lf 12953575583) (lf 7084324435803647606824) (lf 12953575583) (lf 12953575583)) (node (lf 1728715) (lf 6567707499954620760076) (lf 1728715) (lf 1728715)) (node (lf 17114833089) (lf 9003074058645175894072) (lf 17114833089) (lf 17114833089))))) (node (node (node (node (lf 1335435) (lf 3326217) (lf 1335435) (lf 1335435)) (node (lf 10551960982613777367054) (lf 954865386523361338) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953526433) (lf 8265060171711282511912) (lf 12953526433) (lf 12953526433)) (node (lf 16980386013) (lf 9002749775282748817420) (lf 16980386013) (lf 16980386013))) (node (node (lf 110510650499205) (lf 3244351) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727112241189) (lf 1144037463741677664) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 9371900854828492554298) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 1098966279941685268) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892722831) (lf 3178861) (lf 13892722831) (lf 13892722831)) (node (lf 1062944631225090188) (lf 9372080975723843518480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388905489) (lf 14161117196) (lf 44535388905489) (lf 44535388905489)) (node (lf 1957999) (lf 13154648132) (lf 1957999) (lf 1957999))) (node (node (lf 1677910035) (lf 954870333587488792) (lf 1677910035) (lf 1677910035)) (node (lf 1107989973884518550) (lf 7822176178857304195102) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 2023641) (lf 81372987424776) (lf 2023641) (lf 2023641)) (node (lf 1693417238545760312) (lf 1071950177184907306) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 9463472261) (lf 3408153) (lf 9463472261) (lf 9463472261)) (node (lf 106113677861009) (lf 954868679756505152) (lf 106113677861009) (lf 106113677861009)) (node (lf 125908377215173) (lf 8264979109117012951084) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348696) (lf 936825693676109836) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 5033271307) (lf 3424585) (lf 5033271307) (lf 5033271307)) (node (lf 57728185999369) (lf 7084261372214724771856) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162573) (lf 8265069192104676802624) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047028777) (lf 8560117993903508357140) (lf 7047028777) (lf 7047028777))) (node (node (lf 26939175837705) (lf 3506553) (lf 26939175837705) (lf 26939175837705)) (node (lf 130853293572238) (lf 8264898033328603856920) (lf 130853293572238) (lf 130853293572238)) (node (lf 14027448465) (lf 114359947386960) (lf 14027448465) (lf 14027448465)) (node (lf 17114718415) (lf 91270471270436) (lf 17114718415) (lf 17114718415))) (node (node (lf 31337759285257) (lf 864780749256523806) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 7822257243650597011486) (lf 1531963) (lf 1531963)) (node (lf 794713) (lf 6789149491433807593480) (lf 794713) (lf 794713)) (node (lf 16846315707) (lf 936849882931986480) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2617368583) (lf 3522847) (lf 2617368583) (lf 2617368583)) (node (lf 1400995) (lf 1135017070347386952) (lf 1400995) (lf 1400995)) (node (lf 13893165191) (lf 9298077842039919706156) (lf 13893165191) (lf 13893165191)) (node (lf 1876131) (lf 134149814779916) (lf 1876131) (lf 1876131))) (node (node (lf 3020038157) (lf 3293521) (lf 3020038157) (lf 3020038157)) (node (lf 1044936279962452104) (lf 7822194185559232315408) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 121509793800333) (lf 9298167929425630068808) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960235) (lf 765703206855852070) (lf 16040960235) (lf 16040960235))) (node (node (lf 114909770817677) (lf 3539327) (lf 114909770817677) (lf 114909770817677)) (node (lf 16308920467) (lf 8264979098121896673304) (lf 16308920467) (lf 16308920467)) (node (lf 1728659) (lf 93464058789930) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 8560118002699601379364) (lf 2007157) (lf 2007157))) (node (node (lf 119309428072601) (lf 878296496611885096) (lf 119309428072601) (lf 119309428072601)) (node (lf 1564735) (lf 9298077834343338311710) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 127552476479496) (lf 1007691) (lf 1007691)) (node (lf 2089087) (lf 129754318340146) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40134926016521) (lf 3391789) (lf 40134926016521) (lf 40134926016521)) (node (lf 1324114368224616482) (lf 1135020368882270286) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 110514274869385) (lf 9298023806540972556346) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 93468018163726) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828891447050372) (lf 3318163) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59926672416811) (lf 9371810759746200797200) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644900102929432590) (lf 9372081009808703979598) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726093) (lf 1310768) (lf 15906726093) (lf 15906726093))) (node (node (lf 172051) (lf 954870333050617872) (lf 172051) (lf 172051)) (node (lf 1387172460662915092) (lf 9298077831044803428376) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 729171) (lf 15839518828) (lf 729171) (lf 729171)) (node (lf 138554908639444) (lf 1044926379994775590) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 10671579275) (lf 864785697394393132) (lf 10671579275) (lf 10671579275)) (node (lf 12819325087) (lf 9297933724652820332584) (lf 12819325087) (lf 12819325087)) (node (lf 1663131) (lf 9002677717688710758412) (lf 1663131) (lf 1663131)) (node (lf 2072801) (lf 114362363281476) (lf 2072801) (lf 2072801)))))) (node (node (node (node (node (lf 548875) (lf 3195139) (lf 127557308317776) (lf 548875)) (node (lf 156132396138508) (lf 1135001672419213347) (lf 156132396138508) (lf 156132396138508)) (node (lf 2089151) (lf 9297996775047603634216) (lf 2089151) (lf 2089151)) (node (lf 6510321741) (lf 1044923083876270092) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760605869319544422404) (lf 3326257) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15503532199) (lf 1135023662652096547) (lf 15503532199) (lf 15503532199)) (node (lf 128107668906181) (lf 9371846811632964010042) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 107761669537806) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961376916589078724614) (lf 3490145) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 59926672416805) (lf 7600977371862391160848) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092566125297806) (lf 1004392885984198664) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484325) (lf 828760198708920370) (lf 16980484325) (lf 16980484325))) (node (node (lf 172037) (lf 1144021517400522768) (lf 172037) (lf 172037)) (node (lf 16577454265) (lf 9371873814539030609944) (lf 16577454265) (lf 16577454265)) (node (lf 974931) (lf 1099008065611399276) (lf 974931) (lf 974931)) (node (lf 17114783987) (lf 107763280150566) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1089541) (lf 3211535) (lf 1089541) (lf 1089541)) (node (lf 8191075032088930599054) (lf 1135014320964337722) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1614019) (lf 9371873823335123632168) (lf 1614019) (lf 1614019)) (node (lf 794719) (lf 8707610877302113878028) (lf 794719) (lf 794719))) (node (node (lf 110511187435657) (lf 3473729) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999399) (lf 6346364587667236257808) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893214411) (lf 7600959383852160712768) (lf 13893214411) (lf 13893214411)) (node (lf 15638257863) (lf 93468420816916) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955783) (lf 3211631) (lf 113810124955783) (lf 113810124955783)) (node (lf 11476983951) (lf 7379409281792660979736) (lf 11476983951) (lf 11476983951)) (node (lf 12396644407632502259728) (lf 1062965520469164052) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1648386740300103758) (lf 16375873652) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 10268893331) (lf 1134996726496591896) (lf 10268893331) (lf 10268893331)) (node (lf 3825541145) (lf 7084324430306089467934) (lf 3825541145) (lf 3825541145)) (node (lf 1827015) (lf 10738532360) (lf 1827015) (lf 1827015)) (node (lf 8389615675) (lf 127554758180906) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11074117765) (lf 3375389) (lf 11074117765) (lf 11074117765)) (node (lf 1008894837821472912) (lf 1008913531800387648) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412670172896167502018) (lf 7600923344060025405484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8302034753247350751392) (lf 97865930522636) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 13624254603) (lf 3391821) (lf 13624254603) (lf 13624254603)) (node (lf 101716168335497) (lf 9371657637358869921808) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939107644646129676) (lf 9371900858127027437632) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638241481) (lf 8707800032884510294036) (lf 15638241481) (lf 15638241481))) (node (node (lf 10035389073414974177288) (lf 3391869) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737416605713) (lf 7379472332187444281368) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556881) (lf 1004393987374891044) (lf 123709085556881) (lf 123709085556881)) (node (lf 15906709713) (lf 93469494558756) (lf 15906709713) (lf 15906709713))) (node (node (lf 10330573028832560971784) (lf 954870333990141982) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015911276715) (lf 7527136360068471586846) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272277) (lf 8707628889501600137224) (lf 15101272277) (lf 15101272277)) (node (lf 1711436586065756268) (lf 13959299120) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 13355786375) (lf 3162407) (lf 13355786375) (lf 13355786375)) (node (lf 95119098552453) (lf 954875282128011340) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874309) (lf 8265096202707324796972) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 765699907113009166) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743115) (lf 3473749) (lf 95117487743115) (lf 95117487743115)) (node (lf 12550774955) (lf 7379535378184181071888) (lf 12550774955) (lf 12550774955)) (node (lf 8707800064226900869260) (lf 8265096220299510841420) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 1071947981517602854) (lf 16040943819) (lf 16040943819))) (node (node (lf 936836693155233932) (lf 878288798419763216) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3422855189) (lf 7600923333064909127704) (lf 3422855189) (lf 3422855189)) (node (lf 102762974726248130400632852) (lf 1728560) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1024117) (lf 130852890460196) (lf 1024117) (lf 1024117))) (node (node (lf 7969822186296669536392) (lf 918841537642201128) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1432179870104240158) (lf 8265096195010743402526) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1810643) (lf 6051171644292049518604) (lf 1810643) (lf 1810643)) (node (lf 14093884494345342271550) (lf 114361557975096) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 130857453863016) (lf 1204357)) (node (lf 1279072873453092876) (lf 1144008874291871788) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 35738356228145) (lf 7600923341861002149928) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389369941) (lf 6125057699778824273932) (lf 8389369941) (lf 8389369941))) (node (node (lf 92918464454791) (lf 3506485) (lf 92918464454791) (lf 92918464454791)) (node (lf 1368199) (lf 1144030862041055299) (lf 1368199) (lf 1368199)) (node (lf 128107668906121) (lf 9371864826031473524794) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443613413) (lf 134149948997646) (lf 16443613413) (lf 16443613413))) (node (node (lf 87420906365067) (lf 3309923) (lf 87420906365067) (lf 87420906365067)) (node (lf 11068532859376786243596) (lf 9298086833846011674640) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535523156041) (lf 14161084424) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484269) (lf 855785095008075832) (lf 16980484269) (lf 16980484269))) (node (node (lf 83572884127876) (lf 837753098071392280) (lf 83572884127876) (lf 83572884127876)) (node (lf 16577355943) (lf 9298167903037351002136) (lf 16577355943) (lf 16577355943)) (node (lf 974919) (lf 630578717843881992) (lf 974919) (lf 974919)) (node (lf 2023655) (lf 130853024677926) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4630585349) (lf 3375377) (lf 4630585349) (lf 4630585349)) (node (lf 8191210140077751713934) (lf 900827140743299136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412161093) (lf 9298167911833444024360) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843423) (lf 7231889365801174908940) (lf 1843423) (lf 1843423))) (node (node (lf 7379382255801213173892) (lf 3178821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128485) (lf 7822104113566684741648) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893197963) (lf 9371846814931498893376) (lf 13893197963) (lf 13893197963)) (node (lf 16577781927) (lf 828743699055116308) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 16040419471) (lf 8264852997332330070040) (lf 16040419471) (lf 16040419471)) (node (lf 14027448525) (lf 14966587440) (lf 14027448525) (lf 14027448525)) (node (lf 1958123) (lf 1098992669026058320) (lf 1958123) (lf 1958123))) (node (node (lf 10671546515) (lf 1143997876692082712) (lf 10671546515) (lf 10671546515)) (node (lf 4362543129) (lf 7822194193255813709854) (lf 4362543129) (lf 4362543129)) (node (lf 2023575) (lf 1062937482117349384) (lf 2023575) (lf 2023575)) (node (lf 17114833147) (lf 8707746001783609655338) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13221798021) (lf 3490077) (lf 13221798021) (lf 13221798021)) (node (lf 1008911880453030032) (lf 1144021520621748288) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8412670172895966150788) (lf 9371810775139363586092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843843) (lf 8707691942095406694412) (lf 843843) (lf 843843))) (node (node (lf 13624500363) (lf 3408207) (lf 13624500363) (lf 13624500363)) (node (lf 128104447385737) (lf 7600815242275805528080) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713566560397) (lf 8265060189303468556360) (lf 112713566560397) (lf 112713566560397)) (node (lf 1049465172316979368) (lf 90170691289124) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 88520417992845) (lf 3539325) (lf 88520417992845) (lf 88520417992845)) (node (lf 1369121227708629008) (lf 9297933715856727310360) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14027399313) (lf 14161313828) (lf 14027399313) (lf 14027399313)) (node (lf 8255365235) (lf 936838887815643172) (lf 8255365235) (lf 8255365235))) (node (node (lf 101715094462601) (lf 1008913529518686238) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260109995) (lf 9371810767442782191646) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272217) (lf 1062924286098276360) (lf 15101272217) (lf 15101272217)) (node (lf 16980599029) (lf 16375513136) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 13356032135) (lf 3326247) (lf 13356032135) (lf 13356032135)) (node (lf 774711505958748292) (lf 1135019269370642508) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99135754527527676485877828) (lf 9371954890327439704108) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990819) (lf 936836692953399310) (lf 1990819) (lf 1990819))) (node (node (lf 112709673787525) (lf 3424599) (lf 112709673787525) (lf 112709673787525)) (node (lf 129205167038635) (lf 9371783738148436525072) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 9371954907919625748556) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 11409817642) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1812127763) (lf 878304191582781456) (lf 1812127763) (lf 1812127763)) (node (lf 7852204069) (lf 9371810764144247308312) (lf 7852204069) (lf 7852204069)) (node (lf 134705007206549) (lf 14161428530) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566549) (lf 9003074047650059616292) (lf 8389566549) (lf 8389566549))) (node (node (lf 253979) (lf 1008913530189774888) (lf 253979) (lf 253979)) (node (lf 1581247) (lf 9371954882630858309662) (lf 1581247) (lf 1581247)) (node (lf 1827019) (lf 8707502790911056789516) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 8560172056890246201400) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 9002947964452679057476) (lf 1204359)) (node (lf 10551960965571011592206) (lf 900827140340645946) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926222979120) (lf 9371810772940340330536) (lf 175926222979120) (lf 175926222979120)) (node (lf 1024093) (lf 7674584201973245181964) (lf 1024093) (lf 1024093))) (node (node (lf 110512261111943) (lf 3506491) (lf 110512261111943) (lf 110512261111943)) (node (lf 26940786663461) (lf 1135030259721961539) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 9371873833230728282170) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 10738630676) (lf 16443547813) (lf 16443547813))) (node (node (lf 113809185431687) (lf 3228009) (lf 113809185431687) (lf 113809185431687)) (node (lf 130303739076749) (lf 9371900831738748370960) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523123217) (lf 76971384373260) (lf 44535523123217) (lf 44535523123217)) (node (lf 130307497500845) (lf 1071957877122252856) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 116558232961156) (lf 900827138058944536) (lf 116558232961156) (lf 116558232961156)) (node (lf 1107989974287270038) (lf 6862945487022662680606) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1777875) (lf 8707493781512778776584) (lf 1777875) (lf 1777875)) (node (lf 1693418338862825528) (lf 882798990016774186) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 2483200005) (lf 3490065) (lf 2483200005) (lf 2483200005)) (node (lf 106113677910161) (lf 927848738507571264) (lf 106113677910161) (lf 106113677910161)) (node (lf 97926681115943859833552900) (lf 7379535393577343860780) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 828739301008605196) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793767399556) (lf 3342661) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 31339370061833) (lf 6198817656675055681552) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551710733) (lf 9298077853035035983936) (lf 59928551710733) (lf 59928551710733)) (node (lf 7047274569) (lf 8707664924895688933396) (lf 7047274569) (lf 7047274569))) (node (node (lf 26939175854089) (lf 3424633) (lf 26939175854089) (lf 26939175854089)) (node (lf 16040583311) (lf 6862945483724127797272) (lf 16040583311) (lf 16040583311)) (node (lf 114912858284177) (lf 1310815) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114718415) (lf 1099008062188847212) (lf 17114718415) (lf 17114718415))) (node (node (lf 1237127) (lf 878294296917508126) (lf 1237127) (lf 1237127)) (node (lf 12416524441) (lf 7084387480700872769566) (lf 12416524441) (lf 12416524441)) (node (lf 729173) (lf 90169080578056) (lf 729173) (lf 729173)) (node (lf 17114816755) (lf 11945787440) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 2617319431) (lf 2617319431)) (node (lf 417827) (lf 1008916280780783688) (lf 417827) (lf 417827)) (node (lf 15503794375) (lf 9371846803936382615596) (lf 15503794375) (lf 15503794375)) (node (lf 1925349) (lf 127552744914956) (lf 1925349) (lf 1925349))) (node (node (lf 3020005387) (lf 3178833) (lf 3020005387) (lf 3020005387)) (node (lf 1044928033423917192) (lf 9371702673355143708688) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510062301325) (lf 8265096218100487585864) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742763) (lf 1044925284241702948) (lf 7315742763) (lf 7315742763))) (node (node (lf 114909770817679) (lf 3441023) (lf 114909770817679) (lf 114909770817679)) (node (lf 11289920815357025861650) (lf 7527109335172172431384) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1745107) (lf 122606686961702) (lf 1745107) (lf 1745107)) (node (lf 16577880243) (lf 97867541135396) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094446217) (lf 1144003926154002462) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004372998013082) (lf 9371846796239801221150) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007709) (lf 9002839845076273135624) (lf 1007709) (lf 1007709)) (node (lf 16980549853) (lf 1071986461069115440) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 40133852209157) (lf 3195179) (lf 40133852209157) (lf 40133852209157)) (node (lf 1026915284114751620) (lf 1144026468625399884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485861384) (lf 7600923351756606799930) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315726437) (lf 90169483231246) (lf 7315726437) (lf 7315726437))) (node (node (lf 918813498284261508) (lf 3391835) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1417261) (lf 7822284257551779889168) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 9371900865823608832078) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788191944845590572) (lf 1098971778305130538) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12013756563) (lf 900827137522073616) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460663029796) (lf 9371846792941266337816) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 9003002018649834406036) (lf 13154017348) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 138554908754148) (lf 828753594659766310) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3959676955) (lf 837764092583575587) (lf 3959676955) (lf 3959676955)) (node (lf 17114341567) (lf 7527046293573482151976) (lf 17114341567) (lf 17114341567)) (node (lf 2056403) (lf 6789068428839538032652) (lf 2056403) (lf 2056403)) (node (lf 2089185) (lf 107764890763326) (lf 2089185) (lf 2089185))))) (node (node (node (node (lf 1597579) (lf 3178765) (lf 1597579) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 954870335869190202) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624272032) (lf 9298077839840896450600) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832804045) (lf 6272640659568023879692) (lf 14832804045) (lf 14832804045))) (node (node (lf 92919001325701) (lf 3350935) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339370061863) (lf 1144052854756982908) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302231115) (lf 9298167921729048674362) (lf 5302231115) (lf 5302231115)) (node (lf 7986864231) (lf 90169885884436) (lf 7986864231) (lf 7986864231))) (node (node (lf 10671480971) (lf 3195245) (lf 10671480971) (lf 10671480971)) (node (lf 129753983303820) (lf 6198817661073102192664) (lf 129753983303820) (lf 129753983303820)) (node (lf 53331750395921) (lf 14966423564) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438324303) (lf 13959954512) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2080579607) (lf 1008889885857439768) (lf 2080579607) (lf 2080579607)) (node (lf 1515577) (lf 8264898036627138740254) (lf 1515577) (lf 1515577)) (node (lf 1777815) (lf 9002677715489687502856) (lf 1777815) (lf 1777815)) (node (lf 2056315) (lf 101166478721066) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000343173) (lf 3424537) (lf 10000343173) (lf 10000343173)) (node (lf 123705863905425) (lf 954870336271843392) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111478853765) (lf 9297996777246626889772) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348688) (lf 1044912086343614476) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 2885804043) (lf 3457353) (lf 2885804043) (lf 2885804043)) (node (lf 89464347826477860678565896) (lf 7379409277394614468624) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 59928551661581) (lf 9298086860234290741312) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282128667113555558440) (lf 8707691946493453205524) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44531361882121) (lf 3539321) (lf 44531361882121) (lf 44531361882121)) (node (lf 130854635782286) (lf 9297915701458217795608) (lf 130854635782286) (lf 130854635782286)) (node (lf 123709085556937) (lf 127554087092307) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958125) (lf 7674593222366639472676) (lf 1958125) (lf 1958125))) (node (node (lf 10330428896601853558792) (lf 878307491057238046) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638576115755) (lf 8264979101420431556638) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 91268592222216) (lf 6510288921) (lf 6510288921)) (node (lf 16846250171) (lf 1044936275599491120) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4764852231) (lf 3178789) (lf 4764852231) (lf 4764852231)) (node (lf 1466531) (lf 1144024267454660680) (lf 1466531) (lf 1466531)) (node (lf 15503777927) (lf 9371864818334892130348) (lf 15503777927) (lf 15503777927)) (node (lf 1925351) (lf 8707745985290935238668) (lf 1925351) (lf 1925351))) (node (node (lf 5167521805) (lf 3342673) (lf 5167521805) (lf 5167521805)) (node (lf 1400875) (lf 8264916043329066860560) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 9371954905720602493000) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846266603) (lf 91270202916902) (lf 16846266603) (lf 16846266603))) (node (node (lf 114909770817673) (lf 107215269134371) (lf 114909770817673) (lf 114909770817673)) (node (lf 1089973376418857106) (lf 9297996766251510611992) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1744981) (lf 14161362986) (lf 1744981) (lf 1744981)) (node (lf 7852679253) (lf 107763145932836) (lf 7852679253) (lf 7852679253))) (node (node (lf 119309428007049) (lf 837761900606865448) (lf 119309428007049) (lf 119309428007049)) (node (lf 35738356244511) (lf 9371864810638310735902) (lf 35738356244511) (lf 35738356244511)) (node (lf 614427) (lf 129751499767816) (lf 614427) (lf 614427)) (node (lf 69827243663423) (lf 134152364916786) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 40134926082057) (lf 3178801) (lf 40134926082057) (lf 40134926082057)) (node (lf 10847144904496058220550) (lf 1144027568137027662) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912455614601) (lf 9371810782835944980538) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852630117) (lf 8707628892800135020558) (lf 7852630117) (lf 7852630117))) (node (node (lf 918828891648401540) (lf 3375457) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 24741897609229) (lf 7527172381168909221904) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644899552838074382) (lf 9298167936022699835476) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726061) (lf 107762877497392) (lf 15906726061) (lf 15906726061))) (node (node (lf 204821) (lf 1008885487811190800) (lf 204821) (lf 204821)) (node (lf 12819308723) (lf 9371864807339775852568) (lf 12819308723) (lf 12819308723)) (node (lf 729159) (lf 16375513171) (lf 729159) (lf 729159)) (node (lf 2023543) (lf 1062940778772693030) (lf 2023543) (lf 2023543))) (node (node (lf 12550660251) (lf 878307491996762156) (lf 12550660251) (lf 12550660251)) (node (lf 17114325179) (lf 9371720700947792756776) (lf 17114325179) (lf 17114325179)) (node (lf 2056347) (lf 765699906978791436) (lf 2056347) (lf 2056347)) (node (lf 2072769) (lf 127556503011396) (lf 2072769) (lf 2072769)))))))
set_option maxRecDepth 524288 in
private def p43857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14228e6c58f08e9472e2028228a1cb05ec0c090e517f147262c881c0a38f05fc1054f2b885e3caa8e2c68d04e1470e0f787a107ca44261059109225547060f281e9007e46fa8dcc635237146fe31a83f1237a018411651bd8c6a0fc48b3910503f600928ddc60b041546e61f6902ca36f04ac11751b58c16451a8d9c119049d46c638e833ea2e3228445489531212214c4839171043146be2ab90e4a35b451c0cf890b04322176456885ca3573c34793836f1da546a630d85470c8d469e30585bf228e070c8d2c903234724e441f5117a22e0862889d11312a1468631a919f880240b28cec635233710048835169a2d2214a8ccc7b90f6e19ca8cbc045031e006c07e51958ab61edc3ad51938c4e146c31d5191823614128c7c5570c3e15da8c6c5570aed462e21c8572a313034c106518782024616106918381a605828c0c5570ae545fe4848906a2fb07d4105517b838645e61059177a23a20f28bac1ef033e443410c40b7a07a070a05ac0b5001602da8b9c85312a6228420951718b0618f28b7c40717fd45b63cf87c8a2d70604894c55522511cc63d387c88e571cac3988672a2c718ac8b1516992a623fa895c62b2255459e31a83f122cb06d411451638c7a23fc4a9912b90a6254489551618c2e44b28afc909109e082a8aec1fd021e089a898c5b90aaa44c28adc41122b3241c48488a8a2af23fc8aac95312a1454e0c49136a2a30ff48a6c6352299453e1798672a29b06d4816512d87c644b28a5c291073945261059139a272213a8a3c5bf0c7945163f1895112a6450e4508410a283115424c513f9292251a89ec62d07be07dc10c513b929623942b35139921225343e448bb91c6252445d48e59272239289bc6110aaa16d42b39063205144d631587a1221e1f8c899c94712922552898c567038644be4718949107944b631587a1221e251c4a4885512aa44ae10c85930fc544a62b388e51272212c10551278f9218f482cd059128d44962f087c8a2471d743e4485b9212216a890c3dd0431447e82d820aa23b2524424511b8f32446648389091279445e208911590a6444e4a988a0a22306b43c68396a21f1e843e4510d8416442e429910992a6211a883c1a9205942263179088a20b07f4114426580760992881c61f087215d2880c3af0b8a0712433c0850d63219c4a088148d5f1ac435785b0a1ff199c335817706bd43f602280fca1f724f487cc909108543de06280f4a1eb1a2c83886cea1e721844a18881069d43c637180c5062a0bd2877c34b1247248c43040ff819a180207dc0fb001a03fa876c175031d43a612f90e8a1d71a543bb50e78db6439a874c1752129439e05f82e2a1cb18642bb50e38c02031c26780fc916b23f445a50e1a16a217a86fc457093143760ba8045031d436e3528672a1b3116401250d78846158421a50d58da61bda869c5c90b6143460268571032d433e37f86728dcf013437349179262245a866c20304020092410c9431041432e346827684fb094c351827ca1930a0c16d4807900e0022863c04709be03f2862c6eb0c01430e4988920a183011c13bc25904ed407e8558350889f109c26f844e8d0b108c3428561086d136e12c901e899b136c2668600908b0714409c813108942fe2fd84e8a17b1b4c34d86f70ca624744a0890ca177109c22750b98dee0d34491891ea16f2084491c943110120464088922a16b250443350b384b2013c34c827490d7247437c480b901621aa488c65310222442280c42900d614043568460a1631b5c17050af881e0d32856c34d2157219c4a0887ea15319cc01282930ce600943c781b70735429e43f834ea14b21a443bc94310ed207e43a881ea147109c027869908954286213804f0d32113284fc6e305e94276129827c90eb250443a509b8c3e138a276c59f0735139e27685e909cd426625584e8a12f24c445950958eaa0d7a140c253050109be12c826ea1270964027869904e5218e4988862a1231bb406782f4a11f0cbc3a6508d915e062421b508b8df221d44a0891ca11318642e38646a10f254c42950858eaa1dea841c3731b3941a602b9068a1031e043cd841520ff24dc49c88a4a0fb24ec83dc92f117d41e631785cd0a9a191a83bc62f0aae171c2d84db985460a5c6dc50758c5e14b42538504a0e718c48255071890e11ec2d8506f8f7e1ef4339506da05e08bc835c1fd004941a634e827e8937126c2cd84948dcf109c2b88695089d1b9637386e50c01419e2e881e6a0cb17440f45063920241864a488e2a0bf239449c884aa0bb182c104863b20b7212482cc9491201415e24f84c2a0ab12bc285458d8b2616343f150538c621154253852b0a094146173833ea09f1ed4826c2e707ad14ce31785332097115428450498f6a1f6a823c4a709c54116319878d0f761fbc19783d6a0871eec3ac835ea08336ec6e482a71b9940fe0e2903d90a6254c41d503b8c5a07dc3d6821b20731f8c81bc85b1212256a81ac78f0ce540ce0fa83c0a0631bb430041eb83d6167c0f043d39162250c46c43d187a617fc1e8502f835e07ec1174713874a1042380c7010e2619ca38ac7030e2a19ca816c1ff045140ae0558496a053189c2da86050c79409e11481fb031d4096303851f0985408e30386270a3e40862df8638818f030c0638600a03f012c13b501d84a2099280dc04501ed) (q (ReplayFast.packedGroup 6 0xd641d48bf90f361e6462486bd0eba155c31085cb0aee15cc621860103a6063421e86ed215148de38686230fb548ae3d38781166945ee0cf9116a2df060410551178c5a445a88ad10f17ff1e641cac395128d2ff61ef819f0822445489e4bf38e2648645cad13f1145276e30b817f22f507860f08bff0fee276a59ac3e5207107864ed81e117e608ec5ca8241166a067c3c0916f243e2ff281cc62b2071487e1d5817f0ece45128b7cbf31002276a8a2c5c5243d2fee900879897eb18ac8a24bf397ea1e044ed81e1074a2fcc5fe86170ece443c89a894707c625245ca8935046a1e642e28b3497e71ff44edc9db17f648ac5ff87f517fa18242de86270c7a24044a4894722de48645f9516fa45645bc5ff522b97f648ac5fe92358f4248c28cfc5550302467a919c635036a07fc11752318ece449a917c1f5238d48b62d685ab072d48ae3ff89daa453037c10452278f1a461e3199186a447129c300518787fe461a90dc18b0049276e9118bf317f6189c30591dd120225244a3921b0fe2276a911c9db22df1e34319916f230d276e5fd8bf50c4e2ffc3c089db17e61eb41f0922297f316f4814876b2235276e5ff8bfb0c4e182c8ee89011292251c4ed8bfd13bb1d9c88749db97f6189c5fa91dd120e242449e878122de16f40f089db13ba1ed491383e3172a18d40da81ff045e0f541eb80cb023204941ac824f004a0e943cc875d0ed62fe42ab86210b9606342bb522797f6189c5fa9225a3ba241c48488a90e2545be8b783dd17f6189c3c083fb17e61eb4911c7e312a2254c47f91dca3b7189c30487a123b548864298951043217843f1521f838643ec3cc512b908e0832894c1890c221dac8944395929224d21c9c3930b5e0e520f0c1e1100644aa8a4c7672291481e4278909129944b68e68794a07340e410c512b83c22fec2de86270c1618f447f890112a625244a3912d17e6481c5ca912b17fe1fd490d521d835a172c0f2512b8f5a44aa90dcbfd24331e9c905c7670f91481e0fa85bd0c4e182c31e89011292212490c81e1036a0ed4105817b241544b65fd85bd0c4e182c31e89011292238c4249151172a07bc8968bfd240e48668e38b34a42f17ac2f683d4a40f45445ca81ef03c206b41da8ac903ca172c5fc85550eca06242b351fb8aaa467e3b28566a25b1ffc0f050e5822a05a20f0cbf503c244b459a91fb17fa467c5ca920703de48545fc85c7033e18b41d7878107c61e843f190e51272255a90ac6170b8a1d948b5519f97ea47ec5fe912d166a0ebc0f0862f036a467c5f987a71a6e481c909c78107c24512908c219222a10528b6c5c50c2206048bd512d83c247ec5fa8bfd0c2e45b45ca81ef0ece44b4903c7f717fd47ee3fe81e0a2db078431781ad17ea467c5f987fd17fa34dc30b83a50ece1cc44a38949114625548b65113a226104a0f0cbf517f6189c8ee88ff120e254c484885312a222a40f08b35075e45b45ca81ef033e44f410c8bf307ba0f8c5ff86330f1a461e3dd8bf6a2db18d40da919f17e647ec208822907c217fc90341e197f62fd40f08b9522da461c1d28f0ca30f189c8ee8907121222a41cf841107c6461a8b6cbfb03c22e540f781ad0c4e477448089491092182c105817b24162fd45fe8bfb03c22e5431391dd120e242445489011292251c305839f08220f741f187671a722ffc3c6916d17ef1ce43f74ac982f6082a0f0c1ad0c4e47744808949128e212447f895312a2182c31a919f17e607d48be820d02f647ec11681191592037c5fb81e117fa1cc43ae876517f2483e2e5918e83c32fd431a81ad233e2fcc31391dd12022524424860b03ea08344838909115245f40bd88ff12a625448fd822d0452046456480df17ee17f406981e1073e10441f091878fe22ffa0f0c1ad230e07840f280610ba202c402192098e1a13aa8fdc3dd08122ffc3c087ad0fc5461e301918723f6186430e8b9517f22ff40f785b70eca472e0c49128a30f2fd43018bfb0c4e47744808907120625244848939109222a441f91871592482459a83af2396440420b8411027a0f74106916503de2e52906c0df0419461e5fd862717ea47744818939107e241c48488a91202252442488ff12a6214c3019209166a0ebc8e5910100e610441ee9165172a07bc8c38216a2cb17b42f29164a397066c0cf91cb172948265fd862723ba24044a488490c0606b48e58b9503de082c0bd9209241707942e5818917f148265fa8bfb0c4e47740d691cb172a241c48488a90bd617941cf841107ba0f8c903cbff0e721e343f752058c4e447c8ee5203814e41928e5c5ed0bca472a900d061126947fe04c808d004947f63b58798a3830ed48e051fb836a18d42f686030c3218741148bf917fa0f74204876517fe47e63c09134a24f189c2de8609224d22564a48894a3ef00f407c51f5926a1e628f9d155126523b64a988ed0b291e2e3c3878b0ce547c62e58576a3df1d743cc51ed926e181c8f5c939120618f2455c8ad1155234e49788d2a3d31c342a484e8a3cf40948f2c5df0419478e03d81c4a1cb171449b883f0f32070c3ae876521ca155c5fc51e18302070a8efc7670f3147762de860b0c79476e3f191570c79476631a84032059475683791d4a2570f940fb912aa3af156c30051d587f60f541eb835b229d474e03d8ddaa3a3031c01251cf8a7a) (ReplayFast.packedGroup 6 0x18dc31383b10b8a30d40fa89fd0f5a1e0495291b5174e23fc4838903036a18d44a98909127246dc47a8951127a20fc3f187e10f361e6492183dd0e3a1ad435e875d0b12310c2f1909f049e2b6c1168079025606fc6238181093e312462285c92315427e31a81190a9e08bc19f874d03fa427a31cc639254f1ff462546398c722e9c4b58c3503ea182c95292a2829701f40a552a58b7a1eb41f291628c7318e4951c7f1189d464631a84550a6e464294fc635081608a231cc96b186a07843fe8c4b075218e2825c63520954a7607780248c731e042de929f035246dc305862b0f361e6435a86bd0eba310c31c863d1202252442486bd188617443ae929d23161dac624504b8256412a94ecadb0c1607d494e46398ba21eb431581a904624a6c2a780a70fc612640f1849b12a211540bd842d12a6311c47088ff0c721444622918b18924a862aa8564a53f182c31591eba3d624da94ed20d18894a6e0d48231253318d41ee8119045946de30587ad0c5618d40fa85ed0c4618846228c490aaa18f447f895311ea25442f187e3093e0f748db8c46a4af05fc92b8416a52f1dac89852958c22060489852118c5a4842949c5930f3520ce88e88a2829749340a588bd127220ca948c61122dd4a3e229847492d71ff44b552658b9e155c2bb817b231649846228adb245318549145261847e41e2925c60b03de18b41f19171251548ee0c4820a92d71fc40f0896b249649941d6926118dd48861f18781075a18b40cf85c524764882930c3e30f0207bc3898bf5222e228c45285d70b06067c4a48939169a21244718937041649843cc817b18ce1d748f8480d801223f4406528d8c1607bc8d6c62d23594a2e1d08410a507067c0e151f18aae18848f8526592d6492c31691dd120e242449e88a91202252447188490b7a182c0f782130fe24a0c124824b25164992890c62d224149960f083ad24ca155c31085cb082e082c0bd85770aea1d74849879d0d7a0aec1578c57014e36da945c62d23ba241c48488a903c20eb41f18410a5071fc44b5862d23ba240c49c883f03c20eb42de928307f60eec78783e316a2067c92152838fe225ac941862d23ba241c484893d115224044a488e3109207841d685bd0c1607bc93b92650aae172c20b820b069205ec571857724d21d74053879d0d7a315a941c7f10c424a0a944c54f0e994a1e05392858a9e05a2890c77f0b2644841cb52838c5a4774480894911c616f4305926524ef0f8c912527580f20712932d26118d5492e4b582131896492c124824b12d616f4305862d0c7a241c484893d12022524471884903de07843f88c4f0f02499493a86b50d7a310c053854f0ba2126424d85a1212649dc15c82b3057a36d293bc5bd0f321d742e885bd0c164984624820b02f615da938d04b188d492e625927703c225ac2de860b0c5a18f44818939107e49c45a28adb0fe2492c627528195b61d24386927f988a03ec06f851f1c0949f6480927b929221241065277989616f4305896b0c5a078431e8901120e240c4a489091272212449e883f24e22d1493b80a70ba225ac0f792750a9e1ad424c85ad24f32b240f1527783c225ac62585bd0c1618b431e8907121224f462186bd24eb07843f88c4f0f0249ce1d4879aa4e3067c1d89242a4df06b4832526d835a16c2935c54f24c549a60d681e2a4cf034c10452458b7a18b40cf83b1248949962de860b12d618b43108c490c7a24044a488e324c315540c49260a4c71744053816b02d2030407e8049008a124c2d681e292d71ff44b55247926e24e492348e9921223a2930c76b0acd20e64568838919b254c466525f80f201f45a341c7807a03d20dfc1c70b0606fa8cdc62f046a466a92ec5e10bae082a92dc54109cd49661b5820aa4af070c92ad1a31149241628c860b0c4e127c928882f106a254c49788cd120a13e42bf863aa4a715542db81890ed618442b3518b8aae462a928c0df0a260522927c5572205493635e85c100fa114c28b8474a44b189c912524b8c16189c2de83a90f022fe431e8c491202241c2ab86210b9625244848849127a1e6c3cc86bd0eba310c2b98577087205ec62280df042125ae3f8896aa49310f42b95247914a105a922d243107e24e448191b4a48705fc0e1502d87fa06d40ff8635205a48e68d9822ea3c316e48f05041864e0e6a502cf7d057a41024b5c1e112d6313c6378bb5075a189c8ee8907121222a42009233082e0d2408c8ae292d70784315878124720eb41fd896b176216f48ee8907121222a449e879b0d7a2ea4502824924830eec7864a05882e1ad40f0834905760abc55c854f014e126c8498db692d707843c0862b0f6a07fc1ea83d704be48cc8a883592366032c1d6823112d60d249208a05024a359c0128fbb03a607640ee8eb11b96062403e8c6718a6188421f8574a4830d241d691dd247f241c48488a9082d25ae56f896b0b7a47740928bf9120e009456e8909031a155c31085cb127a47bc2bb523d8692105a91dc953114224cc41d84150f360aec0e252398f0218ac3da89ff189627f45d385bd03fe48e45a283b1236a241c200890907aa24f43cd86b50d7a310c8a8923306b2093c0a98157021e044c24d8bf9004a10fc624523983fe18d430585bd13fa27fc3c0862b0f6a06a431e8907121224f420083d5220e0f5c11780cb06b6))) (q (ReplayFast.packedGroup 6 0x18bc8d452bf8ba24afa825c5352095441631a9104a20f18d4883468580721a12873c25521cd48ce34b9084a12b097c84a50558c624152821c25f208509d612c8274888f109c223444d884e11323adc55b0eb505e62ae817884e30964138427384b209ca323c62f0c8d15ee2ab857a8aeb155c2ba45798aae15e2258c42b0961112621384488897109c22545058c621412230c42908c10bd612e82f48a0f18c428345038c62140a284c6310a11142e318850a8fdf18cc3f7435f84be0d7a116c6350459089e31a8226845318d4114422b8c6a08aa29fc5cd0a7d46561fe92328f0f1e1c8ca50f184ba43c2848c25d212140be31a902ea5bb069c0f152db808602b296cc405045f18d4117525b8de210b406984bf24b6311223cc4790e994a6622b85b0a34b085c2ef84f8832b005c0ca50218b7e189c0e291a52041492625384e8908b211448551f3a3e61e628f6c7ad0fc606d494c51038aae1dcc92445778f02155c31391030aee1d7462291ed0f314a5e0c292968ae71af42b952d78c6211542d852d586e20dcc7ac52d3a2ba2e9a968c7a1189d4b3e0f281e9031647fa8aec63522b94b362168492a2570ff40da8396917f1dbc45f485390a6254c895453f8c5e186c29f8646a59706b483350c38c2e451a459d0c311654b0630b917ca3b31dbc8ec52b1929a232e48488ca917f155430b88bea36b23a44a6514783de082a89dc7a10c2e1f22483c1ad03cd22fe3e48189227520fe3139147120e240c4848939127a20fc4a348438c4e46d22b9c55700fe17141d892c10b26163c0e28841108624bc48488bf127a11cc3ce842d0eba15ca089c10f022600928cfc5c50c2e467a4a3c5c5076201fc35e92b09093251c3fb8848a3b3185c8e54bf7835247624a3c947189518f6313863c928f078424a8c4d109216f431386170c7a24044a4894717ee486461a4bf7875231343b387bb189a16f430b86270c7a241c484893d0c661e643bf83ff17ed4b263d39126a58f45e40df522b833e48aa960c5570b8a0ec435e91eb0f36164449d893d125e242445f884308e606fc216817b0ae947ae2e283b100fe1af40e290fb0f3521260f08849168a17141d88495189a4b0c6274849989e1e0424a8c4d0c56185c0f088490b66173c2e585d11896312462187650d7a47ac3ca4849989e4b044248c4aa4e318bc32385510a8a2b6c622926581f6498606f8e02909307841d48495189a18bc3c087a10c2e4b146248619258e160c2e08c430a9649843238adb046a2e9c0f79271129221244a3912324c949c6315885512aa085c3f0810102061c7493852c7892a3134961c7810f42185c3b392c2a58b1e043d086170b6e1d94961c799126a25244a387c8a58312546269235189d4ae6316819f04314ade308818122f94ace28a928ea497241c48488a9247b0eb420b51c584b2471291cc17b23192b663d987b10ce525ae29884e291c717b42ff87da917b24e445e45658aaa06048be905f0ac91bee8d281be8c731c1c37d44958c7225ac0f092390fe216cc2cd923d0b9a17442e483ad092a4b04313860b25662d4463591dd0302242c8be8851915a214224ac3ad18822d0c61e8c3b0f02182c2aa81812052240448389031292242449c88e3127a20fc2b2879b037e10b435a807300f212542a78ad8a47b48f4963924b256e171c1d6921316a2315c635807f254b18440c081bf22ee45f2925d2c7075a16cc6208b43186e30f43c0807f0d7a171c3cd8c3b127a06044848843037d48f62d985cf0b964ae4313860b254a4acc5088a0f18ae31ac1d691dd0d7a240448389031292242449c8849115224f445e917d258a105c3cd879d0ac20d242c78ae308de14348db52398c7225ac0f0924b0fe21ff41d692c3075a189c31b860b259631045a192c90b7a47743c08901120e25244848849115224f43cc875d036a101491c923d0c6a046411781ed0bf2082c0bd81810aee30ea91cc405036a18d42f6923922c94b2e1d6860b0c4e4774909890116a22524424922ea47b48f456c52c998822d0c9108ba4a5734ae462952b7a56e314a963c3ad254a189c2de91dd2566241c4818b5118ae242449c807f0d7a24f441f92b1a5260712952d2b1186d492e31c896b254a1fc492546fb8df619ca95fc1a90462029c0f1524b83c21ff41d692bf258607841d686270b7a4774483890911524b14620924b17494afe1d687fd257d412e39d904aa58b4acc20883df17694afe95f92c3987a4b069098c6ea57f0eb431385bd23ba241c48488a9082e0d2495f8ae325662b6295fc231014e153c95dc11902d14a963f881e112d618e495292bb18ae30dc95ec3ad242718ac90952bb8c7225ac0f087fd25734adc61e52138f5a484a95bcc6f0d7a17041d687810f5a0f8495ac79b126625464a9862b12a21f8a952c7f1254a315c61b85bd25654a9631385bb25624acc5088a0f075a477448389091152104420b83df06922ed457192a5236d4ace305862707c218f4483890911524a2a958c5bb0c4e31041d691dd0d7a1e04957d1190f354ab630592ab8f5a07d41f29163a2c6160c954c581207149fe93f8adaa54f037c70252a58a9208c40d486350232089c0fd81fd23fe078c87e8160a36f08c40d48635023205a4113808d013207ec835509f835218d42f68119044d18e60f0896b0c724a9c9518b450c16) (q (ReplayFast.packedGroup 6 0x143490f8b45266a42246248c4d269a310c2878c47233e2384843934902d2059c039809b225e03f40cd819f25a54d3605486cd02d605a424d80492697030407e50d5836e43523e2d3350efa14345a2921f211246a462485b30ffa1fdc6268c4f0c1e1d948cf87810f42238483088e522aa24d44a587e10f2a1f1438e86b50de21d3290fd33504722e9c90f93458ffa313290fd335168a067c3fb8c4f0f02487a99bc11d0a0d4cd63be850d1092312c99a8c450a3614446218c4701524cdc9a0c11d02d14cde3be8c4b266a311428d8c430a1a212405486cd0936144462382492322046c2578165009203f299acc4b0efa14345a293411886145462384a7268a4cdc0399335189a1c3431184e9029a4d0a99ac4a702fe4cd29a4c10102362e9c9a3c19f03de085a99bc60b0b7e05a4080811b174e067c99b53458efa312c9a08c430a2a311c253850d0492046c9a1c73b0a0d4d064248c4b0efa14345a280a90d9a126c2168439189218142df90291202418499fc18125414cf6302876520524cee8318562a673182c99bc63d03de23fc8438216a66b18242df93350202046c5d3819f03de070481e8216a217442c10b53358a0e1c7439b8c4f0f4218f447f890322aa468c3f0859303814cce8ab863ca64f4184480863ca61f17fc3f748e79192239a977c10109f524be480863a8efb1df42a8892ea3db23cc4ad492f925e2d1462585bf24ae23fc48188cd22aa468c98f91ed038201cc98751ed833616442c9819f174e454461a91ed189e10243c6822d0452040408d85ff188e4bbc3f751ed8c4e47b2987d31f168a312c92b8901223a23fc84385bf125e182c993930ea5ff240488e92c1186a454497f8ba6a66306bc012532f8f024cb63d087e2a65717f42855329a4ba1f22993c1ef042e24e48c1c10123054c3e5d39151261d4bbe38e84fc8efb2d141d5877c9dab1a54225477d925e1df476a52eda402158a3bed0890ffa1df28fac4a70a051df66248c4d0eca3cbc3bcc77d0cb21de2788c5b90eca183c2b3913120c2164c8fa4ed598963b549778b4525da06fa76ad2ef125e212409782951e2236ac16882cb01523cb476a8f0118861ae401b90efa1de4072992c4532647127c27c52ef925e312c98f92ef174e01cc5a285bf24ae23fc48188cd2346070c0b581690b22034c080811b1272311c990c5df09f14bbe5a285bf033e4bbc0e1531f82fe2d1298ec67d20394c6e0d78178a63322ec23852439206468c9215317880a4c1298ac3dd045d4c4e40688f4a61f45f461a524382fe06fa497c92f0ffa2d141d5892f261e31243108557168a312c92b8901223a23fc466860b0492490c2c89313245e30d2989c63503fe1ed48ca86010202046c24e84f9188d490e5a28c4b24ae240c8d185c524854c46345844aa61f2d14625930da4ae4c2e4809309a0c2494a949d1a311f6171494991e0a60f185c398512f8b8a06048cf912f03814c161418340925f2d141d5892ea6070a0c1cd5301818a03f297fc1ef0c2e447a497cc4d168a17144978239174e4bf60f792fb833e276a497cc4d168a312c92b8901223a48c42f0892ea5f31ad486452f78eba15ea97ac6e905e94bae97581c4a5e7013c978c69904ed4bbe5a292ed8b8a4bae8d189030c814ba624f84f6a59f447449752578c164b8a915c04d0895477608c9194a39f127437884e8a3970a0c1c951c3810a46fe4038816a37b115424851a782f6463a8d2c03f008615d28bac1b700ce16c28b8c75d02f615e28b5c04b0af143560d88024a11b108c84650c78c524692858c5cb259d41b61d192568297145c0a550698c22472a82ec1b5237941160da91bea077185c8e150278c4e469a6dcc62d22e9254e308916a9293189c8b84943862e431a4a0c63520d924e6313905c926f18d4813493183ee48aa497c617238d24b61fd9044924b0f9481d491f8c62473a132c68704c9246e31391dc921f19dc86a490d854236e2484c2a920d122b612a90b0843718b410d427b84a609ea320c6270c810d5e12b835685c7095417142e584aa0b92170c25505c110ce2118432886b108c21a4431884610c221bc423086d13e631484f88acf15542b345638aaa158a31fc6270c7d1f8e31587e2843f18b410f42178c5a085a10ec62d04391f9631587e48fc318ac3f044ff8c5213fa27ec62909f913de31484f689f718a427d4899915a2262448c8ad112123ce48488f2918724244614837921220da427c909109d230648488c0901324c4404481992622062407c943101d201e4a188069163250c45848619286218247ec943123d232649788c8906b24bc41a4873925e21ca462c939118923ee49c8936911b24e444648ef929223ba463c949118d222e4a4888a90fb252443e48f192a623c2449c9531125227e44f892c91f3227c48d48df913e237a45bc89f116d237647e88dc905723f4415481b91fa206a329c9410ca512964a084a491ef2504492482592822092329c90d0ca523d648786528bc723ec2f148f391f2178a478c8f50bc523be47b85e28b2b23cc2ca48c591de1652461c8f10b29129646184a4901f23142524009901e0022404c80900114b9e3c08b358f5a07dc59a52e58d3a09fe129827e843318b410c52e38b7e18ee313863aa5c3006c1af518b8b92187c8c552df835208a23f3c62b0fcd440e3109102a353) (ReplayFast.packedGroup 6 0x15c413b8c470a42146c56d8c450e1a4fa2623c5771896182c4838c430b7618f4480911d02f6311c9f08c44988f1df49df86ab0aee06349f3877304ee15c43b88c4b0c16241c62185bb0c7a23fc46681d303a205ec24a86210aae27f44ff870d208e311c22993e904964b4c31a84eb01a603d449c80c703ea4e429f4c54905ba138c3619376a7cf312c3058907188616ec31e8901223a1df49df8577031a05ec35586210b9646049f393e90a1a148428a851b15b6311c6228231094e2e9c27481ef24cd4fa63be93bf0b961aac3109181120e15dc0e981d1031a12549f4844b21461a2c16e53e98d561df49df8577031a241c2e58621230210b424a8c4b0c16310c2dd863d120622f40e981d1088609dc9f493eb0d6a11bc2298c470e821d2c8fa53eb8efa4efc3558577031a172c3109181088609dc0e981d105ba12529f4cc4b188616ec228846f0d6a0b729f3c70d0e0e112a483c77d0aee074c0e893bf031a1aac24a85cb22061b3413b82dc8aef312c30586ab092a1df49df86210b9615d48c686950b7a18f448188bd263e15dc48393d9988610b424a93bf0c42312c3be8073014a027c56d844b0a421c34238845108a6311c29784a709d21414951c0c101e915de35584950efa02ac9ec8c4b0d564efc2de86210efa172c2bb92a2a68b23ec3cc46ab989631343049345188616ec31e8901223a472435593e582f6479692e9230986b1eec3f746ab989a21249a28c43189616ec304863d120623ec9f2890b107222f4480913f118e44743be93bf0b96079c03980a515b6092c290863523ca4c1c61a81ff232a04040a380df188a187c35584430ae91aae62585bb0efa4efc2e5855713fa27fc30f8575085a11c422884530b62311c29784a70a061804355906ea3cb1df42e5875d231e15e4622842d01be479426153e58ece4f029a2c849189618243be93bf0b961b3405585bd0c7a240488e934524624c7c92e817b03cd4f8e2d58498a7c31df48a38211174e037c1188adaa7bf01cc0f453dd835a07a29edc4550a054b2e05583b725954f663be839f25954f5e4809329a23a44fc99453d5893e23c29e9c59d0b5e078a9e8c5af03c94f3e2fe84e8a79b1a5422652e988a64ba2993d3270acd4f2e226869109d14f2611793c7823e049401253c582024d0e29784a72685431e22990c6a5a71df40d4849d0bfa4b4c27c53a3a7461f6a823c52f208d4efe9df8c4a90d7194c43553c38e861fba896c07d0d7a44b29e0c77d073e1e7435e83b703c14efe62493bda61640a248fc73b123d42e638f90b8a77745a431d53b9814a07aa9dbc0a503d14e5e31a85ab0b424e5a9d6c35b0eb54e5e3f782230c014dee2cd85ad03cd4d9e0cd8216a69f1a6485d53458ba216b40d484990a9e092a98fc3b70ef94bfe2d781e8a543164427c52818a224ba293fc58f09f1496e2168496a39306b43be4f31844e2e9a703c5df042d1df63be934526ce1df25a2c42d0eba46023bec77d15b6312c7038c49168a14849db85c918852d166258b450efa2b6c92b890323464c7c7988c4300f60eac0df4f31a63e2d143be8adb1896495c48191a311f624047038c491e6218842df85c920a631149cb8f2ca0a71724310870d0a82493c21c937a9e632d14625934f189a4eb492b931f25fd3cb606f937e9c0f312c9a7877d15b64ee4703850d0a42146493f8c43188e1c343119053094e13a427180c1087603d2703cb450302155430585bf0efa2b6c92b89011206418445e91a30ace4a847038c4300f647240df4e07968a1fc4627842d0efa495c48191a3269e212436693bb037e1e4c79692810a823cc407d925b1c0d4eee42486cd168a1df456d92571202182c313934f00e64eec24d8ba70a6a15048a88c47188a30d424f81f50f5a23ba9ddd25711fe421c2df819f03de085c0988938a7732d140c08c4b0c1616fc62693ad24ae240483091faa76f1df456d88490a1a148428f85191886311462386cd087246f28e4c79323914ed62fd87daa767040c4924bfb97f6159a9d8c04908954ebe22f9076a75b14343be8adb0a42147c28c8c43188a311c22a84a727571cec2815351a3464d429d4c0c101f14e9e45e8470a39311dc23a856123914e960bd8574838b170c3ae857b085a11dc0e28470a74717ec27553a18a96093a9cfc28b0f1e1aca9cec0d309d54e6e3c684090fdd4e66080822ea72f10b48c0875d27094e562629393919221329c8c7b518694e3e03080aea18f040c863538d815e4e2e00b818ea713234c42c538795b218029c2c3ab03864e0e2c98798a6d31ad424b534fa69e1ff49b45381808600f4273537f8c2a4474463820926fb177c261537b89c6139c2559379808a03d29bbc4a90ce54dd6929876b17f51c0638084a909c54dce2ee87e0a6e308649b7c5e10fc54db617883d6a6d70eac3b5818522894da66269367269d1cb633984ad0e5a140a9b3c7f7189e4d8c5a2536592aa44fc98353638b8a0eac96153618df223f448a535f8d6a1d329aec7a126b71e043f0535983fe08ba9abc03f015d4d5600d818ea6a719843ba48bb9176158a9a8c85711a2431a966d2cd0ac54d3e3be824e838b16443c981c4a6931eb499ac7810fc54b663ae9238a5a7040496c521f885e4cf28edc4ab09c944be3c091da91c3114c27c47c5808611223bed3350ffa1f14622877d1092)))) (q (q (ReplayFast.packedGroup 6 0x38747b783091ea9446688c879aa9ef0aa479c52afa55e18f29f7d3ef245d53d61bc888fa2be223aa79c0c720d603d2a78d181032d53be3498270a9db01140cb54eb8c2a038c1074211987a03745754207840e176410854e989220b4424954e78b7a18f2a72c17b249d538e3669428a9c3181c31d4127824e048401254df8092537606080f6a3cf2404463911d0c16479aa6dc0c501ed536612d825905ad535e025857aa9ab012c0278574a9a71974008866f031e1ddc8c654d188725172a67c6090c7553362e281c2a9971a3c3bb54c1a30253048c654c9826e13e2a63c61f0af553163bb86950ae9530e8c6918102ea5306026818ea97f17ac2f683d6a97b0b9c18d54bb8a9e1b3424c54b98a9e428aa5bcad9120d52d600580f6895f12bc01254b38a12141c2d685fd045d493e2e4924e8dc31b84258506b808a01242ba4113a92a044c0d9d495045a08ac0d9906aa963044408a8024a95f026c0478024a88b011ca2254ada5e60b5aa55c5bf0c7952a60548168a94f1afc432c8f910c951c611b9470a94b10bc3029057118e24baa51c7ad282152862fd84e2a93f07fc115549d8a86126aa4dc45d022e1412a2ec0a928b952667848e9706ce3b4aa4bd16925c552560fd81af0451524e3029326a9232124219548f8a9e05aa98dc1fb263552363cc83950f99522e0cf9424a9130b9c18f54878d7e0214a42c81b12314d362a7934ca9072404421548183f61802a3fc03d01ed51f63ae9144a6eb16dc9ba547b8b6e44a2898c185226151e617383d0a8ef05fc74b533183664cc2a3ac119045551ce2db85c116e151c61fa946f823208b2a36c62b0c522c42a35c3f50459214e08080d310a6085aa34c1ef2571519e47d879aa8cb037c30a820ca8c71d9c96451318c1e44c2a30c2f5065e1ee43f7545f8de61f2aa2ec6cd0a9e126aa18c7672861516e3878322a8ab5154a2e945b1f29517617c83051c59516e17f8e38a8ab3d34a2a8f46a8b30be41838fa8a8af0c047e5545585f638520cac00b0329514e02594518d2e09daa25c5bd2895513e0cf80b7257151362eb863ca89716dc2e28b888d4b1a9c35285b0a8931a5c3bd543ba8763c9aa23c70d0e1e03e2a08d4110c755116349831704ed510e3b5860d17f551068da910ea3e71d9c3d091f30fc550fe3cc9119a23218eaa1ec5c511f6468c3cd85930385239e21788e6a8773c241b48ed2a8730fac826543785ce0c62a1ac2ef0ce550ce3b58767171550c65ff9218a85f21dc440542d83ea185c106542b9bca366409e8e68a853115429a8498a84f16f449c541f8b7a4f828a3c60b228d4fb630593ed123549be05583b724dd418e2bb9063283e2d2aa12c17f204d508e40886f8a84307d4106541f8ff21ffc635936318d150763869046a8371e841f2930722661f8a831d41320c550663c09417833e2cd2a0ad1790381504e401857692a716e43b58952a823254447f540f876201e40df41998c461c3427141938332003c0c9540d8ace23ac4488378a817147c06f8938a81301e496354078eca1e624a9c1ef12a5500e30893ed2051418e2bb87ff0aee18448319403169a2d3c81487a1120244fca02c7650f91500e8319363277a31b28cfc54902c9418e8cf87f918e2418c637519f8ff22d42831d02920c6467aa00c00d015d4ffe4788846a7fb067c9fdc17f0756409a004c8b700114fe602380f4a7ef032c01253f58256142a9f9c7a1117d4fc696093efa0b6210a9f6c901223a451a9f5c78107562fe293ac3b124e94fa62158600a7bf1d4c9ecc75507a916be2d7822ea7830a3c01253bf8d2643029c8c7810f314dee14182d48d971b143658672a04301e41d890209c0f040c70384faa63f177c262527185e60f5a624c103042d212645b88648efb1a4422545778efa312442485770b9e186493852d3919a13e2968c545211149ee9948934a39307bc10c4c4d88c216c2624c5770ffa313462485b70aee22fc3fb92d0a293040c47048e78c1a415c4738562a0eb158c90087949e63186c627c5450c8d312e1cf93de988b211c84388cd174f4a8410b49fd88ba04a483a48498aee1ff43be85770b9e27f430c87f7189e2e9c2ba918d0d2a1d743be8849076e06b462687a10f02185c3bb87510eaa1f241cb894507ba25425d3cc4d0aee1fdc62787a10efa185c11a8ba703de05ec8a44c43a4f6233a56dc6610eed27fe055854b0d9a173c4ff849b0dce4dea4ffc6cd0a9612624fec77d0aee31246268235174e07bc2db91d88aef1df49df85cb189627f44ff8577263e188442485bd2722310c30592d302f6062c0c693c1239207a403980a501262b6c01285210c7a242c41c93d9188a24e40a381ed03de04047984c4581a6037c622870d27cb12ac27553d99896182c3be93bf263e21242de85770b964f048e481e9014a2b6c31e8903117a24049c88c430a424b4c0bd842d1e5a311422193d8a7831df41db8848a5a74e446218c4b0efa4efc98f85bd0c4215dc2e5918d0eba4b4c9e0921ca5a7312c30585bd25a54c7e2bb877d277e172c6258c4d0c1221249c88c430b764c7c31e8901223a47249f281e4a7cf451c9f0d05b0c794e4642485770efa02ac98f926ea5a724f4623d17f0c79241e3a987768d57040c7374577a77e312c3be89fd13fe1aac31084950aee06340e881d3120e310c9f387710ee6) (q (ReplayFast.packedGroup 6 0x3312afacffb1f520efc7ee55f385ea195c13b55f1885215642d855ef8c66155c31087af018d57b607380ed00494b762e5818b25b94bb62db92ecabd70b3424180509f5f045414795bc9f2f3e5c18482fb1f5d3e5e7e983031f2d57a60d38178a7a316749e855e7835601c29a0c53d268157962d1855b06be0e62adfc1ad2b7e07a2af1cfc51f9e158475855bd88b201c2ad7c0a72b7a56baaf0c061007a02c28fec5b723f9577e2a58646a59b155430688ee91771704309842f0eca22ec237408b8b6e1daca21879902f624d40f190610b5a4b32044c0890002022a3cbc7970b021e72aeec73b27b5576e3c086132bb31d9c89a52eda5da1e72aebc1ad014a0edc0f455d5880e1e340d69303876e4c0a82ac12320a9574e4e889d50049527e200949eab9b0f84ae655d18f020f8c89a55cf8e7641caae6c7810c1a1d9489a55cb8b8a0614a2155c98f6a413c1eb82f101f156b60da8405045955162cd8646aa874634acd875d085a1e7483e846ea953153ca545539854654e2898c76f226151860659460a4eb171493a521f8b76487aa84c2b32a85515e1b89544a67b0be4a2b44a58b6a4cf2212c4250949203e212880ea2c307bc8b047cd8d2a1f32a52c1a92a1151ce06294a4a53f1714a394265836a4a7a128c25104c944560d49114ab37171cacd51038b92440aa96c7ad07c24cd2a01c3b5035a54b28ecc5b7117d46e60c49402912f1e841f1916290b70f0444b889510b62554ad644af8a12141c22e84aea22b08cc8dc50d38aae434a27bc51508a613da23ec7812229019e033847d08c122fe8ec85e1117d571e0ff86350f6a188c30055c5893e54c2ae1cfeb1c9a12fc7f255c19fd6404c1b78f64ab7f16741cc55bd8cc6196c72786ceab771dac3b38a8aab73152427255b78b8e18648c055b5884e10ac30d854709c556ce0718978ab63109c336865b0b961ddc8c055a18f821802727c54f1c9d24366d995a1121a3d041568dc0ab5f109c21485d1092d56b60fb95ab87ca1f8cad4c5930431569e009801f01ea03f4ad2c54903310f261e48600a057174421384290d9a40aaad1c6330ab210a4936c78d24d948263da860094c714bc0cc4a5394c6144428d8a5294c7298c28a8a508333109c21581989c9f109c21480a70ba2124a71bc4270856188c9044e2b9c6e393c17e8e2aab4336cc6e68f5105363df2acfca7714c210bc548559d875e53328dec5352379566e30c8574ab33037406f8baaa35b0a0c1fd839a8f9b15c422647c78f8e175c3e651698c7e45a410d4d618bae17848d64d519ad235446b0444f80921a4422755978e6a1cbc339559589a6428aac9c28307310f6612f825d07b1242602e953684a7094c4844d0d80ca02b2683c6b51a0e3432ac8c15b01e9563e12e82f50cd200926a8c2f91aa1563600880fcab1735f46b483071aa15436023950cab130b243a655878d1a56160238272ab070f8c1ef8b6085c31b6c1704d1f9a3e35441828d68ab031a24367557f83ee4ae26dac5c11b6955ee346957aaafb1d2c0b2557b859e529e0208272a7830beca534d119aa20ab46884d07855e341a6b5c48d0161352e0e982489a1b352c68682b51ad5359617493c09ab31c3c3ed4d57979210bc5e24d4d958e0f7c577428190160a026a3cd471aca352c14c8d569a8f35346a382ab1ab1353614f82971a9955e636b82e29a0f0aec6834d099a12355c686829b1a95342668482970542341a684cd09055a351a6adc6d30df1354eabc8d531a8e0abc6ad4d5385460a5c6a955799a9635ac14e8d56aaef0a0c169557580ae556aab9c0bf05c555c623686beaad718c431a80c12ad555be85a909caadb1b6c171556b829a551aab4c69b0d7d559e02e955aaacb017413d556398022e5cab0c3e31811557e02e827eaabb42d413d555b8d4609faaacc7050ce5555e060812ca5cb017497255558d4654daaa9c1ef0c160822aa8c7811249553e2de8640aa9b49f431f554b9032220aaa4c6bf11f221baaa3c061025955161b68f68aa870abc15a8dc8aa8300b480e553f80de01a428240338d3600caa53c0bb2a7500ce33e94a700664072a9ec485214554ee36d834f285e0b8aa9cc05d2a7142de1a790b701c954e634e9537869e42ac13f5535916e2072a3ac3f528e954ce2e7823f235154c6229851509f154be5358a67004954b62e7824103c951d611b9474aa5704ac8ca5529847a107aa6ec03d029a5372399c73308b6140aa93c61f094e14bc38495258886138a9c3c623270d548e244868b00861132a90c5bb0a2a18ea064c17301920092a67c5bb299d547e2dd8640a17b19dc85e551d96c6462c5b2551b836a0fc411b822caa33172c04c818d03c5456e305915b0c79545e71c8f4d06163f2aa7bc0430d16122422554a58622011c07e4dbb8c42188c85d4db58a3652926d9cdb5055e0a8c15d8db29b6b36d415a829d1b7536d6a7b8db4aa2b3d8c72b83051f91544e01f80b2aa03544ca808e2d06023852a80c3032a01544e72c8f6505fe3ea2a88c29d05463d32a87c01f002603f2a86c69304e5542e41c890aaa1308cc11455078d2e09c2a82c26311231dac44855039ec239541828fc6aa030c2c7a354ff826605049ddd3bb042d53f60639378a9f720f4a7cd11d040d3dbe0fa90689eab49f431d492fa23a24ba448d253031223ac448837c9c3b) (ReplayFast.packedGroup 6 0x414b7e87f714b13cdeaa1884b1591310e419841694b318540f786190b8e4224b5795df0a7229642e08a5b07c62c7467e80df1886452252dc1ef0b8e0e943899117114622942c9911d11f61e64b5c820a94b30e9452d8a591e6e3382b87c3fb076e3c3ab7ec3a515262a5c9138d051e6f03642c196bc9e6b1dfcb544105ae1204148348c9b074a0f7c0fb86152dfa5b6c78d8f0d1513228c1bf911d24b23c22543c3dd2d510416b7f8779020a41a454381ef0c260e943b3970b2e0a1fdc5448193171a05fc74e4a8999b63c641db8c2d0d7a5c3c3cb8f35126a1d1488e8f37097a0832543d069020a33fc66c8a89150e170406c8532ae1f3cbc3a58f3481b318540f783a50f020f8c9a296bd0e262fd43b087690346069445088a3114a1eac8aa911d11f61f9c105820d0f361a6c0c380d926255c360cf817f03de18548bcd1792b395c2e3c083e30f422fd2082c1052e131de4b83c7671e4d04168348cff0c2a0414299c7f71a0504160f783a5150e2a243c083e3268a581c2088bf50ec21da40d181a51142228c3d591550a6657fc88e87e719ea082c3908105030e4c4ab82c40d2df541a63b59068ae070fec79450698b6e07bc83457018f3e5aa2252c6372dd61292b7fc40d0c6e5beab7ecc9b26470f7c3894415875a0d2420a4c358a224c8a252c6370eca129479784b9100a3cdc3c683ff0e7e30d2b7dd227100959be3c683ff2cdd5be61d48c16adef0ea460556f5893e5b1222cc1ab08b15bce3cf87af193e582c3e456f187f64c12840c3490d7a420294cc78f25315bbe188964caddb46940f356eb900a1d0cb74c78d2dcf0ffc61a56e5855e1e5a223c691088d5b8e0d683b703cd4d161f187812c0e10442c1934511495b861db93b8a8bf184ca2f56df8ece1dac67f56dd8b82183421785630f2611bab6dc3a503ee0f7cb6d8583222d5b6e1ef81f7074a1c4c88b96c9114941d62db9074adb31e040fb83e50f5a4ad499a895512ae225447d879506ca0f02b6bc3a524255b5614182d6ada71ad43ae87948a671e048aa95ff0a661f9ab68c3d70ddb1bb425856cf8a26415ab66d06f0c015b2e1f1932ead9323ec9c156c7874a1e62263d2b1098d5b1628984f8ad6f5adc26351498a3a127c8a456c38202034c0398160972b0d1c5ca51af8b8e46ba5cac6f3172a105a86cc42921b1119623288c4ad8305ecacd56bf8b8e41acb4156bd8f02581a5a2c8fb117a1e745a2846ead771e3420387eeabf301ec081845326a2440287dc79d21f644029b7c3af0b8a1e041f1936ea0ab115482a453382021c74299549b850657e229dc53b29355ae60bd875d235d5ade21696b58eba56dab59c54b2d631b343a656af8aa24222b56c7a10f4e31fab55c25300ae219a08bc11700495aa639c87eead4f1dcc8c6555d8c264a5a383c7730e0e1f6a144c08900ae557440a4117a1aa0a24047811708ba01c2b52d6a518f60f8c65056a587be0f9466556a38cba5a863378776ad3f1c2c34b831cad3b011cb244adb8caa2b6ab4dc3af17f95a661d283ab16d55a5e7ac8fd906ce3ae2b4acb8f193e2ff466456938cb619b43bb55a18cda19a421595a097f716dc5fd56918a161d0c282568f87360e4c3c4835ea91f029ca47534f809e4d3a95ac7810f5a0f9495a568d809609d29b7c7991266421c8aa936f25715a2e025964ead1305d41af56878f1e1e2438a5685a8a6428cadb56838b8e46bc76a959aad0312148d2844a88b31164869567f8dc60bd2b3ec25904ba0c62b3dd155266959e6141931186760e4c16f83550789120e2419310acef0a3c1ce567582ea0f52b39c5b723f559c63498274acdf1cf461a566d8b3a167c1cb566b8ea61f0232bc6570cce1ddab34c10309f1599e0cf83ab0f024512b32c0610159598e1d583a916795986141965f87260e6c0d8835eacbb0a3c1cd565b833e3122b2cc2830671595e3aa961eacab1a3c348857aaca71d9cb1156518a225382b27c69304ed593606280f8ac971cd435956498d2e09d28f9c78123e5591e22e850aa66f14f439d9336ac8b18c422a90d2ac870b9c19d56418766472a976c6bd0c1a10bc976563f8f0247aab1ec73b0a1158ee0658340a0ab41542848129004958e628d851f155958de2889056ac6b565c3a6563387521e62b18c5bd0c0e1dac99d562fa0b21cc2ae7c5352b9d58b636690c8ac571ad486444ed8b3a13b2b14c3e52691589e1f7841e9acb0d046b2833eac4b01cc86440e18de6038426255dd8a6a5772b11c5bd0c7a240c47d91a32709588603280b0a677146c217933b0c75587e34b8776ac3b0f441c0833aac371bcc3e3521187564842b0cc9070eee0d6c1ea56178a3e5382b0ac76b0acd43261d990c8ac271ad416d50a985e60bc485454a387ca528ab08c59d0b3e46b2ae5d1a503c50e561ca8796a52f104488b88a30bc244fc9054b95972a1f1a908d5cb0b264a5a840c3e32422160c840560fa71213e2b06d57f1df557eeafd8f0cac172e5420b514387c6450cb01d08722aa580ab04c347082d581e1f191170bc22fd28a1c3af22854a5e3069296ac0b1e3c22d9076a4231e041f18415242222842f08950ac070f8c99a85e1257158063228fc6aaff19147de503d87be067cabf903d220157fe84391550436178499a55fd8b8a0ebc3cd55fb8c8a3f9aafcc739080e0d02afbc7670ed6))) (q (ReplayFast.packedGroup 6 0x484466251318c2a07bc41d883d210e447410b913104115cde8bb9282ae6b185cb9a56c987565b22b9ac6f32e06481c3e552cf83de34fe2de95f9259e240225bc7a725922a2425b87930e9634fab99c5bd020a0e7c3b396c925864b245b7922716a55cc62a7918902c55cbe2f59466ae5b10b4946c75d0af12a26480911d03de18b43d38a8928590ffe1ee83ff251a4cbc5b7572b814a05aa627c3a9189d5ca628d8ca89f271bc4715830306123e4ab93c44509c940fe0cf903f042d5c963b292c8ae47150c21c84e4a80f16dca0357218a9205aa419c41310660832861d0c304195c7e1f19113a22654b2b8ed21316bd5136a269334ae3704440b053cba7961392b8ac5d504195c3e2a39088ae071854071820cae030f7c8ad56738bfe519a42dc1f710b5577e2a484e69e6b3cd420844b78c2e447489f820d0f9612dc25e8d3d11dd5276221857aa7871e7ca3353938a92059a9abc17b28792a2647f8901227e2a22974c347082543ee1d7807f0d7a43ea968c0dd04194a5e054816aa3eb41ac07b4051887e469483594d500a145ce8b98218a3e70834898c1012187034c0b350818a1e4ba2799c2830f1a101c1cd4f29893e4e4c2614db1a50645dc8614d618b7a0f8c3c0819f2c06358447f9297207133462de95f88297183cb394105829610340828804989f1af43cb41958872029ca4e4105820a186c627814b020a4b443bc853f1e665c5479491431a06338458e876b030a01ec74e8db1032a4d5a082cf332e2a0e940a58105161633c41f1914324262df46468cd10ef233a43b5970299a3173c082814b19e20f8c30c95df19a24204b878c1e9e675c540a58f330c364b443bc9131189f173c62751318a7e4b4494f91f30ece0e942a28f2f2786067c8988b1719b6145c8fa8cf6a78714fc55a8b770a2e2e1c8fac73b23e93cce0a581052e025c540a581052112171c30c95df0a720e94844850d2786422428683a52e16334c67281ef0c2e114c79986bd18420edcafd53c3ae162dfc5868cd327863392b8ac14b2d5e5c54b8d95332e393ca63bc83a502962e4ca1983e324263ca41fd8b5eae3b5c748a190691a055c768348b8aae375c540a596af074a04146748cf12e331e049ba5717a61224d2b8ad6af2e1147ce1d291f2ae030e94b8591d919d547ce1f191f2ad73168430056959016556aaaec60f0e6155161d7944ea3eb186c296954523e9534e859831ca74f0084a694a87888656da483d20d042d052e3fb814b244e241c5439225074a04142068c9f2d2a55740fb93230b82445c452859311f63c343cd83b70d7a30ba543c14b244e241c3ae83df0fee327c0828c8d0ed6326c9f6817b02fe463c2e58b5e920f489c0a587f72db6327c912922702965b6cb808c850fee327c3c68105191a0e9454389071e4d431e9d38902920f1de448396b90a1a547c47f8903210e233447d920d2a4e152464a90c715d95c060a592270fee5b6c7938105191a327c3bc924f2dff05ec9f656a98ce61bf425482f30ddd085610a84fcaabb1d746768cdd23165b7a94bc5d90c79052e3fb81050ece4a5cb6d83dd2aba489c3c696ff07ba5c041ee96a902963c9cb89c7792d7317ec2f5890708865ae20a5c50d0a9214bc5758c9302064f0c5ae95d502963012b7fd227020a1fdc3b396db252e0f74aae96ff2e035c0489356ff87ba320cb5485412de61de479356f38bf617ac8c58439120e5ae634784e2acef17742ea920aabf3182431e555da44e322c893878d2e0150fe2de943ea8cf1ce4b5d53c3833e57e29c1c78d2ced052e1a4814aa52f1d9c1d28411114a23ec90692970bb2445a906c58327053cd6b5c91169c171cf4b5d4b95911a212a544c61311e212dc3e54a598b26519a082ca89081a20147058a89020a42243a587430b8e1864aef850d074a07bc52c8f0d1e4a3c84b64970b172a5bfa705ca89081a0414b57880495131fdc9e183a51c1607bc30a8f0d1e6a2a242de863d244a24041ef911d241a2bb279ac615074a1d9cb64955d2db60f7479a83dd16ba2bac1db87390f1a30143f783492de53cd62de863d224e240c3cf88fb1e6a1e629e1c7f71c16041430a93c3151248949f683dd07be05ec0bf8b5f0f1a5aa42e585eb0f6e43ae2ba90eb23192a261d28f0d03de327c1ef96db0e262a2478d53c38fee382c1d28f0d0c2a07bc08287672d925574b6d8f2707ba5c4c2de863d24622404481879f223a44fc47d820d0f8e1e6425e877f27863c7ab89c3dd16ba0edc0d687390f1a3014a8c87ef1dfa59244838ed30d125c461578f20ad87481c10655d1842e0834b619100a29318dc4024f3785060eea705d149244e184c3b395d1074a041420681ef2d9220141d286132112171c30c96af0a1a577c3a1874b1c163cdc5cac767074a184c06f8b95041a212c426911d10a2223447d88c91146253c3cb841724161a6c1a485dd0f4a130c391842d1252566c431817b04a20df279bd0890a72171c30c95df0a1a5abc5828b1108a63cccb7f8f0c9e67170430c85c7168a3cda705c3a50c2612cc78b8f331c16037cb7f4e0b8c3218bc2ab820d1c162144b5f8045129e03dc905879f018d5bfe5828ab50d7a0edc56b4c458206127c622820ca4b7114492d56fd85ce0c72aaec767074a5574b5c8410ad9307bc0cf89db8b8a276ab5cc8a52a87160cb645149adfe) (q (ReplayFast.packedGroup 6 0x96c1ce4b7185122dc49769367123e0f7c2e880a7035a078c6d4817b2426104445196db20d244743ae8d0122fa462c30a8ceeab0705840b581010a1a13e29b3c5d1014e06b49b381e31b525a94650817b27071c4c3c08bf526d7228c88e925ca6cf18cc51080a7011606b43c6906919324b74a8c90d321b257bcb8d52ed85122dc496bc5d1014e06b4787d6ff03c536a61cf81ad24052dc61d2891f1b522dc42de97009b531e749128c8296e3484c66f4a5b929210423cec3df07c6321a144c2890116187483c879d074a1fcc5bb878107c607bc834911717ea2dc42c185d714b51e76144808b0c3a41e43f99143075e17140bf906903de4a0c66d883d211244742a3820b0c2a334a395c1ef222d0ffe3ae91ae85131e741ff808b1b521ed478789a513425a648348b8922060fec14483e317221e34b5d872b24f31dc49d64f0f8f3a0ffc2e283af123e450c0cf817f03de4a0c41d883d210e447410b820b040e040430a80d319de150c0b34ee3854255d26d4c79d07fe022c6d48b5d0fe22e443c09213124a0eb408094a9167936a60cf83af123e5a6cb5e8ca08f3b1e7469883ff123e36a41fd83a5051136a604583dd07c607bc305891b20d20e9447f890112062e349f69087223a23ec31085c902f60834927918d16fe1d74071920d16a2085c17381011e1a59641dd42899e1e04bc1dd829501520a0c6d482891dc5499e3c087e70f361c749af51fb881e3bf20dbc1b727051e7669883ff01161e748d4891a8f3b26444c6922520d24fb41ee958316b61e340bd87af220618842e4879d0fdd46a6485907591564c8a7d7c70f25113cbe0488e0b836e3eba6a2c25f04ba0f42698c3af2915247e3f8808a8f3b1cac3b8918c8ac7382c64844a5820259621ffc08b07fe2dcc8a187f119bd0ffe04583a5291648943f883e316ed086608e891e81170ffc082821923522db425285cf2bae30546629533196e18342a887f7199a1e040458cad085e1af4afb9074811718340d680a724060e7c04544a5820a0ffc10c8cc5277a332210cd6af020a0ffc66483ff020a46a45b6860b0b7a18f448188fb1202447447f908703de172c0d695d7182a0ea423e8cad0d7a313c3cd92590b26085c10c810107ba3c847868f090e820e041a0447d8c1607bc053927887ff47641ff847d020a1294a998cc30b7a57e4480911d0ac632a448188fb2bee313c8a397391821158e480911d0ba25cb469844b780e611ca23ec4a50a92172ca998105035a575ca8c8617096e158c2e087670f3a304c1d48c4f08fa24d4665913f0f1a1cc48c38c7a8f3b041425285cb2bae15240d69519096e158c2e087670c2e57e44808903227e23ec3ce8d450d7a443c60b4d458f2e1e543c096f88f3b12942a481ad2a3212dc2b185c12bf2240488e879d073e5cc239bc711064512de8c58195096e1a24b5045638b96575c2529533020a32acb7b85bd0f3a4d9a25bc5cb0c3e155c9278439014e5bcc0c584930b4e436406384ab2e450ffe25291a9020a2da4b8784a50a9204148d481ef16d6182425b8b630b8257e4480911d231244fc47f91550c3e158c39b92c916a60ffc8a387c702f61bc48c6857509d21a542fe96188e6f2dac3ae972d231d158e08291a916d612dc5b185c12bf2240489f88ff22aa2334304859d0ece4b245a983ff2462443c2ee879f16de1fbc38e873709ee2d9a25bc4a50c3e46a4082924f20f205ec5b585bd2bf2240488e9146894b041425284b70ac632cc2db87f727e632e22b1c4a50ac6173c3fb84b7020a06b4aeb8d4523f63cbc2e0926725ae4fccb7c52d78b824bb49b55267998e304490fc3a9258547ee30980a703c605ec90f85b723f623ac42881ef041e034ca47521f8c26331c0f7910f129a523c42792669e5f5bdc65485b726cd351625b81052bed158e25284b7235204145b48105235216dc3fb93f316dd12deb5784a5896e04142528cc3196a16dc30b81ef020a46a45b581ad0ac632ac05385d103c605ec8fd88eb291e214493345638b6e1d9430b81ef020a46a45b5842f0ac623ac83088e510a224d44a5930718f60624627820f1826034c05296eb02d51296b9985bd096e041425288bf196512960d686090b7a04143bc95f72bf235149648901100a41843c684a50a9e029c2e88f2f03c64b5c288817b23f632ea252d21f2dd61294b948f2eae7305ecb70521f98f2487c6395733896e46a40828b690eca4b24b7d8b5295131a443479180896f2a248d48105096e2dac2e583a92bae304a25bca89073e46a42de95f91202447425b9731a43a5cb60bd9146896f041425b922724621e845b74a89a35204145448b6b0b9606b4aeb95192df6304c3b3861718f63c9c90c964912963b4c47d8797055e3bf2544ca890f3a20129b5d2c3182d4d9e9618cae8f3b172caeb81ad0aae0414319878d0b6211448c385cb0b7a57e448188bd11f6240489f911d0c2e451c0bd8d3103c64d9c039879d0d7a4864600479d8f3a5cb42395367a43231ca544d6fb151112de5b28b530b7a57e448081ef0c5a12da698c901223a23fc843861703de029cb9881e302024d9a544d1a9020a2d945b58b530b7a5cccafc8d31151146a608296c927fa33243fb96c9020a33343c096c9020a4ff466497392352171c662819f26d55cee46a885d042d5ce6b64810527fa332465b85512112) (ReplayFast.packedGroup 6 0x152438687f116de1e0436291850d6a1af459c811716ce1d3428a84530e3a34f447682150fcd46163cd879506e2082a362c993132a12cc5b1951d0d8a1d742328798a307022c3fe9131017a022c5b592ad0fe22dba8a5c3fb229545ee0c08566a26317140cf809b03de0eac0bf9283107620f4843911d0a92085c08081671e0f034c10349af81a6560a0bec0110042063a04dc08b0ffa02f404d8b6516d618542de863d1202418448f817d24a62da20bec9af017a2dac2de86150c7a24044638f07017a2dbc9568b530b7a185431e88ff119a05f45b3873b023a5bc20bed5c5210204040be4f0796d62d8c2e480a928ba153ca71842d02d62d9c0699636935f02f45b5808b135e2da42de8615261618f24d7cb3916d62dbc3c085bd0c2a18f448188fb135e2d8c35e84650f3526be3108b6b16de1e042de86150c7a240c47d8901223a07bc2e483bb08ca1e643ae925929863c1a4d5c33505b5026e4d5891f0b8a067c0f780bd01164ff45238a43196a332c30a92e718f60eac0bf9283289e20f44d783dd223a023c04d8209219a038c8278576a18741ac07e4b71818e03f24d7c61503de20ec41e9087223a085c8c182089357067c05e891f13564ff4609963f199526ae05e85c50756522c65a8cab0a9e05fc0cf913125051c063ae93908d8b188c2a180a9231610e43b8849b0d8a1c0436541178aae152431884a7208e13a4300844501d2080408b49a3a31a15ec2e490a2830b18140c2876b2c45267e34890ba88cb0eac1d48b38817b119405e80a52bae5b842e584b7850612da35ccbf526d6104225bc3b72b7e0b4c0ba82898096065a05ec08b0ffa0e9405e417d8e3a5bc205ec91f08ca0a242e0808b017a05f425b899f13462e4438980d9114222945bd915511f615243869266896f07bc8bd417d83de0f8c5c8819f02fe4a0c41d883d210e447410b820b040e040430a80d3272633ba05ec91b121622ac208891b120623ec480911d11fe2334843860b03de0f8c5b889ab135e41a49f68b8d041a05ec0be81870c4212dc35c86b72186040408e8217170e16440d2920d0a2a54c43b084fd017a1b6498950c385060f741a08743218512de48d8903117a23ec480911d11fe421c30581ef0b821e6c3cb85930b1e1d7410b857b020210b425b9184a3e70a0c03982da8f9b01343e651bfa37e02028f5c2cd064543ee16d82d30d9209da855c699089909ee1a790ab04f5382e44f886e94b30f7cab049e982f645f2232c3a521f6022c3fe8a5908ca1fc461883e313d2382cb7c817b0b96463c4f6c75d268927a652c90fb01161ff43f88c3113d227b414485c101b2307287dc3a501160a242328a590fe217046d489f513e643ec31185490e1a41a49f691eb185a05ec35a85cb231e15d434a87712c6943ee23281ad01160a2452c87f108c641a49f68c2d02f618842e5951920a315d476a918c9e2f114ca8f88ff119a4a0252cc2890b821af40f783ad14b2249a77fc1010e3a34b61fd905094b30f8c04590fb0ffa247c1d682890d7a11942e08463035a3c5c77f862323d629647818d2f1a5a5af42e586a50d9e56043459180a3d707bc8f54f17a1f6022c1d682890d7a3c5c52cca591e413bfe1f190fb0116247c1d682890d7a47cc79087fd19de296478087450a1e3c1467d84b9268253dc77f4a5987ba0d0c24a82e714b23c328f9c1ef075a0a2435e85c123d543ee0f783ad05121af42e090fb07c6249a87dc1ef123e0eb414486bd0b8243ec493854901161ff40f7891f075a0a2435e85c12d4a47ae305891b11fe24044819087223a23ec3cd859323e6085a87dc1ef05121704493808b0ffa07bc14485c107be5a94647860b1236146c47f89011206421c88e88fb117a1e6c2c9858f042e11d4080807323093c5e3a58f029e2b42cc19142938f1e117c1498d090b6129663a0961c924f1c4c88b8a59114923d6025826e8bb723d445a843688cb022c3fe8465123e176c59e92771681176e1d6924088cb0a240f78465123e34c44938c3088cb0ebc0cf85c10c5a1e04b0183e3207224cc41d92b90bb61e6c880846510ad249e0458289075e1f0c1dd89269b530f8ca268410924f067c2e086bd244247ac87d8f130f061d043a28efb1e2e3c541a186d30cfe1c8c37b88fd124d2dc648d89032346240488e88ff210e182c0f7819f2ba1297e35e8f2093d701fc81e428985121ff4045428985122dc452f96f324de022c6d489eb2df2029c2e8926907f64e0ca4756bda0d234029c1c17b01a601140cb8173209e1254103834318854a16451841693d7022c88186212bde09d405392dd2b5e27aa705d383186127ae70583fb250a0444012825b04ba5af44f5570f8a9e174405381ad03c61884af792dd0aae1ed4a4792870182009486c80690926126468484390ae241c493196870fb55be68348c28ade7297c96b8288a89b16f4a2656bd921a1d0419d56a185ce0ce2af7c5d1031a014252fc08b0512297c3f88cdf2bde41a466b55ef87c61e040f786210b960e94389934517ea228c3ae85d7223a3c3e564918c94bf247c1448f0f014a023404c8b7101160e9448d890b115648941ee83e314c2297c60c90cd209e105c1a18494a89b2284454915522fe5132787c91f1e1e57bab4cd5d7076e5842af7d22520d20f8c66d4f0f851206b42e58f0ea6cf0d640cb52ed84be))))) (q (q (q (ReplayFast.packedGroup 6 0x404c7d682fd1f9d4ed6290851515e94e4e0d683b72b254e0e2358146a6db196c336877aa6d7024cb7153458c12443a9a0c3b723594c9e386854109c54bfe2ad877aa5d70d64af452dd8f0258ca96bc09520cd4ae608e8531256b129c28352af8e321f6a302c6052c294a1e27384e90ae24ed2941c19f2b39416682c87caa47f0e9491f5281894e5ae428551df874a477a939c4a70a5e13a2933c34706920782920c07303cd488e2a0874ca4431b3424841c98aae18c4253852f0e660722900c63124452e9e28c8103119a421c2f085dd174d47be2228574a3d3148403d92eaa3af493c874918aa307493c8c5817b28f9431e02582d2a06f136426885029c0f0a441a046c58d8a381a7f8c8b11229381e28c8e06946b040c70386c58b2213f225bd4610675087e66a924f19ed058e28c86070c7623fc84388cd02c50726a9396cc832b19cc83791d682c7127c05ec103174d022e2ee84f680d7022c05e809b043e54cc311819500d601cc0528163148e290c60986bd075212dc36281c903ae28d485884ab181d1b16a998c1307521af43628a3599861dac92992010f2d1b16a998c130d7a188c2e5918f0aea1d7421688ed08a632f42538c0e896f0294a998c1307521af45218a4700e603c4074815b029a15dc8ff82631122330c2e5818b231e15d43ae842d099e23b422884530d89058e25b8163013601ac0ca84630116087c04c86230a921c3460784e70bf6113434a87da82c7026c03580a5032a1704045821f017a06b40b1817b03ae40dc23185490e1a303c0cc84e7094e12ac85884430cca278c51a86cf0d7a0ea428a8ff0a06f034c23e4163811602f404d821f032a01ac05285cb00e6188c90e918f0aea0e7c3ae8163096e303e31191e882c710b42e084a702c623b435e8c0f0c16312e28a90c72a4123b62e0879720fa11ca0b1c4a9094e17bc213855708a2114c51a88ec80d702f404d821f2a66312c0ca806b19861dac0b18c4f206e304a0b1c09b043e54cc05e9717198501ae10f809b2a6602f46258a43148e172c045870d0a92065431181ad2bae078c609817b230606b4a8c92dd0aae058c27484e70bde12ac254802500d623b28c1c5c101a61fc46658781168a44c6a7c89349897026c10f8c4b206f1524b9580ef01e20edc6d9c28321f5312e045821f0e1a15240ca85c10c4602f40f7860b0c7a23fc4819087119a23ec25b816309d2040424e84a7042e54c42c98b45181d12de30581950b8212da476c1ad0b96110c2d8878920691b162828cbc896f18f4480911d03de462223ec60b27c2554a149c28f2bcd06560ca809b043e54cc05e81ad052649bc901839f08fa15dc25b8c132a0a330a25bc09b0ba216f4898447d81e2523a149c0bd0136087ca998cab032a4ef465441958136172c05e81ad2bae06541cf92032ded065605e809b043e022c31185490e1a06b4a8c87f105261e042e5953308fa1ad40ca8cab0b7a182c31e89011206447447d91ef230511f605e809b043e022c31185490e1a06b4a8c85cb2a6612dc053918b08724b743ae849309c61e5c255893521b2447423e8a42896f02f404d821f0116188c2a4870d035a54643f882930f0254cc65585bd11d90a4e2e58a4d195e029c21c92dd0926138c25590d8843f1b1410f8293013602f404587fd19861dac9299061126a313c60980a5096e5b8248fc5a50356474222dc2790e3a0cf2149c08b017a1b1414987fd19690bbe22d85b08527247c04d808b0c42172c0d69519043e118c828818b02f61704aeb80bd0d8a155c3fe8a471486304c66583a90d7a07bc3c092b5168a31ec49a87b5223a1c1c13a844b23021dc4a7585770e1e516c18d80e72bda0bbc8ff82930ce5087e04587fd043d1b1636280bd18964ef46594c4b817a026c31b821f0d8a16f4045851b0c0e58c431d890311f61fc4663878129462d1463c969918212d1635e92728d8b026c2e5808b0c6e087c2de80bd2bae1fc43628cb9181a1e0435e83a911db182c95746c58c0e16f405e809b0c6e087c0458621035a172caeb87f10d8a1e0428d863b12024474476839f2e5a0792476c5bd0c76240488e8621244250fa362c5bd0c0e146c31d890311f6240488e8c1703de1af48c2858f0b7a146c303863b120622f42e58b45189611d210fc09b017a247c4768cb51956332c05385d10f02087c66185b70312510c1cf93dc843f026c05e88ed1956022c31095ef2206247c93782751b66160c04d80bd24de304c0f78a43148e022c943970f02025a943629037043d36ce04d80bd11da32ac053808b22061884af7926f04ea304c96e891f1996290c523854f291e4a1c931970f2bda31ec0348db32db123b648f924111d9460e3109182a4834b5c04d51318c1618f4480911d08f923b605e8caf22621e0405e8ca50b7a026c04580a52dee23b43c08ca50c0e16f431085cb0c7a2404481911d11f61e64910c75d23075cb48c65131817a32948988ca9017a1dac30385bd0136460c1cf81eb02f64c9a8c1c76b0f02181ca1f85112682329a898c09b035a02f465286070b7a172c0f1817b27cd34f630593e691db32a40c494428d8b332cb52934918f508562ce92fe822f43349b680248137022c3fe80bd22622dac2de860b0c7a2404830925316d2240c47d911d11fe4554466808b23062d4c3da8993132a026c31181ef0c5a) (q (ReplayFast.packedGroup 6 0x47f2a26c5cf047e575a99ed44d08253d1e7a39459267a3e527a3cf4d1eca0bf47a353f18236546a8dac765260e46d40a5523ba4763ae27eccfd906ca0dbc7ab4fd99eb20da47ec52d5a8ae48ee96a8fec962f184491d4b1584622fda0e6c1dd039a16c2589c41d1df92bde9f88b1512f62bdc589897b15ee48c43d087f9162d4fc64bd87ff15ed2c4e4018b12a23f05ec88f503385be0c7a574c3ef0466107a56ec17f27e12b463d39032958307fcbdd497baf8a25ec3f88b1692fb0a0c9bd960305b525eebe4890b1156240c47d88ff22aa5f145578b13081a25f44bd85bd2a5a1e0491283a515d20f741f1879b082e2b0435a9151232a07fcbdd824f15ba2b4414183b705b60e4c04f8359278d5f26be48aaf29ce2c4abe4caaf0c162c4a897c5bd225d311e2c08c46af8b2c5455797c5162e1e849188b12af8f23fc84381f707be44f40cd9172af8b2c54be2922715d15f16557946316255f0eb398264af83092c0824aaf8ffa2c543fb8b17155e2b04bdfc7a107c61e041d28bf4af7b07bcb8157bb8802413ab84c52d25692abe55787fd16292abe55782350f865c22bdcc2350b9e5ee4b994aaf955e1fdc58b87fd26c62c52bdcc0c904514cce2de93332a595ede3c083af17e916be2d787eeaf6b16942ae85f5045e138c2748049278d5ece1d79212af634474b8157af818a4fe2bd6c7090ce5312e2dd845318955eae8d29050af5303ac0798024af4f06d48d954e18a225384b9e88fea36708a48d9822ea3f73c6c8fd8f0cacab59542bd918d09be17249d857a59d2e3c9c1b88f0c889b1a2c22655738dae55cabd1c4b908d210cabd0c4f30a453b6e1b3836b1db55e7e78d83bf1ddd5e7638884e69047208c072579b89125e12bccccab2f2f145c65e5795802a003405857939da63bf414b8ee0af233f7c74f8f6906d63d5a7efcfdf1d6a0da47624fdf86e60d9c7ef578f826a380205ac1df091e02d2bc6c38b21e921e605f90e7021220ac43c578b90de21ecbc4c27f000a0b8abc3c1b526e617fc11757858d161b3a8f1c5c323c55e0e2e890d9004a0254249578183f6089abbfc12b049e56b2794c615235e56dc0bd842d1e52081abbec0a70ba2187c21c924f0a8657bc249818b21b203a48ed577b80b2021abbcc69527615dde3448776a2170034885577582e60812bb9c3eb083d5b360d6823d2d99442e06596b888fb11f42c1910aaee31dbc7b755538c2a185c67651198b7a4462885c1ef2216554abb7d11d120218fabb6d0b304ea1a3424b53bb83de16f430593baaed716f499c516983de45a283cc23920f1542eb9f9123aa160522789d123235d3b467898ed0aed319ec23580892a6a10cabb3d671063e09babb2d05b258103260f481e500c200fc064576380825d863468274aebf13943a484eaaebb19b4009835f032e4f441cb546b835208cca3555cb8b960634ae55471835251c2497c61301be24bca16575b80aa00a40988084aae319dc34e9570aeb319ec12984332eaf22c4434575583b202b2ba9c5190bb15a66929818911d621441035517aa2e5a62b1dd63b05e906ee2e18591037611d2028c5c900a15d46428894f221d5d3e14f909c8dd71bac17a574d9fbe3da41b08fecae97098c7695561aa9e455ca96517391fe242c44988ab078210441aa95608fcf1e841f181ef22e6104c2c987e689f723348aa84faae9317141d78798ae8f185c88e913f25820ffc3985745908e2514960930707ff05ec1ff57438b96531630f94c5231d3d7637186df07ad3d2e7a58f5d05463cea768cecf1da20ae476b5517ae86545c1828e58ae870c2c1838e38ad333d94b4c95169e275d0c15782ab1e255d0e78182b31df55d063578c4c95a3499c1a18ad0817b233484380bcae7f181c28f863eae7b18a430393d4ae7305cc0c74585881a01aa27ac58509ea23ba9b9c78d0fdd13ee27e84fb0b1e4dcab79c73b25715b361da9202ac5f1464b6688ff2de658bab99c1a9046a08b2b94c46b08655c8e189964eae3706246fc57178302513ab87c23d2bad419611981ad076a41940509044adf3182c31e56f783ee0f7c10d56ef87c657faaf3c1292bcd5b364669087146958be31f86410baa5bba2ecc6090c7d087610e88ff0bb14bae10092eaa75b1e249d655e1829a5782a79c55729e544b62e0912ca70b17149c2508d806a423244bc609112d1bbe25486eeab571824b1795f8a71307dc8aa90870f5a56aa2ecc1030a325b3432085d90baa15fc10d93892cd15bbe2c196eeade7176431f56ef82065cec27d46c582061464b66863f07ba23fc3f79087119a1c7436256e18a42547ab66c5190c7e087447f55a98e961d1427349518e22150427447e792a222823f2d08722aa1f943f385e12b515ae618f967106315a661848e14ac8f23fc31f563fa8a65a2c3ed5637883a3d2aa4ed451293a09dab1ac30703c158ce215842709d558c63d087caac2b1c44a44560380825142068c2f101a1579e2539646a64352c40b2421d919a421c081821d0436164499046058b7a1812a8ec6c72a39574602396eea1530fec14194b105a60e4c16d833906b61a3485455bfac362d42ac9c609243155861cf8396aa3b1b043395505820254c2a7cc4ab01a127ee38c89faa7d315649f454a38e2213a28acd1592c11523e1db828328fb074416d546195e2510e28c8ca6a7cf) (ReplayFast.packedGroup 6 0x177c8ca8101023613e46724c439886081a788c2393025334e0a0820691db4f1c4a0482390462c3436a8cef1236242c455890120c2447430580d519e20e949299609082e33ac62f83490c42172c6108ac1191e45f40bd918d0aea5b8c96580431da9208e11886d519de246c4809061035203546788a7714e6489492983dd19d6044c31095ca8dab03543fe8cf085b3060478840d585b22dfc06a87672ca647646778ceb211214342a8854b0a722c3466997fd19c90b6606a86170f8610341d2876711da323c90c82d9129a308447486d524a633bc4118cea81ab48e406a8b7ea473185c91c817f223a44fc92e920aa47320f449a83a50ece0354906981b16fd23b667880d5020a23b206ac3a50ece035236accf1197218dc91c86d517bd490e8498578a47348e45868f1913b62dfa91cccb9240f0d249254f198462604a4edc1b50c1620fc66989db19720eb448d890b1156105c15d8903252633ac2e481b91972246c48588ab120623ec31b83ad0822105c1ee82bb287a1e5c0bd875d236617b48c649db9972246c488c3af24851e0e48191a3117a23ec65c86370b8a0ebc0dc812f049e2444675878319a601ec29091e3033e48345ef81bb080a4592488c9032346240488e8cb90c6e06e412792b70302323c94188eda2a22f7a3c1c12f120623ec65c8637075e06e412787830eba1e9690694248f07172448191a30f062f7c97d92830c4248e23c1c60b0b92240488e840522a2459464789e923191d3e11c915085b329dc53981f5260e25144a6894b129e421c8bf88fb1156246c9068cef082244f41ee8bdf05b2276c5bf42d9876e5ee206ac783046a2f7c11f8b0d03de03543d28c210e560f7c64786170f860edc14187a30f1241a4675874f11da5ddcb0f8cd301560b623d2c349082e22844559087042e31240808ce5127e1e5c35e95cf19a51e8e0d693408f0729c453a8cef0daa16f448d912717be2404481890b0f4a1e8c118913f11f622ac58687c70f2e1e64b0486770f0621aa476c5c108c606b411f8b0d046a2f7c30c85cf1222566cbd5842d0d2a5b8c3bb8c210f1201f435e907708a223b2488c1ad03de05ec0e9820b108e212c843888d11f60de43cc83552241208e30b86190f864224082854b17be06a4ae5968302f646746479219240e4b023a7c767235e05ec30b927b0e9e200c65c474f8ece1e5c90691af0e9e2f7c11a90890a96334c35e8f19076e30823a7c61702f61f0c08281ef047e074c1058b0d108e4474322908711463fcc10b813b082d1b5606a87c3020a084c2068cef049604bc36a40d58b06164c06a8cef12365f4448140d58f860e940d281a30b26160c97d8b7f03de185c082823f161a1d3c06a820d2fa2212a06acc8f0c2e29c453a80d301aa037406d8c5f101a2224173876723be523449a86f1111644fc18e87c904c21e8c1ab83768e9f0e942c983df0822228c452974711f6501c67546d583de185c48d8901223a083448588ab120623ec89f93ed0b7a4ce405c83a5006229c453a84170ece482c8ef87c70f2e1d3c36a8783061219dc4888822a5f707bc67885c5075e4beac0dc17f2b391f961f187e4aa9b182c0fa80dd2a9940e62c48587207116364aa88550f5a163489e517383ea45ca424c84904a160661cf9212a9af013ca6b581781e613aac0ac2650bfe4e6ac09c1192b596046127824b03524d624d7c453093e26bc82b44fd88a6145c27e40e1893e0382c07c75d209160361739489029e0cfac05c60b01ba0d1c891409b8492026ac04c2372fc9601e0cf81ef07c640e2958d2b10f955ade42688511192253c3e587c70bba5adac02d7030bc2517ab29c61702fe594a8bdc61122f5600e1d7920d2b3960060bf83a33002081c425911d2346228c0df8143082d60060a0813f24ab105c92a81beafcf24d449e893f223a43e445597e6afff178410657e782fe0e8c10397e7037d5ff61d7845300f6170c0bf81bf107a210488e888b20f6081c1be847108ea493406d80dd0cfa09444248436aff71c74a5957f983de5192bfbc0af1bb54c7e0bd8206841318440c082089e5b231c88e860b263e3cb4914867f086a07c40f98008ad9f145c47041c58c2a037cb6741bb838a05ec0df81c10f2606eabfac1f528c95fb63108600912f07bc44b510da40e44ea3f3c61707c607bc3f3970b22c25fb40998371221a086abf9d08723915fc6423911d22aa24043f185810c795fbe0d4840126b15fb60f783e3041a211c84391552392164c99657eba40e083a473c5c10eca239aaaec719063d492e925891aa247448c31f48f38f4e15543b288f3129a5572622c1ef01be144c62257e992024474b9657e7827a105abf2c119293d4e8e311871927455f8e26a94deaf7306a4bdc57e18d2e5a32befc25f04b60e4ab94c67b2e515f760ff87bb08060f5abc4c6a30db65e22bedc61f0872138abecc40b02561fbc2fd85ff0a1616b411751f98c1e1d948fc57d783a646ba98fc0df263e24e2bead3c70656525225bc28329361ce425b46fb8df618f25fdc76b07562feabe9d0910dc603fc17a57d191f6477abe7c17f0c16588abe6c17b235d5f2e06180f6af93097c12e83daaf8b156c1af507da0fa4932bddc7670ed62fa2b01ce0102623692041c8b7103a020a936c63324d9546e3b58af6a8b3096c12e833c923f069c48f51fd8f02))) (q (ReplayFast.packedGroup 6 0x14842dd91cca47b0d2491e526393da2d1c1099263049623fc9328c3f27121fe46385265876a498c0f789ed18da2d1c570860b120623ec480911d0a4216ec2e5926503c24f748c286b5219225f49bd81d1013e4bc42bc53dd8efe1e8a932c8bd11f6473603e86bd239a2d12931d263243a2d1c57089ed18da0ed41db857703c2499c925526393da5fa46364b4793da31b49328c69205249946348b470aee498c1da93dd18aa2404481906111f653fc0bd93b903c21dac62754ffa4ca31a44f6860518d949965a3857724c60ed44f68c6d27ba31542dd926517664874a0ec17b1a794f765a3857724c6174405383b527b949965a394710aed498e11e8b470aed27b69319265046a2ecca0e8c5d15c2037c401857701f60e948348e4d18d21fdc0e991af13da31c2932d41d18ba4994570541da5be2ecc57088030aee1fdc63883e3283a57fca40c8a10e25507608081032686319296fc5cf251708d47985263968e504a883d107100631b2883d3fd169d2d1e883840d168e31b411f8a712fca2eca883cc3f220e31c45a3921318da0eb4a2681e0a20f2d1c81fc7f718d92eb60d4823123412d1e5d6823117662d1c91283e3244e31c25d6c40d00d6604c5d94b47987e07dc1ef860b168e252494581e0975318f42c1913c968f4cccaea8c708a9b200c5d48b47207e15342bb87fd0209153629f854d01f6173c3fe854b2112191c2f485ed175a15dc8839263082649bc9335263914644744509155265e4cd462e85e128c9441e57b91f915c12eb61ee95dd25be2ae45d58bad01be144c702503f97522d1c81f854d8a9a14fc931503f975240fc3fb8ae2a07f14fc93287f718bd315e0d48119044d31461f0911297532ea43fb8c569753200c2bb8b470b9e1ff462a810517523cc462895db07ba0f848838c36968f1fdc81f8c57207e2d1c4018577075e484c61b87fd020a45445d453b7875e0b6281fc8030a7e15dc3fe854b0fee42249db941d075e52046388bb318d20f8c81f5481875e041416c8baea83b041459053b7a76e2d3c5a48b51169657348a88b42a76f0ebc9db8c7105b231aa9dbc3af24264edc8a88c3ea76f0ebc90982d922a230ea98cc6110b864c6499f53518206145c229819f26a2478a9c6c0df11cd4d0606f8de4a5f75354a2852938046004c0c79682a0631574a404fbd81de11327c1d05b28c93dee81883da9eb7188ca0e4f3f9e7e3ef47c182971eb53cfe7bd8f4f053e3cfa7bdc29905563dea8bbd1770381453e8a7833ea4f700fc9c6501b8182406a92fc0ab093548e611e93b6a387029412550e387e60e6a86bcf85055e3dda865d11d28c942ae0268448a07f07bc2dc97168393187c0e44ef7803e008c10293e8926f037c92f8d88887f17248c0918d087e24da778c0791de13bce11d91509de307dc81f4eed846e0992775c61518893ba60f7944e9dbb31c42048bb2890713542414ecd8092438a74ac68b276137fe0de802b010d368e1c585b0916b1a6c45a408380aa00bc34084692f4604e40414d0785ee470a586c18f14e7172c8c048b78ec2194a0e7c1cf05fa3bf245ad54904a5208e02386d585ee09ba0e7ca731dda3b747788681116a073c76686f105ee341c58682cb059a368c4118ef3116e1b546ff90ca961b3bdc340846304de09c402580410d1a3a546d18ef31dd222bc85a8b0c9bff245474a80471bfd29ce0e78ecd0de20bdc41186d5008e514477b90c10d1a29ca774c03921ad3b760e78ecd1ccf013c17b92f09bff22c47744b0d86d63bac1c082531db922d60e78ecd0de20bdc41186d5008e09bc17b81cf1d9a1bc441186d5008e514477b867f1cce368c6ff84db0d1a1a647798ef11dd222d448c90cb16193ba6017846b086a5ca42af84b3032e006c87e4dff85ee073c76686f110461b540238e671b463a5445b8ef1214642ac26e949c916f00ac14a82f7039e3b3437888230daa011ca288ef70cfe3ba445a88b7123220748658eed037a37fc2358ef323871a3486050cb852a0b041668edd1de61a7423586be9dd300ac17b81cf1d9a1bc441186d5008e514477b867f21ae11ac8658ef29ccf073c76682f7008255ec77994511dee38241658b0c9c130bdc700c04104dd073e18383011dd1018e03181cf015937fe043808900aa04bc9518e669a0f0bdc34b90c110461b52672c0fb1c053086021877c961b1e4c7764a759c060bec7774a738f263bca418c2f701f520be23180ae9047208c18483031dd1208e77a82fb1e091b567008e0905fa37fa05ec10303de03741a38149105e20c405e911d2e29035636a8bdf01aa41a467540d581aa33c43fe882294e308fc035482390462dfc36a8bdf01aa33c40d683a50b9618842ab81ef14ee29cc67785bd0c16246c91293ed2e0223fc480890312160f740bd8c8f210e447447d88ab231a15d410684170eba1dc43b987d50f2e48343cc95970d6a085ca7f877f0e9a040458687a30a7a5a042a78341184242cc68389db851e5d02411c6d517be0354678817f2506468c481891b0ffa33ba3c1c75d29851b562068a7114ea208c5bf83af0b8a1b5467789db0c16246c4808783223a48e481386fb040e082c672819d034200a40f991c2a473208c0bf8b7e99cb10344118b7f0daa33bc48d8783161a240c480911d11fe233430585c5075e409c37d943d22fa082c2c8846d191e) (q (ReplayFast.packedGroup 6 0x16d499d5039935201ec52e4fd98af228fa6d8c8ff2ca134569cc89ce95933f64ba64a7f82064d0240fc3f52949090e519824312f102ee3d38617285a4b043e580310176039440f957894fb569c71b4a7b825e18a4259849f0c2a519406f80f7108e34544784a798f5a1e9c5504a37909a23240e24a1b8a225cf447f85d8938b0f842c6903911dd266e9418a7f14f6266c3f98a7c93372b244cd8a7b266a481451b89c514360ebc21392c105b2212c53c88fb234656dc3ae9802938b36c44e28ac91336481451b83af250629fc53d87bb27d2187430c8a7d05b229e26d8cac9133617149028a37075e29ecaa48a7d266a36c2aa4d28314fe1fcc53d528394f62b244cd9205146e5a0441d9549138a4cd49415549ab3a29f453d861d2d82286cb40884712662b244cd9205146e109c1d787810b8a1e643ae95b72a915a0653d959d14fa18749028a3722aa5a044e296c12a5a286ab60c7b527d15a068438ac91336481451b819f07c64722acecac91336481451b968114f25b044a588fb2b395b06b408a790c1e1d948875681884e29ecadb875d2d022b244cd913b0f0217145ff56819592266c90283af146d56761d78781280d29eeace8a7f1592266c9028a3714f6210c6b088ff138a4554b40902d14355a06902952d146d5676564920520b629ecace89c4ab9b0924082559d9592266c0cf8ac927f6266aaa4d2b714f153fe2a2861b0e22138a564d205146e53fc53f9549138a0f8c5648a7b084e41a42a696c114f15526a7f8a7f159229ec9028a37046a4544b6b8a1aa9ff2b2453d92f78b9e568a564d205146e1564214891b11fe45545648a1b2a5a29fc93685cb14f25c943f88a7c9593246c48188fb1202418447f91550b7a2b2453e92f7138a481451b91df24a61dfc53c85cb26c94bde53e9205146e5b2c9138a7e95931ed497b93e9138a109c56454038b9615d29f4c63503fe4fa297bc91b120241843109548a40b500c53e92050c3a188453d93bd14f14816902940314fa109c97b899b222a20044e28a7b159316f430593bd03de5be453c89010b9644745648574a5ef500c53e87f514fe06e44008a7b0f02109c0098023031e05fc3058a092c464bdc53c5403a9fe240483094032a93494c53c5403a9fe240489f940314f618242ac84290ece594c4cd910f0b9649b453f54ffa806246c53d54038f86004c011940313364cd4b49818f0ece3b12a01c7c326da004c011819728054db630c95b0a40b286c336865b26da29e4a7f8777240a200453d52058cda196ca7f87770fea29fc310875d084e55244cd85cb0aea05ec0fa860b240955262de878107561e6449e917f108553fe2138013004653fc31091810af6172c0c754ff884e56dc53d946314f94db62af936d0ed6004c011819727bb062476253d7859e5d8a9cec19727a14e6611b9812a6cb18d40da95f0a66b109c0bd81812b3629e2978d11d2ff14ace2fb85f10b611ca62dd92b28e4f08340a381ed27311936393864d0e514996b9b8206a4c718848c0525582ba03ea867d7b112011c2e38590cea3fb210c0bf93d6a06b1d5484a965f004640d28e6c4d501ed36260998d88a2eb4cbc3b29364a20f182c882c7ad266a455ca734581abf2160499650c381a6303a81fc5c125853cf66db82a11e793cb60fe92f498e31eb4bdb4c6d92b2234c8404c6982fe495262ec499093610ec86c4c3f908e212c46691a309f21644ace4bfb8ffa08ea5d9d175234a02b25a7c12b26852b860b282f1218528260bf861117f522ce0bf854c85330a647df45738f5a216a2a6c781074a1ae211dc8b3169e3154638807518da1e045708c3f282e2ecc504857707e208ec8b281b5045207b42a685c5075644a47868c690766171c2b981e095c301d463688b3141215dc77991071765282662a8c710f0222cc5a783af14122ecc506c19f2c0d282662e8c3f232a049403a8c6d22a208e457081ff07fa06d44598b4f075e103462a8c710f0217145068a0930025f9c8fe95fb0f361e6463483bb0d6a1d742e386192302463414194c3009a0e741ea878f20de10f434c80af05ad31764598b4f075e31549098c7098ab01d481f4a0b8bfa138a03ac8b3169e01d49fe8bb2940f05fc8a34075916618dc8828c3f07fa07fcbd39105187e45444598b4f1086240c47d89010c1616fc5058a07081a08dc8318ae10abe4fec0bf83ab0342483437d875d00f601d462a918b18ba147c79651058c1622cc9f78b4ea0b710240da9673236527b63c4835b072d22ce4f68c6d277a22ca76ec6f127392d1e7c1973e916727b46368b4715c231a476e8c55141a2824459817b031a062c6328c5d0872187c82d8901223a081c069854123b65e0a82dc9ed123631b2632c0df2e7e416c10348b393da31b45a38ae118d23b7462a924f18ba03ec28f80df2e7e39546fc89010a6a1d243a1874b030e231c6328e591cb6395c0e286d30cee1bdc45984349dbb2d1c57089ed18da5b848e681e1076e498c5d981a913da31b45a38ae1121622ac480911d0a42172c932809f01263b740f282330aee0edc4f68713074a0f747f388052dd61e3425b4edd976606a44f68c6d141a28240c581d1004a45448229105187e15dcab08edca4cb0edc0d489ed18da182c2e581e903ce08cc0bd8577074a45f461f96eb1fcd47364f68c6d168e2b8448188bd11f6) (ReplayFast.packedGroup 6 0x198c32d80190c82456c1ee87f126e6526cae9879f0d9e26dc50d87cb0d7a12fc6c24641adba0ebc4e38d17131102eeb2888ff22aa1eb41f087e30b0e538203ac99b0012145403c80bb00ea25e4b708903117a49344f380792ac2035400f8019080e519caea949b0bfe5e9c0964075933601e400480bb0a2a16ec0fa860b0c82240488e913f22fa08340bd80d31c6e1a1406e8e372ac222e403a8aa10e22519c2f596329173182c3d397250f961bc4b1985eb0c3e519c5484685884e260c96497250eba531c57b40bb8a2a16ec1de84270cd2007c09786852b4a152401c82f503ea182c7d28fc70c822014480911d227e083417d80bb18a91a1634292e314dd1a16ab087f101a9002603c88b914da00242a495a5153223044a291552a5a2a74213861708561a14069972f09c9230630b87a7084e10ac98387cb0eca1bc484d8a848d0b07d4b6144158816046419f40398a9203c4bce400994da266c03c8981001200e44cd89810d0a23044e783df03ee086c20a885d13de2574a9695d5153923064ac8a9d0fe22a6445d8617150a1d94398894d2baa230492689ee92b31a1428b84530f5a54b44aa895712b2225445e88d3249a13e427e89ef0bbe1c7420288d585060edc98846858202040c4e781a9080a08bc2ff94672dae2a7201cc8a1114a455445e952d249a2a74aea89ee8013258421089a500f640f44e78039114222940049155117a0404a96924d153a526c4f74039934a0ebc20883e112bd002603d83af0a2e170422988a1114a233447d88bd234613e423891e3037e128c0d0819d241a1a1401c80089177187cad848b99336114c03c84270966143c45d89810aa622e446a846b13ca04dc7e849e59302266c24f96c5119e231c0e248d5933612cc2a9850f11721ad44c0801300325fdc287845311aa170446888d3117a2564238952d085e2a7468b8a8491ab143c24f90810e3a07d430a80df0e9a5194378939491732604287849f0b82114c46a8475117223348aa908109f259a4a96871d0202273c99d8a9c91ab143c2298981093e12cc009801f01ee07d406f9465108e2334a648e3c917723544f786bd0a1e17042298559085222ec46888d311f622f48d1895908de251ca96842f134a2a744f28a849177143c24f8453210213e438e8101075a484c54e88bb150a345c4d289eb2676273a68bc559085227962e5926c91771af445d875e91ab143c24f84530c5207d430a89e5139e235427c810129362a743d689c491ab41d446a49e5b02608c44d297b312bf416c54e475f8fe22a6235dc5cb0c4215d20c1c0ad092501e68b88975250627944cd80130856007c7318a470a3216f47788a4f0f5a1e0403c864111fe240448188fb117a493451785d103ea55343058577030628fc0fc8a3301ee3f64a7080df287e1e5415c8d1683f3150438897da830707d42aa97252e7a292c5198541033101e63c087ad0b7a25d428c89e512be109c2108013085200644ca80ad076201e4aa788ff1206455447d88bd23461f843cc879b249a49d40df87210e3e1ad435d8a2f0b1206840ce8ddb092e15042e48a33147e53843af818303f24c4a778ce63148e16f44cd917112ea1464778863525062794214860b0c76240c47d88bd249a28bc9498995076240840cd85930f1a1fc48698a4b280e28fa949d17112ea4a0c4f2899b1cc6291c2de85190c1618ec48188bd249a28bc2ac8429227317449364fd98eba231c88e842703ea48a40e2817b0ac23f62731ce63132a44e43fe8a4a9cc745c44ba8ef11336004c336801f0cb608d42e78f310ffa28cc07b8a4b26da144c06f8a3f0eea4a4c3b2854b1cc53bc68b88975250627944cd89bf02063bc44ca935b148e4bdcaa88a4ea6b7040c77889950ab210a428c85bd043a19041f28903149e22f4936924d0ba228ba778c5c507623bc28b8d171148e1fdc8b88a47149e3c443c089bf14e2505c4ca5171a50627944cd9171149e50449ad92ad137d4d6e305935aa82314542888a2f1466569452592c92e4a1d748c58a3ea6b7293c3c087ad0b7a18dc1de8669003e504431d83dd11fe240c8aa88fb0232604c3f082310e3a26541d8883f0f3628bc19f86b50a9e0bd43a6870f100945c6941899b13ca4d6c51795af0a9e26541d887f1145e16f4213842914961824b928a3f0b92124c03992c922e21bea9adc5150fe2292c971c60925c54a0e941897526b62654a268a472a923c644df5549a55a5754527535ba50625d44cd935b2a9156762a8823921114d6e213945d145e3c4452385152a3e23fc8aa8119080a0a0ca4d8341149e1c743d6935aaa9306e49418975137e067c035934125ce291c3fb8a4ea99f566ca2995b6a68318dc124533b88125e1a89cc7a7084e07d430b9215147e566cadb817b0eba44e4960528393364a0c52787810f5a18a40fa933b148e14642de860b0c76504447f890107ba23348aa911d0fc20a0c38e84f50682040427c849f1466291c30581f5100a462471b533b825e109c009842b003e48843fe9293266b186c2a284e3266a1392910c42708524882941d2830fee291a910c5cd0a964882949ca3301be144c5258a2f11ce28fc9b69292a66b1c4407a5283933614643059283205628bc97187f114954b8ea678901227e4862941c60b132a266c28c92e3120244fc3f89219149549f606e927ca40b)))) (q (q (ReplayFast.packedGroup 6 0x4c9c0578a5700f626940098023031e05fc6ce44758e22259c0698981134a17140fa8427002610ac00c9215285a2a14425861f03f222f427180af14ae4934286845300f627bcb15847492cf07d44d28427085638dc54c9215150a187c27287492c6515564af8959126226040fa85e3134a00244cd86290026007c259849f0c2a037c28980f712ce25a454c87f50c1a2a7454287ad0aaa4ffc1044969a6c625a24b3c981134a004c00c80af0aa6295c03d8d92926325644af85e3134a00244b38a992732273c49889698ff22a724b1c4270856258a4b3c00912b2257c68a895f12b200242f189a50fea506454e495f8bc600244cd87ff0c8226a430581f50b7a109cb9292c919a226743ae8901223a257c105899902f6531a4b1c61f2b71257e89f911d0c1607d43d3942d29c21f2c25f8d768c83182c9f7460d8b92188421380130046063c2ba45e38c1a178c004899b0ff219043058e4f0ffe257c95689c113aa5484480913f2b25257e53c92311541190600494710bc518364ac80090bc651c44e787f9153a1ffc3c08a990ece506a2f1c5e312b218345368009077a008c32081a904660fd41da87ff11765d72320c9590c1a2604004899b139e040c3fc9551153918362f180090c1a1fe4305864112be4aac3ff8aa111765c94548495f8ffe270c4ea88bb2e4a271a320ca772556270a306c009002619b4011865b04661904a5285ed0ffe56c43ba81972b764b2474e81891515178e4ac899b0bc6174430681f711e616f430392ab02c6568c4c348f39dd62602306c9590012266c3068967130207d4119895f0b7a459c4c185ed0f4e56c4a70855515ed18363068013003e12cc07b8959001219b432d88f3139e037c8b385ed12be56c43ba8a99150a1d94706495f8ffe0022479c99b0b7a5944480911d2fe91aae1fc94a48c1b266c4ac8009046607d44e785bd1f0659422f1c4b312b200244cd801f0032154c2f18233025a18344b389c1139e144c2e0892f0ffe2752306c013003e12cc07b860d0a26040c06f8dec8c1b260430592ab0ff2261a2f1c4b312b2154c4cd8427003e00644af85e3042604b4355898112ee144479545e392be2564004899b0b6e15543ff87f914f2178c4c081f529c1178e53c855f0966189430685b70aaa127c1de86290ab2144c47986352b4207b42f194e110a22a6406f942c92bf12cc4ac85530012266c009801f12be258c3ff87f92b6229e42f6916703ea29ec4b349639336007c00c8213025a1aac4c0860b2556345c4c346ab8a261aaa4afc013003e12cc07b8a8515ee1444953495990060022479c96713824e344ea47c1884e26644cb89a9133a143c3b2842f202d1d7e4ce876513511cc6548876515411a16166968c8c830fd400440798ba2575cad74009801201e44cd86410ebe1cc42e4860b26661f044d8899d2e4a1fc434247c19236240488e860b266618dc1d78bfd256e271c82d8a908e63109c0fa891b0c1623fc48089032666421c88e88fb041605ec3e083af0e622ff447993650efe1e34ba4928d152123ce21389d9138e5cbc2ba47c1936218cc3c695f126ca066c89e89888ebf1f043fb87c10f1a07d44d288f30b922a1490a875e91e70ebc9b28bfd139d060e2138013085200642e692210a96060a3e0c427002610a400c88f30b9a48842a587c1030523ce54e97b313491f062a78427085217343fe84930f8201cc1d797b3254a40f454889d90c3241e2320c55908521744936902b1c9e23cc0fa86412a5a255488e81f524260eb44f7896928ca02ec4f34641a056393c4798629153a1ff405d936d154203543208a9091e7182c9998987240e27d2460c5d1014e5b8cad74731884e10a41d792b703024a94425943d00e64da2342c55908522a8489c89a88acb185c9608851129e1cc203ac23128dd002603c899b0012159403a46418c1a127c47945658026008c00f80190d0a1fdc3fe85650c821f04a99936d14de29dca9783e123f11f064d486171181190633683bd0cd21ff43e085510c5e109c0dc86410c3656d477b87450472251e78e8f2108ce3c7a2b2c6850fee15444a385c30aca5eccb4d9089047227624a3c7f70ffa154430a849f14f207d431488c1047e173c538936d0c8e17b44a38a9111e62a824a3c49f0c5254b44aa92cd18ae271a460c427136226a41f0878122ea44d4b5a899c8acb5ecc2b28a908c83190453b45658c2a10bc2b246858fee02ec3428615093e02ec0fa86291182261c3d683e12a5a5ecc4e2895512c6259c4778235080a34ea460c61503ea109ca328847109a4554464952d038a567cacd817b117226c43fe936c91730ebc03d92c68d0b5b5c53b4641af66266205dc427002610ac00f933480eb002403c8427085607d403a89770fee29841f0952d222625541a3911d14025194a7f8a5080eb01d43fb8a6080eb0f8403a823f2f66265a03ac5510ffa422452e917514a9002603c800914ae182c9998a610fe2518c52e400980f2266c00485bb00ea594447f89011206233488e88fb2346571484081010e3a07d4a3280bb0d0a19044c389d9244a06d41ee822d04620d044d88283128e27d2320c5bb2ca223fc46695c50202420438e933b0c821a162dd91a92ca119062dd96510a2a181c47f88cd2b8a0404840871d120244740fa820d120622f489f906108a6109c0098023003e) (q (ReplayFast.packedGroup 6 0x287c50b95d513c21b3c1d686bd1fde3af42b087968307002450a80790426266c4b781831446146410e962f07c61c7451596bb0f5e5f020c1c96f142a0b644c883af26a2060c50b42d98ab210a42e781ef05b249b451542d982060f8c10d885d0ffa25749978a268487271c5154199932e240203cc009033201e451187fd033200245138009033211d403c8a23048628ac9b18990848726443fd8a15075e1fcc51382d90ba6287a0ccc07908ea090c4d281990856156431295c712f629b49088a848c4b090c03c8475134a004c33680230cb62a643128a850eea06443b281811d8918960cc91dd0332090c03c8a9908ea2694009802300322604b49818f133a05fc3b38a57015e01ec6cf4243833207fc23a8a0122a208e412185d38b8e2662121c99b0176060c2e98013003202bc01181910cda196c3ba86450f82090c57b8a6b14aa144c8e942438eca4edc0c082431d91174e4d48983151629bc52e90390a26114c217931888eb066423a919b033211d48ce8079033211d42158559046226042e98a992b8e25ec5368a8501be5a622e9c19908ea44542e987c31009174e9138475833206a403c86350012288c2e795f10f1a00242e78235133628ac3fe8f31144e4db450c8a1f08ea191c28685510a9625bc50b89eb11cd11d68b283dd23f101e60cc80091336109c21585bd0c4a174c88a81a9046611d450b85d122ce17b40f683b500f207944b7817b0a32502ca138a1901a6150427244758ba644542de8009133651c4a3583f512de0404a5285ed03da182c31e88ff1202233488e95c52a6228642ee820d08ea034c06e8a2713f658ca2e9c99b0f2200242e98a171322182c41f89e10766264450b851524ae240c45e801300324e64141896f015e0b6c03d86b50e511e968d887e08ba7454420e86370f22270c2e98013003208dc05783ed03fe10ac2ac865b0f4a571c3da96c115825724529855307aa1f6413b8931071e4d923d2c9c30f4a0614b298a8a938745441f684270026008c4bd81b5232a5a4c4cc818f0b3a15ec20e9041297d24c679f82d32a2e07823c8c79103fe51d44988791081a004c2158559003e196c4ce95bb2b8e5b0407b8ac120c609dc3ec951692f31464288897892631e44498899d92f617244ccc4270026008c0c796930af124c6be787910f4b10ac2ac87a52b8e26a44ce88bf8b7a22fa3d2c99d0b7a266c4e189988f2316f400489910f2224c44ea87a5143d275651385c91086240489f93650f1a4d145154931932224443068a1e922316f43d2c18129251e46004879100121dac50f47918eba109c2e4918b0af2460450c817b0bda459c11b8c6512dd18960cc85bd0012266c21384290c4a28544ea8991075e1e443d280730c1618f448189110eba24c450f85c9092e15e435a9356926318940048a15132216f41d7860b0c7a240c8d18901223a47840cd89910c6e10148d981ed126124462de8009075e182c31e890311f618d42149749241a1dfc0da90d3252a287a3d2c3af0b7a109c305891b0df6240c0bd818111f6468c50f91010b924a349064791942e28544c889d9075e1454a8f890311f61e9430585151322547c48090610b7a2444235933f143e109c00980230eba1e444eec18f0af51e463c8860b0a2a547c48090610b7a11ac99f8a1f120623ec31091df144d27661d785152a3e240c0bf943c92231454488951e93ab27540cc4075835201d24eac625001228544e38a2b13aa0eb44ec49d58c4a002450a89c71456246c48188fb035216f431a89d50f321e5c3bf95f10ba2285c35e89d9abaa27824eac625001228544e38a2b1236240c47d81a90b7a18d44ec879b0efe57c42e58a1f0eca27524ecc75d084e1e443b38bf9144e287c3108a7293ab1fc451349c79236240489f85bd0c16240c47d89c72612287a4e3c781084e172c4ee8a270c4246043ae96c693830d2492846258c6e489c312897b10092626127915092f71884b6046258c4a4fa43cf96c124622622398c731224d18964e0899b0c6e18944e381ff277a29ac2888401209e280c8ca91dd0202602c4bd49c78b7a28cc51f89c3a61659424e0d22708561564ae3914893134ef45454977949e2a4455093b7136106660cc8977139e27044ec8989246a27524c4c989084e246c48090611386494c53989c69387188492989c6931326243f889d90f021d742de87ff137e0e9488d891a93131d74336865b13aa1dd468b89d90f42449a0ccc977139e266c0cc89d52ca626224e0c009244e26ea0ccc9cf138214342888199138527063ff89bf13121fc44ec89cf2a9e092453b89c10c1a4c344e34a778c1626243c0890311f657f41d785bd084e004c011818f02fe3a6423586fa94a30ee491c497792ee1ff44ea4977884e004c01187c312ee566c9b6818e94371e045ff913a92ef200c4df83a5100626fc4e393b71312173c96295a313b1090e4bb82430a2e29424bbc5130a1e25da500c62f0856156430e920893df07bc10d49eb81be28624f3c4fb2c8d27960539066938b01cc6254997a23a281a4b4c5bb210223346d84967b022527a4afc17b248125660788719291124c6305916e8bc705ec3ae85648aab1d9454244758c2e109c215911d227e083476e87ca8013178c4ac895f134a00244cd8427002610ac00f8019126226042aa8a6d12ce03d423a8a990c46) (ReplayFast.packedGroup 6 0x21b440d808508d24bcc72f4a5585ee0bfc53d957b0d1a0c2417d8fb11b8e3dd47d981410052015c77182a109b621b4755881b14aa020423481bd1f2e29f4166909285ff0bdc5428e411fae3f547bf82ff1ea655ec6e7805725e647147cb829508d255d43588a54950b0bdc54582ff06063e747a28f711f321a34abd84db1b863a9401582f725e647145428f9695170bdc7218e291c7a38841808e130d1a55ec26d8d8f1be600ac97991c51c762a1614a8a172eae55d253fcfcb1c720c0c7ca4a7d9f2638ac17d8fa094f729ec182830905f63d2253dca7b1c320be47194a7b85fa0c1c7084a798ef24f9ca8d83472bed29de85197e1230129be06a8cb894c71744055914094c348eca2b8e9f06de3b1252ed463196d295e344877a8797202c49042e38db655d485282e287930f2c1e44a55805204fc04248db942e11a484b88db2f41294e3c490da8b17455c9ae44f58b1613d2515c02f2eb1289e017976894330304885492f8a3e24ba321c5c323d1184e01d864281c3184c0704a178d025e8a303c6072409260e2ae8982886f1a1c21b4a1185fa55ca502c1512fc5280e2dc917a816b0b4405a4a018ea25dda4fdc60b2aa525de3de8976820b1f0c08241b7880e06da376c3172a19033e06786ec93d7298c00449d9a8b235924eac621250d271e2e2954493870fecb0e499d85a257aa4cdc61f2939265e3189280930f17045a249838b4a579239bc0f10e6d2606311932692f702a4a5d4979811e43924bbc78924f1258e3c7914a88cb0e9423249618c325afa383c6210e0d10de01d843692bb0b540ec82d69273147ca85493181be184c88e913f28ca081c2f0817b1e2523ce0f792d091cf0a3caf648c18e2a5a1c3e0c29107351e4601e92a28ebf1ef49d642ff86160bfc7cd4731807a0314ac84729aa0e490a321c6872922094231dc6832039189630f91ee854f3d3c1848e16854b0a941538a0505720adc6e042a7854a36f47bb82bb1f090a9615282a705420a8c6ea42a7854a37241548fbe854b0a7c15382a51b990a6631282991e960a7c1538f508c4b189486b82ab05663df2312cf3b1e720ae47a04299852e0a7414c460dac722ac428e8b728b5f37dc6fe83651be90b6628c954c81c3144c070421d9c7a385c1838e60832306d4b4741838c1645a20b1c40b0e7a04acbec87e90b5d01e639e81a9081604acbec822f0b564caa00cc0f10e22152401c874d2a460592004c079001206440b180190306292c91392771541060e0c185930b12266c03c819103de058c00c891b11fe421c10e890311f616f400491df244e246c480913f0b7a293c3d094e1146622ec51f87652689060e00c8079133600240c8816303064fb40bd8637042607bc48d88ff210e312416c824b043a2304480911d0c16083406988972ed60404466922714c21454306871d1e2e13dc06a85dd12c61cc2306d6f11a5a27d450885d38686492a0c1c63703de246c47f9087043a2404830818310090b66035810512e90876109934100d604144ca965b12e9006603c819102c607bc00c821d05b2292c4d4819f075e174c8b68a8a85b301e40b1801905b25b244ca42d980f206440b18019043a0b643fb89772e1645841d7875e85b301e40c881630032174c10ec2132b9a291a00cc0790322058c00c8a4715320874bdf8a9c8033266c03c819102c6084c336801f0cb600649b6877514e204b416c8a4b147e25d43b281031cea19147498513017628ca16cca7126da0b648348aae85b329c49b685cf05b2185c622860d14d61d94ad1916101a9183653880ba85b302ec0818013003e03dc16c8a6f0a26037c3228dec85b3004c00f80f7130629fc537416380120b6425281628aab0ed40d685cb2471129611e847587d210861da841e82c706443fc82d9100601e4109899b003e0064096816315322604081842082c7246c47f847502c648d44c1416383de246c47f85bd02c62e9c9de923114de22ec54544759542261c5d3923088431d9cb498e8e85b301e40c888030ff20b644d289a9246a26c216cc19f2d924fec54c42438aaa2a620c8c1910ffa090c004807913360b643ff95a50026196c5238577146616f4387849f0a22594447f88cd08420b9ca5e83fb094a09d2210d2a127750b6603c81ef0ffa090c109899b084e10ac00f8019025a1ffc5238975049610842de860b020614647368e6f0c4638dc993863b0e96034c517890b1ce220e49c141918ffa090c03c899b05ee064453e82d911e629b216cc2d903de16f430589791ea910865238a3312ea16f40b14191ab4a06443ff8a32832307bc07184751c9e1834a2584210026008c0c882f72b4e2a144d281811bf111d623a85110a1e295a23ac0e303de084c21387ff00d6291c51782490b7a36d449c8a3f02f61aea210d0cf2ca1090e3fe824285b30374ad9424380f2266c3f88243084e49dc9de93ed152205ec0bf86210aea172c4d84243953a0f8c4b0842103de090c10d91c90206160c4c095a501b229b2121c3e3210e520210ecd1720d22a120c1cd1724a628fa004c1830ffe00240c1821d1456289c4019235144508763fc818380f2084c0048a15030601ac10e862f14e2190c4c88ef70f3e090c3fb8a2a84871e04c03421d80d628541098a232682090c48d890311f6109c2ac84290cc6196c319878d24da345c0e685d103aa))) (q (q (ReplayFast.packedGroup 6 0x5eeca1d85cb216646020e6c1a9046a08a20dbc6170f3e17ac88e913f04164b643e440ad815a1ebc0e681b70a7e240448d83be8a7f02b43dd87af039a06dc5e0911d20c2494c5f4853f166248bc30583be8a7f1ebc3dd8bc103ea1edc2f585cb21d605ec3fb91bb17d906de1ee87b70f5e1eec2fb85eb03de0f7c834878d19361ee488e863316be06b42e5926d21d605ecb4493ed041606dc888839d193e18540e98291191a191c29f852d08c118ce3dd87af02fe4fb431947b98f761ebc480891b0c671fdc64f41cd8f5e1eec20680ad0c6607bc3db85eb074a489483481cd0f722e3c5c585c721d65a2488b878d080e066c1ce8f371fc51ee683492250f6e1ebc3dd85eb0fee33fc2e590eb2d12101c88881d31e3518ce3d79225077f1fdc5f641cd82fe271a0b1c31928aa08ea056c40d0f5e1eec49580ad0c6e06d420485ff23660efc821800f0f6e5a241aa95d502c600241178125023e2364080878d25da17dc31988d72cbe07740ec81cd0f7223747588ad5184a06244828c2b2e86307a3dcc78d0f6e1eecb2f800925da1ee43d7879f0bee17ac319873906760b7c4ad8899121a547435284609133301c0fa891b078a2264485495b873e182c130964908e642cc13a857b0caa118424d850d0c7e2404445837506ee0624a8d83491855235e821800f0f761edcb44860b0f721ebc2fd85eb05220e0419386730882235c34b9767216615ec06980f709c6143431f8901223a083410381f50312326a46bc31b1e8e08ea220c6930d1e29821dfc5ff02c6002420488d9036a08bc3c692ed0f6e1ee43d785f70bd618cc1cb839d03ba07640e98291064e276caf48673278e0144220951d0ef2126cbc88749008e09b44cf823a815b10242ff81b5045e1e3449587bb0f5e103446b88d9015a0e7414183270742327c58c8c2f06920efa1d0c409036a08d44ad40ad8bfe1ebc3dd892b081206d4117812511b21edc8219689001e28ac79983a1046a02b41d28eb91f7657ec6e9817f02862aca1d0cb19185e0e841a48fba945717fc3d7840d125610240da88d907021fdc8d98b192baa0764617834911bb410c00787bb0f6e5a247588dcb1ef20aa446e84731f91267e53c8a7e91af10242ff892b0f5e23644cf82352baa2c6446b8c2e933f17fc2048929881a24a24adc78d072e3cdc1ce492b8bfe0992494c7f72f4d23763db87af1e9a54441b98fc92eee3f3a46dc355073923660da8119045d235e1a48fc2877f3edc1df8f94918b1574be248c3880a5ee242ec401279120a63d683e108222fd462388a8901f08940ab824a8deb04cc1a746a18266242234fc6810da612fc37c455984ba156c2ac86e30d2619ca328c2a325c9193e2d185a506520cb41cd42d585aa0a640f044478aae16842cb899f088e010c24c462d844a0922313c2b90699165602082cb2ea9148e85a8ee288e70b34bb044258aae16842cb8497093213549a742898aae157414444238cfa0a7434e86be860711ac51543018ab6155c52b42ff80aa04dc04242a78bea155c2f393cb08910a0669281bd1a1d05be21983d30a45016e3a587450e820bdc17f82a700b639047eb8fd51d0602e409a84f302de3f4ca8b957b2126373c14a82c500aa29ec7bf416f8e821d143a582ff054e016c17b842d2b5205bcabd951682df39047ea84bb1d063f5c279813502ca373c583846920e62bfa02dc2a70e963f1c15387410e8a1d2c17f8e81054e1d047e682f70502016c71083251c520c04709868d2af60b1484982731b1e38ec013805f8272236a02dc4f30da61ad41ee82f706060c2c25e80b9026a017c4148827105a108c47e880f11be227c4aa89570a4a148c42e87250c9a22f431386490c9e1944350869f0dea18243d08425118a23bc02d816f101200d40148472884b35541928d5c80bf04d405c84bd09e60424085805500be016c494842512562374292885d2df25fcc47f44258c5a12f436987250c9a192434f859510ba235c46c842511fa1bd430b81ef265a1e848f6485d8a4a16ec29145958c5a1654461885d12b64dc2494cd492af6342a211c6d3104e20b447e889f0e4a1934324869f265a1bd2153c7410e8a1d2c17f82f708460c9453e8e59060e2a141538de71c36383c140c6d309e601743518725050224a2542c74b1caa37ac3a08e5b0da62a1455748db8972236a557c4f31c462a8635195671523382c3924a7d88460c943a087450e960bfc17b8305061229f47a18e791ed63db402e86a3017204d42798109050220a253ec68d14fa09da545c05d09e629ee53d956694fb1d2cabd8165064a1d143a0804f2b52377c53e8a85852a471253ec04f201204f452a90191f223a447718057017213cc53dc86d1056042252ac46909762b343668afe88471d043a2874b05fe0bdc19e8a7b0d1a55ec1628165212609ccad4802700960e141c68a7d08460c2417d8f971f62371c73f84bb02760adc566442395220adc52a81bd08460bf46f48e31010638ba211ce611c66397c6f78e490276095405f842300aa05b48df4a5594f62a846fd42ff85ee0cac19882ff14f61a34abd8a5515162a445428aa109b637ea550c2f705fa136c6f84a919b1a0bf46cb4a8585422a12545ce1f05fa389a542c02b14f60bdc54282fd1c6238d477188691162285c9798e2e950b015c0158a7b05ee398473281431dc6) (ReplayFast.packedGroup 6 0x397e11e83b92771390e1518e429c9f002c00a80fc9c93015c34e94869c87407c9724e418b3616743594e1b8856386a71fc2fb1f4d38f6712833a8c9720ac44246498c92192c3924e3b9da63bbc17c8efc8a0710a42158503001138de16695869c6b3eec72683091fd538ce214842b001214f49d54dfb818a37ea718c0c505e938be36186729c3710a470d80089c5b407c13e4e258e760024acb4e218e1e52f26cac01d2b19362e6c582a3054236526c5cd8b057638926c7cd8f1c420aa471f4e2b8bf61ccc56c4a7f94fe38ac71682fb1cb138b67d48e2b86120bf47164e298036003c07e4e278aae5fb270fc35d0739386e29e85049c33004401081969c2f0624929905f29d5384e062958e9c2306240bf8b5a83674f1c0d94e0f85060642706c5cb1be537f60d691cb05065a3c1cd817527a137de85a95749beb073c6fb8df51e0937ee01e80fc9bef073c77a4df585f23b626f9c62125e64bec9314df18c4215ea6f7c18902fe2e326f6d1cb009643b26f4d2fb2301379e1418de6840b05dc1024de785a6379c0ac803d21ed379e169833902b21e426eac7b125c21baa6e7c4a9270d3736a3d8af69b8f1a943674dc38d5e1a9414c4dc18036003c07a4dbd8c16507c1064db583a200fc0c74d638612358a6d8d2e105e9367e34b90c09b3b0b148e24d9981ba5a626cbc3ab02fe17149324d938caa4d4a3dbc7b70ea21fba6c6cf0d1e120d841b283631e4e3b4cbf08e969b0b1ed431192ae9aef2e8c5a096c91865359611e809903d521ae0d592d68cff19fc4354d5d8312159a6aac61f27c925ae253896a9a77182c96892e9301607b469d4d4982f6311269dc1012629298e3668a629a2f185c8bc4d1581be213c465937d28c9160620988a1115245548bf85809a17276c1cc4c5798ae330c8348bca98af246c480911d20c2451c9298bc898ab031c87e4a5b8c425a9a0fbc1f707be296a623c1b5080a4f22622c61726513096adb922b235d2ffe5ff813b028636625ffcda5027239a2153c043054d1ac604086b12ae92ff633e82b520392d161548b4497f3188c2744b4580525aaa508c2fd026e2844a17834e960f182cbb7820695ff177c2f092b109892b362d990eb2895223e447837c955f17ec2f59524950b07d430b96c3260d29f62e394c094f35e7c7844a5784b6097419d4a2b80164e2a4cfd46317110e9e0bf83a7281102b63fc80ac872b0e54983428b85160e6a46bc00d26a91aae0d683a193b60e72056c3a10c0a02b44cf87b70f5e1fdc0fa86170f3e17ac46b863302f61aaa4cfc3a10c0a07d430b80ad0f3e28ac4cf86ab8d56082a515c3a10c0a02b43db87af0bd6185c90c91d9129a213c91792c116d205ec3bb49c78d5e0e724cfc17f24622daa46bd5f711ae16dc7b748d7a462330a1fcc3f915911fa612c869921424a6433946ab90a2253c90c4605874202b43dd879f0ff248c43fb8c7a87f3074cbc843f787664dea1d0c5ff07420fdc35583a107ee06a405687b70f5e1eec2ff85eb0fd608a411a8cc90c1631f40fa89c7223e246a1fbc3a10f5e0fdc056860507f207bc3db87af0f7617ac3f487eb0ff606b41da83972d1218cca3d8cfe8c0b1ebc5e687fb17d90fde05687af0c0a2f341fb87af0c0a02b45e688d7074124ae34586892301235e3d785bd0f762f040fa87b70bd61e340d683b5072e5a24319899e8c0b1fe43d780ad07421edc2f591b9198a5bfc31943a18c0a0e8451583ab0f5e1eec305817f1086409c480819f223a48bc5e046058ff202b43d783f98fee33221d0ca2b015a1edc3d787bb0bd618141fc8c7d199207d449584090b8a44a466287772d120e821fcca2b0f760fe41d5817f0f6e17fc3f48265036a10741cb96891d7118160bf87b70f5e1eec2ff85eb0c16520c88e9061245e31f41fc83ab0c0a326c42189032346256c0df819b0f1a0994776841d15da0e5c03d968911ae3212515c7af015a1fe45b649c78c6633140c48928933f44a45f449298ef224a24adc3ab299924a6afb8ec4920b003c05848d78b9243aa44cc18b27911ee618490b6877f103482d40ad877e02b43cf83a50822228c89f861724150efe3dc80ad020a02b430b87bb113205ec2ff87b904ca0efc3cf88d711bb1d9c905894d129643e447d938491af2c8c3b38564913322642ff87b904ca0efc056879f11ae3a5c0bf810524622cba46bc7b70f5e17ac3bb48998bfe1ee413283bf015a1ebc3dd819311ae1de444c48d7a8ee2cb41ef8b5a91331dbc9ee47b98f720efc1ee85ff12511ee620683bf0fee09221d0c5ff07425e9a3bbc5c721d50efe3c683dd015a1ebc3dd87b70f3e17ac1df87770f721d9c31987791d8a22641cf83b70312235c89387f717cd235e30b823504622bdc9188c99185248641a4960a91330e947f647b9815a1d9c1ef87bb0f6e0f743c683bf0eee02b43d785eb0c661de476281890f761e7c89387f719311dde0d6968903a60e5a1dfc0ad020a0efc05686170bfe09943dd879f241625348bf891b0fee2efa1dfc5ff04ca1ebc3dd87b70bd60f7c1df96890c661de4bdd8f268c67172c87543bf87be17fc13281ad0f1a0f743d787b70bd60e5c1df839c8a7f185c0fa97eb260d0efe1db81ad1e125e7c1df8f270ef25a4c3bb961f0d121a3c2e590eb2b96062c7698f211e463bf4193832913b20abcb1a43bf8eba)) (q (ReplayFast.packedGroup 6 0x2502390c7ad0f4e340a302d105198d17663058b6926662e3221dc41d1e3506666f3951680b7016c302946680b7066421d858d143e287431b8c9d0ec6103402d8bbd09ee2bdc2ec87810eae201233fc7210cfd1d5e305863f121622ac40081ad0c1618fc480911d121622ac69d8c3b080a18d450f8a1d074a336488c83490d6a300c14191cb26f60e6cb47898304d21e3c3ab81fb1b9e19ca400c3b7247a300a2ecc5210a321764640405b8ec6182c0f7889707c6326c8b1870d123623fc48087e52dde447438e8101268632445d384f315ee152400c874d18764cf410680d30612016c80a476398f21ffc91a8c9a8bb3412c64844f78a9246da21dc199100210ec913858d09ee4654080952b07f606b431b85d9100a2eb457b8763068e32ca3b1d22707f607fc3da97c9158254ac0048bad15ee182c24a8a6b18c20edc14191cb0a321e041d2911906b21ad4623809f05b517665d68af70372163465d8763198e28f451c85d9198913de5e48959244e2fac27b923517d113de57b84f712360e948ac8bae99d30a0cb0891cb014a0d64673d0a9218e5b8a068c0e90956080c08880d092b3489c5f58bc912b22ebc2de891b0f020e942e98903173a23ec1db8283014a584c3cd4ce38dfa5eb23b6c09f05a51d8e3f8870d0c1618dc5e48cc7233a2eb42008ac10b7a604457b85770c7a040409580dd11fe240465d88cd223a146427d91230e3a0d1460887af19c632a22ecc5190bb223fc27d87210e3e242c41c8901227e447446687a10c164d143e587630eda19fc32992d101ba20542ef82070e4e448c47084f9030e0d14bbd4ce391c2177c9684cd9874a105a659d23f1235315e2ee84fe887720040cc858d0c6e10ecb7d495981e20b9c1fd96f319661c4401c8009076e472c052831d009e5f7c1ac90a888771fc421d83fb035a084c31b8959049613dc62b83b7239658440f281e906b2027c0cb44f787f613da4acc95918ae0edc1419611014a0b4c87d804b2dc5315e24a85d324ee30b221dc43b198a489c91a8cc688771fc466381ef0426246c480911d07f6182c21d8af725a215dc27bcd8528f248cc710443b8e1a246c480911d0c161e042de890311f6461435a88ff22aa233451f8a3b0c6e5bcc2a48cbb0e9a1c7462b820d0fc205ec06985dd25d6303caef84f7095632a48ff843b264132ce173871101e2534c01c4c718e1a188c2a48c0f1f7a138a39bc03921661cda400c1990b1a200488a87ff17d21de4bdd83b51fda0ea45ce92312baa1e845f5480190022bdc3ff87f903de182c48d8901223a32cc9688c7118d532ce48d8901223a07bc659860b25a248d411d4cb39236240488e81ef0c1631c6173871114d3462418f4801876a0fa411e81ef2fbe182c2a496f30012246c480911d041a082c069817b02ce359497594b08a17142c00447b980964d9a3d7c5412d61158e63c891b11fe421c31b8249177a35840cf81ef020a01ac64e8c9b15ee1ebc6248562833331c40cc8c791236240488e88010c1618dc0bf922527f64fb410583dd033629a45de46fb87ba29a4105419998e2200431b86fb205a066237dcc710c6e40b431b8c71049220040c985bf0c1616343868c8910862404481890b223a22ac0bf83a3287a081c10586fb1d36105c15d802903e604f43dc4c89a7fa2f22638c7ff10b61ffc400858d18e245440da8193191232cc3c696e9083a5f7419490e29967594c6814c89a2a208dc57b841d26c616fc305817f07561bec03d8cd91d5e15040a18eba98e320043ff81999086182c0cc8be92f7647f260dc3ab1d7120065ad8c1b0c6e40b45b4863704922cb462c8b8d2dd21c7439e806b10022bda62cc3fb07c63c6a60dc7ff17162f6691887a10ff22e325bcc0e925392b4626a832294d72b046354a6983da46ca532c0dd040d216e64d965316b52006596962f1701163642d8cb314ca32244008ceb0b1a339c533c60b2665299642d8cb3074a216c6598a6517b22004675858d19ce16f448d92252586242c7558ce911562bdc560960918b1216e4008ceb0ffe33a43d0858d2462339a400c8010fe233a2400c58d19ce489ca318c888b1b1fdc2c68803196516362c6885b19d116363f98ceb100216346594a6594ca339c533927719d5299e5328ce70f1a1fc46748cd128ce461c203879f2f8e32222c6c58d0ffa33a2532c7fd19d21fdc42dc58d19d51f9e0fa8ad10c2e4964983458d881a1f9c64483e118e2163442d8b7915ee2f645328a7119cd1f9e7528a6519ce466c5ec8105047e1f9c57b4a6594ca225c5ec4a658c1210140da885b19124774a95935915ee338c08085192ea623fc48084fb227e1c7c39093452c62602c5328a690ec619fa42dc40507c231c42c68b7900ea2bda2c6c58d225e339a2c6cc7116f260643d68a6b14ce230c5ec971f0b1a216c1a4911d06aa306c9c9877f124a04cca164eab87c20f8c64491dd17b13a969b18b789d3b5bd492d90569d33535453b96491345309632e96a318493a4e2e782350352078a424c61b2401008642484368023008400881d3031d3a46a2a831903c10a9614c82a5008259c2747c0472ec13a0e12f82592f21386e70d94af02d139e62008e789cff046c29e84051cf31ceca594e759d5e3f041b58fb49ccb16fc37d4e639ed23f3c1828e5c9cc3172c0eb97aa96e3172c2ab906b16e1) (ReplayFast.packedGroup 6 0xedc141859d23960b4c3dc96e290530a0c1db80a505b51f2e20189668ec73264bd98d00894b2d6c1f0952d12aa447444a876285b3084c1228104854f473c3e540758ffe0b64153911500ea267c5f487f9246a2faa03ac0750b1a0b64153899f03de129441449ef876a54a24d5d2f11201267e3ff880305b20a9c88a80750b1a18545f381ef133e2bdca328851129e33fc3fc8d012dbe443a4cfc2d9094a0a9a4a4c3b52c4d24e6a6d831a91a306ac0f442a791a20b641538803193208cc8b381ed1271234616c82a703ea01d42c688d1127301d42c682d9054e1854a38894915ed23460d4823307e208b408083b52fbe459ca38812b15ee200c0048cf30a260324832849f0b3a335c1cd88e10506234449c8c289293147c7c1863e854f1ffc1538949100632624a4cc9b0ff248d464e42a7900625243ee80750b1a267c1538af701be50b4423911d27122404b9f8be6854f25243ee82a7133f28f467f42a785b201d42c682a7255a5b345e8851b25c50a9e5f38781054d252640187f91a06518c6804939917a493246ac39f258522de06094b50259216e68192fd17d5160642c8835028d0b6640187ff05b1113606f893885b30b6422680750b1a454411b8af70b022e245c5973f12024474a3285e12461160603a844d05b216348a8823715ee16040bf8c6485b3216c5c58bd905b1216e16c885b27fa2fa242dc7f905b24b3c02d48018bf617f41ea46d9a27e4474c0242d997120b645f3444d889a1b643ff8c9a8db31b6422687ff100120a65a38af6900319045c547e783ea5c0a36cc44d0ffe33fa226c44d0f86216c56e899e8c7b185c47987672ea118162fd85fd2871077e06e8d9680eb200c03a84b3003232640ef84750ffe44545f3823d15ee5b7c30287f91a0118163ff8cff0c2e07bc887894d109e23cc1068c6701a658522f7cfeb060e3d622c0ccff089b2e243fc93631a010b66b648cfe80eb200c3fc84b3003234040ef83b50f02113416c807517cd0b663c087ff05b11136119823d17ce2bdc492810102064d0c67942d999fe0a9eb6f941a83ef0f94b14938912aa211c4a288950fcd077e259801917121fe468087ff26c633fa03ac3f5083d016e5968beb26c62fa201cc41d1835006640080190c7a016c2c68039143e0b640ef81a90e422d3c202807515ee07dc15342d983be182c3f88b4f080a01d457b9333054f31ac16c8cf68073287c01c41f783ea182c1f097f1143a083431f85190282160467a403980b607dc2c68801003200e457b81a903ea182c5a784050b7a4ccc48d83a5151e2a3467b88ff1202240c4858519119a447445e88ab22fa083466c817b069204f40998c2d076e0a0c965839b19b61dfc9478c4b09fa54c4a1f86b70cf2423436c88b683ef163402d88010c7a07dc3f882a683ef331c3d6871103ea182c0fb83dd0b7a246c3c088ff1202240c4499155223a23ec3f091850e3a1ad43a685411952261c46a8c1083ef182c30240398a9203c411881f702d6075c01c4413a92a4f1c116438381ba0d1c41941df8aee28fc51d838280731c442a4803904624afc0ef41f78e2206a42a4803901e208c40fb438389ee2d3c57b82d91975006631e880100b600642c642a7a8c6331200cca1f0031060e0fa860b07be252420982a7041a05040998182854f211c88e908712022ea20fbd20303bf30ec51c4067865e059200cc01903ea182c15381df2666246c1d68beb18d623fc480806707be2524843911d25d227bc1068af70202034c052919e80cf2e749568c2c8033182c31b801904960a9c0ef9333075a2fac616810524de019c68141df83ee20a45f5406780ce077a153cbc9255a331a0efc60b1236240488e81ad03ea0ef48be820d02f6034c0f593d103be0f746fe839b051e02c40208043054e56a476842a7982229645ce41df8c16489430240678c162bdc48d88ff121622ac480911d1126188c38881f5073e0edc106820b01a605ec63083dd00ce077c5fc924909ce12ac850812d063a002c197844d0e99077e29781df2f2a551a0efc1ad27a61d0c3a581df143204b20efc3bd0016005c147839d06760d541af82df078a19643d68275121a30b2033c0d3076e188c0d693431356077c64083410e861cd45fc84e7054e4e0403385ef279a42842d88edb07063be40a08f0a99030e2c14780b1008613ac2fa85ef13b5318620886049357034ca1581332c050066402854901e21c445fc8019014e059439b83b70f5e1b344d540198bde17d401c80f10a9206b438890a1063a30ec6408c910032054c19783270e9a0e6c169859d18c1006638880f1063a00e48cf8019014a548c194829918225b5c6164c9186560cb400c4c818bde17d40d683b703ba07640b2832f0e9a31863458dc6987705ac0b39523211d28f668192ad17d118f63fc858d00b6200451e83bd0466459c2fe83b507e25f7c8b281a9045a52540fa860b2d1e5d7403480c920ba16cc31e8901223a082c106817b01a607ac021975e947b28f43ff87212462340a51ec7ad255a1ffc9188be89473428418e4a1f815a519a400c05b0c82200250ec8ff22aa1eb41f087e30efe45ca4accbeb2f662f22400c05b10022da431b85d90f1a1fc4a3384071716512c82d879f2bf25f1c59648018ff2016c3ff8800912f07d496848018c822e3491a8b8a8ec744fc3f347578202)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x216e6a489348d5706b42e3862f0aae276c355885b2d1e4254beb46299efa54b22c3c5870c513e4e646970d17813206ba383df19013e4647d943d07fe1e5a556cab5155a3e161d2903e9eff2feca8b8d17a5e6533a2ecc3af0ece17640bf85e1188a345c49a920c9efb4554ba24f7b847e5aba7bbc5ab07393dd630c85c70aae18bc54394c31df13dc61ea94f306b6530cb2b94cb2a2d258ea958009232a07fc20281b50e220b9c79593c706b2258c1ed8aaf20dd3dbe1fd87a3076e0a0c3c48633031a074487d82db0e82590a7b6c557249e18cc3aa86aa9ed74c140594f698bfe311a789cf1311453d5600486190b8e155c31782e71eaa56dca618ef915121a64b7e4f5595b60024b4f8657096312c40ca4f53880a3d4400481b50c3208d4b999089292a572c3fe854b184a4f1a7a8c12b0e7614e4a594f4f8c2e07bc1f191610f421d748d7817b22113d2e0c592ea95c30fec141965901525a8457048498eba5f34105454790921174866453b8a8e18642ab84a7109214ec1008b792e4e43327a4c0d324e53c4e30b911d227e4c7c7894f458506472c7a28e3c9e8706340d684051e86104a51bca3728c93d0e0d4818d0316074c7a14f4585d640d27a1c8ed051e5a3a7a0c70d1e7f150479dcf1b2fb53ce62a4909885df18c43c782ee932f1cec0e48201132d361638683fb05ce36148fd83b70ac53cde8ff93209e672a3c004919503fe172c65992eb0c4a311a795d06b29aa0c7278dc4ab249e10e42a0818b2f0513fe22884fe91c3127c47044ff8e3a13fa78bc4a92a393c3e2028119260a4bd4b2c4b098cb619b458444158e721052717c6c91c5d3c2e1db80a52151142e214842b0a153c1e206839f08ca472cb0894c29e0b5a6c6514ef98ebe0fec4b18ef09deb44747834ef1a0de3dec3394eed82fe2cca4fec9fd219a212276fc2e70ac53b7691e8c309d933b2457b4edb8eba469a76ccab5168e2dfa764cb4700313b1e004853d0a053af6712914e9d770a4438548e18a1e2382263c6f301c65cd4a2f85df098d0de60bd83789d73063431247178c3e1bbc38b92fa874f328c5c98cf1186607d430a83a69767155c5d94eaf8eba3ca2755d2d310753aa606f8f289d4b447489f912528c93a4646696f49bcf0d246174ceb83fe10046754d6580e6538a6b0c0df19d93566b9f8c65168e33dc480817b0bc210b489f928d0f9133de06f91e72e7d33d63208b928dcb43fc3724cebaf924f22659c18b031a4f1a648c5ed03da3c3a644c04f09353206451841098d314140044c67a5e645aa630c3430db24a122f1d24f0bc6462a626c25b04ba0ce261fc01919fd257e4af814485b3186c16c4c3ba13e191a60dc00929612fe62a284e697ef160c10b46298c524f525ecc5ed0bfe35625d4c70f29112e368e196e2971705ec2b24b89814a5b8a584ce2508564fd4004467f81c62c2227ecf191635128628b845311c213f4b7a84a10cfd2e0645f8b1c8edf06243b7910d040d0bb663783431861026604c80a502b247fc17696b896b71034816438383de0f8c1c14b4b81a655724cbc7b50c46579c86680250246265a4c4c40d131107060e0813f04110e0e1c18bfa965b29945fd4add83fe10048264a8f82565fba546c1ed147b1014bd34567a882159a51cc1ff080246ca38bc7172ab1287611a8bf6943314b49244a0d921a3a424d5c2c50817102c1a04403880607fc1ed499f9dbe3c0c1548da492b3132c26b8600915b0c6c747831e90b7005c0d38c4c8ac70c6cb4e831e894b18a49ea8b7a85b31514a51405b85b21fdc252856305b2016c5968b8d2f7e1ff45c5405b80b61ff416c405b8b8a158c1d784a510b6158c25283af0f02283402d43a3874631a23b1c67305d638f2252c2d90ffa158c16c84a50e9e2bdc3b18b8d17161e8430b952b232a2e0408088ad074a50cc90592c3128a252c2bf929f119a455447d854b2dea4d743cb858d0e3a1ad446ec7110e9922b62b18b4b068e1de4a198fce8ec717142b183af05b212943a78af7077a1d8c681952b232a33d408088dd17f60b9c0c9817f2fce60049c88769115a037c24f8c3f040d22b62c685450e223aa476386d7211622b246ec0dd068e105c451911d02fe081a3b1c3af0e9e2bdc3b3817f2fce176490685e11a2d1c86322874c894b158c3908b8d094a2e2a390c5630e42326cbd98d028e434d8c64e87210bb3185c0bf88dc8ac701d416c87f7198e01d45b487fd26c6331216cc9590ac60b6403a8763133e17648168b5a933f256416c85630ec6246c480911d0c1601d44b3c4052f4e07b48e3476380ea2e24816876292b3158c16c8075198e01d4661860b29ce240488e88ff22aa23343c08019036a10148d981ed03fe31e43d687e70fc215dc38e8959045a604c080812b15ee32ec27a96f492b301d420281b5236607ec6618a3f16d2093c110930513b23044076883f1952153c04e81648ac70b6403a905a85b301d412482d912b2259c2b1899f165a064ca3b499f933e31645c6499f833e4fec8a18d0092b3259c4cf89591659267e035899f15ed158e03a8b5b0ac632624cfc1832d362e224b3cb691912330a16cc9ab133e1ce4b7487f105b2259c59642d980ea0b645c5969b193526ae4cf8af700ea2da46618bc9003226ac811499f80ea09240358b2d244e259e5f3864117791ee61fd80a50f46) (q (ReplayFast.packedGroup 6 0x10dc1efc5d9074a1d9c77683df1e9e484c59143df96c20f7c59944378bb208e430b84370bf60f741f08b5715523d441d287672586443c06f81b516b215fc4a2894d0a26233442788372c021c9c09b96f48bf71e0430b95d8886f10345b08a6f156a037c3b38a8480670e8430c85c7274e266450f862f0aae103401983a5086e0914322896114361e045708bdd116605fc1ee893d0eba56dca618a7d0ebe08040d889c707aa24ac544843d0f3e17ec3a68bd5266e1c745f18c6d0fc124f630a87810b8a18642e393a7228a4e440cd8935127a447487c8207041606fc06980e303da01cc0b2823b022204747aa4ae18b8a07bc9b783e30eba5f34a274a1b881a2fc4b868a6e92c310dc0198a1f16621c045c9443780660e8430c85c7047207fc21b875d235e29f446b81af23ea10047a891af11ae171c30c94c3274e266431785571df23d545448f7e8a53287c2068b1d14de33f4c008ea8886f287c1d08033047210dc2e283a508c24e4449f88ab082e24f487c8935111644742008f5103fe18642e393a702fe0df44ad8207060a066c06991950476047c7aa4461881a2c74537817f2fce4e1406f94fa886f10047a8823900660e8430c85c716fa2acc5c280df0a26465408f91f50c8a39521e9c781074a1c4c5fa88a30bc2432a019c767081a0f4c3228a1f074a091430b83a1086e05ec6228855114624d441e8955082e1e5c906980308c2118c2948f4f22764d74594894d1296213c446820706fa038c15780328a5318642e38b3303de082c10b884b02022234570837d055e2d02230c3a51dda311449a883d300648341ee8529188a24d441e980310aa185c2068a6f16662ddc0f78c4f0416085c5a0885102020a0c4a796a12b7d10de2ec91af0c321ddc3aa87bd143e0f4c1d28eed07ba103412285c7274e266421b80511e5e43341ea4437a35e18643bb87510eaa1ef456d8a1f07a60e9477683dd081a191412283a10b8e18bc2ab97ab20a2258400583d502ca07b4080811d08c216c40cd84370a533d3c50d85c1164d10de5378b8716662ddcb9d88e087a7186421b83d307fa3c1a1e9c7670c3210dc53e81af0b8e530cadb83a1047207fc9d38999143e18bc2ab83d307ba310c21e875f138d10de1d2843702f61d74622852907ba24d42b885c7081a1e5c35a81b51886152c24d8db506b23dc2621c1b5086e05ec62289350f2e1ad44518417107a600c2e38619074208e446b91f503fe4e9c50f927b155a54ac7aa96852daa499a400c5c1143514a64518712886f07fc11c83a10c32287c8d787770eba1ef43aa8751086e0f4c1ee83d487a70f4c2084437873e44aa1e9c617081a22844519155223a44fc99787c914de1784a3285d915690e8650f83d3086e20041d283a102f614a43c092130d720f8c5e0452997263c145f843a190020e9450f840d086e09142e38619274e46bc92783a10eba14a21d0d24f0b8e18942a289990c320e82294c7131142229484388fb241a14a48e4878117e1200621b83d3143e20040bd87670aca17645918f4f16c1200650f85c7086e0e9420682450a8a18649d38999235e1894927875d1dda0e861ee96f30742005400d80e902223ce4990873f1ed510de20685c70c324e9c4cc862f0aae06d420284372b6e530c53e8a8703f6310c1dd90b3159110de2e383d3086e05ec4008405036a28ac2a2862f0aae10342b890e9169e3dc477a839f239611927b8cf71077653a41418f769ee348b41cb8a0109213bd656d875d08c216c43bf87890a52532c49a8ef509cd200621b817b04720f4c50f88010bc6462c3ae8c45114624d441e895530062d8455483a519b258249ae834916861c7459b87112d6520060bd87671001310e141839d0f1e1e243398e3d09524312400c565188a24d441e980316c23e145aa472d8b561e24396453b828604fc62144378c32171c9d389990c5e155c8d787770c4a493c3aa8751263606d483b8405024306d41ce806f13b60094090894087a7151425986370abe103421b8245025e14ec231924f0872462ca68846507765f847f38fe507a63d6229dc40d086e09142e389990c324e9c29d85451ee20fec7ba85711f2e0d6ca6588009eeb18642e3862f0aae530c53e875f150e08040d889c69ee318642e393a713320fec32b443783fe08e421b85c7133218649d385450c5e0ff44b18d4917f65c4c7b84529ae921e642e08b74886f103425986370abe3dd4231924f0872462c7be8245025e534423283bb2fc23d64afd8fe507a714a41e984369efb15142e389990c324e9c7ba918b2e262b6c21c82391ef914ee0e485ff03fe14ec1224aa189e62a827cbc6190b8e15c4b8983d50bfa5ce483584e49ddb104445088a3114a421c8aa8c4511f64cbc90691c91dd93dd62a286190b8e4e9c4cc8f75047207fc1fe81c90cae352456d85712e263df60ff85450c32171c317896329e6475454484e68caf1864317959b235e0e842218adb0cae06527bac40d1eea09124e3cef10f1e271a0cac203095606527bac6170b8e18649d389992de603441fd83a102f635243ae8adb0ae2200437887090f8e47544a681ed22bd20062a286190b8e577c271906b10020d640c74d498c3229f410081b11ee90e8630c85c70c5e155c8d787770c4a1e243aa90d507411c061f183a50a9a1c4c395817b114a160c8d788fb0e01) (ReplayFast.packedGroup 6 0x3c9448786d30d36247447b87230e4206dc01990891dfa1d2c79087431e4a1d24791812f0b8e3cc429482f7121e24741a490b51ea610341d28f0d077609f41418ee0844f04bc0db80330b8e3cc484487490a521d0c29c854b0c3218bc2ab822707be06b4ae583fb042a590a294c0fb1efd0f7e01987f70b8e3cc40db83df0e02286c5c943df836e0e9401987f7211214e42e38f310a1a2fc45988bdd17c61e042e280df2fce3abc3cc4227806645420dbc1b7006642242e38f310a9614e43fb82270066041430b8d331a6e0f7c0fa87a72e8a18a44788be5093e2f7a1efcbc31f0a2ee2113c0332112152c2e38f3107be4db409786190352572cb41818b184a3bf49e382271cd65f2c0998e0287bf06dc29487f707bd14a601986190b8e4e9c4cc81b5080a104c8d2906b0743369c701813d1df906de0db919b006642243a185390a96171c7988105025e18643178557035a0fecae582152c8656646724215835a0a0c14789db01620e2c10a41b7806642243a185390b8e3cc4082812f22a206dc06f8e0301f622dc69641b78bb22ca2019c3a1036e00cc11a8f7b0a521c045624529874206dc01982350a521c8638096d7178114ee86c84988a5306dc38083a1006608d430c83a50a521d748d7817b03a2074c29d83491ede2e82294c033074a14a48d786ab82f607440e9885a8a530e84019823507f60e940db8adb0a522f542e09391127e22ac66c834917420edc3d182831256472a294c3a1006608d44e886191ede2e8422c817b03a2074c35544598c3257bc1fd936d0c5e18cc4b0878908b243321d0c1b70c523d3c2948033046a3dec55d87a10c2e0e943b392c3221e0e842e089451296253c5d28bb922aa23ec455935d0f2e336438e86b506921c845cb8711076e27fc7f64529836e3d3c3d086170f0200cc11a8f7b26da18642e3862f0aae14a44b281ad1e960e943b392c3221e2fd42e089451296253c1ee8abf22aa223447d88ab2bde152c94c935d0f2e105c7b7871d0d6a2adc82a872106860abc5448ab906ee41bcb2189d906aa0f541478203025914a61d280330a5246bc0bd81d103a61d9c42d453bac1a14ec6e4485b9bae14ec3228ff28a53171c019936d046a06dc7a787a10f022fd41ee86190eba5a8c56d913b128a25344a5894f22aa213c47d88ab26ba1e5c20b871d0d6a0d243908a89299652dc3aa875107aa07b4a3287a324ce1c445cd41b7943e00cc11a81b717e23dec58e83a50a52328cb6d93230eba228445191af210e44740bd81d103a65bdc10381311ba514a650f81b7006608d45f881ef1ef61864294875d2b6e46bc0bd885b074a2c7414a83492166105c451911d2452081c5968cf101a61c44b7e4529836e287c0198f7b163a186429491af02f607440e986ab10b73dbc6194529836e287c0198f7b163a14a40bd81d103a61aac61987a30506280416d46ab874a0d2420b88a3114a222c47d837d2a121e5a294c033036e287c0d68f7b163a0fec1d28a9f26da1864206959b0c6610b43de87550ea20f541ce87a3051e30cc8668349088a57bc20b8a6f19c222a430a851d1a290e9e3888720836f0e940db8033046a3dec50f83a715de320456343a7806608d40db8a1f074e06b41ee86190d5632043b3852918120edc141968f23963fb40c587278eaa18ca294c7670692105c45188a51262311447d80d502f6313c29446ab806608d40db8a1f074e0f7430c8bc30ece1e9c2b28a85074205ec06980df176a46bc31980d50e222b6c3a885e324e61aaa1d3c617074e2fcc5e141b7874a00cc30c8f6f143e103442d8a6f00663dec3938767046a2b1c0f78985036e0fec0d6861726da18642e3862f0aae2b5c6308ae305ce24f442a8935241a1e5c6278217055e2c1408095ef25320ce414790cd12c205ec4474961a6da1864acd91af0c6610f4a5b93d8927b185c88e913f188a08343e3817b01a61bc4a69959a90b7287c0198f7b0e4e1d9c4c281b726da18642e385451d723dbc56b834315c61c4479d8b050cae216c6274727836e185c0198235143e186420683490e4e29bc49880df126a24f40f78eeb28ca5adc3788f6f184e1d9c29c873b26be1e5a49ecf6f174524ae500965712b91c9e0db8349006606b430b823526da287c30c85c70a8a3ae47b79267174627cc388876703de3cec60c85c10cae05ec0e987268caf0fec2ab959b235e195c2218adb296e27f20dbc617006608d47bd8a1f0c32171c20684171146447489f81b714de24c436c8ac715c607bc3b382e7041608343e3817b01a612f437891af063a55fc79583b72c9106de451911d07f6185c019823526da287c30c85c70aae3ae47b7892b03de06dc105817b235e493cb5189fd0cad24ae45288fb11462e8c3b38c4f188a53945eb4849818e47d2393d4f5188a0d5442a89352242477a1ffc5c511f6468c9c883ff281d14a69278c8688c338947038ebc886f41bcacb96a887a71e3c9d743a783de185c2089117114622942c18593223a23ec42487988743582406e8f128067287c1d08033086e0e9439383a71f265ecc50d43a7943e00cc1d08437074a1c9c11c83a70f025ecc5768c8d2fce60041e980df2e920f743ae8f511e5232521d3ca1f074200cc2068437074a1c9c2e38b1d194629bc230817f074e07d430a875d11724b1c2948d6519c11c9eb8e8b92886f))) (q (ReplayFast.packedGroup 6 0xf7c5a18aa9151a4b421efc03313110996019840d049e03cc5a68ab1068e31448a88b5c830700cc206824f03060994305891b1202447426083df01e611bc3f884071646225c59044c184ca246c480911d0c16060c019840d049e0f7c91380f316a223cc59943df956a1fc41ef4265830600cc5c88b2f0fe2101a0c1c033081a093c07981830c16246c480911d04ca5f0c55a426580661034127915101e611bcc0a82650e8607b478f820d02823bf2237cb51112e2d820c1c40d049e2d3455883471df903ce23781831122182c99980f324ee2c8a079c46f1122060c30593330066103451e85ed03da17f40fd80f3266e2d6435587c31236240c47d8901118e44740c1860b2666262c4c785bd0f020bdc105820d074a05ec70880d327221e6c607875d0ec22d5ca60857b0a22127c2e4842d16aa130485e896881e71034019846f1122060c3059333147a17f40f685ed080a06d448d890120c223fc466898d1322093c554977f2b5a104c5ac81010a3213ec477870f244a1f7c27a96f516ae03cc27584450e2523be3558182912311bc0c180332dae2d72237c46f1236240c47d85bd05ce060c3c083fb0d5652fc1d2870f301e1e62355c033081a1f74402446f80661034237824903063164597446f80662d6a0c1c46f080e1aac3f88033081a084c1248b611722060c0358ab48d5711bc355891b12024474305840703de1c3c1738a688d5711bc4488407806610341098249020a2e3c5c9891b244e519c203878d16be1e7cbe3446f8d5623bc50b846f13fd1c4e929805a88df246c480911d0c161fc45b0917d02f6508406981f5135a26c438781b5121622ac48188bd11f616f4019840d0e2637bc1ee8621147a17f40fe81fb143a0464607933701aa2e1c288846f260a52bc3a1816488df18844d689b1036a2d041dd8191051e23b40288b77189e1af4229875d08de10b46f84a1d935a26c4019840d049e3b642098a1b888a13aa50bc6ab158227fe3f88b3291df1aac448c0330fe22e42380c0f12e411aae2b386aa877f00cc1df46ab8066287c5b08b9328c62e422b3c0332e0914ceb3d88a0874f1f148558e9287070e9c7984379850e38f210fc5b70eca159a05ec5170179078e923879880671ff401981e320d2103402d8a7115ee0e9410f87812f7e0f8cb6b871317ea326c45085d70fca57fc77f8382843f1fdc019877903c641a402d83a51a0604143b383790d56087a1bcc03303c641a43b396db193a016c1bc877f0f4630b41a48c4f20fe336210fc7670c2e00cc0f1906900b607bc1d28cdb259630b41a48cd91142228c4529087223a44fc47d9465041a1f1c90680d501a61bc4624861b1432087a1bcc03303c641a43b396db193a185c0f783a508c617043cc948d06f224d437890a1223a519410680d501a62fe21bcc7670c2e0e943cc948d126a1bc488e92d1041a31ac06996fc83c714cc44883a500661e049ba8af700b654cc11f85510ffa173c2c686470bd617b438097bb17d24b0caed913b0b820f741f0894b035a2f445de888d014e0f540f1835506f11c062e7823f187514ce3fe80330e0214cc3bc88ef046a3c9a299c76b0a6523be0198a170c22494ca3d88e50bc2252c90588ee91231ff44488033074a27fc3c093750b1a037c02d96d70ef2287411a8a1b2e0e326a50ec3a50f024dd402d97bb17d24b0c89d85c1129a253c5e8884f1156081c66c817b06924b2c5ce4a1b80660e943c093752336016a4ffc89113fe1ff41d280330ef2286c0c4876b1d8a3c9c0e98fec9437286c019858d01be28745de97bb150a2fa250ec0330ef208d479385338ece14ca50dca1b0c22494ca3d969911ca178406f894b01aa482c50e8bdc943700cc8cd8a178fee2faa4ffc8910066016cb4c80df0fee0352448c3a50066186c448878126ea016c2a285cf0c8e1ff411a97bb17d21e8489d89451296253c8aa88fb11561f843cb96090e3a1ad446e8bae912300cc38088910c22494ca3d88e50bc2252c90587fd0b9e4a2c477c7f717e122462e78f310fee08d45f54701874a00cc02d85b70c2206243b58891281a0d543fe81930ef23f7a314d5cb0a5306a42028412836f50d41eb40338ffa00cc4ff8619035a572c3808629211206dc2e385511e621d242a585390fee2bb458590510a522c3ca368b1d03ea0e9430a8227093e1eb4a968a7712aa0edc6b888ee93ff18a401990890e0206dc2a887f715662bb4bd98b1c8c530e944ff8033020a42240db85510c5127fe01989ff0b8e3cc47a949ff806642242a88033211206dc3fb854b0bb22ab24fec04923991c963518724895f140c25749af923e46da4b2c0e91e7125860958e78927b0f3c6ea405f805e017a498c14f25451ca647a872892570aa4ab8491f88522c22201c7bb0805243e0168bfc8f2305343c848d9880a236245bc02f142d22d62e58eb889070124241450f8a1e26ba0ddc5c1037522a62f397b4896f101c25b41179a8a045a447c2a9116916a62d4891e90b70ed4574480184ba5f52390c61711e51c0639083a50e011c8601996ae8e0300cc8a881b70e422b1438087f716391c860199151036e422408286298ece152c3fb8abf10022b1a1efcab3020a2a8a13ed42b2c0604dc6c442278c32171c191831b018a47d20dbc03321121d243a587430b8e3cc40db812f0a520bdc1138f231e42) (q (ReplayFast.packedGroup 6 0x6a48d080dd040e05140a4817b00e601f428692eb0142077425880dd068607fc20287b52f920024019937504c633cc66b830d061e494416f86f10b1a0f6c45495c718ba0d6c78b44b183fe10143da97c9151e00240d486350aae296c44889770c421d744e3826306aa0dda050c4171146447406e820702f6229c41a81a9006614cc05085cb26ea335a04fc3a51e3210143c081a90c6a00cc90984b1187a288c51093751932155c2e58f4304ca30141db828325965b8c8e5839b1906027c3c4878f0b824b0c64f96870c42296c828918d296e19cc17586e50ddd0996019937519322bac1a4841711462294453911d11f620d44c38c83249e322ca3281ed045e04040958264896310140d481ff151e002425883b7050623bc8e597df06b2217427ec04b0ed912c6206867f00235fbc0808a8f1e3200cc00884b1082e16149628af7069230a2258c0332dbe228c45284fd227e23ec259913b272216dc61f4011835246840ff8405096219bcbef97c9002217ac31944b18b965fbc08f8101151e00240ff8f19080a18d40198f33196627ec25885eb07aa0d5427e84170b0a1e842c78ad324161d9c4a5888d11f65b941bb458f8f4200cc1a48c23183a482c96189450afe3a422c2cde7163113f601989fb1146229c88e913f106a13f42c2920b1631161601989fb241630bc67c89c119d913f64fd85e10f4208346b08b188963002487586590cc2199c25844799b9604c47404407811611e427e8a1f0ba60bdc2c2891b120623ec48090610b7a06a4203858f076e0a0c2028f19073616743bf83a524a61e6c57b86b51be64dea2c7cad7253648922c2c91b121620e44558901223a182c0d48d3b068e4b4497485190a42105c0f683dd073e08bc080812b0a66174466a44fd88f2022c50f80330b0a13f2050c1a910d6419c03980a10eae05122c2c0dd025e00cc54e8a9b05ee0e94b4c8d010b96101c3108df30b0a393470a83b704c630c22c2c6351b8212dc8358f6888f3022c2c288cf0fe2233c2c78f191236240c47d890120c2447430585bd10662b8c577917d02f63c6420281a90c6a0e949298af70aae172c3108575231a296c3ae87710f321e5c3bf86b50b6211e49818ad688f326146278b050e1e389423c4833919e163c202891b120241840d4863512be0edc14191cb2fbe5a3c4c1839b004607ec0ba859d0efe1e3c4b681f5168e0354479883314b6373c81a496d9236240c47d890120c216f41d292530f3232743ae883292bf481c48d890b11562404830911d0c1630249298cd903ea45f4a108c2d027a2d1c0bd85cb0c4215d406a8b4f085a493c6138c4b1831233e50f84068b1f246c4809061081a2a3cbf792270012163c5608495141e23bc9298cb314d5163ebf78101244e2a3c78c891b120623ec47f88cd0b7a233c58e898516222e048ef8af70b1e3ccc61a80d4919f489cbf78101151e0024202891b120623ec480913f20c223fc4669207119e0edcbef88ef02f632cc63288f3a4a60062477c405076e5f7c3d1859d151e00240ff81a925d6079c04f8c46919f16f46198c272cee477c28c927e913317444b6891b1202418488e860b0352494c57b862119224634af7889891232a3c00497ef0b961884659918c9067463c2bc80d50fbf10b467b4585943e1612389c711244516160458585006631bc0198f191636101465081f5153a2a6ca3d8d011e86172c203862114b646343b887131dba1df61db8f448e27101c0198ca103ea51ec68085cb0c4246343b8875d074a228c452911d11f651943cb80d5249e337c2e086bd0f3230c43bf83b72cc116165d68033244e161458d467f958212522c2d7ef02022a3c004803318de2a6c67d8ac11a0a185c8ec87671a023ccc65980d51d4a127c45188cf2d9e3b749658cde8a6703744af820689f71a8c13f8e0b0e4513d617b82f905f63b4c9df8e0289d71e4c7e444c181ba19fa25bc0fb0c3e53ca237c77d0645101e019840d10090efe0e9947c84cb2bac64992511915060e30f918f24025d0c3c48f6c81e7185c90c408b80661034079818304ca09241df87810b0a2cbc59085bd0c16246c2e9933311fe24044818b1f164623348aa906111f60fec14186ab074a494c9c8879b00b61d7435a808b02020474595840723160f7c593871d0a2a279a203cb29269a238459343df8a921c343a6408ba9520d04593871d0e761f840458b2a877f103401982650492060c07983bf00d62c8459985d3163e1e3425b8183081a00cc132824900d6489c59943bf806610341328249030601ac5974265830603cc019840d077e04641ef8265080e182c2e99333166e28f420296591e5a4c12203c265030604641df803316ba07d43d6952d07c2255444a83c305be1014b2c92bd16790f7e1df818323ba03cc0198b4d14ce2d0a1dfc3bf030603cc019840d07be174c51e85ff03fa519c8ee8f0f16810f7e206905b17210efe07983bf16a109968ee818381e6060c13283df0c16246c480911d080e4ccc5a18aa911e62c8a203c18307be246c47f826501e6101c5518aa70fca5bbc2e9871d02025bc455244079236242c4558407068e3362203c91b11fe03cc2068b212f7e1f94b77823b0e3a0404b78849487bf099401980f3169a2ac459780dd068e07bc1f1883325d2175c2994265806603cc20682650c16246c9998901223a) (ReplayFast.packedGroup 6 0x5094912817f03361bea008c3491df5003e018808b0022246c48588ab120241840078033081a4894929804d26464fb41f1817b042257540d28c9c8423004402693ed02f648941f1891b121622ac9918cd91202418492983a50062240c47d808b081a233c3f88a2914b232742e983490b9647c452d849515de1d743b8870f0f2e313c71286b525121e72026c0111236242c4558cd91202418492983a5120623ec89f911d11fe4554305800f011600cc206804d2a5a564c8be817b04221fc44eb8beb0b9606948f88a5b17461d743b885d30692313c3cb8e25092a2b1c5eb86b51f5d084650f8bf0809b004448d922507ba24048309253074a00c448188fb223a23fc8aa85bd001e022c5de85cb04221fc45e1878127221e6c3ae86b524c647c4026817b031649743f0871d04362e5c1db948f1bf9086e0078031137226ec008891b121622ac66c922507ba174c1a48ba5157652c44ec4211874a00c400885bd001e2f04961923127862f0a0d1c2e70e1e158c05e4031806200449f6817b20d207bc007808b006610340d181a50f723b220d2c3b70b962e3490e41a38ace1fc4045803100224fb40bd92eb1236240488e860b03de0834069890b1156336491283e320d210345d4849524ce174cb818c2d15ae27d406a86210a921c344b288b513e63cda0a2c3b707f633a2082c2e7017a388471e8773246503663ae80bc8063159c3f88011123648941ee83a50ace240c47d85bd001e022c019840d00620edc3d196110506472c3bf83590f321e6c3ae86b5017a4dec41482db008237cc125939c8063159c008891b121622ac66c922507ba24048309253074a240c47d911d0b7a003c045840d00624e443ae875f017a499c24a85d3136e26cc5ce8ab70b963d2c8f8926302f6063410394b101c611842218b9a817b2f6482740318ace004448d890120c2494c007840d17d62e8c31085d302621252008c0bd0022022c1d280d907c607bc3c0803317ea1044b0386b91e6a175c3d587a91142228c2c181a3034a05ec3ae87e52bfe4474493869b041a19e401880b923e241a45408a83262503661f197bf03de00cc5498a9720d21cac2a68f3519fe160c0bd875d0b9603648c78cec817b00440078033020a022c019800f074a00443c0937517ce172c05e89cf1396103414183b71e9605140528ce6828b092c78640bd8066003c5cf83ad00221e04045937517ce1aac05e8105adae2efa05ec6210b962e7c0988bb11be60d0c1318f4c8143374c7dd8e851fd63f9415d80831fd21d2c7f34011919e1fc405088cf0022022c0198b1b017a00cc0f796bd014a0edc14182db0d9a337c2e082d315362a7435a840d0b9618845c494d5074a062c78596a5124d02f60198b1b006602f4b5e803305da30c41d681ef081a188408281312d4a1cac2c1892682631c3c76f809e820b00cc3108c310d7a0aec1578cdf014e440caf782751b6d02f6206806b006607bcb5e803318620eb420b88a511f6228c88e8a9d1536172c31080bd0f2e1d74931918d009a05ec0c581d303a2081ca588fbf01a655f205ec621006630c454d86bd19be5df488195ef01aa09d430a9703041a31bc069945a802300440078033081a04bc125808b0142287c0828033081a5a946828ca120d234042e5803320d2340431083a503de445c20896db0b06164445088a3114a1d74843911d117a498c8c6821b28ca10b40bd80d5040e462c09a813108e2337a050c033001e287c5f74011801e00cc206812f0496022c0508011244e00cc1d280bd069230c41db8f0c817b0e940f7841711464474a3280d5035a00cc8348d010c42572c54e8a9b1b0a265c7a08c6f19f602f466f40118066003c206812f04960044050d22717de041468240118fe22fba007c08b080e004400780a11236240c47d85bd0d5608443c081a9080a3c641db828323960e6c0c883a526ea16740ba939115ee1d740a242118b7a182c99980a1001e1aac48d890311f61e0410884051e320eb44b79391130e1d7444c8ae6801f481c48d890b11561aac050890311f623fc466860b266616f40d48211080a0edc14191cb073606443c4878f001e008c0ba902f2596040409583a52fbe0a0c99985bd0f021e6c9c884170d6a0d1c9bd826513f227dc61b8c392c9e3fac3b084a084cb09a43b142118f0227844ef83a526ea4e44601875d0b963d0c0a2c6212319028620081ff0d561ed4be480a1175a246c48188fb0b7a1e041d293910eba4dd44488af68143051456080a11236242c455926719b105165478009080206a48d081ff028a0edcbef828311de472c0e8817505a6012c42e41458f02481c54780092fde246c48188fb0b7a48d44f883a526ea4e44615875d0b9632cc79985790fbe307a04fc70f20910046203808b074a027c17b8f19080a1f74019840d242600441db8283100a028410881911b823932050c405076e472c14181a9151e23bc1ac87b5001213f467540118f02484c78c8405035200cc0088a21180a288c9ba82651e863262008c781013e3c64202803303fe2a3cbf7801102021ed4be480a115a6308c9ba83472c1230a44538f33106a494460e40a18f6a2a3c0048f19035200cc1a18417114a23ec0509375130e2bdc5808f4b0c4257bc67540a18686105c45388351146222c43e911d03fe10143da97c92fde047c0808a8f0012)))) (q (q (ReplayFast.packedGroup 6 0x2f6a0c8cbbf17da1d9c5c540c98b9606b4319918d0f121d541cb401187ea06d40c883b5103e51ac11997df0bda04ac6fe8011001201d406485b303363414617878107524dd20cdd3f32ee232820c8c3f517222d745c787a103ea03cc4a2889322aa4d7438e8191076659e20c8c0f3128a45549ae871d129623ec3b387810c2e07d43d09663167a4b0c1ca89870afa1ad45b9904b0e2612945c1412187ea0ecc7074105880a06a48b28628806700c40198bef020a2fb2019c031006644545c88105171d00ce0078cc916d6332c0078bcb2a5632f48ca81011e322be40ff8a471482290c52283bd0ece17ec8ec913b07ce330c4a2894d113a3ccc7a588cd109e20dc65a8c4701be519428996f5004e051c0f881f300b22022018c031100618bc0078033164a2edc5e68bcf0b9e06b407985fb129a0f7447492531792155c30c81210c8e572c3a4854b1ef63cc429c82272d06085474c818b076e5a3a090c00f179a2edc079894d11d2494c5e48619179e25148aa935d0e3a1d9c42781ad0b9e18bc11f92c1150a2af40bd80d301be46bc3bb8bc70f121d5431293931eda0e74b5c83272e1100ce00781b5080a00cc5258a49199a2db44618781046a0e7c8b2852926ea572c6624033880a003c30b96ad0066173c11a92df2e6607348b28647025607b43a4854b00121d0c7a983a714ae57dc3bc900511861f246bf8d8320260e7c4a288f1096a29bcb8c858c80671014788800f16a62aac00780f3129a23a49298b690b8e18642ab884f03ea264c4ca81b50c5e4b04a32817b16ca46bc3bb85e30c4a1e243aa907726360482018c0311de600cc5988b33020b1e043d083fb05ce0f441ad83bd001e17ec3b383e72276226c4a2887722aa1f8438e82e12c863eb414194cb0ac500ce120847480630fec0078031164a2f345e789bd0f421e043b3913b128a25344a5915511d2223447d87e124a61c745e48f4b2c860a0c1488b990752261c3cb8bc50a961164844817b03a636d4a84837c80630fec007919b0e9e4654a958b6d16de2aac0808b670f421e043b3913b128a252c466915511f61f8438e964305062ce4232921f130e1e5c2bf8b630d6a5bd43898b648023172cad880c8801f003c0188d31020a00cc00781b9081a00c41098249033e07bc00883af00d6445c1f18c6f03be2c6a06bce4d01ab3eec1828f5881171e3c1454031811600c40078641001e06e4045891b121622ac4818901111644743058011075e50940c292250bb205fc06a962319b206740d0805b07ba3994a1e820703e61d8415d802903220c141ba825706ae222440689d301ae26d20c8c23b03c2035e141819a8117287c04580d7001e00cc0d140d7842206442068011001e06e40198405147a01342f681ed0bfe07f406b83470686070cbd982ed1e1e2c6a0e1cc051e1e2baa0c8c011001e00cc63797b31879035e00781b928f6016c0bf85c5075e00cc20b83a30322078c45188a50eba4474a1e94c10fb6082c2e4870d0e921854667846d1f8d022e91383bd0116004400783af037200cc206817f07f640b45d889cf13962fbc3c08a0900b625dc06b834706862b0c5cf82830336212c4ab925d040e1f84071871d17b60cec1ef82f31c5d066e2e2888d234650f40e181bf0d6a066c03982d704c237cc1ba859d11b5035e3c08033139a27240088bb1001e05fc2e283af082e0e8c83681e31142228c452819d03421d843b49155223a50f492e82070fc2037401480e301ae1c7434d8ac317b64c4c95c871f17c1004600881058fe2233a008c1051236242c4558901223a23fc466860b0066003c0dc840d0022092446783af284a34c4912817f0c82035466c859107ba399410381ed0bbe01cc069813d209e2aecac18161023a2eea0d1cbef2f662efa082c8cf0e1e00cc00781b9081a004412483af04362fbc4e587812f6622cc9ba8bbf07ba016ca5e81a312ee51e48fd82c10209086e467870f001e00cc8a1969b1b2e3284069948881b30f7406c4191801e17142c9906c81ab246c480911d0c16471c007401180621034019800f037228f40fd81fd080a40b400897b31442288c06a81190436004406a800f081a00cc0dc902d2f6605fc5118a21147a07ec2fe81ed080a233c1d78c050776064414795ed181e322c30a820b258e212c88e943d11460aec20b40d5801e06e42068033147a07b481697b328f6016c0bf85ed080a06d42e283af049e5dfc57595ad19266004bf3810127221d7421f8c83117201ec22985d51d5606fa008c40d0066003c0dc8a3d03f607f420288cf0fe22a6c54e80110232035410dd305295e59643a1874102ca0c44b6a40d5801e0ebc46787f1081a00cc0dc902d0022046410d841702fe2a7454d8a3d03f617f40f68405077630c40c8828f2bda303c06a861504164b1c42582bb2879004600781b9081a00cc51e81ed119e1fc4a3d805b02fe2a7454d85fd0bda101438781b5075e093c58d841300220a0c13382650c2a33bc222981684cb003c1d78033258e22e40398cdf0d9a0b5a008c40d07760044618421b914a468c451911d0066003c1d78ca102fe48bc0df82070c2a01cc069919f19dd08460078033143e022cbd985d91a09022e2068033001e06e40458c9f1a0a450c8168bec81171764007404d835e07ec8d940319236240488e860b001e0ebc0dc8033081a) (q (ReplayFast.packedGroup 6 0x3cec65681910eba1d7c8d7817b036e0b640698207109623ec4c38f6f182906de25581b707a600920c8c00f149607bc5388afb28f6331452488b50a8a1c4479d8cad0b9e3cc430c87811ede064460a884b11f6261a0c8c00f1496292445a85451e7632b42e78f310c32195c7b7817b182a081c0c880d3143232fa05dc00f017607dcafb913b128a253442781ef001e2c5c9c48c7883ef003c7bd820303ee2b92101c61903de003c018876703e244ec639894d0a96213c844946518ea07bc00787810ece078c0f8941b03a6493c63940bb801e15dc05d82032bee44ec4a688e924a629c457b420383de003c7bd85fb0ece0f7489d8945210e45549ae871d1a5a590c0808283159607ce5fb921e817707bc00780bb03e657dc89d894d109e519458b858c83e707bc0f982030a964224108c5570b9e18bc0d692990c32078c0e986330cde1162101c00f194a1d9c886946483e718640f781f183c6170446a40bb825e185c0d685cf001e15dc31781ef0c3602ec388854503e257dc3bc913b0ebe2534427820d01a6139c27482e70bea12a43f4831c83e3151400785770e2204bc05d88b503e2462cb518f3a83e322d42e78f31025e02ec30d81ef03c6074c319866f0cad078e30b85fb0ece0f7489d80c9129a05ec8af41df8b82487a0e6c1ef001e2db430b87a10f0217ec3b387c928360f744a2894b16a6421c8aa88fb26ba1c74696964302020a0c23289068237003c5b7800f149e2934666876723b2331c08d839f076e305c0ef8cb90e22151445a81cd1e7631fc65786bd0729077e1cf800f14e22bf48ec8cc70ece173c30b8eeb1d4a330449a85390f2e313c84486b5195e0764a14411b801e33345388afd23b2331c30c85570ece06b42e7862f023631fc2b28a8502f6034c06f8633235e566c65c87510eaa10e43888a191a15046e0078ccd14e22bf48ec8cc70ece06b42e78617149e29340e68a6f1dd63a9466089352c0a14e408d8caf00661b1c21e91bc839b155c0d685cf149e29343178545116a0734b0295270e5a41bc2a385b08237422430c8ccd0ece313c08d41cd949e1c445268545116a3cec65785cf1e6218645388afd199a1d9c660819102373dbc60b4031a7125d12008c0310ffe003c2bb803100221ff45e58ccb03c6077c0f8839f001e332c0e68cb50406185463d81f3197a14f408d87ad0f0248bc423915526921f841ee97fa83e71eb430a862b03e507c60078ccb03be0eac0078ccb0c56073465a8615040631ec3d68211195607c424e849f232232f2108c61503ea05fc007922f258e212c039807f287a4be460942038c6a1ed40ff83fd232a389c1eb811b019d07360788c0f037207320f1c00f002200c43fe8ccb03c6077e0ef8cc283c7004401887fd001e332c5e5857704060e7c108800f199606e4127915118f61eb431581e3196a18540f8849f2efe32f20f1c00f19961e04655817f03c50846007857704060e7c0dc824f22a231ec0fa81b515f205fc3e185c300f606fc963883b102618548aa893f196a1c643d68a471482290c522878126924e443cd87e107ba1d8485e84131d3600fc6d74203875606e41278f0c83e7127c0f8c1f502fe48bc423884b11e2468c2c494cc836f2a1c9bb40dba0de06da018c0110062200c06d8bed26c62fba06dc0db03e24e6458c41f181b64d8c30b8c6f163617141d581f119de4fc467d9809194207d43d380f32862161c4a241f1846e2a7454d87010e2215249c0904481b705fc0ce823b1a0a0eac3c081df00ea036c66e81e319da037c103884b234650f4a0781bf0d6a589461741e3a31610e4388854123061d74273920d01a644c206dc1df0f020eac2e28a97152605fc03d81bf107620f4420881322aa447483d893f24ba081c9c8879b0fc2034c06d80df0ec21da435a86b70e3a33b430f871124e61d3467c850d08a61c7c2ed847083bf1e0450441cd8bfa28f2018c011001e070c0188cc926c6332a0e1c00f179a4d8c5e74031801e15dc0dc803100b657dc0c08a0311d641844098935270900c60d0936307561e040bf85c7036a06e4007959d15f610140e18c7d03ea1eb401883bb050607344258957040e51943f080d3196e1c7438891eb070507362e285c70c3206e400788fb23463e443cc81bf0d6a1d74039807b298632b41ce854b27c500c61d5817f00623eecafd884b19a5070e2028f512b3a18642e393a7036a07fc8ca811f038647d47aa41c38b8e18642a2896280630eac0bf91a31f220ffc0df86b523e600c20d1c78906b644aa0d0c00f199a06763b3817f188a24d441e93848063003c9b18c14802300443ff803080fb18842e581ad1e9625dc1739479209e23041aa820329124124795831b004a034cb4e875d04c24dac0bd8207172a0dea018c03100221ff4007857717962b0463d81f500fa066ea3d8cc280fb2b0431085cb001e290c5238f430aea10b48f887710eba3c6457c8a5b080a155c63d81f5035218d43878e250efa304c03e8cab209657bc7a08cbd146e32d203ec4630b82371c627807d0d7a1d3449d850d20f611da0c8d07d189d00ce29a872d2c8900c600887fd001e1ffc5b54011801e00442bb8031169a216c5d840318022003ca094011806200cc4028011165e2fb45f78bbf03ea17ec07983dd129a0ed442788e924a601d40c8921d019208f430f8ac328ca) (ReplayFast.packedGroup 6 0x422453e85450e924becace81f381f6545a06cc619001e2db430b8239155603749688897040e07b45a9817b235e4f7c3bb407d802201f406c81f3172106ae07490b1034e06ac5bc41f3801e332c3ff800f199607bc00882f71a0a185c3b381f303ee2c6c10a80750ef2062470b925319de23ac47288511296083c3e380d30de20c2caef92f31c3908562e58d050ece003c665801105ee0854677926b2c36337c4a588fb043508560078ccb0b9634143b386171536004417b977d0c3e22d466f8215043624d488e820f02f618cc2ba899b1cbe1984bc28c3104c61af47b1421b989e5c3c61842158a921d9c06997212e5601cc61882630752313c35e8935127644fc43987c706120afa0fbc7670c2e2a7454d800f199607bc06e92d128f62a14425885100ea328447d894f2c361f1c67786f1039a337c6278c3107725dca0f9cd050ece185c54e8a9b001e332c0f7801105ee08f4a3d8b1b00ea03749688a851096214465088fb129e586c3e38cef0de2187c45a81cd19be313c61883b907d203240f2c1d11b65073645a8f3e81b3200c0078b6f0ffa003c0f78a7115fa51ec663861901ba173c5278a4d0c5e0bdc66686170ece1c84428894f0f921f1cb0d879f0de232e425b88b50a8a49cc72a8f3b1982145c657407d802201f40078ccb17de2e4488a8ca101b201d40c491b50ffe341206cc01100fa2e440078ccb17de2a7454d85cb013308cc0d491c080fb200c0078b6f001e2f3c007919b18fe07d411a8a4f149a4b7c65c8e17020a331a008c01100fa026406c800f0aee4d8c0ef40d998de5b245fd4099839a004403e809901b2200c0f9817f033e07bc1d58d9728321e04b33895b03ca034c64f875d107620f41ee908722aa44749a3820b24ba040430a87e119161c7438c93a3260a3c520f9c17f033e1e044ad83e9107620f48439155223a4d1c92e82e702021e920e6c0112d9201f206cc01100fa0264401817f033e07bc1d5819d1b2e256c06c8d0501a620f41ee911d1116082c30a8cef0e320c8c130837506fa0d543ae93a32c8242ca06cc5c51dd10266008807d0132073400781f3199205fc00783ab2832599c0f280d918f507960cf81ef1b723ba42eb92a8839b06e40e6895300b50736b6487fd017705fc0cf81b903de003c5258a49075650643c094cd228a31f441e875d223a35241058615196d026603e800f1996003c0ce87fd199901f604c80bb002201f46378b4d0f02073461e9629035a25544ab906111f6494c03a85cb03ca2b7cb668a5118a6261c0f041e583de58a44aa911d0f024ecca32892518c64f1462d41cd87d20ed4a9481cc83bf1ffc11d41cd876a07bc56f947b00ea1ffc11d87672276078c4a6861f109e519462d40a183ee079203ec0990022073404c80bb002201f405083b501421ffc10a87810b96080c11e96cd2e1e48740bd81df271240ec4998cdd130e30ba0efcc9f180a077c64142038f0207bc10d83e5124a15cc2fd810104062c644fd93b3268633e210dcaeb193e185c3d087670f92078c4a6861f109e5194645421599421ffc682876701e625344278d0503de15940bd921d047a2c6ca328cef0c3e08461f780c881432e445ae87ad03de0f94b148955112a0f0c16f83c10bf62e3c88e81f703ca080c1b18615040e2d2c5bd407d8132004405d80a10ffe0fa41da807d03de0b9cb1394bf07a203247b7835502f606340e896b901a6081c425888d03c630bc1d48fbb06ea0ab46e941f7883210ea0f4c5cb03d101f654d8a9d03ee0fa41da807c83ef0ed41f48d050ece185c0f782e72ee652fc1e880c906aa3dbc0bd8c31075253d20f4c72723190796786841b1fc5028604c80bb00222e443ff81ef171e185c2fd876707ba44ec4a2894d05ce455442794bf07a24d74105835b0e3a05ecb218acd0506487c59e40998176003c00881ef0336004405d800f19961e042bb8b6b1486079404c8c7b2d4a4e2459a85731266160c10196d90c2a1ad465a977d1956261c4148c12813308440078b6b1e96290c0358a4701321ed4310870f013e1c1c0f481d3031a43440a28c1304ea0ea4050814f064507a63108213034a04c20f2c011001e332c2bb8211001e2be43c081ef03ca31ec9c489252766211c0808cbd28ca4d0c65a41e58426092c0078af90c42172c3da8d3903ca07dc65a41e5801e15dc387821304963c8c3da87070c42027c2e58f4b035a572c57c85570f86291c5218f41195607a414a81a5076e43440f28efd1eb63c744238cbd0d02421c4668517217228d20f4ccab1a72304c6e38a5e83cb172c0078a4714863c340f281e9075205ec8688c13040e024c0698d55004908460078cc903e7003c66587a103de17ec3b3878107ba5a9489d894505ce421c8aa87e10e3a34b419d8101050607cc60940bb8ffa02ea101d62912ae23ec4aa911d03de4b9c92c917d06c648320fbd26103e3155c42441cda0d201d20dbd24f0c4a195a05dc011100602ea0c8c189043d046e0f8821115e102ee0078577023607bc0e680bb0f0229c457d819118fa4e2449293b3108e040465f9465268632da0c8c00f03de29c457d947b198a18643c08a4914963d2c0c88cb71dd6519465f884b0a7223ec8448f6f0e76305469689870252048c65695ef0049064600781ef28f633147a586190f02292452581ad0b9e1c442a28f31116a))) (q (q (ReplayFast.packedGroup 6 0x541c2bd4123a5e6187c106820b01a605ecaef95a90af625f4a774105b0125ef459740e180fa00c45c781f3128a45549ae871d01b20264c048b2f03de1e8430b862b00224ae45c1854901c20e7c1d992c3167a15f413188f109e23d82070c0d9013200c4c048b2f00fa2e3c0f9894d109e07bc30b801105ee083410580d301aa4b54a8b96630e8a25f204cc0d90ffe00c400882f7020a026407d84c11c05026608280e101b200c403e8099163217ec1ee84208133041407080d9006201f400882f70132216c5f681ef28f601d41da81ad0406187c0fb83e9152a2a640918c2f011646b49bd87890d9210da091c263068a3b3a04cc011020a038403e863d0c2e004406c803100fa02640c8807481330ed406e85cb117648740bd8475076a17ec3b383dd0a7e5f7c04c8bbe820b00c40f189fb002201f406c80e1020a07bc260820d10a2253c0918b1903e71d9c89d4123806227ec0f7820d109623ec03e884727120364008863d19da327ca3d8eeb0f0201d467c85cb0aae06b41778f4b076a0fa454a8a990e7607cc2f485ed2bba33744c38c2f05065bc40918129004a4754135876c83e70ed417b821e83c7004403e803101b2038408281ef03e62c64a3d83b500ea187c0f141f38022036406e81f32d3201d20f9c01100fa00c406c80e1020a0bdc30f81f3076a080c1f4821f819207440fb821f2aee30ba10fc26307520d14b1b41f78b964bcc97d8a7283e7004431e807c828b1e3c3e0410584662b0c5f680dd0c2e1e843b780750b9604145ed86f32e6a131c36c8aff085a21c4286851d0a262f4c5f08455237a1b3424986b5173e01cc13183a9068a0afa082c233158603741198bed0c2e17ec3b3969907ba44ec5428075129a2efc30f884f041a081c0f6817b03d218cc3de83d481c30514018810516f6036403e8011171e2ac43d0945f129a232c0708b8311d225148aa80dd26ba494c38e807528be253442786f30c2a131cb9a8207085a2bfc0bd850d0c1a4f6c2e485e90ae9041601880d900fa00440828ab10c7a07263ff8b8e820b00c40828b2e83370fb48a6410580622ac40828b8f028b1ffc06c410580fa004406e803101b21d9c89d894d11d2494c03a8767227625344278945119a185c4d089a5041a081ca1681ed0bbe05ec5ae924f16e607248ca8b8302025b3a06cc03100fa00440078b6b01b232d40cd8105179607bc00781f31992291c521878128f65c0c6618847109618849c4888d11f631ec7a587b507f6051460982630752261c65595ef1e5e433401282f107b60d541bb83750eba05ec8f84105801e32d40718231001e07dc0828cc283e7003c3d0945f129a213c78c97bd1795066e0088031001e036465a80e305ee03ec0cd824b1c05066e00880d90062003c0cd8cc3001e32d407196988337066c018800f16d6036400882f70b9637cc0f982f701f6003c65a80e31c2a098c60983b71c9a0d841b6836f1c8e37e4874822683e7003c0188b6b01b2066c3da863503fe389c1fe8a8f036f033c1eb419b80220bdc06c80fb0062003c57c8cb501c601f466487a10de6517c72c894d0e92232c72a80e10a3a32f48258caa81b300c400781b7179607cc0358031001e06dc5e581ef033600c4007801100fa2dac0db8bcb03e62be406c8781043e31ec9d98925278a32f210fc7b50b96003c57c80dd05ee380c69c84b683e706dc018824b001e2f2c0f780d914862dac03e801105ee51ec66185cb1be65df465585c103e631ecb6c86b50d7a304c05283b705b907ce3da88b50b96155c0078623148e290c38681f30b521c1cac590491e8e1dc417982158ce6389435283de83e71c34a8b41b78062003c5b58011036e3c640078cc303e62be406e81f783121844007925311d621448a8820f03ea31ea0f9c00f198608c46cc8af8836f00c40078b6b036e04160078a47148604120dbc0110062003c5b580d9001e08c457c80dd05ee172c6f986350c46414c3868cab042a06dc9399796836f39543a4951681b32014018c80300fa004406c87fd0061046e7b283611fb900c60db8a71001e046c01895f70ef2089a018c2f7023603ec10d81b70c32345c0f980311c2a191472a800f04c618f465b8c151dd6147465f8a631959046e0f7800f023657dc3bc8dcd05ee003c06e8e5d1b8253b476281f7031233120fbd10d0e41046e2a281b70b9e3cc430d82f70c5e345c45a8031023612dc07a80c52e2656dc26f8f46823703740078d1b1c2a395408d81f704c630520fbc1f7197e145c65686cd0872497a0fbd273094e1d1439f816312ba0c9c283411b83de18ac30b87a10e42211c42888f1129e0a9a018c1ef001e2bec018811b15c906de0f7800f132a264c5b687810ece185c3d0941b22762d4c4a6884f11d2494c5b485c704165cd40bd81b716c9036603e801101b21ff40fb421b801e087a0fbc1f7001e57dc3bc821b1e4d089e17b800f01f6397410fc0dd01c62bca10dc00f046a2f348ec8bc883ef07dc0f9c2f71a2e42242e78f7b1e621d240f941f7801e08d411f8abd01ba1ff40fb42159be6370425b87b10f6a1f3c1af83f883ef003c30c8bcd0c2e1e842fd8767150a1f241ee8bb7129a213c103820d02f607b40f48633235e1d4c1ea40d9801e2c943fe800f05ee2db430b87a10bf61d9c3e483dd129a213c474925316d218642e380d9292a) (ReplayFast.packedGroup 6 0x1e84246935c8a7b07bc0cf85b9252206048bb4533801e2f22294c00f15c9141e0078bc489fb003c57844fbacae472a278c1ef176d0ad66d28f03056a3b3a263cafd0943128455e43e596be0f9459841b3a92a06ca260d6e9232a1c7497740d987c6036225ac7fd0fee1292258c73f0a0512a631b8010894b18dc01c44a187ca2b92246d1330c1e5012245c4630d9d10f60cf85bf26710eb61d6843c88f30e246d144778446092223ac5130a3e32f2238c00f159510f68038ddb08d63ff221dc43b087909d6020827488b30bec72a4445801e290a0d7c1af2f01110e214842b18d110f674081351f8d005600a9400887705040998e8888670f241a04377818a47da1a1cd4f1ace0c1468e430d9bf2394c2b08e5c85db0ddc6e58e39027e3f1a14dc29b05da3de215ec3431f923eec15e8dca84ff0c347a68dcb056a3f2209cc27f0272372a217c2c5091a0104b10442384963c8a1bdc2491e450dd6b24804f2fc20dea005c00b002a03d20edc37503b5108636984fa88373a3417e8e7c88330564a3f4417a03e3b8a209c67712561b5c9b04411818a0c449fc44078d0212e437c413982723f1a1a3c3471df90ffe0ac8f2287b70bdc07a43d78bda282a14dc2ed05363d321eac05706f90f4e2f590be878717b49e743c1835208ba115c24f04550a061408d72875b0eb47ff846d1bb10eb623384691bb90d861b08f5706c63a7a1b0c36106da3ad21d1c25f20690a6e14d8dca83b711e471c413982723a020e5c1db039616c21bbc3a306ed08fe12c823e874f4cc411743a3828604f472a427f84fe376c09d8d9a868f0d1c7354395808234321c1c7c30ded0df6014808486f7512435d83ba86ef36440a08dda86eb0dd46c881331b350dd609b813d1bd50dbe3698aa0849b050c78f4225844a09321abcd811af21584692435590ea5e221a4d0ad1dc50d1e09b8da686870d0c6ee82b71fd10d0e15d82b91ba50c3e183900c80c7019401e815b00c50c361868db705763d8a186c2af055a3772176cf3d055a0a5c6df42d98d361a8c7c542d383b23c8a15fc86504a10a9e231844a83ef11ac0fb428b88c611a474a900084ff050c09b8e8884d71a8c548957484cb057479142639246078a084c05502720422000c69d0d7e244c48a90b5116209fc0008432843f119c10f843284c30bdcb274241826654e211fc6971c49072603081c8846b1b5ca11978a844f0a5c18386831ab6247449090b510c6556c000863a843f3fc4ab44215858a3a3a107c1d9049d080e33e869d0846244c48a90b510c209fc000901c83ef00bc33d82ff290a55a2031c063016211fc2458da283e700f40ad8d6a83d71a7435f88f92f15078e09b834e8393055405841c38d224ec20d0c0a928ba1b34a56419b996a330c2178caa829742d485341238cf655a207cc2f701f1041601e966481c343fc30040d987c22aea05dc0dd01c62c2a04ccd57178d0116308814b11d62394428894b041e1784a02403185ee41243ed86eb1e8d004604c8011017600c401c87fd0ffe011206ac18f2e7259d2050c1cf1e4501160dc817d11ae0bdc0078a47075601143ea968b0e1a1d148cb8cb51cc65154071967f1c2a39341b483bb1c8e5b541ac94ae808b064c310817d1456235c17b8105232e01142a48b792e7205c405092f3294258fa050c62105ee562c7a380a120921bac3ed40a18aae15a43b987710f9e389c254821481330044018803902fe0364758817f0372016c0508ec301aa0c1c18482fd0c463a7c04c971a81b30bdc3108eb101b20bdc18383091d3e37e49798d9f1be1035617b8ec3060e0c2417e8e9f2e363a9c0238d9f018a4124af940bb806205fc01c81b900221ff407080bb0326035403a40bb802200c40dc817f00721ff407082f70c4202ec46b9379020a1f443ea968b28aa59fc091824703233bf470183051da5048e1f586210372066c0ff841d07aa530c2ce859f20824d62082c2f714fe545cb1f87b50dd502ee310817f05ee3ac405d80d99d861f546f8965525e637e41828e9e81770bdc183830905fa3a7c05d8df881ab3ac406a80a11d85035617b830706120bf474f971b01775ebc75340a18faa1dac7624099a8e63a9a01cc1050132004401880bb0072036468283ab01420f7406a8efd032201140918e0301c633b20c8ca99037205f40bf82f7031e044c0ba8bed1e12599c6cb836906123b4cb458f228247011401f972081ab0eac17b841d046e2fb46cb80d301aa5a2c71a40d9833a00c201cc105006205fc01c4099820a00c40bf8011017606e417b809901b2037401c88d726f2380c20e83ab1c9900e601c8e96820b004401880bb1009038617b800f15f2093c06e8e9701c2380a05dc803037202ec0c9817f001e24a205dc803034204140e19363017504160bf81b905ee567408288d726f2567417b8d170b8e18640bf81b9001e4d8c57d85c50756037470a8207109623ec9c8875d06d2530c723410585ee345c2e386190c5e46bc74f87770ea653cc6fc83051d61038646b937881b34d8c58c4099833a3412018c09901b200c411e894880fb3804137804b03d500c6070809901b200c403e8b5d27322cbc1f285fb0391038606c87ff013203641f489ef01b20264c04803100fa004417b8b8f165e185c0f981ef129a213c474925300ea04145bd861f01c24bcc09183b311ea)) (q (ReplayFast.packedGroup 6 0x14a20ddc60b1ab1061e2b48c7e82933e0cb0b403383ea036c305800f029206fc0dd803312e2246c5a38901030e28c2019c1bb037e036c31a804d029207e401982331236240c47d8901223a16f40fa860b0fe22d1c0078a6f22fa05ec96591f1045a3032119c1f5001e2d1c52e40338292036c0078635009a06fc0dd81f915e625d42ab85bd0ba20ef40d4929928c62bec88187f100662bf457a965112063d0c47d92cb23e22b2c116c75d25b907e62e885d90a82187c21c918b0bb61394b8981f9096d06fe0a481f501b6182c00781bf04b209744b88a2d0a425b845a3954d120228c42bb911d0e220834069831c84530e7c9208c4a837f07d4026860b0376155c2e581bf1236240488e8229015a49b49cd87430a0210ec1064229801e036c0df860b1236240488e88970aee240c45e88fb11fe224c02681bb0b9607d4114852122fa2d1c106817b01a64524310870f23e215d43ae842d225a08b493997ab2dc63032116c75d0e1e05ec2de822d0f5a4e441b19033078908b660b8cc1138a5b8a114c00f0c16036c2fd81bf1236240488e890311f623fc8aa8893009a06ec2e585bd03ea06a4657946322fa1eb43c09105168e32b40bd87e107ba3294310918d14b61c743ae877127221e541cf83a906c61ad40a28c0b078a4deca5b867305be17a20dfc04d0376172c2de8149077a036c305800f09fa246ca31890112062bec88e88fb0c421fc48be8afd02f61e04882918d14b6261c1ee875d0ee22b2c3ca83b723960a0c35a83a31c7a0bac4be41bb8292246c480906103ea494c76441b3a76a51820c9c54f135d061e88e89e9249d061649c832282933c640264121afc242cc02594f081b7013411983f122ca06a406d95cb0415036e11981a907e208b4a4a83b52fbe174a026c1210c6e013400780db049e182c2049151029205fc42186411202240c88e88fb117a468c0c293850376016a0a4c00f16a6518c3f88b6c8243036c31b804d049e003c0909151229206d40bf860b108619044818ae511f6468c1d58185270a399402d875d00f618846398405087d048606d800f16de18dc026923516da246c480906124a62da4310911d155626544c9824f0c1606d48a88b5303ea441c2db8b47041a0f742bb8b6501a608a40d9870f0bfa286a06dc7f90ffe0fd40a48193024205fc4218901223a01340df8a6504760b9c1e88add0f7a17ac6a289032346503c2fd81ff11fe45540da919506b2174c06d81871865036e6a282e70766022cb0880db0e163caa0c3cadd0f3e0fd46a285fb27d61e0403a81870fc106fe4218903234605fc47d88ff119a182c58e9195020215f49f583ab27f64e1403a81bf287a16443ae80730d6a30d48648b0b15aa462c41f8b02830f1c740c341498242210c48191a3009a064c0a4817f0c82503c60383ab0aca06fa0c9d6530241036e6a2807503261de44888a612b76036a172c6d721160b920a4c64115d9048609081ff029224b48ca41498ffe04840ff804d232a04040a48ab5172622fc48d92310ece01d447f89010bc217743cf8c450aae23345a3817b16fe187c927920116ee5b3c5c341498242465408083bd009a084c30592351566269c4d487811236240483086112a562e1428c89e70e3a061c0a4823a830f465409281b507da2b7417396430bd61ef41e8829105060d6438588ed0ac6535c18d41498a32242c41c8901223a23fc466860b001e03749688149160e051c2e085df068a061c1f396cf09f2227440c977a81b709a406d41218ff204845b092350ffe2d7a090c7ff041617140909463172504860fa8b47036a0fc4305946316fa1e0448d861f1202240c88e913f11f645f40bd924f0c2e261c59f83b302420a0c8e5835d0736167487545c5809a518c559420ba77a01d2026c04d015a1ce49cd405182be1242026c04d1086240488e93990c1618dc4b3404d836a4e6431b8a39001e4e645b7860b0c6e2d4c0fa87ad0c36441c1ee8119147a01342f685c50f02246ca3d857711fe24044818b6922aa447447d87e104161c740bd93050a162ce4028898716c5186e007939916a6518c5b64617a4322dd2308c60b0c6e01d4a2586111ab911be851846e8acb01cc03d962d190907b60f68b468a8b18242b244a18b96151206cc0d909410d26150834880c70b1c0314203853a080a308c55f2865176e21585da8bb327ac2ec41f7857607da307c6772ad11836184869e8a6701d4299439585860e52082c14d0209070e26f81c28bf719c448f45e98cbe1c5a2f1c5131d3911866268460832b313475e401d803a065209fc13f14a9142e28589d88bb722d478d45d9916a3d022ebc2a91c9117566c58d8e854b0a5415244f7923e13da2e9c12b00124f1a2e7c7bf24e1171ea2a967f2a2d16de30585b7155517160fa860b1236240451e911d0bfa1f9c10690c316c9170647f890122aa4474bff87e287cb2d7c1f291068b6f16f49f088968b270a4467143c38e2203c42a483c28b1f003c5234589801e2f3a0ddc75d16a62b9425a824f22ca06d41148c910b9206ec63945879c4a1d322c2c5191961160e19b874c8aff003c5e5457d82562c3a2b9d7652bf115a65d68afc8807097c12e84031425026e109809a8acf185c93e8cd0837701ec29081ba8acb4164668454d843615da2a3cb7f2d922f7a2a2c1d12f5514fe0078bcc891b) (ReplayFast.packedGroup 6 0x8f490e41838ff2594c0c9418183762bba056d0e9212a049c0f3404d830606dc02681ef1a7e06fc0568183009a0604105861f0c161e341f986c50fde07041da96ff0191070639e8b58837f06fc0c181b7809a246c480911d07de082c30f8a07036e2d7a0dfc183009a0604105861f246a07bc305891b2462159c47f8901174e310488e8c970e223d2410641b7876a5cb406441838ff2518c026820b0c3e082c30592ad0c82246c5c98901223a0ed48be817b04210136105861f006601345e0891b2ca61d9c91a8901164631140db8bc2809b00cca31820b0c3e182c02685cb12362404481911d11f645f40bd924f231e2f543ae8c4f17420ee41084181841616f40d485cb03025be448188fb03062bb4512977d035732143fc970f1946301c3c089868307060c0c081a9035648d43fc8aee836f05ec1da83f3019106ae105823d0b7a5be4480911d076a5cc20c1c181041606a42e585bd00662aec5e087f92e1e2f0c90f8b968303082c0d485cb0b7a182c0c092ad2df2060c480911d035606ce11e83b513d248720d5c61f163a0fcc1da89e90191060610581a9006606ac562854913a208f445d81808357082c0d485cb0b7a060a0d4c033035206ac0d993fd178106ceb2981ab83522d7c3fc819283531904019946307ca1fe45c94193a46a2d820c1d5ab1db615ca0c0c3b5035a06ac858811102cd051e1848fc6824f005c48240eb80ea00cc0c491b92f7644da06ed2ab19c1027e0c0885510ae44748d181c080f31fe45e1404d806619045984033809a037454780dd0c1603ac04f80330a3218fc47f88cd098200cc06e8079013e1fc405681ff0aae036c31a800f0bba127424f86010c3e48c465b403381b6037431b80eb025e027c3e580790fe200cc0078403009a172c2ab8635197e06ec65896e924da07e4280409f81d604bc06e81ff009a01e42e5809f01b618d40078a4d024e330448d86210f6a389c28c88ff1202127446688c7032632bc0fc8cb901be0714216857502f62c1a075c0dd009a01e42e58557013e036c31b800f0ad21fc458a87cb15f62bd40808cd1246223fc2ee88cd2dd213fc93640dd8066036c007809f143e31fa03cc0790fe2027c06d800f277a331a03cc04d024e01e40758127123623fc46680db001e03749de80191976147c24f84c081bb03ac02680dd024f027c06d800f149a060a075c03301b6003c63e88bf18f1037658a83c4813f03ac04f80dd035201340ff81270c6a1ed4713904b080206da093c7b507b2176206ec04d01d62a3c18e81bf009a027c2e880eb01b6182c00780dd1976006428c973f01be2b04bf788ff1202242c2bb8101119a231c41c844d028e0d140398c110d9a178a06ec1bf2052240406e80eb223a036c0078ac10aee062453240dd8b6a1f7406d800f03064fcc524409f81d601345478127025e03ac0ff80db009a18d4305800f001206cc31f88ff1202233446381a90f6a07b42e586211c4e127456097ef080215dc6f984b702025f2406e8cb30aea10b481281f1013e5b3c65241f18e1a132410e409f8c6a07b4093812f01d6036c00781b303521ed4310804d0b9607c431b855303fe389c24e860b0c7e240c47d8901118e329c65885bb01be027c2618e050eba1e04250879508d6376a0f6c127001e036c075812f0366182c31f804d2fde040447f88cd261608ca0d4c0eb0fba060c2008d44824f03ac0268a8f0351027e310800f024e027c2a641a981d608b43da81ff01b6013431a860b001e06fc7138bad093a2bc457a952111fe23340c9d5052fdd03ae01980db009a18d4305800f142628541d18781032604bca73890101d64ef463c81f918ea147c06f81270eba50fc1d48c011e864b2a075c03301b6003c305819329ce240c47d8901025e1e0450983a3142a01340d4863518e614841de85570b96261c600822901d631d406f81270ee61dc417794b70ce612b40f68e26824f172c8f8926302f610b49bf40eb8b9618842ab81a90c6a22d425395270e1a14bc39984e91c564e1c25b80eb03f60094093809308ba54fc03842298066036c007860b009a064ca73890311f60ef41d1878118e6172c2908901118e04bc2de863718ee08a463a8553038a037c24f8969085a131438e92630de25b4c3a642298066036c007860b009a064c1de8a13074618843c08c7318ee148450a81a91e86172c8c785750eba10b4114943e877b00cc06d800f0c16539c480906124a631e20c9c03301b6003c50983a3009a182c57281bf032628540d4823114264574858839f0b9618843c08c731cfe31dca90851509ee23fc480943f18ea398446688c70eba143c2169262837f06fc1de83c595ee546c8a943bd975a01320c3c6bd2231060e01980db009a18d40078187077a31fc66681ff19a2240488e83c50aae172c918925d03761e7c1fe817b030629ba1e2c0db001e0ef466691d9198d0ef60c380db009a06a431a800f063a172c1d181ff2fde2a3c0808009196648d465f891b0a3223fc480890b119a231c41c83bd195a493c65b80df186a07140a38451085a01cc8698497140215e21dec55711c254c465b849d0c3e5d0c3de86008747036c019800f246a31f218ec0db001e48d49de8cc48467003c65d8019264a32a20c3c03301b601340078187045b013406d800f037e2eb491a8afa837f036c019804d1e32))))) (q (q (q (ReplayFast.packedGroup 6 0xefc1938b071ca6364472c80831bd5058e05b820b0b961ca41f483b5035a27b47a5801d02c617942f585ed0c3e12dc05d95170e92532c39f87451eba140c38d86910af205ec0c68033022e0a3c15283411742040423e416387d20ed400e820b016e172c39481ad2b6203740f68a8913da5f7c0a281950ce64a8c179816281bb172c0ce401d8f86007407540db8e7e049419f40b59f76060c7ac8745055e3fa200ec7c3009a02dc1f480b50766036c00e855503c9036e05a83b307d21f0c00e841f01ab15541d983e92c22472c1fb957713320d6c36486c302a6065200ec0b507661fe400e83e9016e246c480911d23ca05ecb0891cb06b61f0ca6281b4816b007406d80b703c202d497987291c0209bc47a9507238a15ec2e585c9008e187c0dd80d5057a107405b826f008e1ca42e591c51c024bcc1f487c302c206646d38327133e0aec06e40d58c6e091c49b81b6816b007405b81e107d202d406a841d1236240488e979323ca0e040bd949881ab107c05b823d03c20ea47ac8fbb055e0ab414b8fe91ba63e043a286a92f360564aef95c3037502d600e80b703c218dc06a83b5048e0ed41f48b132f263b4c69c838107160abc15692171e42369c05a8bb281ab02dc3fc801d07d218dc20f8247035a27b42e587c3036a0354ba141b5a46a06d206ac17b23ca44744808cd0803b00743e1804c803b036c1f480b7003a0ecc06a81cd03cb1f0c0e0d6110381035600e83b301aa07c20e2c3b32ee5068e9798d9d0d9213b426d81a283330f44a5f8359038903561f480b701aa06620e6c01d07660fa43e180b7035a172c4f681f1039a4bccb0f857918ce07920e6c1f107d200741d981ad13da1f0c045c3b3035a022c2e5970f2fbe02dc0fc951701f607340f441f98b961d2439f87452996140c16e8ce301560744610857883e30fa400e83b3083d03563a2937a803b1fe400e83b5083a2c4c30480b701aa1ca413795070b66011ca6b95f90c3e240489f86d90a8e58c40c9c3091c0503565898ed3060e3c8c06a87452e21060e2f78fba803b07c405b9773047a007497987291c0209bca7791c50b66011cafc95df12021b6415e9653167500760f89773047a0fa4bef87f90f8602dc00e81832a2e3d1c92a950f1c52393c8cb8159018a009402481930346172427686a92b0229820d1c5750af217b4344961883271f0c3a682bd0325060e3e186f10e8a035413f82a502b20194a2a82f30e36060c2e495130881060e348868f151217ac0c1857881ab1f0c0fc401dafbe1f0c2a4861f003a562ca8b896501de38cc86a89ed01aa43acb3684ed06b20a3c5bc40d5afbe43544f6861f0aae5ce40c780d502ea2abc0a28ef0803b5f7c3e1873f1d8e00742cf84ed13da164a00ec6fd0e125f7c0d1866106b627b41c9828f03622de430f94551a3e007419390d5234a467a0d1c61f2fbe532c671878f0345064e6bb871d032507e60fc8d76842306b4bef8e3305e242c20fcc7a10a8907c631b81f1048e5dca0f8c1f107d206b44f680b70b961ca407d87c32a2e532c3b38e6283e30fa4bef87c30c6e5dcc12381ad13da07c40e6c8bb039907c630f83e9035a27b409080b703d322d40f481edaa2e43dc7a341e99176172c0d697df0aae338ca65878f05de05e41cd89db09be347a0e6c1cd2996462a028c051092d0716b2b94d713b9070697984fb1bda15e20dfd2f31bd106ee5d596c9169106deb298aa6836b317c0dd8ae2833b0634b764149a3ae02b2064c54911b902de0ce87ff009a02dc1f797df01925dcc3029479266e0d641ad8009036a389439f81492912239cb5041b5a8f20d6cb218ebb301906ce3ea8a7283475304a6181b1072d05e630f8a72824b047460d41218b9642cca6a964914e503263ff80c90ff61292049c09311a1047e0c5817881931fe40d9811f024202dcbb987f9048e004405b977307d2082c1738283297e590c0648741077d048640181210ff2036c00841218ff200440db8247035a02dc026820b07d2172c7a597df028a0b9ca3c94bf06b656c40f4870b02420c6a08fd195024a047c2fd80b707de06d40a297df034651e41ac82e70e160094a448047063506deb1380b78ffe1fe405b81b3809a00420d5c7f5002106a60198010833b1fe40084181856a06046d082bb1dad02de3ff80b6830f134c56840b78ff2004401987f900721fe407583b50c160fac17383d1297e0ecc1cf89c307021c7419c8101030e02dc0ce8ba1166220fc0bf8bd52c4617243c1419d8e3a10f43c0891b2ed623fc2c888cd22aa1cec3f08c57170902de5f88b930b7e067c9a3817f016d061e0c381938b16246a0c3c18712365dac3b395431205061e5f8819d1665060e01f80d483030ad415782ad1b59052608a94b12bda09b4a1b40dd85423b9203cc5bf033e2114a55404d841606a42e5818101ba01e4019804d17ba07d430587f917e22d1c3c08ac52d9a5c3c5ea8ba10a360ea40c340dd830207d403c804d0c161fe42de92ab19e203740a48b1c81bb01e402687f90302182c9558cf10b7a060c10581b32d9a447406e89012325060e0c080790ff24ab467a418180f200cc5e081ef009a3234105891b27fa240c5af88fb0b960604b6681aa83032d1c5764079a8c60604019923500f10606a31820b0306172c02683b50ff23344480911d246a451c647818102f6) (q (ReplayFast.packedGroup 6 0x38e7658eb706ca3afa06ec70f023d0356071800f01ee03544c983ab0066522c4de40d581ee00cc00780e3137a05dc52480f7277a246c51d8901223a05e43ae80dd01a905e6b9691f081ab003c07180f70c6e293406a891b120623ec2de9391073e0fecbef417781c6003c07b80dd246a293207bc4b501c6111207ac25d04b259f4a2a811e81d70c6c7a3811e81c7097412c80b7023e51547a3865d0cd61ffc38d84df0cde532c741817d02f23862022c1030b02596a011c5eb2941007e004825d27ed004e87496890eb21f6a004c429001208640098009085610a432d801f275609dc3a48176803f004c00f80e313d603dc00480450c4218c45d485fb1dee1f3c02280e30c42109c0098023161a37c2071c0e301d6003c52540eb801e060c07180f50b1e16f4719819d01d628cc4978a1483070024b3780e3100a03d671980e3008a0024215842926da14e4844969102560912075c18301d603d4071858f008a22ec0d184d9088604040078033087a26fa07ac0450c3e0024213904681c703d400e80b7023e19a432d871b2a1e12d454c8a6d0de6038c72c40f5816e011400484270026007c30f80eb01ea14c4258896a81d7011400484270856187c0cc4045830606ac004842b008a03ac0c5800f149628fc51987650c0e577451740eb8b1e011605b811f035603ac54c824300ea19b432d87750026008c0cb827724a606244728ea1008a252c18587c68357003c0c187ff0b1e4ef451f4183801214e40c141a3801e26520cec00f12e9066629784e4832b29fc18f811e831b3c341b28f268317002429781838e76140a0bbc1ed023d058e18a93008293073c7918eef09ea3bf20a2c3212a02047a098c3fb028a475208fc11f001e15dc0d5811f0072003c3fc8576823f003c00e857681f70bf47d38fad0f263e7a06ec7f104be0964b5183f92875036e0078cb481ab29345218a1300664ab44de40bb80de11e205ac00f13c502b612e943481170f2c84e407d8f1e198432f804d035a172c2ab808b1c1a01f4148839b073202b494c86a50b620b5422f80b5078e36c205ac6650cc6172c310855728aa3d1c0e18a730aea1f4c0c591d0815b1e3c0d6829107320e6c6a380ad03c21b0c16a40ad9a3e562c6a883c721e101f614883b7076a022c70685cb0c4201f405680b5017634246a981d7091215d205dc6610cc619940458e0d076a0edc03e80ad0caa01340f08d1f1aa243c40628f4b07f61184a589446816b383431080b503c2347c0e181b2816b1884684870d1cc102b6ac5849480fb0edc0458e0d0f1e01340d685cb0c42155c94c86a50b621ab422f807d015a545c0f0890d01620f7c73040ad809a022c1db85570b9606b494c86a50f1e16c422f80ad0f9e01f4026808b0aae172c0d686a50f1e16c422f86ad0cca198c31080c716e200940c5857509aa1d3203ec04d01160edc2ab85cb035a4a64352878f0b62117c05686650cc618843e9807d0386031c90d857480fb013404583b70aae172c0d692990d4a1e3c2d8845f015a1f4c70686210e1a01f47308a0c815b383432a862123e229cc0c581d7245624340f0870d0cca198ca8b8b7903d9022e3c786650cc6198432a81ad0b9618842ab870f011641248f88a730fb6062cb4485f125664a64357845f24560e64bd483b72d1a0c8a045c70f016e1e3c33286610caa0134310808b0b4e02b41db8375064602d41c080d5017655ac05b862f0c6a172c33286630cc2197c02686212a3a04c4874905124d203c412540d5816a0e041bf83410cca198432a8e24816b0c8c1db85630be606b43c78291073a047c33280c50cc600942d386610caa0cac7128293012a169c3328663004a0a4c73081d9096634a46a08d431a56089c69740ad8f1e06b40568291073102b614880b50e1e1e3c33286630cc2197c0d685cb07360354361951d115a0f1c87480ad03ce056490e40d58f1e022c2d3964a8177389435940b5811618842d3866128b60484361823f273d022e38780b70b96155c0d682ef0f1e013431092990d4a1abc2d886ad08be1d343e787fd01160e6c1cc80b505b602942a980bb063e0f1c8748405034902ee33286632f52132c0bb8e26816b155c2e581ad0d5e1e3c1cc839b0242158c191807d078e03c40a4408b8b9606b42ab86a50f1e16c4356870f0f9e1d3422f80b70cca198c330804d0c420edc1ba85630646031403e8025030e062c2ba407d8b96155c0d682ef019e1e3c3328663253216c4300905108be033490d404d8b96188483594d528b6063431081ad0b9603741db91f1076a535483587d52a2e125200ec7ff009a1ffc05b808b003a0ecc03e83e9038203aa045c01d01d6022c06a81c5003b0074045807d016e08ec05a80bb01b6380413794ef238a011c20e8a7f02c20c9c4cf85d506123c8a06dc01d016a01f405d80b704761074ba540b5803a01f405b80bb016a38048e282bc816b007403e80bb016e08ec1d480b480fb022c03e855501d501f6045801d01d602dc11d83b5047a01f41f497df035a3d2ca8c821101b637d2045c01d016e077c3ff80330c6e022c12383e9003a00cc20f83b301763bf41a28ac5248a2aca05dc03317424ff459f408b803a02dc0ef87ff07d20ed40d689ed0416172c0dc801d016e058c20f808b25e6068c0df961f02f252fc633857901f602ecb91817b03a2) (ReplayFast.packedGroup 6 0x1b3485942898aae357c221844f09410a06192819483e3155c02d934f0bea179c1fe40ad9cce016a04ac2c50619016e0f88289015a010402d831504c20f0c202831b05ba344c1b88d2080b7156c2ab9449051202b40208557012a59c4055835700b502560f880ad008209642ae8195050202541488024850302dc2d08597015a4f5c2488d3502be4e82056c0ad0b2e168424b868d09260a240f8855b0aae169413b8323133a419c3bd855706ae0a0424a40ad8b2e168424984970e8e165c2d0849706020a240f88195015a15742ad835f093902b62ad868d0d8202b2256c6cd06450c6e2028d2706e2361a16ec6f10612101469183711ad907c616e85a10b2e07c405b882306361a3424b80a9106107c602385a10b2e07c424b86cd2ed907c62d0859727ae12440ad804704b217e42ae81f10b42165c248854b049634d2250cd1d05f6359a24ecd251b020dac6b742dd8a8217d42d085e70b2e138c272849309220c3c16e449580ea003c5b4445d94c205d456444599f4a11647e3412988ba04a4282448986321802025c04b04e511f6371869304d111be26c883088c31d1c122445f943e0042228c0cf0dc203aa20ec02f083911360a7901a847f515411f425f84be1d540c4423585fa08d20f5c2a303d50916a8b824486f30a0c1bc8e3d03ca090c075444580920f6a221cd5f1ace0bf46bd443f808e10fa220c195076603aa1bcc6610caa0de221fc04105d910eeab7891285f342cc41182f909cd10de196874c885b353c6bd83071acd086610c842d1bca0504734442d82765e3a215cbff1e0239bc09b8daa824f41cc09384ae8853099c12244279bbe372c1838db6883f06ec70f41f98d2607e210fc02f043d102e02b88671dc5101668c8d631ae90f0e1658e08851b00cc57c4285865e059a11cc05d14f502ce23180b2846f163457b851f0a2633ca00cc00f0032330a105c20b067d08667808e05026639ba0d1c1a32dcd082e1c2833c83fb153c94b41cf8dd2091a068c00f18f5005e00b83c311b1005e00b870d01a2399caef40d19cce152400b870d0c46008c047c3b50fb5005e04780170a9204641468259065203440e78333043206642f685fd050a0bbc20f84e281a303a40fe94f8811f152412c8119051a023c00d81fd03e1023e00b872f011e046412384050671023e2a48119051a09640ff840101a2086200bc11904b21524146820b011e08dc00b408f8a92059c074808e802f152412c8119051a082c00b840b01d208e4047440b8a92046400b8167047308e4402428d808e01040b2420b883e09cc0fcc68d0e99023e0d78e1a802f152408c840b002e1ce43a689ab0619005e07780e909c2134439f82590d261bf40d1841f039e046421381f90fd604642a482590416005c0478071272e386a0fcc1190a92096431a82c302d2088c3f5820b0c020a342ad81f8884f4c3c10c440b823215240b28041061e1ce4205874d0586107e349827304d9082e31a903104b20094105804f09c9087e33d821e883b19ec23585d688132a2413442f785ee38c2201c2f71c25047e17b85c6815b02b408f40c98192047a0f6c2f703d90ff64a8811e87f351e408f421d843a047a0c2c185023d061e0c3811e816f02dc08f43f788de047a1fac2f727510f0e1e1811e838f0bdc0e343f385ee37ea005c2f700150dde17b837687e30bdca5343ef85ee56120d0c2f703410fb617b8e0c87d70bdc9bc40bd817a047a1f4c713023d0f9e5d4811e87cb0bdc9a543df85ee36521ecc737023d0f2e17b8e4e878f0bdc71b43c59c42047a1dfc2f712790ef617b8c5487730bdca7e43b585ee367a1d9c2f727f10e9e17b879087470bdc6e0439985ee5f4a1c9c2f712610dd617b967e86b30bdc39841e583ca047a1aac2f711e90c8e17b91c486430bdc92a431f85ee3b3218ec2f72a0d0c6e17b90c086330bdc375431785ee58ea18ac2f728a10c4e17b964c8623142c08f41bf837e047a187c2f72af50c3617b958686170bdc95142f985ee53ba17ac2f728a50bbe17b909285d70bdc848418b8316047a174c705023d0b9e381811e85bb0c5c08f426784ce047a13bc2f704ed0b56188811e856b0c4c08f42a585d6047a148c2e9023d09c617b827084e70bdc139426f8dfe047a136c711023d09a617b871a81fb0bdc07e424785ee0bd2122c323023d090e134811e847f0c6408f40e781ce047a076c0ed023d08f638c811e81e303c408f423b87f6045c1fd965c8467357c6b382f91a9d00c601880c501d503ee11993e701f63fac3c9900c84674f9c2758fba845b42d41aa4229abc60c341848ec3200215848094227a0123d841838fc682633c8c76983071df900260048130815b0024056421d80125ea210cc009074d08460048436841700245bc41f98012338a0f8c009188d07a600493c883cf002452941e580121c2a0f0c0090c71077e00494ae839f002499841cd801220020e2c0090b51045e004811683830024a8e41bf801257b20ddc00921a906de00490cc8227002408941b580121b2a0d9c00915b106ae00491fe834700243c5419d801246620ccc0091281062e0048714831300243394025801200920c1c01d002100e63ff87f9003a00e20becf63061e3f220bcc2e7023d05de0078bc681ef05049e040e1918a0382071c0e301ee3f6c1b58ff481ef038c1b883631fc1))) (q (ReplayFast.packedGroup 6 0x220c40c880b006e039c1218047002e40340d78ddf03be02241d583e483bf118c235844b200106be20c8f22806f3f2c0498295002e04bc7b280eb048a03141ec900d0cfa1224877803b005a00dc8008ddf1d86056c05280a903be053420c90ab035e42241bd448987b240340758245018a3f2c00b83f301fa048c6ef82d700923a34194841ba00210560fb901087b303ac1228f651f960a5400b812f0d921b349d890010d0e00ec87783f31bbe048c746874b201211a40fec3512a960bfa091cfcb052a005c09783d906a6220c43181231eca091412894dd2002377c487900d0d9a3a52091c3d91f9604bc14a83531106206420a8039002e51cc72c812302a6055c6ef900906e24034236808907aa0eac7c682c11fd5048e7e5812f052a0d4c441891701da005c0fe83f72002106c3a5874302aa40348088ddf08d6048a20dce59201205ac25d82cf194a119c8064415895e06521f2cfeb0582094c7c643d9802e0f640ca80eb008e0f921eccfcb052a005c097832f20220c9c7c684171bbe0fcc0a98155048a0b3c1424017825e12d42a49009002e3d941ec8ddf005a105420d837b03723f2c07582ad07361d0424484af829e3c8a244d0111d1a0154279810b8102205440d90b5104a23dc4429567021619341a88f8d07c6108e1928ffa8837005c1224415802e091410980171eca0f646ef8549201212cc09780eb082a053c746839b0e824044279810b105a237c0198524873700b4804900d0e9a11b433e85d7073510562a492ba87b3005c10fc3ff0489005e00b84b51f96087c1bd414b9f1a052c77143d785420ed210fc1b90a924024097821f07b20a540528ddf06e24034236808910362214007835286e30a5416282f9898e3e3210fc1b90a9212cc0978e6706e20be480095df1bbe0a54513821e86f700e41bd428d80720a343fb8422877b0a7c71643b985063e321dac3271f190e6e1948f8c85eb03ec17a8ec28347130c80940ff80720bd40d1823f0dc61f543a4868f04d20d0c68f80f50736047c1da80ff0bd612d4a33880481ff1b8c347839901fe364c0ce43b58ae215bc257439b85ea068c11f87d50e7e1a3c25a839b10090976125819083470bd43ea81a31aa208cc1da8adb04b90ed63ea868f0cce1b7c37e83bd0ade1dd212ec0d500721f540d182f50d1e09a4268823309c235440c487530c020ee40638751096a20148c384152ee9068e12e86e3034612d40c1c18310090dfe20d8e8086d7011c185421f9a0e399c7ff9445201a011c36a82951f92087c803836b031a053c0ac8e8b075a377401788b72a6a0bfa1b5d4451a0e40347e482fd08223e9a10fcd07288a40347e482fd1f4e1044683815d1e41063602386d5052a399c68383b5288a09640a480c51e423c74791837f1e3e25e425c8025043e0f0cbd2818d02ea3c2210fcf1f025e05a46d3832f064e0dac10f8ee686ff3c74790812f02a2056c24a8da706520dac77040e181d6091441884b5007203141f583db2f222984024837f01c2008c91b83d706be04c412783c1065e4dcc402435f849604c2070c245018a10b4ac583eb2f2220c425a803909ae00c41af85ff079a03821afc4d7018a12241af8958898f015c13d421d807a030410e4275859609d2262c59d27c50c4e26a8049062503fe123966b05d603fa1f8c2cb07e1122617584888217042c002810c89873f3c1848e5c89831dc43b9818887df03ac0ca83ef061a1a5c07d44b79cae38fc7e444b194ea3bf20c9cf2303263bf2257c0c523b5038617580e105ed0a16142874c84c3010413044a98e86019a250c32702c9127636b81ea8853074c86e4371814a38221b5c02f08d65aaa1b2c0b9020d0d8e0198b6a83eb07d427840e381c60d9418483631ce90d961b585ae81db03b4214436386ca0dc41b18fb886cb3acc1b28eac86d70dac72583631ca10dae1b8836b1c89126606580c10289125e1da8194844b055c11241a38d1e43c439f81a2892b3c747928da71e423bf40fb8e6a88eb1dcc3b8807d03110e760dd839c88e7003c60943699b6e37441b48de280274124009409384b20974075401dada21802004c47315ee12a457c8afd12e20a34125860b157a4aac572801d29ce16f42e5890311f606b491a8afb0c421ed4026807d12ee07843ae877327220e7c1d48acb012606dc00441e183c21f6a239c4a9277a2be200ec01d051b11cc57e87f70519007655e801d09524ff457c44738fba06a2212c0411911101602383f481b303646a684c680e356f403886a72f090ff63da831887d311d406d412b8e7604ac284439b84ba0bcc0d1436187de0fc46c8435f8f7620121abc24b064700cc609431baf321484a214303a46a3052180c3612d2d0b767e28dcb1f920c0c7bc42898dd21b74075401d801e2aac144801d15610a26007880315550876030802483e307c400e821c83e307c410ec00f12e507c6401897e80eb01d463c40ad8cee1a7411a405b815a155c02d869925fd02b602d80ad03e2013c23941f180b6399c02d86990aae4d3c12c855b1c4a0fa2056c2dd015a087421281f0843b0b742d182890bee179c3ed80ad016e155c02d934f04b217d42ae85a5090a13a410e8065073612d41f487ed10090a2616e855700b64d3c2d085a30b2e134c24c830105de0a2416185590c9e1aca180c05b0aae09b49a742dd80b6) (q (ReplayFast.packedGroup 6 0x403401e801705a64e3c23181ed040501be168803f85a6041200fc025005a377c7f580611eca046c1b680d51d8600fc0ba801f043a0512016cfcb004a03ac1da806f004a09147b282ad2012050c0168017081611a480080af80920c2a037c0eb1eca0ab48048143004a0c9c0a540259eca3a341228fcb01d600946ef802d055a01bc80484f30102078c441887f10c623dc324954081033f2c8048e8d026e031438e8d7b1afa02040918feb015e3e342058aa108da11a4368900d2002091c14584dd099e10ca057cfcb20123a3427981370e3a005c05792b5106102beac48ace81034024279813700aa042a037ce8d1f9600946ef81371eca0ab40168055048a01bc0dc8081102e2184086805280df3a347e580251bbe09140758017015e01ba091c017037a0fac761410d9f963a340128ddf048a005c07580af862640040fb874b201901be00b80b71e4612d41274053921e09448068483200100967b28fcb004a01947c6829700a6556c434886100de091401e80eb018a005c4fe900103da0942012c06f048a00f407580c51d1a3f2c0498f65002e00943a5900d055e1a6c09180af13fa40041d182511e4604340e88ec282470abc33e801708c61504242956906ee0afc800410d9af635f442f90b52abe3e341b680ed80c63faa037c24501d63f2c746871d002e402409d84f301da4ad401c806e81db03140d7406f801e2bd2036c127159d01a618682d480bb1a2412f403786f60d3a015c2a100ae1ac200bcfcb00ba377c00b900100d24024234802f006e00ac097806d1d1a05940378ddf00aa40048048469005e403424d874d05760bfc19983290e7220547fd8fa91832209405f81fd07c6041a037c0550e824044279821f05fe205440e881b104a23dc46f8885021a0424326852706a202fc6d4840f08463ea2036c06900ba00dc257815480d3005c800805d1bbe1d2c80687431f9640440fb8e8d02ae3c8a00bc1b1201a03b4024805d1bbe00dc12d802b1f960aec0df801704861d3401c833506660ca439c838907023fec0cc83d12bea558a00bc05d1bbe06c48068fcb057603b401b8017025e01a4037806d1d1a098c2a790a31eca00b41e5812284c7377c6be8262837f01746ef81b101da00dc0158017025e35f47f581bf00de01b4121826384c63d941cd80ea84c7428c9a784c521a5090e13280ec837f012412d90b301d6031401281bb08ba1b9cbbc89e5007211920d8c0ed095e005c07680490d1635ec6be8037048611ec243802b04c611e43a086a904b606fc00d81b121ea0e440f3833f01fa0a920dfc1bf004a03141f74263851e00da10fc2b7055a3fac7b283c705aa21e47d440ed80ba00dc076815589420652076c0170a9e428c122405d80ba057c791405d80ba1d341ff93d70489017601b832907fe065201bcf8d006e377c1ff80171f1a00dc6ef805d200253dc8068fcb05461a74015812f048a0bbc48480ec80bb3e3410f900d006e377c7e5805d1d1a05340a98155050a065202ec2a30cf61a7401b8ddf025e01743288e4310da21bc206882b11f21afc233900902b6057c72c806b06c9087e7c680371bbe005c097821f1eca3f2c0758245052e0fcc8798250843f3e3401b93d71bbd039e85b834f000a5a544414037806e0a847e540378056005c09780e7006e118c10f90012146090c806846d201209941224243802e428c74a8244843f04bc20e8469201a1d2c80440e780ae00bc01690011eca0bbc13d8fca806f04bc01b96ab201900de0978fcb0816039a015c017052a3f2c0158f65048a00dc80686c90d9a1d2c9d8900920021a1c01d821f1bbe11a4791814f1d1a0bfc40a8817216a22c421a855f04860b247c68ee301cd090e7f595c1210a046a10fc02b043d00de015824507fe00da0efc2c71f1900de35a80371d1a00ac12280eb018a3f2c00b8ddf05ae077c194901103ee4004120c04901f9077e01b8e8d00563d940168fcb052a048e131931c806f00ac2578244805704bc01b81231bbe00ac80681df05820dec7c6402b8246377c01581951cb23f2c14a8017025e1b3416290a31f1a40043a5900902ca11a419783d52022148c40a41df8246377c01581951f96005c35a82db064e3a340b2854f214612a420d4123805606547e5812f05860b3c7c6900d001e390c746832f02aa1d3201bc02b1cb23f2c01b8ddf05860b3c7c6900d048203b674681531e4500de12180ed005639647e58295002e04bc01b8353110620640918feb03be0dc480641df83be0eac0444123852a0b34160900d1f1a077c1ea40378056396412180ed002e04bc1d28feb059a0b048068f8d03be2d12015cfcb025e00ac01b83ff1bbe048c1d28fea82470a5416682c1201a3e3434e80572a6d00ae01583ff1bbd00ae17c900d025e00ac800841d07ca3e32015c3d905f2005c09790a308c6153c3a6802b02463a32015d00d1f960a547218f8d05820ca40fe802b05e90f9617c900d1f960f940a88e8d0e8610521f2c02f05f2403423583d91f960a54097874d03fa0cd474643d985f23f2c097837b1f1a0b047f5840f1e463fec0ae83330e990dee806841d1cce400217ccfcb052a005c09786cd061e0b1474a8ddf1f1a400402b802f0e821d2c80890091dc611a443340e78e82404201bc0371f960a5409780e7059e0b1417c8dde81cf3f2c097829506a6) (ReplayFast.packedGroup 6 0x2e649fe84728217067c28c94971891042601c800f02121ff460a41098f8604243ee84a4821300e400787f7182d041e7e38dcb08d23f12082c46b1cad03fe6ec84bf1b2103b601e8041048900a601c802881b317b40ff8398817300e41248190810300e43dd87b51009007e00f838d070a020205bc24505ee03aa058c03907d2147c2c24085801e00e404283090e963f24122854f21463f14652846b1b96057c0c94085848a12cc25e808529720152042c4bf06123f12040c0ff159101be1778355063a08a2036c6ed0141015602a900880c70c240004055828e3952029c793007f395c1848fc8805300cc65540278e1a03aa012c00f1801007e1c2838d0601005e0d9819d1009000601c8001002e003c0314001800240443a1801e8017011c005401f896a00048088fcb201204ec74681431bbe3c8c19b8ffb0072005c107824f04963fac2078741201a0ae419180ab0a0204ac18d400b865e03aa000c00100520094804801f00161c7400b874d061e0b141868ddf05de3964ad4813f20010006012801f00161c747c68fcb0002009c01f8ddf082e014c7fd840f1fd60b343a6405380a600a4005801706560dac0ca4053807e377c7c68027004a4024014801f1d1a2a8454586db000602e47d480811cb100fe7c680010052002c020830f0596403402a8fea806f103c1de40279f9600a401290090016005c0a0813b087e39641858e8c80033f2c01290090052007c005801705de400401381410276050c72c8e8d1bbe0d8420295e1061a19d4259846300024032013c00b00520bbc800802520123f2c00f871d0e9a07e418782731bbe009c234840a8053009480480371cb200a40a08fca805300a401f8f8c805300a46ef80b7003e002c00b8fcb069e220c40580b1059611c2014c0371cb20094804801f001600a401f8f8d1f96102c073846308d212cc8519000807f00fc01b8052807f00dc72c80252012007c005871d002e3a3405c84f3026a08e47c6803f1bbe3f2c0f1864b021100fe12c8041058601b201bc0250e3a00dc6ef874d00160b3c01f403780163f2c16a8fa9004a402400f81432a760d3c0018005110621fc40c822d010a3e3423682152019009603783b9004a377c7e58037027a396409b8e8d0016011c00b830b004a377c7e58037026e3a3479180d91f9600946ef82790e3a002c01b813d1cb20b5419d40d9807212d4407406f801e3c8c01c801f002e12d41ab40378072007c00b8471002e00e401b8063851a002201bc74b1f9600dc7f5840f1ff600946ef801f0016005c80682db06623a340fb900105021354ae88fa9017e20c4a9d4053864e065201bc0251bbe3f2c00f800b00a60b341608f8d1dc642d443f803680a7007c00b803908e1009601c800b1f96007c0128fa900c63e3403782cf059640347f58053045a21fc1d2862680a7002c012819500a6005c020830a80df018c7c6805300c23f2c0128fa90db606540058041003e005c0e481f308c6121480690010cf600040f584b30809018e0058259004a0654029821d00823f2c00f80171af635f416183952c42018c2e881a708fe3fac2d88331071e3fec1e895f5081e3002029c025032a3ea40058041003e005c6bd8d7d1d1a02fc22d8f8d05865884217806308c6121480690010cf655a4489887507de55b2012cfcb0016014c16a8e5901da3e3406c82cb00de3a34099802480df005c030806e81db002c16a8e5900823f2c00f8017058658842178463090a4034800867b2ad223e444386f5064e3a3206cc00b00a60b5472c8fcb003e1a8c06c86a11d19036602980b1216a21fc7e58feb003e0cac8578ffa81633f2c351974f1fd5014e005830f201a014c1658feb01621e4c80940b18016010418a405580161e4c18a901280a738240054025803e005c238401f8016007c00b841100a63fac012871d0415014e005801f008e3f2c01282950e3a005c6bd8d7d05720adc14f900d1bbe3e3403483952c420cfc2e881ad09020e442d8401f9f96002c0298ddf00aa3fac15c801e80ab002c0298ddf04ea002c0128e8d1f96396409980531bbe015400b868d201a54e47c6806500df16547914055852a3822029c0251d1a3f2c72c8133032a0a540058055056e0aec15080291fd640347c6868d0d520c9434282711d8600947468e590172002c12c871d016e05e4152818907023fec00b81f11fba095c0b68807104e041c10980d90f6e1e1a012c00b004a377c0298fcb07ae0652029cfcb052a0aec747900c804b002c14a80251f96030412c821d00a600fc8064053802e0a54020966500c202c42e88d7b1afa0ae41518feb1f1a0cc40ec949508f21154aa3403f9d1e002a012c00b1f9606541938f8d0546007e9eb900c80173d94012801f001600fc6ef8061048a0a546bd8d7d03e6403414e82b301da3e3201fc2ad1f95002e00f80251eca005c7e580eb048a3c8c0298f8d0d46002c6ef803d06b22814a6e900109660944309885f08c642d49c7974f03b23faa005c0531f1a3c8c0128499048a03ac00f8f65002e35ec6be803f07d63b0c1b9901306ce3f74005806f04420c841d18959079e4252037c245002e555c01c835f0a5a0c82029c025064e03aa01fc2451f96007c7b28ee321c2014a016c4d500920fd200fc025005a377c00f8245007e077c012802d1bbe007c122806f1eca)))) (q (q (ReplayFast.packedGroup 6 0x14ea0bbc67703d505be2c1841f1c4902b608b800902720bb403894df022e0bb409c80c112860004259801705aa05b40568fc91ef23f1c2098f94815b050c7c49007015a3e920b6cdcb1b7e37740568dc482c3428c038414d9ef239ec5088f7282272214089834f1f99044e43688852aea0d3c7bc40f79b96376c6f08dc501ee364205fcdbf1bc2376c1b78d9a8107059c10c800880ff058413e800880db01b471d405f9f8e376c15b8fe6807700ec05f815902ba017c859811680bf3a3c01dc025017e05640b6814f02ba00ec13f811305361aa40a6800100525604bc2805f055a01fc7b08e7701063d7a02fcdb71bc60da421490828077009405f815902da34440a7814d01d60a6c13f811306521aa41c4800102ba04bc231805f1a1e366c6db8ddb1bc21a0c279838b21ea376425c803b02dd017e3548389004a0ab47b08e771a9e3d9c02f978d1ebd05b605f814f004a05640a680eb053609fc08983290d520e24000815d1ad2359c7e38dcb1d023f3402f978d1f890536376874504fd044e089814d1b960ac47a6414d856e0aac6db41139ba63d641568fba817f009477e80bf0dda1d140d840bf9dfa00940008093038a369c01e814d02b639ac78f81770e9a3c8438e82b9054619dc7868ee106660e04089873b065205b40508eef14f20f4405f810901a214441724177800207146d3815b1e3e00f404980250e823c940e4806902625e4c078832529ee044c78e84b900d605da0e4c0010da6056c78f814d1cd6028477780f121ce53dc43d8f1d1022101a0e2cefd004a0ab415d8ed31d1e3c820bec42702fa11ac7af41bf81d6031407e41bd88d63f120d8d7111da502d63a280b4835f3784801846b201d06b66df8f8708d63e2a0d5c54f0051025e04b8028834f11540144009943e00220b9cfa31f4a11a42338dc51f4e0c3c3a280ea82db154484487fd0fee01ac0b98533091a05b20d2c74d065e065201cc0390449067601c825c833700e40fa4199807211da00cc0390031063601c836281a300e40684177807205da0c5c0390afd036e01c80da82e700e42c4409b8072026a0b6c0390a7d055e01c862c813300e404c4155807206920a5c0390435052601c96a4828f00e412541458072092209fc039196904d601c8cbc825700e466341258072330a08fc03916d5046601c8b6e822300e45a940bb80720eea05bc0391791023601c8bb6810300e45924071921a0b5c01240098072003c0044017807212d408880170e1a201200bc0170063399c1224017802e12d402484d51cce03ac08f803100e202343a6808103fe07ec05b84030cbe5e6c08c816904460a3c1a0408180720202046c03901d6030c0e781ff010101c600b811f0062009473380eb011a02ec19780708177399c08f808d009213dc05d8393026101c62f685ff0092071407580c3039e0ca410081b7035601c448640bb8072399c00b84d5023e00c404685ed0bfe01240e28125004a03ac06185f30bf212d43a6868b017605ccbba81ab079a05a40ea8d4b1b862b24ac090710ea2084205dc74d01d617cc2fc812b040206dc1e681ab060205a403881dd017504ae2f985f9016e08141a0865f2f1a0c02092c0eb018617f42f985f90bda0cb41e4874d016e5dd4102865f06020e1c87a4031823e399c075812500620564194874105ad00c601c8e67023e049425a80170222030c2fe814f025608c42f684d50e9a20143d7803118e21f340d2412b807203ac12481ff039e4c5a092ce670261047e00b80c308890446b398016811b024c26f80f48103092409840179cce00e4092811f01ea1cfc38686fd0d22023425a811128aa005c0408805050e1fac18b41279c82437a08fce67024a0912046c12505de02342698244811b0494177808d0223347c122834309990236088812505de12d408f8039047e032c1e9870d096a20143f5808d04b9044609283d3024e044439f803901ea0f4c3868691096a201400b87eb1c0d049e1778125096a047e040811e824b049425a812704b21a6409581b3033a060a095c735024e0bbc36184d509be1d32093c12509be12d407580c501020c62092c4df024a10b402dc55700b64282092c4df099e13743008e672b15048e7938ed306e63a5a08dc1490262064c0c695d080fb00e403e4117875a043624d8028821300e40078c7681e702ac01440bd87ce0f140bc83fb07f202f41ad83792d3901ae01c806a816b1d241d640538002014c71a408d80720f04115407d8066066a014c00f005218dc00880290fe600a43fb84a5005300e4046860b0052141c03e8c732556287c657407d8072023401485070c16489c65794e7120623ec2de8a2d246a4ff49de8cad16c632a43da862100fa25dc0f0875d27220ea4605941d0349023601c800f1955013601c824e804b003c0124027807240b2012c039021211cc48d8901227e013460a802701e60092013d227004d01363f88027807204242398c17060600e4084847312362404830802724a63042013c03902120c8c5cc84730c16305c9558c010f6a246c48188fb120244743c085bd021a2ce405a8f4b12ee188403e804d024207843ae84c10f320e7c01c87b5021a2ce40d680b507f608ec17985cf022e16ac013811b024a0234149411b807204241918b9903de11cc30580b515965f2c968818b0289043601c81090646) (q (ReplayFast.packedGroup 6 0x19ac32f800103c9001e2d6859f05de0c3c248400180620004003804909be070c348844f0aae172441883df01fa030c005802b0b4e115c23d8087063e18642b5856d02de511453083812f2100ae0188001000e137c41881c3089e17244bd803a80171d240004007800e000405a80290a9e002a003c001000e002e3a28116800f000423780308003001c000803100ae021404a8039001600a2000c001005600c426a8830800f00c402b8085012a00040158009000e00b426a831306fe04dc01a4085806200ac418803100021354015800909661d2c018800705b9015e000802b001200c4075831300ae1d2c00340578062000401580eb062603140058029007220c41f584d71d62038402b959b2806013409840578d123d341b390851f6d002e01880010056150441840018056002400080310272030402b83b30616110421380490016050c7e28fcd116e0c9c457829b1bee3de202bc08508c600c40158009027203040008fc71bb6089c1a282fd07d63e94760832f20160c9c7c480571dc621b4437881b11f237fc3078fe7078e401a042c0310056002409c80c1005202141d98226810b00ac0428009006204e406081430766109a042c009027200c4057810681030634040403780023f1c11382fd28e63e92015c037002e00c401d945d005500de0338031006e02143a686cd00750216018808501d600dc194829b01165174012408b818a0902042c03700ce00c4733811728ba0c32033c5490a9e00de018802b0092428c0df402b805200c401d8295000200dc2a48117020e1d04183808500020c1c0148295025e019c234802f2016089c1e382c51fce3e2420b83af0055019e14a812f20063d7c1628f87001e105a01bc029006200ec14a812f0002019c3a58741020e0c1c17e8173011602b47fe90031ebe1b4c1e382c51fca3e1c01b8aa11fee0cac74340ad806211a4a39822681170c1c14a80859b6e0b1405f814f1b4d019e018811702a205743a18494806300c403380010226022c056802901ce577c042874b020a394a073c0ad0052022c03380010226015408384690612394a056c067048a022c07b84ad022d022e018808b0a9e022c033824505de00c40b286cd0349022e0338245002e428a033c067047e022c07f959501fe00a40338745096e00e4056846b01cd03fe04580f78a9e00c2073cd9105f63712056ce5305f63e8a045c74500ce08fc733811680070a0c00140878bd61b7c0d98408809f03d42668071009e06da033c74500621d2408b8165002e0c9c067403f8c460ff43ed40318012076c0438195064e02b4000806705da1d2c01882a9007d021e004874905d9019e17681130e92000201ac001084e0bf4ae88dc4800f04bc08b883108de15040008029060e0bf4003817c800b04bc418400380ce00c4001854f0a9200ec16b90a302ba00d2001c071096a00c40338003000a13542a080358052369c790846b1e390016033800900060d1c01880470e9200043a195d107ea00d4231808b1dc23c840738f24800700c4033800309aa150401480050073372c0de8fc8800b019c018800309aa15040148005000f001c2088dc4800f10447d3846b1f450016018806709aa150401481ad0e8606bc16c84b30e92000416f82fd046a05b407386811ffd000e018804700ce1d2400087432ba200d4231808b00063de47c78f8b1ee6053436982d90c1e19dc12a82fd089a244c48c88f91d4621d447b881b110e55e41708723069a001c00287ad07c2194c6ff878517e9000e0018fc91f9a19dc4474003801204dc01c86d7000500e600481371f4e3eac73e83f501cd000e02b82fd01ee403c7458ee308420b8c116834910d2000c40a8877010e0b840dc83e100723fe207bc2fd02ed022e6e58dbf1bba371433b82fd093900d601490a30aa606b40d784ef0da60b641358dcb1b8a1c9444f82fd2f1500c6033874900021d0c1228031006a0024056808b01ee3f247e684b501cf1b4c33b805701ce094a07bc057027a380c72b8e5b0c8a19dc3698ee301cf108443487dd11fa0e0c0c1408b9bba378433b869d01ce013c04583f708c610ecab4408b8da61a7433b84b301161be2073c69d011603da01ac12f0a92153c8518029035a06bc0878dcb1b22376407f803501cd043e02b95551f9210747e2403180ce1d2412280010e8600fc0878029022611ac0188549010a428c72941139b960c246c8403180121d24000803f08d6044c09e80311ca5044e0188fc4821f000401f867708c6153c0048031015a1a7435f8913122a42d447e825301ef372c6ec8d910c1a3782056cdbf1ef204f47114089809a064a033c117096a02b40b780670112033c733823e819f05940d28691088e1cfc06586e304d204741fe87d50fb2033c0b08165034a032c1ba86e301ea131409381890eb6068413883cd0193347c3004089896a02b40b78165034a045c25a80ad02de019c01282d721464d3c2e490df098a118c02782db02ca05ac07a812f0e7e5c8c0f280f70192044c08780888227118c097853b02ae02260a281b90112206c089415786ba4c6a064c1d3031e05d446b81570739019e00b80c904da019c0ca416f822e05bc00b80f082df00ec16b944500760b5ca39816f02d20b6c19c83b7028a066446c416f8e9a00ec16b811721464d3c2e484c50d32536402480c102de) (ReplayFast.packedGroup 6 0x3c3415c8f20805729e41e88012804f34e469a84788027003c25a80d1002606e43058033004e05140cd843d020200ac01a80950212042c0428073008601e41d8802480a7129c0494035802600ac25a80d1006606e40a280350a423c7a01ac013005612d40688033004e10f40808843120244740cd81b9028a182c8c48086805712d400980d10066009c01584b501a2004c0198027087a01f402981030211004e00984b501a1004e01a800f0c6e00cc0098026813701f4086402d8c42172cb7191f1024200b423a409980ea002204ac1a72c79000e3a582bd00060092049c1a70a090246097882e811f04bc1ed408d825e03e2045c12f025902260978146801305ac004408782ce0022042c1690011013602680088097012c004407d83560022021c043001101d6078800880e31524004406f82a20022036c11d001101ae03684b080b7016c4ea406788fa0ad2032c00704d1016e003823c805314ac01440538a6a00a2028c4850051013e21c8028809b150c014404b8a6e00a2024c6cd0051010e05480288083028c014403f890200a201cc48f005100de2e48028806b003c0884027801e0232011c5b9013d00763a581808037006c31b92270305006e00383fb1a8a02f200ac0a50011004e50f818301aa004c00a891b277a23fc03a93890255005600380bc8027287c0c1800701aa02f4109819b143e060c310800701ba16f41098d3d1b7a05ec069815502420912006c043001a004c34c934f214636ec055812080270034021800700261a5476a90bb01aa00541738474802b001c00a4013800e03740068043000e004c00ac0a70309004e00687c50c4239848f8801315910036a7b8043000e003400a801b0892007414880ea803b007401184190489008e0548026803b001c0c2401b801a53dc00d801d00460564013c02501763b42011c00d002a091200ec01b004a0034a7b92db00ca02ec14c401b802a00340218007030a188400a800d0086001c054844b1daa0fdc32c904902b250ecb448122802b001c06e400d800e037485180430d3236eca9e934f00b60964a7b800d0ee2161a006c5c904b21f6c4d185f10366063c0b89298800f007401182450002001c0768276800f00740118195048a000400680070d2e1f6c1fe801b22060fb400a401b803a008c1228697003a008c0ca80070fb60ff400d8001048a03b41e183bf032e038a011c023018a000400681c68047000400e80ed001a001c0758443061e008c41883db1cce12ac4c080c72f2a1f3c16580fa8047007400385f1011d0076013801d0dc6091c06682eb0046000400387d104c20d0c064402780461d2422c823f0d2600040208273001a1c343fe800900aa03cc013401d800209840118749047e001c1788d1f06861ed438687fd006a03642008961003900d6011800d0339008e3868022804f013425840239062003601187450019008e0118053004601ac0068035047e347c00383430fa20e6401b80292a2a540c2338039004e05941938115009e033a01cce531ebe0c147e24027806a00343fe87d51cc65454013879301ad009e006823f1a3e001c1a187d10732008c0ec8027017100de2a78037006a08fc0b2832700e100de01a823f000e003468f83430fa20e6417880f50046054c04e8091036e180438695cf08a100d601b800d807209140068697006a00fc2a781a5084a05940548272807f00e402b8244806b00e4122803f004600a4851806f006a015c025400d8072065412280930046001c3ed83fd001a399c0378049005200d4025868d03661b0c139403588ce00d2024c039032a001c3ed83fd001a1ec43d982450126012434681b504e501260118039032a238c00387db0f661ec41fe800d003601241228e670ffa01442d6806700d7057c0004067832a032c00d800d0126059405381450e9a0cb40f440498126167c2e685d1028a07a42a781c1086d00fe01c80172bbd00e6029802380ce02840338049004651cc0984023809203bc03380e9004601ac01f40238092019c00380eb092e399c3ed8039004501ae18a813080cf1c340248001007a03f40b19445000e354411987d1018d01260c98191006f098400040078fb218843118049269e00dc033806b000e00a4025846700df394c0318fc480973f240318e56800f00dc02487d900ce0004025861d00d6064c0a981950a1a17b405480a7000e051421b822e80d71f6431180490002012ca3981590141019e0248057861e0002025c7d90c42188c024934f006e143430e80091062015401480890fae174402b830f0d1a124c22a82370d9a012c11440578012015401488310a1a4d3c04485d109361244055845500de08da02ac5210a3a036a024c7d90fae0384024824500a7056400040498fb204c201bc623006e1f6402480010296057c069819280931f6401b80d300a900eea3980a08073056c00040378c4600e401b883080731f643118621048a4d3c729861d0c4200ec3ec80550a9e003c311807d0072026201dc0090fb201543ec87d703461d2c1228e39068a009400082cb00a500de3ec803707e6000201bc03702ba028201cc06b0fb200d602a815f00cd00c622f8a1f0c6e060a016c2a5001500ae0cf81b9013600241d58642803f1744014400b851208fc075800b00560cf419f80eb003e09ba015d4dd074e0ba2005c0eb0cce))) (q (q (ReplayFast.packedGroup 5 0x3b4c0c380211e39002628681b9042605140058025001e000403981ef01a6011409a8009041a211c843934728d204041ee9659260a05e439e81488013003c30a852f027d00060dc8213028a067c0f7800f1b4e3bf400083a100f604dc1a3824d027a085c5028855223a08241068207024a180c0bd80370ae90006000800f0372084c0a2819f003a002401180750c2a04fa00ec1b9042605146d3819f001e0004005801d00ee009477e834b11022084441880b03de1434013806f1cd60a0cab28ee0804f0004701807f020201b410b813510b2114c46988e109f2128c072401d8002003c77e834b110620646d381ef003a04fc30a80230a1a012c09a849f004e380cbad837d042e0164b0740278a1a1854069806f041a39ac42682ff119200bc82b402383de00244298084803b013404c4017801e143400b8055012a02c200bc1b9042605145ff850d043200f40058025033e07bc00784b3002e04d428b81032cb601247348e71004609b41a681251ce6220c0278677212e10c4736401780a6129c0948090800b00ac00e8005002e38ec0c88131018a00d419780390002025c0218041004d00e60d39036806b005c71d8191003a00ac0358043008200e200bc005003a00ac01a8049002e09840864039818a023a01ac01d0056064c0508047018a00d4197806b011e010a01ac0490e99001600e802b006a001401d8192800b00ac00e8035000e019c2588049000a010c035809b0182250a01ace3b03220314000803d011a010a00ec02b006a00e471d81310dc60194364801c807300d408d8035000e019c34984b1008e0a9c01c4035806a005c01cc057128d00d60c8813109be1d144a3402b8016009200ec691128d002e00e8da700163b841508efc803b00740059792804f0734045401da7ae00d2005c03500164f5c77e801d064e01e41c08092803b3bf40058035052a01fc0348da7056e3c341c080868017007400583810055002e01a86a9003a0a54005808700ba46aa00ec035064e00742308082803b0c9c013801d00d5009e147825b2e960a941948325018a0c9c01e8311037600d4354825b052a00e4344805d03ce122c0138396807311741c0979103ae02cc013c039007e009a035c42b010900d677e81b1006a0a5404f809d00fa1bb434980a300d60c9c1f8807e81470ad4015407d8146027404f803500fa0b54015c385005501f604e81951c063c8477e8329064e1d3473581330d7a01f2051c09d1dfa0a541a2806b0652064c062874d008e01c407e409d813a3bf204fcefd006a0e0404ecee105463c8201ac0351df9024e6d382b71e19021e01583851b1901e6198802a806b) (ReplayFast.packedGroup 3 0x246c48188fb12024474305803322fa05ec0aa920f0aea00943ae8c4f009d000600080050c82004a002c01b000300c43f880010352062a000c0010372084c0a280091dfa00143a4806301420d647014009801e0004039853d024a06e41098145033e07bc00580250012010c2e1817f1d2e505430a813f006201d4038805a801306e410981451dfa003c00080730a7a04940cf81ef00123c7c00b813b0282018410b8e0310aa00f4a6e911d0122187c1038037009e4e92004c1b90426051400580251dfa003c00080730a7a04940048e0301be04cc09f8e6b0c3e018400e82670122014401b80290aea235c045401d8016)) (q (ReplayFast.packedGroup 2 0x57540078033000a172c05b859d0c1604ac95587a30025000e00285970b32166c2ce85cb000e007c00c851b00160774001805e800f00540e5802a800b00c4002801b002500160028033001e001c05b87f1255a04aa003c0d50c42001c48d8901223a182c8be817b005a00342ba40058966188c00c801b0026) (ReplayFast.packedGroup 1 0x96a00c43f88011277a00c4001800f0002047c040801b00264ab43f881188007117c0198005004a002c0448002800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43857 : (runProg 6 (evenMask 217) (s43857,get4 s43857 0) p43857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6633 := (m.poolC false [33, 51] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h30 h60 h64 h78 h87 h88 h90 h91 h94 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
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
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s43857 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3306 128),(R (R Z7778 u30 30) u94 94),(R u1 Z3 1)⟩,⟨(R u109 Z663 109),Z4336,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u87 Z1612 87),Z5363,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2328 109),(R (R Z6920 u16 16) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z162,Z3546,Z162,Z162⟩,⟨(R (R Z962 u23 23) u27 27),Z4673,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1873,Z5719,Z1873,Z1873⟩,⟨(R u49 Z2528 49),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z3759,Z300,Z300⟩,⟨Z1102,Z4871,Z1102,Z1102⟩,⟨Z2041,Z5856,Z2041,Z2041⟩,⟨Z2768,(R (R Z7337 u16 16) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u14 Z472 14),Z4032,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u91 Z1388 91),Z5036,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u43 Z2213 43),(R (R Z6594 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7522 u30 30) u94 94),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z752,Z4534,Z752,Z752⟩,⟨Z1678,Z5396,Z1678,Z1678⟩,⟨(R u109 Z2361 109),(R Z6947 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z182,Z3614,Z182,Z182⟩,⟨Z995,Z4732,Z995,Z995⟩,⟨(R u45 Z1904 45),Z5746,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2587 49),Z7200,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z341,Z3813,Z341,Z341⟩,⟨(R Z1146 u94 94),Z4922,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2067,Z6094,Z2067,Z2067⟩,⟨Z2804,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u43 Z521 43),Z4102,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u26 Z1424 26),Z5206,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2232 107),(R Z6764 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3108 45),Z7593,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3436,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z822,Z4569,Z822,Z822⟩,⟨Z1773,Z5463,Z1773,Z1773⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6978 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3658,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1017,Z4778,Z1017,Z1017⟩,⟨Z1964,Z5773,Z1964,Z1964⟩,⟨(R u120 Z2660 120),(R (R Z7259 u30 30) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z369,Z3866,Z369,Z369⟩,⟨(R (R u87 Z1199 87) u88 88),Z4951,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u120 Z2087 120),(R Z6280 u16 16),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7406,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4220,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1489 u30 30),Z5266,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6801,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3153,(R Z7650 u88 88),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z883,Z4620,Z883,Z883⟩,⟨Z1833,Z5488,Z1833,Z1833⟩,⟨(R u113 Z2512 113),Z7023,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z263,Z3707,Z263,Z263⟩,⟨(R Z1064 u23 23),Z4811,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1989,Z5816,Z1989,Z1989⟩,⟨(R u113 Z2713 113),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3954,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1309 26),Z5011,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2175,(R (R Z6416 u30 30) u94 94),Z2175,Z2175⟩,⟨(R u60 (R u26 Z2950 26) 60),(R (R Z7455 u30 30) u94 94),(R u60 (R u26 Z2950 26) 60),(R u60 (R u26 Z2950 26) 60)⟩⟩,⟨⟨Z612,Z4272,Z612,Z612⟩,⟨Z1576,Z5293,Z1576,Z1576⟩,⟨(R u45 Z2311 45),(R (R Z6853 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3232 u64 64),Z7728,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,(R (R Z7783 u30 30) u94 94),(R u1 Z18 1)⟩,⟨(R (R u14 Z693 14) u16 16),Z4362,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u91 Z1617 91),Z5372,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 Z2332 45),(R Z6928 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z166,Z3560,Z166,Z166⟩,⟨(R u91 Z970 91),Z4687,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1879,Z5726,Z1879,Z1879⟩,⟨(R u113 Z2550 113),(R (R Z7139 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3763,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1111,Z4878,Z1111,Z1111⟩,⟨Z2047,Z5976,Z2047,Z2047⟩,⟨(R u120 Z2772 120),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u26 (R u14 Z478 14) 26),Z4056,(R u26 (R u14 Z478 14) 26),(R u26 (R u14 Z478 14) 26)⟩,⟨(R u91 Z1394 91),Z5042,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u43 Z2218 43),(R Z6715 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R Z7533 u30 30) u94 94),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z773,Z4550,Z773,Z773⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5403,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6959 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z186,Z3618,Z186,Z186⟩,⟨Z999,Z4740,Z999,Z999⟩,⟨(R u109 Z1924 109),Z5755,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2605 113),Z7221,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3821,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1187 87),Z4929,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2075 u56 56),(R Z6236 u16 16),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z7375 u16 16),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4116,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 (R u26 Z1428 26) 60),Z5213,(R u60 (R u26 Z1428 26) 60),(R u60 (R u26 Z1428 26) 60)⟩,⟨(R u107 Z2237 107),(R Z6771 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3117 45),(R (R Z7601 u30 30) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z826 u78 78),Z4582,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1779,Z5467,Z1779,Z1779⟩,⟨(R u49 Z2490 49),Z6988,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3675,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1024,Z4784,Z1024,Z1024⟩,⟨Z1970,Z5781,Z1970,Z1970⟩,⟨(R u120 Z2667 120),Z7281,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z377 u16 16),Z3875,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1218,Z4958,Z1218,Z1218⟩,⟨(R u120 Z2091 120),(R Z6301 u88 88),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u128 (R u120 Z2880 120) 128),Z7419,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z593,Z4233,Z593,Z593⟩,⟨Z1506,Z5271,Z1506,Z1506⟩,⟨(R u107 Z2270 107),(R Z6819 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7655 u30 30) u88 88) u94 94),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z922,Z4627,Z922,Z922⟩,⟨Z1850,Z5497,Z1850,Z1850⟩,⟨(R u113 Z2516 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z277,Z3713,Z277,Z277⟩,⟨(R u87 Z1071 87),Z4853,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1993,Z5826,Z1993,Z1993⟩,⟨(R u113 Z2720 113),(R (R Z7320 u16 16) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3988,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1316 26),Z5015,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2197,(R (R (R Z6460 u30 30) u88 88) u94 94),Z2197,Z2197⟩,⟨(R u60 (R u26 Z2961 26) 60),(R (R Z7459 u30 30) u94 94),(R u60 (R u26 Z2961 26) 60),(R u60 (R u26 Z2961 26) 60)⟩⟩,⟨⟨Z616,Z4293,Z616,Z616⟩,⟨(R u91 Z1599 91),Z5301,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 Z2315 109),Z6888,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3238 128),(R (R Z7736 u30 30) u94 94),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,(R (R Z7791 u30 30) u94 94),(R u65 Z22 65)⟩,⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4368,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5376,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6933,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z174,Z3570,Z174,Z174⟩,⟨(R u91 (R u87 Z980 87) 91),Z4692,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1884,Z5732,Z1884,Z1884⟩,⟨(R u113 Z2554 113),Z7154,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3774,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1127,Z4888,Z1127,Z1127⟩,⟨Z2051,(R (R Z5996 u30 30) u94 94),Z2051,Z2051⟩,⟨(R u120 Z2776 120),(R Z7356 u16 16),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z507 u78 78),Z4080,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1404 91),Z5050,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u43 Z2223 43),(R (R Z6722 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u60 Z3054 60),Z7548,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3393,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z808,Z4558,Z808,Z808⟩,⟨Z1752,Z5411,Z1752,Z1752⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6965,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z190,Z3633,Z190,Z190⟩,⟨Z1003,Z4746,Z1003,Z1003⟩,⟨Z1939,Z5761,Z1939,Z1939⟩,⟨(R u113 Z2617 113),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z3854,Z354,Z354⟩,⟨(R u87 Z1191 87),Z4935,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2079,(R Z6253 u16 16),Z2079,Z2079⟩,⟨(R u120 Z2818 120),(R Z7388 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4120,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u60 Z1433 60),Z5217,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2241 107),(R Z6777 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3137 109),Z7619,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z87,Z3458,Z87,Z87⟩,⟨(R u49 (R u1 Z840 1) 49),Z4592,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1784,Z5473,Z1784,Z1784⟩,⟨(R u49 Z2498 49),Z6999,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z244,Z3683,Z244,Z244⟩,⟨Z1035,Z4793,Z1035,Z1035⟩,⟨Z1979,Z5794,Z1979,Z1979⟩,⟨Z2681,(R Z7297 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z383,Z3880,Z383,Z383⟩,⟨(R (R Z1226 u23 23) u56 56),Z4965,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u120 Z2095 120),(R (R Z6316 u30 30) u94 94),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u113 Z2921 113),(R Z7429 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z602,Z4246,Z602,Z602⟩,⟨(R Z1513 u94 94),Z5279,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2277 107),(R (R Z6830 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3186 128),(R Z7667 u88 88),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨Z139,Z3509,Z139,Z139⟩,⟨(R Z931 u90 90),Z4645,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1859,Z5508,Z1859,Z1859⟩,⟨(R u113 Z2520 113),(R Z7063 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z289,Z3722,Z289,Z289⟩,⟨(R u87 Z1082 87),Z4859,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1999,Z5837,Z1999,Z1999⟩,⟨Z2734,(R Z7325 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z4010,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1323 26),Z5023,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2201,(R (R Z6533 u30 30) u94 94),Z2201,Z2201⟩,⟨Z2978,(R Z7489 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4306,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u91 Z1604 91),Z5312,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2320 109),Z6904,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 (R u120 Z3292 120) 128),Z7754,(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,Z7827,(R u65 Z27 65)⟩,⟨(R Z747 u16 16),Z4524,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u128 Z1658 128),Z5389,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 Z2356 109),Z6942,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z178,Z3596,Z178,Z178⟩,⟨Z991,Z4704,Z991,Z991⟩,⟨Z1888,Z5738,Z1888,Z1888⟩,⟨(R u113 Z2558 113),(R Z7181 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3799,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4896,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2058,Z6062,Z2058,Z2058⟩,⟨Z2780,(R Z7360 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4092,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u91 Z1410 91),Z5198,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u107 Z2227 107),(R Z6732 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7572 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3399,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z812,Z4565,Z812,Z812⟩,⟨Z1768,Z5457,Z1768,Z1768⟩,⟨(R Z2456 u64 64),(R (R (R Z6973 u30 30) u88 88) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3652,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1007,Z4769,Z1007,Z1007⟩,⟨Z1955,Z5767,Z1955,Z1955⟩,⟨(R u60 Z2642 60),(R (R Z7248 u30 30) u94 94),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z360,Z3861,Z360,Z360⟩,⟨(R (R u87 Z1195 87) u88 88),Z4942,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u120 Z2083 120),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7399 u88 88),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z565,Z4210,Z565,Z565⟩,⟨Z1456,Z5259,Z1456,Z1456⟩,⟨(R u43 Z2246 43),Z6788,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3145 109),(R Z7641 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4613,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1819 107),Z5482,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2508 113),(R (R Z7005 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3690,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1039,Z4802,Z1039,Z1039⟩,⟨Z1985,Z5805,Z1985,Z1985⟩,⟨(R u49 Z2693 49),(R Z7303 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z390,Z3884,Z390,Z390⟩,⟨(R u91 Z1292 91),Z5005,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6364,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2937 113),(R (R Z7444 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z608,Z4252,Z608,Z608⟩,⟨(R Z1517 u94 94),Z5286,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2301 45),(R (R Z6849 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 Z3198 128),(R (R Z7688 u30 30) u94 94),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨Z158,Z3524,Z158,Z158⟩,⟨Z936,Z4652,Z936,Z936⟩,⟨Z1864,Z5711,Z1864,Z1864⟩,⟨(R u49 Z2524 49),Z7078,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z296,Z3739,Z296,Z296⟩,⟨Z1096,Z4863,Z1096,Z1096⟩,⟨Z2018,Z5845,Z2018,Z2018⟩,⟨(R Z2757 u56 56),(R (R Z7332 u16 16) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z455,Z4020,Z455,Z455⟩,⟨(R (R u26 Z1330 26) u30 30),Z5030,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨Z2205,(R (R Z6574 u30 30) u94 94),Z2205,Z2205⟩,⟨(R (R Z2995 u90 90) u124 124),(R (R (R Z7503 u30 30) u88 88) u94 94),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨(R u45 Z638 45),Z4327,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1608,Z5321,Z1608,Z1608⟩,⟨(R u109 Z2324 109),(R (R Z6908 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R u120 Z3299 120) 128),(R (R Z7771 u30 30) u94 94),(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R u120 Z3310 120) 128),(R (R Z7779 u30 30) u94 94),(R u1 Z4 1)⟩,⟨(R u109 Z664 109),Z4348,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1614,Z5367,Z1614,Z1614⟩,⟨Z2329,(R (R (R Z6923 u16 16) u30 30) u94 94),Z2329,Z2329⟩⟩,⟨⟨Z163,Z3547,Z163,Z163⟩,⟨(R u91 (R u87 Z967 87) 91),Z4675,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1875,Z5720,Z1875,Z1875⟩,⟨(R u49 Z2529 49),(R Z7114 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z309,Z3760,Z309,Z309⟩,⟨Z1105,Z4874,Z1105,Z1105⟩,⟨Z2043,Z5862,Z2043,Z2043⟩,⟨Z2769,(R (R Z7338 u16 16) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z474,Z4044,Z474,Z474⟩,⟨(R u91 Z1390 91),Z5037,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2214 43),(R (R Z6595 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7525,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z753,Z4536,Z753,Z753⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5398,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2363 109),(R (R Z6950 u30 30) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z183,Z3615,Z183,Z183⟩,⟨Z996,Z4734,Z996,Z996⟩,⟨(R u45 Z1905 45),Z5752,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2588 49),(R (R Z7206 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3817,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1147 u88 88) u94 94),Z4926,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z2072 u56 56),(R Z6186 u88 88),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R (R Z7366 u16 16) u30 30) u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u43 Z525 43),Z4103,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u26 Z1425 26),Z5207,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2233 107),(R Z6766 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3111 45),(R (R Z7598 u30 30) u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3437,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z823,Z4570,Z823,Z823⟩,⟨Z1774,Z5464,Z1774,Z1774⟩,⟨(R u128 Z2477 128),(R Z6979 u88 88),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u65 Z225 65),Z3661,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1018,Z4779,Z1018,Z1018⟩,⟨Z1965,Z5774,Z1965,Z1965⟩,⟨(R u120 Z2661 120),(R (R Z7261 u30 30) u94 94),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z372,Z3868,Z372,Z372⟩,⟨Z1212,Z4955,Z1212,Z1212⟩,⟨Z2088,(R Z6284 u16 16),Z2088,Z2088⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7407,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4224,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1490 u30 30),Z5267,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2251 43),(R Z6806 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3158,(R (R (R Z7652 u30 30) u88 88) u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3491,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z894 26),Z4624,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1837,Z5489,Z1837,Z1837⟩,⟨(R u113 Z2513 113),Z7025,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3708,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1065 u23 23),Z4812,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1990,Z5817,Z1990,Z1990⟩,⟨(R u113 Z2714 113),(R Z7312 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z401,Z3976,Z401,Z401⟩,⟨(R u26 Z1310 26),Z5012,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2176,(R Z6454 u88 88),Z2176,Z2176⟩,⟨(R u26 Z2953 26),(R (R Z7456 u30 30) u94 94),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨Z613,Z4274,Z613,Z613⟩,⟨Z1582,Z5296,Z1582,Z1582⟩,⟨(R u45 Z2312 45),(R (R Z6854 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3234 u64 64),(R (R Z7733 u30 30) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,(R (R Z7784 u30 30) u94 94),(R u65 Z19 65)⟩,⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z4363,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R u87 Z1618 87),Z5373,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6929 u16 16),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z167,Z3564,Z167,Z167⟩,⟨(R u91 Z971 91),Z4688,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1881,Z5727,Z1881,Z1881⟩,⟨(R u113 Z2551 113),(R (R Z7140 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3764,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1114,Z4881,Z1114,Z1114⟩,⟨Z2048,(R Z5981 u88 88),Z2048,Z2048⟩,⟨(R u120 Z2773 120),(R Z7347 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z489,Z4077,Z489,Z489⟩,⟨(R u91 Z1395 91),Z5045,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u43 Z2219 43),Z6717,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u107 Z3042 107),(R (R Z7534 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3388,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z774,Z4552,Z774,Z774⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5406,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6961,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z187,Z3619,Z187,Z187⟩,⟨Z1000,Z4741,Z1000,Z1000⟩,⟨(R u109 Z1925 109),Z5756,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2612 113),Z7223,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3824,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1188 87),Z4930,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2076,(R Z6240 u16 16),Z2076,Z2076⟩,⟨(R u120 Z2815 120),(R Z7377 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u107 Z547 107),Z4117,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 (R u26 Z1429 26) 60),Z5214,(R u60 (R u26 Z1429 26) 60),(R u60 (R u26 Z1429 26) 60)⟩,⟨(R u107 Z2238 107),(R Z6773 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3119 45),(R (R Z7602 u30 30) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z827 u78 78),Z4584,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1780,Z5468,Z1780,Z1780⟩,⟨(R u49 Z2491 49),Z6990,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3677,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1029,Z4789,Z1029,Z1029⟩,⟨Z1973,Z5782,Z1973,Z1973⟩,⟨Z2670,Z7288,Z2670,Z2670⟩⟩,⟨⟨(R Z378 u16 16),Z3876,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1222 u23 23),Z4960,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u120 Z2092 120),(R Z6304 u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u128 (R u120 Z2883 120) 128),(R Z7424 u88 88),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨Z596,Z4234,Z596,Z596⟩,⟨Z1507,Z5272,Z1507,Z1507⟩,⟨(R u107 Z2272 107),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7656 u30 30) u88 88) u94 94),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3501,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z925,Z4628,Z925,Z925⟩,⟨Z1853,Z5498,Z1853,Z1853⟩,⟨(R u113 Z2517 113),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z283,Z3715,Z283,Z283⟩,⟨(R u87 Z1072 87),Z4854,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1994,Z5827,Z1994,Z1994⟩,⟨(R u113 Z2725 113),(R Z7321 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3992,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1317 26),Z5016,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2198,(R Z6476 u88 88),Z2198,Z2198⟩,⟨(R u60 (R u26 Z2962 26) 60),Z7475,(R u60 (R u26 Z2962 26) 60),(R u60 (R u26 Z2962 26) 60)⟩⟩,⟨⟨Z617,Z4294,Z617,Z617⟩,⟨(R u87 Z1600 87),Z5302,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2316 109),(R (R Z6892 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 Z3241 128),(R (R Z7737 u30 30) u94 94),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R (R Z7792 u30 30) u94 94),(R u65 Z23 65)⟩,⟨Z724,Z4514,Z724,Z724⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5377,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2337 45),(R Z6934 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z175,Z3589,Z175,Z175⟩,⟨(R u91 Z982 91),Z4701,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1885,Z5733,Z1885,Z1885⟩,⟨(R u113 Z2555 113),Z7161,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z331,Z3793,Z331,Z331⟩,⟨Z1128,Z4889,Z1128,Z1128⟩,⟨Z2053,Z6034,Z2053,Z2053⟩,⟨Z2777,(R Z7357 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4082,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u91 Z1407 91),Z5056,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u43 Z2224 43),Z6725,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u60 Z3067 60),(R Z7568 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3394,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z809,Z4560,Z809,Z809⟩,⟨Z1754,Z5417,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6967,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z191,Z3635,Z191,Z191⟩,⟨Z1004,Z4749,Z1004,Z1004⟩,⟨Z1943,Z5762,Z1943,Z1943⟩,⟨Z2626,(R Z7236 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z356,Z3858,Z356,Z356⟩,⟨(R u87 Z1192 87),Z4936,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2080,(R (R (R Z6257 u16 16) u30 30) u94 94),Z2080,Z2080⟩,⟨(R u120 Z2819 120),(R Z7389 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4190,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u91 Z1444 91),Z5220,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨Z2242,Z6779,Z2242,Z2242⟩,⟨(R u109 Z3139 109),Z7627,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z88,Z3460,Z88,Z88⟩,⟨(R u49 (R u1 Z846 1) 49),Z4596,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1789 43),Z5476,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2505 49),(R (R Z7002 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,Z3684,Z247,Z247⟩,⟨(R Z1036 u88 88),Z4794,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1981,Z5795,Z1981,Z1981⟩,⟨(R u49 Z2682 49),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z384,Z3881,Z384,Z384⟩,⟨(R Z1227 u56 56),Z5002,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2097,Z6332,Z2097,Z2097⟩,⟨(R u113 Z2924 113),(R Z7430 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z603,Z4247,Z603,Z603⟩,⟨(R Z1514 u94 94),Z5280,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R Z2294 u124 124),(R (R Z6839 u30 30) u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3189,(R Z7669 u88 88),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z141,Z3512,Z141,Z141⟩,⟨Z932,Z4646,Z932,Z932⟩,⟨Z1861,Z5708,Z1861,Z1861⟩,⟨(R u113 Z2521 113),(R Z7064 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z292,Z3724,Z292,Z292⟩,⟨(R u87 Z1083 87),Z4860,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2006,Z5838,Z2006,Z2006⟩,⟨Z2754,(R Z7327 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z437 65),Z4011,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1327 26),Z5024,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2202,(R (R Z6534 u30 30) u94 94),Z2202,Z2202⟩,⟨Z2989,(R (R Z7492 u30 30) u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4310,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u91 Z1605 91),Z5316,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2321 109),(R Z6905 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3293 128),Z7757,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3357,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z748 u16 16),Z4528,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u128 Z1661 128),Z5391,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 Z2357 109),Z6943,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z179,Z3608,Z179,Z179⟩,⟨Z992,Z4706,Z992,Z992⟩,⟨Z1889,Z5741,Z1889,Z1889⟩,⟨(R u49 Z2576 49),(R Z7184 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z335,Z3800,Z335,Z335⟩,⟨(R (R Z1143 u88 88) u94 94),Z4897,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2060,(R (R Z6065 u30 30) u94 94),Z2060,Z2060⟩,⟨Z2785,(R (R (R Z7362 u16 16) u30 30) u94 94),Z2785,Z2785⟩⟩,⟨⟨Z512,Z4096,Z512,Z512⟩,⟨(R u91 Z1411 91),Z5200,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u107 Z2228 107),(R (R Z6739 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7574 u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3432,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z813,Z4566,Z813,Z813⟩,⟨Z1770,Z5458,Z1770,Z1770⟩,⟨(R Z2457 u16 16),(R Z6975 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z200 1),Z3653,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1008,Z4773,Z1008,Z1008⟩,⟨Z1956,Z5768,Z1956,Z1956⟩,⟨(R u60 Z2643 60),Z7251,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z363,Z3862,Z363,Z363⟩,⟨(R (R u87 Z1196 87) u88 88),Z4944,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2084,(R Z6261 u16 16),Z2084,Z2084⟩,⟨(R u120 (R u87 Z2823 87) 120),Z7401,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z573,Z4212,Z573,Z573⟩,⟨(R (R Z1465 u90 90) u124 124),Z5261,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2247 43),(R Z6794 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3147 109),(R (R (R Z7643 u30 30) u88 88) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3465,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4615,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1827 107),Z5483,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2509 113),(R (R Z7006 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3691,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1040 u88 88),Z4803,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1986,Z5806,Z1986,Z1986⟩,⟨(R u49 Z2694 49),(R Z7305 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z392,Z3885,Z392,Z392⟩,⟨(R u91 Z1293 91),Z5006,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6384,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2942,Z7447,Z2942,Z2942⟩⟩,⟨⟨Z609,Z4254,Z609,Z609⟩,⟨Z1518,Z5287,Z1518,Z1518⟩,⟨(R u45 Z2307 45),(R (R Z6850 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3209 u94 94),Z7693,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨Z159,Z3525,Z159,Z159⟩,⟨(R (R Z957 u23 23) u27 27),Z4656,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1866,Z5712,Z1866,Z1866⟩,⟨(R u49 Z2525 49),(R (R Z7086 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3741,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1098,Z4866,Z1098,Z1098⟩,⟨Z2020,Z5846,Z2020,Z2020⟩,⟨(R u120 Z2762 120),(R (R Z7333 u16 16) u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z459,Z4026,Z459,Z459⟩,⟨(R (R u26 Z1332 26) u30 30),Z5031,(R (R u26 Z1332 26) u30 30),(R (R u26 Z1332 26) u30 30)⟩,⟨Z2206,(R (R Z6586 u30 30) u94 94),Z2206,Z2206⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7506 u88 88),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u109 Z657 109),Z4328,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5322,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 Z2325 109),Z6913,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3300 128),(R (R Z7772 u30 30) u94 94),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 (R Z3313 u124 124) 128),(R (R Z7780 u30 30) u94 94),(R u1 Z8 1)⟩,⟨(R Z665 u78 78),Z4352,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5368,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 Z2330 45),(R Z6926 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z164,Z3550,Z164,Z164⟩,⟨(R u87 Z968 87),Z4676,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1876,Z5723,Z1876,Z1876⟩,⟨(R u49 Z2530 49),(R (R Z7128 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z315,Z3761,Z315,Z315⟩,⟨Z1107,Z4875,Z1107,Z1107⟩,⟨Z2044,Z5868,Z2044,Z2044⟩,⟨Z2770,(R (R Z7339 u16 16) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u26 Z475 26),Z4046,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u91 Z1391 91),Z5040,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u43 Z2216 43),Z6633,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3011 43),Z7526,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z758,Z4546,Z758,Z758⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5401,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2381 u78 78),Z6954,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z184,Z3616,Z184,Z184⟩,⟨Z997,Z4735,Z997,Z997⟩,⟨Z1913,Z5753,Z1913,Z1913⟩,⟨(R u113 Z2603 113),(R Z7215 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3818,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1185 87),Z4927,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2073 u56 56),(R (R Z6198 u30 30) u94 94),(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R (R Z7367 u16 16) u30 30) u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u43 Z530 43),Z4104,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u60 (R u26 Z1426 26) 60),Z5211,(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,⟨(R u107 Z2234 107),(R (R Z6767 u16 16) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3113 45),(R (R Z7599 u30 30) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3439,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z824 u78 78),Z4571,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1775,Z5465,Z1775,Z1775⟩,⟨(R u128 Z2481 128),Z6982,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3663,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1019,Z4782,Z1019,Z1019⟩,⟨Z1967,Z5777,Z1967,Z1967⟩,⟨Z2664,(R (R Z7263 u30 30) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R Z374 u16 16),Z3873,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1213,Z4956,Z1213,Z1213⟩,⟨(R u120 Z2089 120),(R Z6286 u16 16),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u128 (R u120 Z2877 120) 128),(R Z7411 u88 88),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4228,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1491 u30 30),Z5268,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6809 u30 30) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R Z3179 u64 64),(R (R (R Z7653 u30 30) u88 88) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3496,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z906,Z4625,Z906,Z906⟩,⟨Z1847,Z5492,Z1847,Z1847⟩,⟨(R u113 Z2514 113),Z7031,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z270,Z3710,Z270,Z270⟩,⟨Z1067,Z4849,Z1067,Z1067⟩,⟨Z1991,Z5822,Z1991,Z1991⟩,⟨(R u113 Z2718 113),(R Z7315 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3982,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1311 26),Z5013,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2177,(R Z6456 u88 88),Z2177,Z2177⟩,⟨(R u60 Z2958 60),(R (R Z7457 u30 30) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z614,Z4276,Z614,Z614⟩,⟨Z1588,Z5297,Z1588,Z1588⟩,⟨(R u109 Z2313 109),(R Z6885 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3235 u64 64),(R (R Z7734 u30 30) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,(R (R Z7787 u30 30) u94 94),(R u65 Z20 65)⟩,⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z4364,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1625,Z5374,Z1625,Z1625⟩,⟨(R u45 Z2334 45),(R Z6930 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z172,Z3566,Z172,Z172⟩,⟨Z972,Z4689,Z972,Z972⟩,⟨Z1882,Z5730,Z1882,Z1882⟩,⟨(R u113 Z2552 113),(R (R Z7141 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3765,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R Z1116 u30 30),Z4882,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2049,(R Z5984 u88 88),Z2049,Z2049⟩,⟨(R u120 Z2774 120),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z500,Z4078,Z500,Z500⟩,⟨(R u91 Z1397 91),Z5046,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u43 Z2221 43),Z6718,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R Z7535 u30 30) u94 94),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3390,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z775,Z4554,Z775,Z775⟩,⟨Z1731,Z5407,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6962 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z188,Z3620,Z188,Z188⟩,⟨Z1001,Z4742,Z1001,Z1001⟩,⟨(R u109 Z1930 109),Z5759,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2613 113),(R Z7227 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z348,Z3825,Z348,Z348⟩,⟨(R u87 Z1189 87),Z4931,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2077,(R (R Z6246 u16 16) u88 88),Z2077,Z2077⟩,⟨(R u120 Z2816 120),(R Z7383 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4118,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u60 Z1431 60),Z5215,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2239 107),(R Z6774 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3121 45),(R (R Z7603 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3455,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z828,Z4586,Z828,Z828⟩,⟨Z1781,Z5471,Z1781,Z1781⟩,⟨(R u49 Z2495 49),(R (R Z6992 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3680,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1030,Z4791,Z1030,Z1030⟩,⟨Z1975,Z5788,Z1975,Z1975⟩,⟨(R u120 Z2673 120),(R Z7294 u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z380,Z3878,Z380,Z380⟩,⟨(R (R Z1223 u23 23) u56 56),Z4961,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2093,Z6312,Z2093,Z2093⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z597,Z4235,Z597,Z597⟩,⟨Z1509,Z5275,Z1509,Z1509⟩,⟨(R u107 Z2273 107),(R Z6824 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7657 u30 30) u88 88) u94 94),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z928,Z4632,Z928,Z928⟩,⟨Z1856,Z5501,Z1856,Z1856⟩,⟨(R u113 Z2518 113),(R Z7061 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z285,Z3716,Z285,Z285⟩,⟨Z1076,Z4857,Z1076,Z1076⟩,⟨Z1995,Z5830,Z1995,Z1995⟩,⟨(R u113 Z2726 113),(R Z7322 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4006,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1321 26),Z5019,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2199,(R Z6486 u88 88),Z2199,Z2199⟩,⟨(R u26 Z2964 26),Z7483,(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨Z618,Z4295,Z618,Z618⟩,⟨Z1601,Z5305,Z1601,Z1601⟩,⟨(R u109 Z2317 109),Z6895,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3246 128),(R (R Z7739 u30 30) u94 94),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,Z7804,(R u65 Z24 65)⟩,⟨Z741,Z4516,Z741,Z741⟩,⟨(R (R Z1650 u16 16) u64 64),Z5380,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6937 u30 30) u94 94),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z176,Z3591,Z176,Z176⟩,⟨Z989,Z4702,Z989,Z989⟩,⟨Z1886,Z5736,Z1886,Z1886⟩,⟨(R u113 Z2556 113),(R Z7175 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3794,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1131,Z4892,Z1131,Z1131⟩,⟨Z2054,(R Z6037 u16 16),Z2054,Z2054⟩,⟨Z2778,(R Z7358 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R Z509 u90 90),Z4084,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u91 Z1408 91),Z5193,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u43 Z2225 43),Z6726,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7569 u30 30) u88 88) u94 94),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z810,Z4562,Z810,Z810⟩,⟨Z1755,Z5454,Z1755,Z1755⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6968,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z192,Z3639,Z192,Z192⟩,⟨Z1005,Z4750,Z1005,Z1005⟩,⟨Z1949,Z5763,Z1949,Z1949⟩,⟨Z2628,(R (R Z7239 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z357,Z3859,Z357,Z357⟩,⟨(R u87 Z1193 87),Z4937,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u120 Z2081 120),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7390 u16 16),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4191,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u91 Z1445 91),Z5221,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u43 Z2243 43),(R Z6781 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3141 109),(R Z7633 u88 88),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3462,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4600,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1815 107),Z5479,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2506 113),(R (R Z7003 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3688,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1037 u88 88),Z4797,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1982,Z5801,Z1982,Z1982⟩,⟨(R u49 Z2686 49),(R Z7301 u16 16),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z386,Z3882,Z386,Z386⟩,⟨Z1254,Z5003,Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6353 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),(R Z7432 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z604,Z4248,Z604,Z604⟩,⟨(R Z1515 u94 94),Z5283,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2299 45),Z6843,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 Z3195 128),(R Z7674 u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨Z152,Z3517,Z152,Z152⟩,⟨(R Z933 u90 90),Z4647,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1862,Z5709,Z1862,Z1862⟩,⟨Z2522,(R Z7066 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R Z294 u78 78),Z3733,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1093,Z4861,Z1093,Z1093⟩,⟨Z2008,Z5841,Z2008,Z2008⟩,⟨(R Z2755 u56 56),(R Z7328 u16 16),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4012,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u26 Z1328 26) u30 30),Z5027,(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨Z2203,Z6554,Z2203,Z2203⟩,⟨(R Z2993 u124 124),Z7497,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4312,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u87 Z1606 87),Z5317,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2322 109),Z6906,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3294 128),Z7764,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3359,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z749 u16 16),Z4530,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u128 Z1670 128),Z5392,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u109 Z2358 109),Z6944,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z180,Z3609,Z180,Z180⟩,⟨Z993,Z4708,Z993,Z993⟩,⟨Z1890,Z5742,Z1890,Z1890⟩,⟨(R u49 Z2579 49),(R Z7186 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3810,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1144 u88 88),Z4903,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2062,(R (R Z6066 u30 30) u94 94),Z2062,Z2062⟩,⟨Z2787,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u43 Z516 43),Z4100,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u91 Z1412 91),Z5202,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u107 Z2229 107),(R (R Z6755 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7575 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3433,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z820,Z4567,Z820,Z820⟩,⟨Z1771,Z5459,Z1771,Z1771⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6976 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z201 1),Z3654,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1009,Z4774,Z1009,Z1009⟩,⟨Z1959,Z5769,Z1959,Z1959⟩,⟨(R u60 Z2648 60),Z7252,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z365,Z3863,Z365,Z365⟩,⟨(R (R u87 Z1197 87) u88 88),Z4947,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u120 Z2085 120),(R Z6269 u16 16),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u87 Z2833 87),(R (R Z7402 u30 30) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z579,Z4214,Z579,Z579⟩,⟨Z1466,Z5262,Z1466,Z1466⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6796,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u109 Z3150 109),(R Z7646 u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3467,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4616,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1828 107),Z5486,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2510 113),(R (R Z7007 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3694,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1041 u88 88),Z4807,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1987,Z5809,Z1987,Z1987⟩,⟨(R u113 Z2708 113),(R Z7307 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z394,Z3886,Z394,Z394⟩,⟨(R u91 Z1296 91),Z5007,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6401 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,Z7448,Z2946,Z2946⟩⟩,⟨⟨Z610,Z4256,Z610,Z610⟩,⟨Z1572,Z5290,Z1572,Z1572⟩,⟨(R u45 Z2309 45),(R (R Z6851 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3211,(R (R Z7701 u30 30) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z160,Z3528,Z160,Z160⟩,⟨(R (R Z958 u23 23) u27 27),Z4668,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1867,Z5715,Z1867,Z1867⟩,⟨(R u49 Z2526 49),(R (R Z7098 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3756,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1099,Z4867,Z1099,Z1099⟩,⟨Z2021,Z5852,Z2021,Z2021⟩,⟨(R u120 Z2763 120),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u26 (R u14 Z465 14) 26),Z4028,(R u26 (R u14 Z465 14) 26),(R u26 (R u14 Z465 14) 26)⟩,⟨(R (R u26 Z1333 26) u30 30),Z5034,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u43 Z2210 43),(R (R Z6588 u30 30) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R Z2998 u90 90) u124 124),(R Z7507 u88 88),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4330,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u91 Z1610 91),Z5325,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 Z2326 109),Z6915,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R u120 Z3304 120) 128),(R (R Z7776 u30 30) u94 94),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3319,(R (R Z7782 u30 30) u94 94),(R u1 Z14 1)⟩,⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z4361,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5371,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 Z2331 45),(R Z6927 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z165,Z3551,Z165,Z165⟩,⟨(R u87 Z969 87),Z4685,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1877,Z5724,Z1877,Z1877⟩,⟨(R u49 Z2532 49),(R (R Z7138 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3762,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1108,Z4876,Z1108,Z1108⟩,⟨Z2046,Z5972,Z2046,Z2046⟩,⟨(R u120 Z2771 120),(R Z7343 u16 16),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u26 (R u14 Z476 14) 26),Z4048,(R u26 (R u14 Z476 14) 26),(R u26 (R u14 Z476 14) 26)⟩,⟨(R u91 Z1393 91),Z5041,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u43 Z2217 43),Z6694,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3037 107),(R (R Z7532 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z35,Z3384,Z35,Z35⟩,⟨Z772,Z4548,Z772,Z772⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5402,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6955,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z185,Z3617,Z185,Z185⟩,⟨Z998,Z4736,Z998,Z998⟩,⟨(R u109 Z1918 109),Z5754,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2604 113),(R (R Z7218 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z344,Z3820,Z344,Z344⟩,⟨(R u87 Z1186 87),Z4928,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2074 u56 56),Z6218,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R (R Z2811 u23 23) u56 56),(R (R (R Z7368 u16 16) u30 30) u94 94),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4114,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1427 26),Z5212,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2235 107),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3115 45),(R (R Z7600 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3451,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z825 u78 78),Z4572,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1778,Z5466,Z1778,Z1778⟩,⟨Z2483,(R (R Z6983 u30 30) u94 94),Z2483,Z2483⟩⟩,⟨⟨(R u65 Z227 65),Z3672,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1023,Z4783,Z1023,Z1023⟩,⟨Z1968,Z5778,Z1968,Z1968⟩,⟨(R u120 Z2666 120),Z7279,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z375 u16 16),Z3874,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1215,Z4957,Z1215,Z1215⟩,⟨Z2090,Z6296,Z2090,Z2090⟩,⟨(R u120 Z2878 120),(R (R Z7414 u30 30) u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z591 u16 16),Z4232,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1503,Z5269,Z1503,Z1503⟩,⟨(R u107 Z2269 107),Z6814,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7654 u30 30) u88 88) u94 94),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3498,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z921,Z4626,Z921,Z921⟩,⟨Z1849,Z5494,Z1849,Z1849⟩,⟨(R u113 Z2515 113),(R Z7055 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z276,Z3712,Z276,Z276⟩,⟨(R u87 Z1070 87),Z4850,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1992,Z5823,Z1992,Z1992⟩,⟨(R u113 Z2719 113),(R Z7317 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3984,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1315 26),Z5014,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2178,(R (R (R Z6458 u30 30) u88 88) u94 94),Z2178,Z2178⟩,⟨(R u60 (R u26 Z2959 26) 60),(R (R Z7458 u30 30) u94 94),(R u60 (R u26 Z2959 26) 60),(R u60 (R u26 Z2959 26) 60)⟩⟩,⟨⟨Z615,Z4284,Z615,Z615⟩,⟨(R (R Z1593 u23 23) u27 27),Z5298,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2314 109),Z6886,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3236 u64 64),(R (R Z7735 u30 30) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,(R (R Z7788 u30 30) u94 94),(R u65 Z21 65)⟩,⟨(R (R u14 Z696 14) u30 30),Z4366,(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1630,Z5375,Z1630,Z1630⟩,⟨(R u45 Z2335 45),Z6932,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z173,Z3569,Z173,Z173⟩,⟨(R u91 (R u87 Z979 87) 91),Z4691,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1883,Z5731,Z1883,Z1883⟩,⟨(R u113 Z2553 113),(R (R Z7143 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z328,Z3773,Z328,Z328⟩,⟨(R Z1121 u30 30),Z4887,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2050,(R (R Z5994 u30 30) u94 94),Z2050,Z2050⟩,⟨(R u120 Z2775 120),(R Z7354 u16 16),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4079,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u91 Z1401 91),Z5049,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u43 Z2222 43),(R Z6719 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R Z7536 u30 30) u94 94),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3392,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z776,Z4556,Z776,Z776⟩,⟨Z1742,Z5410,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6964,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z189,Z3632,Z189,Z189⟩,⟨Z1002,Z4745,Z1002,Z1002⟩,⟨(R u109 Z1931 109),Z5760,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2616 113),(R Z7228 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z3830,Z353,Z353⟩,⟨(R u87 Z1190 87),Z4932,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u120 Z2078 120),(R (R Z6248 u16 16) u88 88),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z7386 u16 16),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4119,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 Z1432 60),Z5216,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2240 107),(R Z6775 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3134 109),Z7614,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z829 u78 78),Z4588,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1782,Z5472,Z1782,Z1782⟩,⟨(R u49 Z2497 49),Z6997,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3682,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1031,Z4792,Z1031,Z1031⟩,⟨Z1976,Z5791,Z1976,Z1976⟩,⟨(R Z2678 u124 124),(R (R Z7295 u16 16) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z381,Z3879,Z381,Z381⟩,⟨(R (R Z1224 u23 23) u56 56),Z4964,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u120 Z2094 120),(R (R Z6314 u30 30) u94 94),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u49 Z2904 49),(R Z7428 u88 88),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z599,Z4236,Z599,Z599⟩,⟨Z1510,Z5276,Z1510,Z1510⟩,⟨(R u107 Z2275 107),(R Z6825 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u128 Z3185 128),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3506,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z930 u90 90),Z4644,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1858,Z5502,Z1858,Z1858⟩,⟨(R u113 Z2519 113),(R Z7062 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z286,Z3719,Z286,Z286⟩,⟨Z1077,Z4858,Z1077,Z1077⟩,⟨Z1996,Z5831,Z1996,Z1996⟩,⟨Z2731,(R (R (R Z7323 u16 16) u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z417 1),Z4008,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u26 Z1322 26),Z5020,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2200,(R (R Z6498 u30 30) u94 94),Z2200,Z2200⟩,⟨(R u26 Z2965 26),Z7484,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4296,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5306,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2319 109),Z6897,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,Z7749,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,Z7821,(R u65 Z25 65)⟩,⟨(R Z746 u16 16),Z4520,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5381,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6940,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z177,Z3595,Z177,Z177⟩,⟨Z990,Z4703,Z990,Z990⟩,⟨Z1887,Z5737,Z1887,Z1887⟩,⟨(R u113 Z2557 113),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z333,Z3795,Z333,Z333⟩,⟨Z1140,Z4893,Z1140,Z1140⟩,⟨Z2056,(R Z6053 u88 88),Z2056,Z2056⟩,⟨Z2779,(R Z7359 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4088,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u91 Z1409 91),Z5197,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u107 Z2226 107),Z6727,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7571 u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3397,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z811,Z4564,Z811,Z811⟩,⟨Z1756,Z5455,Z1756,Z1756⟩,⟨Z2435,(R Z6972 u88 88),Z2435,Z2435⟩⟩,⟨⟨Z193,Z3641,Z193,Z193⟩,⟨Z1006,Z4768,Z1006,Z1006⟩,⟨Z1953,Z5766,Z1953,Z1953⟩,⟨(R u60 Z2636 60),Z7244,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z359,Z3860,Z359,Z359⟩,⟨(R u87 Z1194 87),Z4941,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2082,(R (R (R Z6259 u16 16) u30 30) u94 94),Z2082,Z2082⟩,⟨(R u120 Z2821 120),(R Z7393 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4192,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 Z1447 91),Z5258,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z6784 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u109 Z3143 109),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4604,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1818 107),Z5480,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2507 113),(R (R Z7004 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3689,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1038 u88 88),Z4798,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1984,Z5802,Z1984,Z1984⟩,⟨(R u49 Z2688 49),(R Z7302 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z388,Z3883,Z388,Z388⟩,⟨(R Z1280 u27 27),Z5004,(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6356 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2934 113),(R (R Z7435 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z605,Z4250,Z605,Z605⟩,⟨(R Z1516 u94 94),Z5284,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2300 45),Z6846,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 Z3196 128),(R Z7682 u88 88),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨Z156,Z3519,Z156,Z156⟩,⟨(R Z934 u90 90),Z4648,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1863,Z5710,Z1863,Z1863⟩,⟨(R u49 Z2523 49),(R (R Z7073 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3735,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1095,Z4862,Z1095,Z1095⟩,⟨Z2017,Z5842,Z2017,Z2017⟩,⟨(R Z2756 u56 56),(R Z7330 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4016,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u26 Z1329 26) u30 30),Z5028,(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨Z2204,(R (R Z6573 u30 30) u94 94),Z2204,Z2204⟩,⟨(R (R Z2994 u90 90) u124 124),(R Z7502 u88 88),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4325,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1607 87),Z5319,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2323 109),Z6907,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R u120 Z3298 120) 128),(R (R Z7769 u30 30) u94 94),(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3372,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z750,Z4532,Z750,Z750⟩,⟨(R (R Z1672 u88 88) u94 94),Z5395,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u109 Z2360 109),Z6946,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z181,Z3613,Z181,Z181⟩,⟨Z994,Z4730,Z994,Z994⟩,⟨(R u45 Z1892 45),Z5745,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2586 49),(R (R Z7193 u30 30) u94 94),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3811,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1145 u88 88) u94 94),Z4921,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2064,(R (R Z6068 u30 30) u94 94),Z2064,Z2064⟩,⟨Z2801,(R (R (R Z7364 u16 16) u30 30) u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u43 Z519 43),Z4101,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1413,Z5203,Z1413,Z1413⟩,⟨(R u107 Z2230 107),Z6762,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3105,(R (R Z7588 u30 30) u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z821,Z4568,Z821,Z821⟩,⟨Z1772,Z5462,Z1772,Z1772⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6977 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z3656,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1015,Z4775,Z1015,Z1015⟩,⟨Z1962,Z5772,Z1962,Z1962⟩,⟨(R Z2651 u56 56),Z7253,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z366,Z3864,Z366,Z366⟩,⟨(R (R u87 Z1198 87) u88 88),Z4950,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2086,(R Z6273 u16 16),Z2086,Z2086⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7405,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4216,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1477,Z5263,Z1477,Z1477⟩,⟨(R u43 Z2249 43),(R (R Z6797 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3151 109),(R Z7647 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3488,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4618,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1830 107),Z5487,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2511 113),Z7018,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3696,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1042,Z4808,Z1042,Z1042⟩,⟨Z1988,Z5810,Z1988,Z1988⟩,⟨(R u113 Z2712 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z397,Z3934,Z397,Z397⟩,⟨(R Z1305 u90 90),Z5010,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2155,(R (R Z6414 u30 30) u94 94),Z2155,Z2155⟩,⟨(R u60 Z2949 60),(R (R Z7454 u30 30) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z611,Z4270,Z611,Z611⟩,⟨Z1575,Z5291,Z1575,Z1575⟩,⟨(R u45 Z2310 45),(R (R Z6852 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3226,(R (R Z7703 u30 30) u94 94),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z161,Z3545,Z161,Z161⟩,⟨(R Z960 u27 27),Z4672,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1870,Z5716,Z1870,Z1870⟩,⟨(R u49 Z2527 49),Z7103,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3758,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1101,Z4868,Z1101,Z1101⟩,⟨Z2022,Z5855,Z2022,Z2022⟩,⟨(R u120 Z2764 120),(R (R Z7336 u16 16) u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u26 (R u14 Z471 14) 26),Z4031,(R u26 (R u14 Z471 14) 26),(R u26 (R u14 Z471 14) 26)⟩,⟨(R u91 Z1387 91),Z5035,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u43 Z2212 43),(R (R Z6593 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2999,(R Z7508 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u109 Z660 109),Z4332,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u91 Z1611 91),Z5326,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 Z2327 109),(R Z6919 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 (R u120 Z3305 120) 128),(R (R Z7777 u30 30) u94 94),(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43857 ok43857)
