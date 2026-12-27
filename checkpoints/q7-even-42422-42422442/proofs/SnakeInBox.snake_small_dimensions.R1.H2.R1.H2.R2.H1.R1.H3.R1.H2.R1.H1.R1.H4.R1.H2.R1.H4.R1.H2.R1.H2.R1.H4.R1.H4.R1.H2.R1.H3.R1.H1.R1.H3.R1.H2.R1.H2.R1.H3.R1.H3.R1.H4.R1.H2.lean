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
private def s39208 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072801) (lf 8781713118765142343716) (lf 57349)) (node (lf 156136825372692) (lf 1008898686447255592) (lf 156136825372692) (lf 156136825372692)) (node (lf 12819325087) (lf 7084324435803647606824) (lf 12819325087) (lf 12819325087)) (node (lf 761941) (lf 8560027915313891016712) (lf 761941) (lf 761941))) (node (node (lf 79790579942186610048679940) (lf 3195179) (lf 8707908139066776682552) (lf 79790579942186610048679940)) (node (lf 15503515783) (lf 1144026463994478627) (lf 15503515783) (lf 15503515783)) (node (lf 99135754527527676485861384) (lf 7600923351756606799930) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906709733) (lf 6567779557548658819084) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3359063) (lf 1171471) (lf 1171471)) (node (lf 11611234469) (lf 8264979093723850162192) (lf 11611234469) (lf 11611234469)) (node (lf 8781650092566125297806) (lf 9298167932724164952142) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726061) (lf 9003074035555431710734) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108257235077) (lf 878296495001272336) (lf 117108257235077) (lf 117108257235077)) (node (lf 16577454259) (lf 9298023787849274884120) (lf 16577454259) (lf 16577454259)) (node (lf 974919) (lf 1098994318561935396) (lf 974919) (lf 974919)) (node (lf 138554908639444) (lf 1098971778305130538) (lf 138554908639444) (lf 138554908639444)))) (node (node (node (lf 1335435) (lf 3211529) (lf 936842186350526506) (lf 1335435)) (node (lf 8191210140627843072142) (lf 1135001675037114412) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575585) (lf 9298023796645367906344) (lf 12953575585) (lf 12953575585)) (node (lf 1827023) (lf 9002812823478508863496) (lf 1827023) (lf 1827023))) (node (node (lf 92919001391241) (lf 3391797) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112224777) (lf 1144030862041055299) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 8265096210403906191418) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 7674611223571009454092) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671480967) (lf 3195235) (lf 10671480967) (lf 10671480967)) (node (lf 12819161231) (lf 9298077826646756917264) (lf 12819161231) (lf 12819161231)) (node (lf 12396644407632368042000) (lf 1004417075240370184) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1648386740300103782) (lf 9002749779680795328532) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1253527) (lf 837759151089598488) (lf 1253527) (lf 1253527)) (node (lf 4362543129) (lf 9298167903037351002136) (lf 4362543129) (lf 4362543129)) (node (lf 1630359) (lf 116011630624816) (lf 1630359) (lf 1630359)) (node (lf 2056315) (lf 1044936279357980728) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9463472261) (lf 3522833) (lf 1062947375842476080) (lf 9463472261)) (node (lf 1008911880453030032) (lf 1144016570873266234) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 97926681115943859833552900) (lf 7084387488397454164012) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 6124958620587021942796) (lf 876647) (lf 876647))) (node (node (lf 10403029131) (lf 3547567) (lf 10403029131) (lf 10403029131)) (node (lf 1044936279962468516) (lf 7822104113566684741648) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344237589254090412032012) (lf 9371864829330008408128) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108608430249) (lf 7674674273965792755724) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10035244958226898321416) (lf 3482023) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1369129474381414416) (lf 7600770210677578252312) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 15101206729) (lf 1004392886789505044) (lf 15101206729) (lf 15101206729)) (node (lf 1958121) (lf 9002812830075578630164) (lf 1958121) (lf 1958121))) (node (node (lf 88520954929289) (lf 1144003925751349272) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550824107) (lf 8264916051025648255006) (lf 12550824107) (lf 12550824107)) (node (lf 15101272265) (lf 1099008066416705644) (lf 15101272265) (lf 15101272265)) (node (lf 16846250171) (lf 8560036937906308562980) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617368583) (lf 3473695) (lf 7674674294856513683506) (lf 2617368583)) (node (lf 1026915284316102818) (lf 1135014321366990912) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15503794375) (lf 9371846803936382615596) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 9002677717688710758412) (lf 1925315) (lf 1925315))) (node (node (lf 42334217707533) (lf 3359055) (lf 42334217707533) (lf 42334217707533)) (node (lf 15772115115) (lf 7527028265980833103888) (lf 15772115115) (lf 15772115115)) (node (lf 8707854109071898132676) (lf 9298113886230101524552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846282987) (lf 1098966279539032078) (lf 16846282987) (lf 16846282987))) (node (node (lf 1812127763) (lf 3506557) (lf 1812127763) (lf 1812127763)) (node (lf 3825508373) (lf 8264916047727113371672) (lf 3825508373) (lf 3825508373)) (node (lf 121510330671253) (lf 129756533358700) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852679253) (lf 882795697656070180) (lf 7852679253) (lf 7852679253))) (node (node (lf 7969822190145161560200) (lf 1008893184392585246) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564735) (lf 9298059819944828796958) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 8707529810309797806088) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 1098968476816900132) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 155655) (lf 139654889996480) (lf 828753594659766310) (lf 155655)) (node (lf 1302559) (lf 1144006675268616232) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 9297933724652820332584) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305045) (lf 8560036922513145774088) (lf 15101305045) (lf 15101305045))) (node (node (lf 79791760605869320014209030) (lf 3391789) (lf 9003083065844430651448) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 954876383787122766) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 9371810782835944980538) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 8781388846397831544844) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961593097067841052682) (lf 3359067) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 130303739125901) (lf 7527136352371890192400) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523156041) (lf 9371954912317672259668) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906676941) (lf 801728704534691860) (lf 15906676941) (lf 15906676941))) (node (node (lf 954846693886673028) (lf 878307490117713936) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974287270038) (lf 9298059816646293913624) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1777875) (lf 122606686961702) (lf 1777875) (lf 1777875)) (node (lf 17114783987) (lf 114359947362352) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 7158066364012550996100) (lf 3195149) (lf 1098971775351783466) (lf 7158066364012550996100)) (node (lf 123705863954585) (lf 1144021519279570988) (lf 123705863954585) (lf 123705863954585)) (node (lf 1581217) (lf 7822338313941447966760) (lf 1581217) (lf 1581217)) (node (lf 12986944728738600517712) (lf 7674701293364533772296) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 6198790635083801870468) (lf 3359035) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728185999369) (lf 1135030259721961539) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893214411) (lf 9371954898024021098554) (lf 13893214411) (lf 13893214411)) (node (lf 16577847527) (lf 9002776796880513089548) (lf 16577847527) (lf 16577847527))) (node (node (lf 7600770206283894702214) (lf 3228009) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 104465014505614) (lf 8265096187314162008080) (lf 104465014505614) (lf 104465014505614)) (node (lf 114912858316945) (lf 1004392886252634124) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718443) (lf 7674611227969055965204) (lf 17114718443) (lf 17114718443))) (node (node (lf 1302679) (lf 878307490654584856) (lf 1302679) (lf 1302679)) (node (lf 12416524441) (lf 6862945487022662680606) (lf 12416524441) (lf 12416524441)) (node (lf 6510288981) (lf 950360688390766642) (lf 6510288981) (lf 6510288981)) (node (lf 8389615675) (lf 1098982773421408318) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10000375941) (lf 3473689) (lf 1062950674377408560) (lf 10000375941)) (node (lf 417827) (lf 918841539252813888) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 9297996777246626889772) (lf 125908377215173) (lf 125908377215173)) (node (lf 942187) (lf 7674485122781442850828) (lf 942187) (lf 942187))) (node (node (lf 11476787339) (lf 3293509) (lf 11476787339) (lf 11476787339)) (node (lf 1044936279962452104) (lf 6198817656675055681552) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912724082829) (lf 9371873836529263165504) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638012073) (lf 9002839847275296391180) (lf 15638012073) (lf 15638012073))) (node (node (lf 88520417992845) (lf 3424633) (lf 88520417992845) (lf 88520417992845)) (node (lf 3959840787) (lf 9371657641756916432920) (lf 3959840787) (lf 3959840787)) (node (lf 8265082710607389065360) (lf 1098994317488193556) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1908945) (lf 8707691946493453205524) (lf 1908945) (lf 1908945))) (node (node (lf 119307817394325) (lf 756691603313459230) (lf 119307817394325) (lf 119307817394325)) (node (lf 16845856939) (lf 7600896314765679738910) (lf 16845856939) (lf 16845856939)) (node (lf 1007709) (lf 630578717843881992) (lf 1007709) (lf 1007709)) (node (lf 1711436586065756268) (lf 6789167521225479897124) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 8707746006181656166450) (lf 13355786375)) (node (lf 1324080283297005574) (lf 954873085252239432) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 15503777927) (lf 9371864818334892130348) (lf 15503777927) (lf 15503777927)) (node (lf 8929278100447367282850) (lf 87970325856268) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112709673787531) (lf 3539279) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941055131661) (lf 9297915697060171284496) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 9372081006510169096264) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15772246187) (lf 765690005200125966) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (node (lf 1387139474911428628) (lf 7379535382582227583000) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 9003002018649834406036) (lf 1004393987374891044) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1024117) (lf 1098968479770247204) (lf 1024117) (lf 1024117))) (node (node (lf 221195) (lf 1135014319085289502) (lf 221195) (lf 221195)) (node (lf 69823216705567) (lf 9298077834343338311710) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 87970057420808) (lf 1728667) (lf 1728667)) (node (lf 14093884496544365527102) (lf 7674647265562168016932) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1138821) (lf 3227907) (lf 9002812839971183280166) (lf 1138821)) (node (lf 10551960982613777399822) (lf 878307491996762156) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 8264979106917989695528) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 828737101985349640) (lf 16980353237) (lf 16980353237))) (node (node (lf 110510650499207) (lf 3244337) (lf 8781713136357328388164) (lf 110510650499207)) (node (lf 57727649128487) (lf 1008922871206674467) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 9371846811632964010042) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 6789149493632830849036) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731956871) (lf 3318163) (lf 9731956871) (lf 9731956871)) (node (lf 15906218125) (lf 9298023783451228373008) (lf 15906218125) (lf 15906218125)) (node (lf 44535523123217) (lf 1004379691844468744) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906480301) (lf 1062937482922655764) (lf 15906480301) (lf 15906480301))) (node (node (lf 1677910035) (lf 954870333050617872) (lf 1677910035) (lf 1677910035)) (node (lf 1515577) (lf 9298077831044803428376) (lf 1515577) (lf 1515577)) (node (lf 1777815) (lf 950360687853895722) (lf 1777815) (lf 1777815)) (node (lf 2023655) (lf 134151156957232) (lf 2023655) (lf 2023655)))) (node (node (node (lf 2483101701) (lf 3211535) (lf 8707691958588081111082) (lf 2483101701)) (node (lf 106113677861009) (lf 918841538850160698) (lf 106113677861009) (lf 106113677861009)) (node (lf 614467) (lf 8265069178910537269288) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 8707800026287440527368) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7379454317793767399558) (lf 3244351) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447402149) (lf 1144052854756982908) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893197963) (lf 7822320312737077985344) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 936825693676109836) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898509) (lf 3195245) (lf 44531361898509) (lf 44531361898509)) (node (lf 130854635749518) (lf 9371954874934276915216) (lf 130854635749518) (lf 130854635749518)) (node (lf 15101206735) (lf 950357387305697292) (lf 15101206735) (lf 15101206735)) (node (lf 16040911055) (lf 828743699055116308) (lf 16040911055) (lf 16040911055))) (node (node (lf 31337759285257) (lf 954870333587488792) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576115755) (lf 8264898036627138740254) (lf 34638576115755) (lf 34638576115755)) (node (lf 794713) (lf 1098994319501459506) (lf 794713) (lf 794713)) (node (lf 17114833147) (lf 1098992669026058320) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13221666949) (lf 3391773) (lf 1062957271447273520) (lf 13221666949)) (node (lf 1466531) (lf 954868685058244672) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 7600923344060025405484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 6051198665889813790732) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 3424585) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10994736873683535806474) (lf 7379409277394614468624) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306155323589) (lf 9298167925027583557696) (lf 130306155323589) (lf 130306155323589)) (node (lf 8255283307) (lf 8781587004781436207116) (lf 8255283307) (lf 8255283307))) (node (node (lf 114909770817677) (lf 3539321) (lf 114909770817677) (lf 114909770817677)) (node (lf 16308920467) (lf 7527028270378879615000) (lf 16308920467) (lf 16308920467)) (node (lf 1990867) (lf 116009886548010) (lf 1990867) (lf 1990867)) (node (lf 8255365235) (lf 9002893894868871446548) (lf 8255365235) (lf 8255365235))) (node (node (lf 119307817394313) (lf 864780749256523806) (lf 119307817394313) (lf 119307817394313)) (node (lf 16980074669) (lf 9371783745845017919518) (lf 16980074669) (lf 16980074669)) (node (lf 614427) (lf 720654014831771656) (lf 614427) (lf 614427)) (node (lf 2072827) (lf 9002776810074652622884) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13356032135) (lf 3162407) (lf 8707908135768241799218) (lf 13356032135)) (node (lf 1324114368157466630) (lf 1135017070347386952) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 57729796874309) (lf 8265096202707324796972) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 936836692819181580) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552868493) (lf 3293521) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403964941) (lf 7527046280379342618640) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465414) (lf 9298113888429124780108) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792233005) (lf 936826793187737614) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 172051) (lf 3539327) (lf 172051) (lf 172051)) (node (lf 12819308723) (lf 8264979098121896673304) (lf 12819308723) (lf 12819308723)) (node (lf 729159) (lf 116009482977316) (lf 729159) (lf 729159)) (node (lf 8389566549) (lf 855775199403425830) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671579283) (lf 878296496611885096) (lf 10671579283) (lf 10671579283)) (node (lf 106115691405471) (lf 9298086841542593069086) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956932425629850) (lf 1044923083607834632) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783935) (lf 9002812838871671652388) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 8707800042780114944038) (lf 1138823)) (node (lf 105014166282395) (lf 918828887084392492) (lf 105014166282395) (lf 105014166282395)) (node (lf 175926223028272) (lf 7527136365566029725736) (lf 175926223028272) (lf 175926223028272)) (node (lf 778319) (lf 1071931485487235080) (lf 778319) (lf 778319))) (node (node (lf 92918464454789) (lf 3195187) (lf 9003083094431732973676) (lf 92918464454789)) (node (lf 26940786647049) (lf 1135023662652096547) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560226109437932765320) (lf 9371864826031473524794) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 765688905688498188) (lf 7449944167) (lf 7449944167))) (node (node (lf 13892722831) (lf 3490145) (lf 13892722831) (lf 13892722831)) (node (lf 16040419495) (lf 9298059812248247402512) (lf 16040419495) (lf 16040419495)) (node (lf 53331750395921) (lf 950352988990685192) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298226494919463764140) (lf 6567779561946705330196) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080563207) (lf 1144003925214478352) (lf 2080563207) (lf 2080563207)) (node (lf 3825541145) (lf 9371873814539030609944) (lf 3825541145) (lf 3825541145)) (node (lf 1827015) (lf 1062965521945559082) (lf 1827015) (lf 1827015)) (node (lf 1693418338862825528) (lf 1098976176351641650) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 4630618117) (lf 3375377) (lf 8707908131370195288106) (lf 4630618117)) (node (lf 864779649745617040) (lf 1008908582051905594) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1613893) (lf 9371900844932887904296) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 9003074032256896827400) (lf 843877) (lf 843877))) (node (node (lf 2885787659) (lf 3440961) (lf 2885787659) (lf 2885787659)) (node (lf 128105521160357) (lf 6346364587667236257808) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535388872717) (lf 7600977398250670227520) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047028777) (lf 1098955282677366796) (lf 7047028777) (lf 7047028777))) (node (node (lf 26939175837705) (lf 3211631) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416572945) (lf 6862900447727854010392) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912724066449) (lf 1098994316951322636) (lf 114912724066449) (lf 114912724066449)) (node (lf 1958095) (lf 1098959680723877908) (lf 1958095) (lf 1958095))) (node (node (lf 10330573028832560988168) (lf 1008913529116033048) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12819325107) (lf 7084324430306089467934) (lf 12819325107) (lf 12819325107)) (node (lf 729113) (lf 1098994319904112696) (lf 729113) (lf 729113)) (node (lf 17114816755) (lf 1099008062188847212) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1006706695) (lf 3522845) (lf 1062977062656868400) (lf 1006706695)) (node (lf 95119098552453) (lf 1008911880586788928) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 9371810775139363586092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 6789068428839538032652) (lf 1990887) (lf 1990887))) (node (node (lf 5167489035) (lf 3195211) (lf 5167489035) (lf 5167489035)) (node (lf 11611234443) (lf 9297870661063897497616) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629957) (lf 9298077857433082495048) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 9003074034455920082956) (lf 16040960235) (lf 16040960235))) (node (node (lf 936836693155233932) (lf 3391869) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 7852204083) (lf 6862963498122637312024) (lf 7852204083) (lf 7852204083)) (node (lf 102762974726248130400632900) (lf 104464342736958) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 765702107344224292) (lf 16577880243) (lf 16577880243))) (node (node (lf 7969714099905612644488) (lf 927848736225869854) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16913006778) (lf 9298023791147809767454) (lf 16913006778) (lf 16913006778)) (node (lf 1810643) (lf 6051198663690790535176) (lf 1810643) (lf 1810643)) (node (lf 2072813) (lf 936838887815643172) (lf 2072813) (lf 2072813)))) (node (node (node (lf 22541666230281) (lf 3309863) (lf 8707746009480191049784) (lf 22541666230281)) (node (lf 15503532199) (lf 954875276826345539) (lf 15503532199) (lf 15503532199)) (node (lf 99135754527527676485877828) (lf 9371954890327439704108) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 1098966279404814348) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046280383705464964) (lf 3424597) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926403915789) (lf 9371720687753653223440) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644899552838074382) (lf 9372081008709192351820) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429788191944845393964) (lf 8707691943194918322190) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 5704458261) (lf 734173610343907344) (lf 5704458261) (lf 5704458261)) (node (lf 12819308711) (lf 7527136356769936703512) (lf 12819308711) (lf 12819308711)) (node (lf 974931) (lf 950360687451242532) (lf 974931) (lf 974931)) (node (lf 138554908754148) (lf 828755800662409258) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12550627467) (lf 878307491728326696) (lf 12550627467) (lf 12550627467)) (node (lf 12953575583) (lf 9298167906335885885470) (lf 12953575583) (lf 12953575583)) (node (lf 8389402717) (lf 738665108900970504) (lf 8389402717) (lf 8389402717)) (node (lf 17114833089) (lf 9002839860469435924516) (lf 17114833089) (lf 17114833089)))))) (node (node (node (node (node (lf 90117) (lf 2072769) (lf 9003074047650059616292) (lf 90117)) (node (lf 156136825372684) (lf 1008898681950724136) (lf 156136825372684) (lf 156136825372684)) (node (lf 17114325179) (lf 7527046293573482151976) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 9002749773083725561864) (lf 8389369933) (lf 8389369933))) (node (node (lf 79791760533807327459983364) (lf 3244331) (lf 9003056044246666379320) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 1144026466477916236) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 7822284280641524072506) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 6789140486433576091660) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789811215) (lf 3424599) (lf 43432789811215) (lf 43432789811215)) (node (lf 95119232770189) (lf 9297996761853464100880) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125265038) (lf 9371954909019137376334) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639757) (lf 738678309751390228) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 83572884127876) (lf 837759150552727568) (lf 83572884127876) (lf 83572884127876)) (node (lf 16577355943) (lf 9371810764144247308312) (lf 16577355943) (lf 16577355943)) (node (lf 581655) (lf 1099000915631702052) (lf 581655) (lf 581655)) (node (lf 2023543) (lf 97867272699952) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597579) (lf 3227913) (lf 1044928579018031146) (lf 1597579)) (node (lf 8191210140077751713934) (lf 1135001672419401772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581247) (lf 9371810772940340330536) (lf 1581247) (lf 1581247)) (node (lf 2089183) (lf 7674674271766769500168) (lf 2089183) (lf 2089183))) (node (node (lf 110511187435657) (lf 3424565) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339370061833) (lf 1144030866671910996) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302231115) (lf 9298113878533520130106) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 8560054939110678544396) (lf 16577798375) (lf 16577798375))) (node (node (lf 113810124955783) (lf 3309923) (lf 113810124955783) (lf 113810124955783)) (node (lf 16040583335) (lf 9371864802941729341456) (lf 16040583335) (lf 16040583335)) (node (lf 114912858317001) (lf 950340894631034892) (lf 114912858317001) (lf 114912858317001)) (node (lf 1648378493627318350) (lf 765693303735009300) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10671546515) (lf 837753098071392280) (lf 10671546515) (lf 10671546515)) (node (lf 3825541145) (lf 9371954879332323426328) (lf 3825541145) (lf 3825541145)) (node (lf 2023575) (lf 127558314950704) (lf 2023575) (lf 2023575)) (node (lf 8523849851) (lf 1062950677867495480) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 10000343173) (lf 3375385) (lf 1098976173398310960) (lf 10000343173)) (node (lf 303139) (lf 1144021520219095098) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 7379535393577343860780) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 6272532573176966791180) (lf 942183) (lf 942183))) (node (node (lf 11476770955) (lf 3178821) (lf 11476770955) (lf 11476770955)) (node (lf 1044928033423917192) (lf 8264825971336519286800) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 7822347334334842257472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241481) (lf 8560117989505461846028) (lf 15638241481) (lf 15638241481))) (node (node (lf 10035389073414974177288) (lf 3252619) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1369129474381381648) (lf 7822131139562495524888) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 123709085524113) (lf 950352989795991572) (lf 123709085524113) (lf 123709085524113)) (node (lf 1958097) (lf 7231952420594004721684) (lf 1958097) (lf 1958097))) (node (node (lf 101715631349911) (lf 1143997876692082712) (lf 101715631349911) (lf 101715631349911)) (node (lf 12550824091) (lf 9297933719155262193694) (lf 12550824091) (lf 12550824091)) (node (lf 15101272217) (lf 5239505895649074839560) (lf 15101272217) (lf 15101272217)) (node (lf 9372081034555501134010) (lf 8707610890496253411364) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 4764852231) (lf 3490079) (lf 8707691962986127622194) (lf 4764852231)) (node (lf 8412490009117514285188) (lf 1144019869408149568) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512007) (lf 7822338316140471222316) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 738678309214519308) (lf 1925283) (lf 1925283))) (node (node (lf 5167751181) (lf 3408207) (lf 5167751181) (lf 5167751181)) (node (lf 8633913990596238000266) (lf 7600815242275805528080) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8117504253868195217548) (lf 9371900862525073948744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 738668407435853838) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 7852204069) (lf 9297933715856727310360) (lf 7852204069) (lf 7852204069)) (node (lf 134704470204565) (lf 129757338665068) (lf 134704470204565) (lf 134704470204565)) (node (lf 958579) (lf 936838893184614436) (lf 958579) (lf 958579))) (node (node (lf 1269787) (lf 1008913529518686238) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 9371846796239801221150) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056415) (lf 9002677715489687502856) (lf 2056415) (lf 2056415)) (node (lf 69827243663423) (lf 6789203550022498926628) (lf 69827243663423) (lf 69827243663423))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 936839987327270950) (lf 155659)) (node (lf 34636696838159) (lf 1144021519011135528) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564831) (lf 9371720700947792756776) (lf 1564831) (lf 1564831)) (node (lf 15101305037) (lf 765686706665242632) (lf 15101305037) (lf 15101305037))) (node (node (lf 79791760605869320014209028) (lf 3457325) (lf 8707800055974254477374) (lf 79791760605869320014209028)) (node (lf 57727112241189) (lf 1008919579315667022) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 7822320309438543102010) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 9002749775282748817420) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365067) (lf 3391835) (lf 87420906365067) (lf 87420906365067)) (node (lf 11611185293) (lf 7600923328666862616592) (lf 11611185293) (lf 11611185293)) (node (lf 53331750412365) (lf 9372081013107238862932) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676909) (lf 828750302298963988) (lf 15906676909) (lf 15906676909))) (node (node (lf 116558232961156) (lf 900827137522073616) (lf 116558232961156) (lf 116558232961156)) (node (lf 1107986675349635222) (lf 9371846792941266337816) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1827033) (lf 93464058789930) (lf 1827033) (lf 1827033)) (node (lf 2023667) (lf 127554087092272) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1089541) (lf 3244301) (lf 6789203553321033809962) (lf 1089541)) (node (lf 106113677910161) (lf 864793393975787578) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953526433) (lf 8265060171711282511912) (lf 12953526433) (lf 12953526433)) (node (lf 12986944728738600517712) (lf 7674728314962298044424) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379382255801213173892) (lf 3391803) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826477860678565896) (lf 1135030264486920288) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15772262603) (lf 9372080998813587701818) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 801717702841729036) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 3309929) (lf 1187857) (lf 1187857)) (node (lf 130854635782310) (lf 9298113855443775946768) (lf 130854635782310) (lf 130854635782310)) (node (lf 123709085573321) (lf 950350790235832332) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040943823) (lf 8707628896098669903892) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237127) (lf 900827138058944536) (lf 1237127) (lf 1237127)) (node (lf 106115288604825) (lf 7084306415907579953182) (lf 106115288604825) (lf 106115288604825)) (node (lf 729173) (lf 1004403883919212594) (lf 729173) (lf 729173)) (node (lf 8523833459) (lf 936856485370658884) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 11074117765) (lf 3490073) (lf 1071957873766367280) (lf 11074117765)) (node (lf 1351843) (lf 927847087293972544) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 9371783753541599313964) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 8707502790911056789516) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624270987) (lf 3342661) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 6346391609265000529936) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 8265096213702441074752) (lf 130305886871749) (lf 130305886871749)) (node (lf 1049465172316979368) (lf 8707745985290935238668) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 88520417992841) (lf 3449251) (lf 88520417992841) (lf 88520417992841)) (node (lf 11289920815357025861650) (lf 6346436649659320827928) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 696403) (lf 116009483894820) (lf 696403) (lf 696403)) (node (lf 130857723298000) (lf 8781478922788425629716) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 101715094446217) (lf 878294296917508126) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227823600260169882) (lf 7822257243650597011486) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761883) (lf 7674476113383164837896) (lf 761883) (lf 761883)) (node (lf 1711436586065756252) (lf 7231889378995314442276) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 10134610055) (lf 3227941) (lf 9002893911361545863218) (lf 10134610055)) (node (lf 1324114368224616482) (lf 1008916280780783688) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 8486430125394151096454) (lf 7822347323339725979692) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 801728703997820940) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835723) (lf 3178833) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926672416811) (lf 9371702673355143708688) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898083468) (lf 7822347340931912024140) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234301610) (lf 8707628892800135020558) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013756563) (lf 3441023) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460663029796) (lf 7527109335172172431384) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 9002984002601856041108) (lf 950352990869733412) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 958565) (lf 765703206855852070) (lf 958565) (lf 958565))) (node (node (lf 483355) (lf 1144003926154002462) (lf 483355) (lf 483355)) (node (lf 1432179870104240158) (lf 9371864810638310735902) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 2056395) (lf 828750301493657608) (lf 2056395) (lf 2056395)) (node (lf 14093884494345342271550) (lf 8560090981101837107236) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 8560118003799113007142) (lf 1204357)) (node (lf 10551960982613777367054) (lf 900827139401121836) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581121) (lf 9297996775047603634216) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 936823494652854280) (lf 16980353229) (lf 16980353229))) (node (node (lf 92919001325703) (lf 3309873) (lf 9003074065242245660740) (lf 92919001325703)) (node (lf 57728185999399) (lf 1008922875703066708) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906121) (lf 7822338323837052616762) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 7674593209172499939340) (lf 15369543845) (lf 15369543845))) (node (node (lf 113809185431687) (lf 3375457) (lf 113809185431687) (lf 113809185431687)) (node (lf 1062944631225090188) (lf 9371810759746200797200) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412305) (lf 122606285029384) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127590605) (lf 1098966279941685268) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2080579607) (lf 1008895936393117712) (lf 2080579607) (lf 2080579607)) (node (lf 4362543145) (lf 9371864807339775852568) (lf 4362543145) (lf 4362543145)) (node (lf 1728711) (lf 950367284923760682) (lf 1728711) (lf 1728711)) (node (lf 7986913385) (lf 828760198708920370) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4630585349) (lf 3244303) (lf 9002839863767970807850) (lf 4630585349)) (node (lf 123705863905425) (lf 927848738104918074) (lf 123705863905425) (lf 123705863905425)) (node (lf 1614019) (lf 9371873823335123632168) (lf 1614019) (lf 1614019)) (node (lf 15101304993) (lf 8781587002582412951560) (lf 15101304993) (lf 15101304993))) (node (node (lf 7379454317793767399556) (lf 3350935) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716168335497) (lf 1144052856904466556) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634004080183119200394) (lf 8265042170506912530496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047274569) (lf 1044912086343614476) (lf 7047274569) (lf 7047274569))) (node (node (lf 26939175854089) (lf 3244397) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605737) (lf 9372080975723843518480) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448465) (lf 950360685840629772) (lf 14027448465) (lf 14027448465)) (node (lf 1958119) (lf 936830091722620948) (lf 1958119) (lf 1958119))) (node (node (lf 10330428896601853558792) (lf 1008889885857439768) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11585104751532957909018) (lf 9297915704756752678942) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510288921) (lf 1099000916571226162) (lf 6510288921) (lf 6510288921)) (node (lf 16980599027) (lf 1062977066146562152) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221798021) (lf 3440925) (lf 1071964470836232240) (lf 13221798021)) (node (lf 1351717) (lf 954868679756505152) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 7822284272944942678060) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 6272559594774731063308) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 3457353) (lf 1155085) (lf 1155085)) (node (lf 90068884532266470469812234) (lf 7526983229984559317008) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912724033677) (lf 9371954901322555981888) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742763) (lf 9002947933666353479692) (lf 7315742763) (lf 7315742763))) (node (node (lf 720655664502898824) (lf 3187075) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1089973376418857106) (lf 8264898033328603856920) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728659) (lf 14161281072) (lf 1728659) (lf 1728659)) (node (lf 16577896691) (lf 8707800032884510294036) (lf 16577896691) (lf 16577896691))) (node (node (lf 119309428072601) (lf 878307491057238046) (lf 119309428072601) (lf 119309428072601)) (node (lf 16980123821) (lf 7379562407478526738462) (lf 16980123821) (lf 16980123821)) (node (lf 1007643) (lf 639585917098639368) (lf 1007643) (lf 1007643)) (node (lf 16980599021) (lf 801730896981262372) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 7305658333200028598407) (lf 3211559) (lf 8781713126461723738162) (lf 7305658333200028598407)) (node (lf 1384615) (lf 1144024269602144328) (lf 1384615) (lf 1384615)) (node (lf 44535120437257) (lf 9298113870836938735660) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 1044923083876270092) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835717) (lf 3342673) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 7822194185559232315408) (lf 26941055082509) (lf 26941055082509)) (node (lf 100948774286038799349235726) (lf 9371900864724097204300) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788191944845590604) (lf 1062927584633159694) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 204821) (lf 107215269134371) (lf 204821) (lf 204821)) (node (lf 12416606375) (lf 9297996766251510611992) (lf 12416606375) (lf 12416606375)) (node (lf 974937) (lf 122606552743972) (lf 974937) (lf 974937)) (node (lf 139104664576213) (lf 1062940782262845478) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671579275) (lf 837761900606865448) (lf 10671579275) (lf 10671579275)) (node (lf 1581247) (lf 8265096195010743402526) (lf 1581247) (lf 1581247)) (node (lf 1810525) (lf 1062937482117349384) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 7674674287159932289060) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 801734195516145706) (lf 1204359)) (node (lf 8191075032088930599054) (lf 927848737165393964) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1441187619047669808) (lf 7600923341861002149928) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1040479) (lf 6789203534629336137736) (lf 1040479) (lf 1040479))) (node (node (lf 110510650499205) (lf 3227955) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727649128485) (lf 1135023662652096579) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 7822347331036307374138) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 6567806579146423091212) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671480971) (lf 3514795) (lf 10671480971) (lf 10671480971)) (node (lf 12819193999) (lf 9371846788543219826704) (lf 12819193999) (lf 12819193999)) (node (lf 53331750363153) (lf 74772361117704) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 6789140490831622602772) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 1144021517400522768) (lf 10268893331) (lf 10268893331)) (node (lf 466985) (lf 8265096191712208519192) (lf 466985) (lf 466985)) (node (lf 2023647) (lf 1071972721200316458) (lf 2023647) (lf 2023647)) (node (lf 1693418338862694456) (lf 855785095008075832) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 2483200005) (lf 3408145) (lf 8781713122063677227050) (lf 2483200005)) (node (lf 1008894837821472912) (lf 1008913531397734458) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 46734412161093) (lf 9298167911833444024360) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 5460875833932270125068) (lf 876645) (lf 876645))) (node (node (lf 5033271307) (lf 3473729) (lf 5033271307) (lf 5033271307)) (node (lf 128104447385737) (lf 6862873421732043227152) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 7822338327135587500096) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282128667113555558440) (lf 6789203536828359393292) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44531361882121) (lf 3244399) (lf 44531361882121) (lf 44531361882121)) (node (lf 11215908654132547092496) (lf 7084261376612771282968) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101206733) (lf 122606285078542) (lf 15101206733) (lf 15101206733)) (node (lf 17114718439) (lf 6789203541226405904404) (lf 17114718439) (lf 17114718439))) (node (node (lf 10330573028832560971784) (lf 1134996726496591896) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12819325099) (lf 7379472335485979164702) (lf 12819325099) (lf 12819325099)) (node (lf 15101272277) (lf 1099000916973879352) (lf 15101272277) (lf 15101272277)) (node (lf 17114816747) (lf 747687701318516772) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 1071986461069115440) (lf 2617319431)) (node (lf 125905692598437) (lf 1008911876090257472) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 7527172396562072010796) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 7674512144379207122956) (lf 1892547) (lf 1892547))) (node (node (lf 1140957189) (lf 3391821) (lf 1140957189) (lf 1140957189)) (node (lf 15772000427) (lf 9371657637358869921808) (lf 15772000427) (lf 15772000427)) (node (lf 121509793800333) (lf 9371864833728054919240) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846266603) (lf 765699907113009166) (lf 16846266603) (lf 16846266603))) (node (node (lf 936836693155233928) (lf 3416479) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3422855189) (lf 7084324427007554584600) (lf 3422855189) (lf 3422855189)) (node (lf 102762089264516544363790356) (lf 122608298491966) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846315699) (lf 90170691289124) (lf 16846315699) (lf 16846315699))) (node (node (lf 7969822190145161576596) (lf 954870333990141982) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138551351525548) (lf 9371810767442782191646) (lf 138551351525548) (lf 138551351525548)) (node (lf 1810635) (lf 6567707497755597504520) (lf 1810635) (lf 1810635)) (node (lf 2072797) (lf 1044925280483147812) (lf 2072797) (lf 2072797)))) (node (node (node (lf 40133852274697) (lf 3326247) (lf 9002893914660080746552) (lf 40133852274697)) (node (lf 127004935774343) (lf 954875284275494988) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135164195684672269221896) (lf 9372080991117006307372) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 6125057699778824273932) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891648401546) (lf 3473749) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11068262641749675245580) (lf 7084387473004291375120) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 131405532684431) (lf 8265096221399022469198) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016824868412175078228012) (lf 8707745986390446866446) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 172037) (lf 878288798419763216) (lf 172037) (lf 172037)) (node (lf 12416508055) (lf 7600923333064909127704) (lf 12416508055) (lf 12416508055)) (node (lf 679959) (lf 1004403882979688484) (lf 679959) (lf 679959)) (node (lf 138554908754132) (lf 882798996190953514) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 837756402512576650) (lf 918841537642201128) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17114341567) (lf 9371954882630858309662) (lf 17114341567) (lf 17114341567)) (node (lf 794717) (lf 6567779555349635563528) (lf 794717) (lf 794717)) (node (lf 2089185) (lf 8707745998485074772004) (lf 2089185) (lf 2089185)))))) (node (node (node (node (node (lf 155653) (lf 16980385985) (lf 765703199339659302) (lf 155653)) (node (lf 1279072873453092876) (lf 1008913530189774888) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12819325087) (lf 7822194198753371848744) (lf 12819325087) (lf 12819325087)) (node (lf 761933) (lf 747672308155727880) (lf 761933) (lf 761933))) (node (node (lf 79791760605864921497911300) (lf 3309867) (lf 8781713129760258621496) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 1144026463994478659) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 8265006138411358617658) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 7674584201973245181964) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789794827) (lf 3490135) (lf 43432789794827) (lf 43432789794827)) (node (lf 11611234445) (lf 9371783738148436525072) (lf 11611234445) (lf 11611234445)) (node (lf 8781650092016033906830) (lf 9372081009808703979598) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127639725) (lf 765699907515662356) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954846693886673028) (lf 878304191582781456) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855785096216887446) (lf 7822320290746845429784) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 974871) (lf 950352991003951142) (lf 974871) (lf 974871)) (node (lf 1040503) (lf 101165807632432) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1335443) (lf 3293449) (lf 1062942977795948586) (lf 1335443)) (node (lf 88521357598865) (lf 1135014320024813612) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953526433) (lf 7822320299542938452008) (lf 12953526433) (lf 12953526433)) (node (lf 1826975) (lf 8707691939896383438856) (lf 1826975) (lf 1826975))) (node (node (lf 110512261177481) (lf 3506485) (lf 110512261177481) (lf 110512261177481)) (node (lf 57728186064937) (lf 1135030259721961507) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302214667) (lf 9371900854828492554298) (lf 5302214667) (lf 5302214667)) (node (lf 15638257863) (lf 8707628891700623392780) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892706439) (lf 3342691) (lf 13892706439) (lf 13892706439)) (node (lf 16040386703) (lf 9298086833846011674640) (lf 16040386703) (lf 16040386703)) (node (lf 123709085573325) (lf 87970326142988) (lf 123709085573325) (lf 123709085573325)) (node (lf 1648386740300103758) (lf 6567806583544469602324) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 1237139) (lf 878304192119652376) (lf 1237139) (lf 1237139)) (node (lf 12953526441) (lf 9372080980121890029592) (lf 12953526441) (lf 12953526441)) (node (lf 9076798002143725928598) (lf 129756532932656) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389615731) (lf 1071957877122252856) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 11074084997) (lf 3408153) (lf 936849882931986480) (lf 11074084997)) (node (lf 319523) (lf 900827140743299136) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 7822257251347178405932) (lf 125907840344261) (lf 125907840344261)) (node (lf 843843) (lf 639588116121894924) (lf 843843) (lf 843843))) (node (node (lf 13624254603) (lf 3195205) (lf 13624254603) (lf 13624254603)) (node (lf 8560118005452542083208) (lf 9297843639466133225488) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344827939107644646129676) (lf 8265069192104676802624) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638241449) (lf 8707691942095406694412) (lf 15638241449) (lf 15638241449))) (node (node (lf 10035389090457605750796) (lf 3375481) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11215908654132547092496) (lf 8264852997332330070040) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027399313) (lf 116008409235476) (lf 14027399313) (lf 14027399313)) (node (lf 1941737) (lf 7674674278363839266836) (lf 1941737) (lf 1941737))) (node (node (lf 88520954912905) (lf 1144021517937393688) (lf 88520954912905) (lf 88520954912905)) (node (lf 16845856947) (lf 9371720695450234617886) (lf 16845856947) (lf 16845856947)) (node (lf 14564270233) (lf 720652915320127496) (lf 14564270233) (lf 14564270233)) (node (lf 2072701) (lf 765702099828031524) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9597689991) (lf 3522847) (lf 8781478939281100046386) (lf 9597689991)) (node (lf 1026913085091496068) (lf 1144021520621748288) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15503843527) (lf 8265060173910305767468) (lf 15503843527) (lf 15503843527)) (node (lf 1990851) (lf 747685508469276684) (lf 1990851) (lf 1990851))) (node (node (lf 81000834017446539126980612) (lf 3440975) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 7822176171160722800656) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 9298167929425630068808) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943787) (lf 6567779558648170446862) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (node (lf 7852204053) (lf 9371720692151699734552) (lf 7852204053) (lf 7852204053)) (node (lf 9003002018649834406084) (lf 134151156957267) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389566579) (lf 1044925284241702948) (lf 8389566579) (lf 8389566579))) (node (node (lf 253979) (lf 1134996726899245086) (lf 253979) (lf 253979)) (node (lf 69823350956091) (lf 7822338308443889827870) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728715) (lf 738678308946083848) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902529118) (lf 7010564478907416199204) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 1044926379994775590) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 878304193461829676) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2089151) (lf 7084387486198430908456) (lf 2089151) (lf 2089151)) (node (lf 16980386013) (lf 7674611221371986198536) (lf 16980386013) (lf 16980386013))) (node (node (lf 84122371432583) (lf 3178801) (lf 8707800059272789360708) (lf 84122371432583)) (node (lf 31339370061863) (lf 1135020368882270286) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912455598217) (lf 8265042167208377647162) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 6272640659568023879692) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731956875) (lf 3490139) (lf 9731956875) (lf 9731956875)) (node (lf 15906218149) (lf 7822284257551779889168) (lf 15906218149) (lf 15906218149)) (node (lf 44535523155985) (lf 9372081019704308629600) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980484301) (lf 855771900063236116) (lf 16980484301) (lf 16980484301))) (node (node (lf 116558434312324) (lf 918841536031588368) (lf 116558434312324) (lf 116558434312324)) (node (lf 1107989974287171734) (lf 7822338305145354944536) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1777863) (lf 116009885630506) (lf 1777863) (lf 1777863)) (node (lf 17114783975) (lf 129753110380592) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 872488965) (lf 3293453) (lf 8707664936990316838954) (lf 872488965)) (node (lf 123705863954577) (lf 878307492936286266) (lf 123705863954577) (lf 123705863954577)) (node (lf 1597507) (lf 9298077839840896450600) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348696) (lf 8707745983091911983112) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379454313395251101828) (lf 3506491) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335525) (lf 1144037461594194016) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758980235) (lf 7527172407557188288576) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 828739301008605196) (lf 16577781927) (lf 16577781927))) (node (node (lf 9346855575561) (lf 3342697) (lf 9346855575561) (lf 9346855575561)) (node (lf 130853293572238) (lf 9371900831738748370960) (lf 130853293572238) (lf 130853293572238)) (node (lf 14027448521) (lf 950352989259120652) (lf 14027448521) (lf 14027448521)) (node (lf 1958123) (lf 9002776801278559600660) (lf 1958123) (lf 1958123))) (node (node (lf 1253401) (lf 918841536568459288) (lf 1253401) (lf 1253401)) (node (lf 105565532782744) (lf 7527028273677414498334) (lf 105565532782744) (lf 105565532782744)) (node (lf 5973385241) (lf 1062965522482430002) (lf 5973385241) (lf 5973385241)) (node (lf 8523833451) (lf 1062957274937262148) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13221601413) (lf 3522841) (lf 1098979471933243440) (lf 13221601413)) (node (lf 1368227) (lf 927848738507571264) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 7379562415175108132908) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 8781289767206029213708) (lf 1892581) (lf 1892581))) (node (node (lf 11476885643) (lf 3375433) (lf 11476885643) (lf 11476885643)) (node (lf 10994520700901422022666) (lf 6862900443329807499280) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 112713566560397) (lf 9298113881832055013440) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 8781532961585907662860) (lf 1925227) (lf 1925227))) (node (node (lf 88520417976457) (lf 3473785) (lf 88520417976457) (lf 88520417976457)) (node (lf 12550824083) (lf 6862945483724127797272) (lf 12550824083) (lf 12550824083)) (node (lf 1745107) (lf 122606553661476) (lf 1745107) (lf 1745107)) (node (lf 1990771) (lf 9002839851673342902292) (lf 1990771) (lf 1990771))) (node (node (lf 119309428007061) (lf 837759151492251678) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953542829) (lf 8264979101420431556638) (lf 12953542829) (lf 12953542829)) (node (lf 1007699) (lf 8707493781512778776584) (lf 1007699) (lf 1007699)) (node (lf 1711436586065690716) (lf 7674611236765148987428) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 8707800049377184710706) (lf 11208351879)) (node (lf 10847144904496058220550) (lf 1135017065582231587) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 8265069181109560524844) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 828750301762093068) (lf 7315726437) (lf 7315726437))) (node (node (lf 95117487743109) (lf 3211601) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 6862963493724590800912) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028331806735) (lf 9371873843126332932172) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 828740400520232974) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460663029780) (lf 7600896311467144855576) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 9003002017000365523092) (lf 1004396186398179364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958549) (lf 91270202916902) (lf 958549) (lf 958549))) (node (node (lf 3959676955) (lf 1144021518340046878) (lf 3959676955) (lf 3959676955)) (node (lf 12953575611) (lf 7822347315643144585246) (lf 12953575611) (lf 12953575611)) (node (lf 1663131) (lf 855771899257929736) (lf 1663131) (lf 1663131)) (node (lf 17114816759) (lf 8707664933691781955620) (lf 17114816759) (lf 17114816759))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 9002839861568947552294) (lf 1335429)) (node (lf 86441664369572064459407374) (lf 918828887084204067) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356228145) (lf 9371783751342576058408) (lf 35738356228145) (lf 35738356228145)) (node (lf 1135030266232471756) (lf 1044909887320358920) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 110511187370119) (lf 3326257) (lf 8781713142954398154832) (lf 110511187370119)) (node (lf 57727112241161) (lf 1008922871206674499) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 8265060181606887161914) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041038983332) (lf 8707610877302113878028) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10671497359) (lf 3408225) (lf 10671497359) (lf 10671497359)) (node (lf 12819194023) (lf 7527172381168909221904) (lf 12819194023) (lf 12819194023)) (node (lf 53331750395977) (lf 1004392885984198664) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590573) (lf 6272631656766815633428) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1677910023) (lf 1008913528579162128) (lf 1677910023) (lf 1677910023)) (node (lf 4362543129) (lf 7822347312344609701912) (lf 4362543129) (lf 4362543129)) (node (lf 2023635) (lf 950373881993625642) (lf 2023635) (lf 2023635)) (node (lf 7852597305) (lf 936846589766008882) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1409392645) (lf 3293455) (lf 8707746001783609655338) (lf 1409392645)) (node (lf 123708011454617) (lf 954865386523361338) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630403) (lf 8265096200508301541416) (lf 1630403) (lf 1630403)) (node (lf 15101206689) (lf 9002947931467330224136) (lf 15101206689) (lf 15101206689))) (node (node (lf 1138699) (lf 3375425) (lf 1138699) (lf 1138699)) (node (lf 128105521160359) (lf 5829855753602429288464) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 9298059838636526469184) (lf 1679437) (lf 1679437)) (node (lf 7047258185) (lf 1062926485121531916) (lf 7047258185) (lf 7047258185))) (node (node (lf 44531361898505) (lf 3309933) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941055115281) (lf 6198817661073102192664) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085556937) (lf 950367282910494732) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718415) (lf 1062930883168043028) (lf 17114718415) (lf 17114718415))) (node (node (lf 10330573011789929414664) (lf 1008895936929988632) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11585104751532957843482) (lf 9371702681051725103134) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 729161) (lf 1062965522885083192) (lf 729161) (lf 729161)) (node (lf 16980599019) (lf 1071984265401319528) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7231862348606289805445) (lf 3473693) (lf 1062963868517138480) (lf 7231862348606289805445)) (node (lf 3020234789) (lf 954870336271843392) (lf 3020234789) (lf 3020234789)) (node (lf 8412634141899923931268) (lf 8265006130714777223212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 666609713886167052) (lf 1876131) (lf 1876131))) (node (node (lf 1140957195) (lf 3490121) (lf 1140957195) (lf 1140957195)) (node (lf 10994736881380117200906) (lf 7822131135164449013776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510062301325) (lf 9372081002112122585152) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449960523) (lf 8707908114877520871436) (lf 7449960523) (lf 7449960523))) (node (node (lf 7674566190327676371080) (lf 3219847) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825623077) (lf 9297915701458217795608) (lf 3825623077) (lf 3825623077)) (node (lf 1744981) (lf 14966587440) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 9002947938064399990804) (lf 16846332147) (lf 16846332147))) (node (node (lf 119309428007049) (lf 900827138461597726) (lf 119309428007049) (lf 119309428007049)) (node (lf 12886425772) (lf 7822284265248361283614) (lf 12886425772) (lf 12886425772)) (node (lf 104576584825608356753915930) (lf 7674485120582419595272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549869) (lf 828752495148138532) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1122313) (lf 3227943) (lf 9003074055346641010738) (lf 1122313)) (node (lf 11342766215) (lf 954875276826345507) (lf 11342766215) (lf 11342766215)) (node (lf 57729259970569) (lf 9371900847131911159852) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 1062937482385784844) (lf 7852630117) (lf 7852630117))) (node (node (lf 774698310208405636) (lf 3375445) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926672416805) (lf 8264916043329066860560) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465358) (lf 9298167931624653324364) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788191944845590572) (lf 8707664921597154050062) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5704458261) (lf 123158389325859) (lf 5704458261) (lf 5704458261)) (node (lf 12416606359) (lf 9371783742546483036184) (lf 12416606359) (lf 12416606359)) (node (lf 729111) (lf 950357388916310052) (lf 729111) (lf 729111)) (node (lf 139104664461525) (lf 93469226172458) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12550660251) (lf 878304193193394216) (lf 12550660251) (lf 12550660251)) (node (lf 12953575583) (lf 9298113863140357341214) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 1098966279136378888) (lf 6510321749) (lf 6510321749)) (node (lf 2089213) (lf 8560118002699601379364) (lf 2089213) (lf 2089213))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 828755793683021866) (lf 1597575)) (node (lf 8191210140627843104918) (lf 954870334929666092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926222979120) (lf 7822284270745919422504) (lf 175926222979120) (lf 175926222979120)) (node (lf 778271) (lf 7674647250169005228040) (lf 778271) (lf 778271))) (node (node (lf 92919001325701) (lf 3277107) (lf 92919001325701) (lf 92919001325701)) (node (lf 31338833158153) (lf 1135023667417153620) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769480) (lf 8265069188806141919290) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986864231) (lf 6789167508031340363788) (lf 7986864231) (lf 7986864231))) (node (node (lf 113810124955787) (lf 3539297) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040583339) (lf 7600977371862391160848) (lf 16040583339) (lf 16040583339)) (node (lf 12396576851988690042896) (lf 122604673695752) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 69826438324303) (lf 7674584206371291693076) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671562903) (lf 878288798956634136) (lf 10671562903) (lf 10671562903)) (node (lf 466969) (lf 9298113859841822457880) (lf 466969) (lf 466969)) (node (lf 1826967) (lf 1098994318964588586) (lf 1826967) (lf 1826967)) (node (lf 1693418338057388088) (lf 882806692772347960) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4630683653) (lf 3457297) (lf 9003074050948594499626) (lf 4630683653)) (node (lf 1008911880453079192) (lf 1135009371618508858) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926681079912863791333380) (lf 9371954888128416448552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 720654015100207116) (lf 942181) (lf 942181))) (node (node (lf 2885804043) (lf 3506497) (lf 2885804043) (lf 2885804043)) (node (lf 128105521160329) (lf 7084234350616960499728) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551661581) (lf 8265060184905422045248) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257865) (lf 8707664920497642422284) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398541) (lf 3309935) (lf 44533509398541) (lf 44533509398541)) (node (lf 1369129474381414440) (lf 7379409281792660979736) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 123709085556881) (lf 950352989393338382) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718415) (lf 7674647256766074994708) (lf 17114718415) (lf 17114718415))) (node (node (lf 84122774184073) (lf 1135014318682636312) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325083) (lf 7527046288075924013086) (lf 12819325083) (lf 12819325083)) (node (lf 14564368585) (lf 1044942872669478980) (lf 14564368585) (lf 14564368585)) (node (lf 17114816699) (lf 6567788577942053109796) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4764803079) (lf 3408159) (lf 1099008059235991600) (lf 4764803079)) (node (lf 125905424130181) (lf 1008913531800387648) (lf 125905424130181) (lf 125905424130181)) (node (lf 5302198343) (lf 8265042159511796252716) (lf 5302198343) (lf 5302198343)) (node (lf 1892515) (lf 8707529812508821061644) (lf 1892515) (lf 1892515))) (node (node (lf 3020038157) (lf 3457357) (lf 3020038157) (lf 3020038157)) (node (lf 129205167038635) (lf 6346436645261274316816) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886822541) (lf 9371873840927309676616) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 87970460073998) (lf 15906726091) (lf 15906726091))) (node (node (lf 936836693155217544) (lf 3441021) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 7852154917) (lf 7527046284777389129752) (lf 7852154917) (lf 7852154917)) (node (lf 102762974726248130400632852) (lf 107762877620292) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 801730904363253796) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7969822186296669536392) (lf 1008893184392323102) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16912957612) (lf 7822320294045380313118) (lf 16912957612) (lf 16912957612)) (node (lf 2056413) (lf 6789068426640514777096) (lf 2056413) (lf 2056413)) (node (lf 16980549869) (lf 1062939679261065252) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 40134926016521) (lf 3457321) (lf 8560226100085774745656) (lf 40134926016521)) (node (lf 1368199) (lf 1008918479804039244) (lf 1368199) (lf 1368199)) (node (lf 99135754527523827993837576) (lf 7379562422871689527354) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852564517) (lf 6272631652368769122316) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828891447050372) (lf 3490133) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11068532857727317475340) (lf 7379535378184181071888) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8781650092566125297862) (lf 9298113889528636407886) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788191944442740780) (lf 8707800029585975410702) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 696341) (lf 878294295977984016) (lf 696341) (lf 696341)) (node (lf 16577405095) (lf 7822284261949826400280) (lf 16577405095) (lf 16577405095)) (node (lf 778311) (lf 1062965521542905892) (lf 778311) (lf 778311)) (node (lf 134706416615636) (lf 1044928582776586282) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 156132396138508) (lf 927848736896958504) (lf 156132396138508) (lf 156132396138508)) (node (lf 140200686117023) (lf 9372080983420424912926) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820749) (lf 6789140484234552836104) (lf 6241820749) (lf 6241820749)) (node (lf 2089153) (lf 8707800041680603316260) (lf 2089153) (lf 2089153)))))) (node (node (node (node (node (lf 90119) (lf 1843393) (lf 8707628905994274553894) (lf 90119)) (node (lf 156136825323532) (lf 1134999476013858856) (lf 156136825323532) (lf 156136825323532)) (node (lf 17114325179) (lf 8264916056523206393896) (lf 17114325179) (lf 17114325179)) (node (lf 1024093) (lf 7674593206973476683784) (lf 1024093) (lf 1024093))) (node (node (lf 79791760605869319544422404) (lf 3326251) (lf 9003074058645175894072) (lf 79791760605869319544422404)) (node (lf 31338833174565) (lf 1144026468625399884) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 9298023806540972556346) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 8707601870102859120652) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961593089371192508422) (lf 3539287) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 15906218155) (lf 7379562399781945344016) (lf 15906218155) (lf 15906218155)) (node (lf 1712209) (lf 9298167936022699835476) (lf 1712209) (lf 1712209)) (node (lf 16980484325) (lf 87970862727188) (lf 16980484325) (lf 16980484325))) (node (node (lf 116558434312338) (lf 864780748316999696) (lf 116558434312338) (lf 116558434312338)) (node (lf 1107989974287270054) (lf 8265042148516679974936) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 103367511432038938879508502) (lf 91265035534374) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 974951) (lf 107762877497392) (lf 974951) (lf 974951)))) (node (node (node (lf 1597587) (lf 3326217) (lf 1071950177184907306) (lf 1597587)) (node (lf 106113677910169) (lf 1144008874291871788) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581241) (lf 9371846801737359360040) (lf 1581241) (lf 1581241)) (node (lf 1843297) (lf 9002839845076273135624) (lf 1843297) (lf 1843297))) (node (node (lf 110512261243017) (lf 3522869) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727649128457) (lf 1135030262339436640) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291179273090748661770) (lf 9298167921729048674362) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257831) (lf 8781415867995595816972) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892837519) (lf 3211625) (lf 13892837519) (lf 13892837519)) (node (lf 16040583311) (lf 9371873810140984098832) (lf 16040583311) (lf 16040583311)) (node (lf 14027448525) (lf 950349690724188172) (lf 14027448525) (lf 14027448525)) (node (lf 1648386740300070990) (lf 6789167512429386874900) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 10671546503) (lf 864780748853870616) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 6346436652957855711262) (lf 12953526425) (lf 12953526425)) (node (lf 1777753) (lf 134154579509296) (lf 1777753) (lf 1777753)) (node (lf 8389615723) (lf 1098979474886524984) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13221568645) (lf 3424537) (lf 1044936275599491120) (lf 13221568645)) (node (lf 352291) (lf 918839888039215168) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 8264979109117012951084) (lf 112713432342661) (lf 112713432342661)) (node (lf 843811) (lf 7231763265011608305676) (lf 843811) (lf 843811))) (node (node (lf 10403045515) (lf 3227973) (lf 10403045515) (lf 10403045515)) (node (lf 1044936279962468488) (lf 9371630615761105649680) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912724082885) (lf 9298086860234290741312) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108474212521) (lf 8781478918390379118604) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 79724190736521) (lf 3408249) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 9297870665461944008728) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 1062965520469164052) (lf 15101206673) (lf 15101206673)) (node (lf 1941713) (lf 8560117993903508357140) (lf 1941713) (lf 1941713))) (node (node (lf 101715631349909) (lf 756694358199435294) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550758555) (lf 7084387480700872769566) (lf 12550758555) (lf 12550758555)) (node (lf 761931) (lf 6272523563778688778248) (lf 761931) (lf 761931)) (node (lf 14020088513050675347548) (lf 6567806592340562624548) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11208302727) (lf 3178789) (lf 9002839868166017318962) (lf 11208302727)) (node (lf 1026915284114751620) (lf 918844288233209928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893165191) (lf 9298077842039919706156) (lf 13893165191) (lf 13893165191)) (node (lf 1990819) (lf 765699906978791436) (lf 1990819) (lf 1990819))) (node (node (lf 95117487743115) (lf 3457359) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055131685) (lf 8264898028930557345808) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 9371954905720602493000) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846250155) (lf 8707601871202370748430) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 7852040213) (lf 7084387477402337886232) (lf 7852040213) (lf 7852040213)) (node (lf 8117540287063797563540) (lf 134155385176180) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566549) (lf 1062939682751217700) (lf 8389566549) (lf 8389566549))) (node (node (lf 221203) (lf 1134993975838007326) (lf 221203) (lf 221203)) (node (lf 69823350956063) (lf 8265060166213724373022) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 765699906710355976) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902398014) (lf 7231925407792333471780) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1062940778772693030) (lf 1106053)) (node (lf 10551960982613777399830) (lf 864785697394393132) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 7822257249148155150376) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 8707628889501600137224) (lf 14832804045) (lf 14832804045))) (node (node (lf 92918464454791) (lf 3211569) (lf 9002947964452679057476) (lf 92918464454791)) (node (lf 26940786663433) (lf 1144027568137027662) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906181) (lf 9298059835337991585850) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 747674507178983436) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365063) (lf 3539291) (lf 87420906365063) (lf 87420906365063)) (node (lf 130303739076749) (lf 8265006115321614434320) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 950336496316022792) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484269) (lf 882793497827508244) (lf 16980484269) (lf 16980484269))) (node (node (lf 1237015) (lf 954852740864573456) (lf 1237015) (lf 1237015)) (node (lf 1107989973884518550) (lf 8265060162915189489688) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 2023641) (lf 950357389318963242) (lf 2023641) (lf 2023641)) (node (lf 2089207) (lf 130852622024752) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1409359877) (lf 3326221) (lf 9002812842170206535722) (lf 1409359877)) (node (lf 123708011454623) (lf 900827140340645946) (lf 123708011454623) (lf 123708011454623)) (node (lf 565315) (lf 9371864816135868874792) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 8560226073697495678984) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7379454317793297612932) (lf 3211583) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 92919941079177) (lf 1144037463741677664) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772278987) (lf 7600959383852160712768) (lf 15772278987) (lf 15772278987)) (node (lf 15503777959) (lf 882782497342357516) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854093) (lf 3178861) (lf 26939175854093) (lf 26939175854093)) (node (lf 130854635782286) (lf 9298167898639304491024) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912858284177) (lf 76971384373260) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114718439) (lf 801722100888240148) (lf 17114718439) (lf 17114718439))) (node (node (lf 31337759301641) (lf 927848735823216664) (lf 31337759301641) (lf 31337759301641)) (node (lf 1531963) (lf 7822176178857304195102) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 1062972119552196658) (lf 6510288969) (lf 6510288969)) (node (lf 8523833403) (lf 1044949473497514064) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074183301) (lf 3375389) (lf 936856480001851440) (lf 11074183301)) (node (lf 1400995) (lf 954868679756480547) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 7527136367765052981292) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 720657313635139596) (lf 1925349) (lf 1925349))) (node (node (lf 13624500363) (lf 3408201) (lf 13624500363) (lf 13624500363)) (node (lf 10994736881380184383522) (lf 7084261372214724771856) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130305886871693) (lf 9371900858127027437632) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 8707800028486463782924) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697043081) (lf 3506553) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308986035) (lf 7084306412609045069848) (lf 16308986035) (lf 16308986035)) (node (lf 1728707) (lf 122606687879206) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 8707745989688981749780) (lf 7852679219) (lf 7852679219))) (node (node (lf 101715631349897) (lf 878304192522305566) (lf 101715631349897) (lf 101715631349897)) (node (lf 16980123835) (lf 9297996769550045495326) (lf 16980123835) (lf 16980123835)) (node (lf 1007691) (lf 8781280757807751200776) (lf 1007691) (lf 1007691)) (node (lf 1711436585663037532) (lf 8707628904894762926116) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 9002947954557074407474) (lf 13355835527)) (node (lf 10847144904496058220550) (lf 1135017065582231619) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259986953) (lf 9298086849239174463532) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 882793497290637324) (lf 7852597349) (lf 7852597349))) (node (node (lf 112709673787525) (lf 3244369) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403964965) (lf 7084324422609508073488) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197556295) (lf 8265096220299510841420) (lf 61028197556295) (lf 61028197556295)) (node (lf 59930564993069) (lf 882783596853985294) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 1387172460662915092) (lf 7822257240352062128152) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 729171) (lf 90165523906596) (lf 729171) (lf 729171)) (node (lf 8389566565) (lf 828753601639153702) (lf 8389566565) (lf 8389566565))) (node (node (lf 3959644171) (lf 774711505823563816) (lf 3959644171) (lf 3959644171)) (node (lf 12953575611) (lf 8265069173412979130398) (lf 12953575611) (lf 12953575611)) (node (lf 2056347) (lf 936836692550746120) (lf 2056347) (lf 2056347)) (node (lf 17114816703) (lf 8781451909986754379812) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 8707745999584586399782) (lf 1597573)) (node (lf 88521357615247) (lf 918828892922937388) (lf 88521357615247) (lf 88521357615247)) (node (lf 175926223028280) (lf 7379562412976084877352) (lf 175926223028280) (lf 175926223028280)) (node (lf 794719) (lf 1062924286098276360) (lf 794719) (lf 794719))) (node (node (lf 84122371432581) (lf 3162419) (lf 9003074085033454960744) (lf 84122371432581)) (node (lf 31339370061861) (lf 1008922877850550356) (lf 31339370061861) (lf 31339370061861)) (node (lf 7969930299079227113608) (lf 9298077849736501100602) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 8781397853597086302220) (lf 1892455) (lf 1892455))) (node (node (lf 113810124972175) (lf 3440993) (lf 113810124972175) (lf 113810124972175)) (node (lf 11476983951) (lf 8265042144118633463824) (lf 11476983951) (lf 11476983951)) (node (lf 44535388905489) (lf 1004393985495842824) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127393965) (lf 738671705970737172) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080563219) (lf 1135014318145765392) (lf 2080563219) (lf 2080563219)) (node (lf 532537) (lf 8265069170114444247064) (lf 532537) (lf 532537)) (node (lf 1728663) (lf 1044951123436044330) (lf 1728663) (lf 1728663)) (node (lf 1693418338862825560) (lf 1062947379332612146) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 2483134469) (lf 3326223) (lf 8707800044979138199594) (lf 2483134469)) (node (lf 123708011454609) (lf 954870335869190202) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663171) (lf 9298113868637915480104) (lf 1663171) (lf 1663171)) (node (lf 8302034753247350751392) (lf 8781713103371979554824) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1006739467) (lf 3408193) (lf 1006739467) (lf 1006739467)) (node (lf 101716168319113) (lf 6198790635077291409424) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162629) (lf 9371846814931498893376) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047258153) (lf 1071933684510490636) (lf 7047258153) (lf 7047258153))) (node (node (lf 44533509398543) (lf 3342701) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416605713) (lf 6346391613663047041048) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027432137) (lf 1044951121422778380) (lf 14027432137) (lf 14027432137)) (node (lf 2089199) (lf 1071938082557001748) (lf 2089199) (lf 2089199))) (node (node (lf 10330573028832560988180) (lf 1008889885857701912) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11585104749883086422042) (lf 6862963501421172195358) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 5973286937) (lf 1062972119954849848) (lf 5973286937) (lf 5973286937)) (node (lf 16980598971) (lf 1099005863165591656) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1105927) (lf 3490077) (lf 1071971067906097200) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 1008911876090232867) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 9298023798844391161900) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 6567707499954620760076) (lf 1925351) (lf 1925351))) (node (node (lf 3020005387) (lf 3162443) (lf 3020005387) (lf 3020005387)) (node (lf 12550774955) (lf 8264852992934283558928) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323533) (lf 8265060189303468556360) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960491) (lf 8781713105571002810380) (lf 7449960491) (lf 7449960491))) (node (node (lf 936828446616682632) (lf 3375485) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3825623061) (lf 9371702677753190219800) (lf 3825623061) (lf 3825623061)) (node (lf 64327135043605) (lf 122607895838776) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 9003074038853966594068) (lf 16443662515) (lf 16443662515))) (node (node (lf 6789122479188201341064) (lf 918841536971112478) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138551351525548) (lf 8265006123018195828766) (lf 138551351525548) (lf 138551351525548)) (node (lf 1827037) (lf 8707502788712033533960) (lf 1827037) (lf 1827037)) (node (lf 2072821) (lf 882795691481890852) (lf 2072821) (lf 2072821)))) (node (node (node (lf 13745036271621) (lf 3260711) (lf 8560172056890246201400) (lf 13745036271621)) (node (lf 11342766215) (lf 954875282128011340) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874249) (lf 9298167914032467279916) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 1071944681640542220) (lf 7315693637) (lf 7315693637))) (node (node (lf 918813498284261508) (lf 3391829) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59926672416781) (lf 9297933711458680799248) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929432590) (lf 9371954907919625748556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429720636300764741676) (lf 9002812826777043746830) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46730922074117) (lf 878285499884830736) (lf 46730922074117) (lf 46730922074117)) (node (lf 16577405107) (lf 7379562404179991855128) (lf 16577405107) (lf 16577405107)) (node (lf 680007) (lf 1004400584444756004) (lf 680007) (lf 680007)) (node (lf 1135041812513980628) (lf 801734202898137130) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12550627475) (lf 864783498371137576) (lf 12550627475) (lf 12550627475)) (node (lf 17114341567) (lf 9371900839435329765406) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 6125057697579801018376) (lf 6510321741) (lf 6510321741)) (node (lf 17114833121) (lf 8707691955289546227748) (lf 17114833121) (lf 17114833121))))) (node (node (node (node (lf 1204363) (lf 3178761) (lf 882798990016774186) (lf 1204363)) (node (lf 8191210140627843104910) (lf 1135001672419213347) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575609) (lf 8265006128515753967656) (lf 12953575609) (lf 12953575609)) (node (lf 1843423) (lf 8707664918298619166728) (lf 1843423) (lf 1843423))) (node (node (lf 110511187370117) (lf 3309875) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999397) (lf 1144030862041055267) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443753096) (lf 9371873833230728282170) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927751) (lf 7231889365801174908940) (lf 7449927751) (lf 7449927751))) (node (node (lf 13892706443) (lf 3162467) (lf 13892706443) (lf 13892706443)) (node (lf 16040419471) (lf 8265060158517142978576) (lf 16040419471) (lf 16040419471)) (node (lf 12396644407632502292496) (lf 950373879711924232) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 69826438291535) (lf 8707601874500905631764) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10268893319) (lf 837753097467224088) (lf 10268893319) (lf 10268893319)) (node (lf 4362543145) (lf 9371900836136794882072) (lf 4362543145) (lf 4362543145)) (node (lf 2023623) (lf 116010825220144) (lf 2023623) (lf 2023623)) (node (lf 1693417238545760312) (lf 936849888300892216) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 4630814725) (lf 3490065) (lf 828760191729549360) (lf 4630814725)) (node (lf 1008911880453079184) (lf 1135014320964337722) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926681115941660810297348) (lf 9372080988917983051816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827459) (lf 6051171644292049518604) (lf 827459) (lf 827459))) (node (node (lf 9597722763) (lf 3522881) (lf 9597722763) (lf 9597722763)) (node (lf 828755251310133384) (lf 7379382255796850196496) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344827939109294114947140) (lf 9298077853035035983936) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257833) (lf 9002812825677532119052) (lf 15638257833) (lf 15638257833))) (node (node (lf 44533509398537) (lf 3342703) (lf 44533509398537) (lf 44533509398537)) (node (lf 1369121227708629008) (lf 7526983234382605828120) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14027432081) (lf 950349691261059092) (lf 14027432081) (lf 14027432081)) (node (lf 1958125) (lf 8707664924895688933396) (lf 1958125) (lf 1958125))) (node (node (lf 101715094462613) (lf 1143997876691820568) (lf 101715094462613) (lf 101715094462613)) (node (lf 16845889723) (lf 7822194193255813709854) (lf 16845889723) (lf 16845889723)) (node (lf 14564368537) (lf 1099008065611399276) (lf 14564368537) (lf 14564368537)) (node (lf 16846315707) (lf 6789149506826970382372) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1543626759) (lf 3440927) (lf 7231952437086679138354) (lf 1543626759)) (node (lf 774711505958748292) (lf 1135012670153392192) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893181639) (lf 9298059827641410191404) (lf 13893181639) (lf 13893181639)) (node (lf 1990891) (lf 8781316788803793485836) (lf 1990891) (lf 1990891))) (node (node (lf 5167521805) (lf 3490125) (lf 5167521805) (lf 5167521805)) (node (lf 12550758539) (lf 7084306408210998558736) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629901) (lf 8265096218100487585864) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726059) (lf 936836692953399310) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 3473789) (lf 3422724115) (lf 3422724115)) (node (lf 7852154901) (lf 7822194189957278826520) (lf 7852154901) (lf 7852154901)) (node (lf 119311307415701) (lf 114359947386960) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 828752502127525924) (lf 2007157) (lf 2007157))) (node (node (lf 7969822190145161576584) (lf 1008895937332641822) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16913006764) (lf 8265042151815214858270) (lf 16913006764) (lf 16913006764)) (node (lf 1810587) (lf 7674512142180183867400) (lf 1810587) (lf 1810587)) (node (lf 16980484317) (lf 1071946878650023972) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 40134926082057) (lf 3162411) (lf 9002947957855609290808) (lf 40134926082057)) (node (lf 1892519) (lf 1135019269370642508) (lf 1892519) (lf 1892519)) (node (lf 99135754527527676485877768) (lf 7527136375461634375738) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6778560549) (lf 738667307924226060) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891648401540) (lf 3539285) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11068532859376786243596) (lf 7822257235954015617040) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8191291231262545068174) (lf 9371900865823608832078) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726093) (lf 9002947934765865107470) (lf 15906726093) (lf 15906726093))) (node (node (lf 117108257235091) (lf 774708755769425936) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819259559) (lf 8265006119719660945432) (lf 12819259559) (lf 12819259559)) (node (lf 778263) (lf 1062972118612672548) (lf 778263) (lf 778263)) (node (lf 1135041812513980628) (lf 1062942981286101034) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1279072873453092876) (lf 1008898681950502947) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1564859) (lf 6862963506918730334248) (lf 1564859) (lf 1564859)) (node (lf 8389369941) (lf 7674584199774221926408) (lf 8389369941) (lf 8389369941)) (node (lf 17114603713) (lf 9002947946860493013028) (lf 17114603713) (lf 17114603713)))))))
set_option maxRecDepth 524288 in
private def p39208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc943a546db9c62384c12586cf0da638cc7068301221a097c715804b1b96139418f84bd15e10c3e718824b0d220984132802b0096014c0278dcb1c56377c36d86d3061d1b6e7188677097a10bc37b89331026231c87f430f86023832065c283019638743778e2306ae0d6436d86ab1bbe38d470682e504b20c2c186830f1b9638c443f88810da6202c407892f10e6449c37b86390cda09ac71782b11c0d00261a5800904d11bbe37783010e9d21de49786f68e9f44cc377c6ef057238bc1568e0701963874141874f0056012c029825d009e377c1af8e3510ee44ac706487782be38ac338842f0d3621dc36f87dd0e3212d4135887110e6202c40788c3113211041a585550e9a1df243bce2b1b9638c427284bd142d1d3e37782b91c5e0ab4703869b019638741418e130496099c335868d0d261a447188e2b1c6a10bc3a788771c1a248406180f502560cfc448826b124b204c43a49218496099c3498e2b0d1a38c47098dcb09ca12f48818af090ef1b743698887102b192c40d89248ddf384c12582e50dde44c470646ef85ca0ae471782ad1c0e1a6c0658e1d0506092c3778e33102a099c335868d0d261a447188e2b1c6a1b3c217874f0c96448c4904815857238bc1568e070d36032c70e82831c26012c12e804f1b96377c17b835f02be38c471a87dd0ef209ac3a68877102a0d2a377c2e5055a381c0658e1d0506092c18f8dd500c209a443888731016203c461880d1132248437782670056012c029804f1b9638ac6ef80b7085e057c00646ef857238bc1568e070d36032c70e866b0d1a1a4c3488e311c5638d4217874f0c960d2c3b686ef000a1102355c24b06ae0d646ef86ab1c69449e25a84bd0dc638aa36dc24b06ae0d646ef8e3506021aae027869104cd13ee21a806f09f61aac23540cb9c26092c8938ddf009e059c06582670ca21a341a98e310db644fc175913ca27f0a0c19e888d101621fc36e913d8782383236ec6d3059d1b6e8938ddf0496013c06582670ca2059c1a98e1307820ee47068e292256105471140cb8602032c8998e2288431b6c36e85f081970c04706830f10fe202c446842105ca0a0c70983b901950c3e172830f1c2510861808e0d05ca449c6ef913306160c346e58e3101721b4c169805790fe2204405880f111a21cc711816704960d4c3ad87590cca013c1418e1300ae0dfc065ce29082a0cf202bcd1f1a42381c134805700c200a46ea80cb018e17c40c1818b034216fc308838d03be10841ec51339c1a0b9414191331c2544ee438895311190a063348029050219a4014879103560e32893d1271c1a44e61809137849644dc327865107820d4c00f82e2a26f092c133801100260f041a9865f05c544d61e0911ca2630ba41758dcb1c62012c3468266a24f0a0c709912705ca44c47119133855a0ae47038e2f0d3609ac439880f11020c3e89482cf1b961b4c1878e30a263096c1b28e35225f1d5c896c7d70ef1449e8958e2306ca449c71a512b8506384c12582ad0572381c717869b04d621cc40788812252372c02582670d1a38c436982eb059d44a605c82e90599449e1418e1304961a443ab8267002e00ac02580531b9638ac05c82e9059a21fc440880b101e21cc89382731c0d449e217826b0c721a5c35091010cd238cc25e86d91c614496439889d92aa220240ac8151139448e407887304d5448621980530d26115288fc43300a61a4c22b511d8dbe0b8a88dc24504d544664a9887ea22f183c27044eb8b220e32272c4eb0bb6139288ac4ad09cd20b6488882ca227250c46351118eae0d4a138c24504e1443e125825ea21b092c029869304c5442e4a1886a942f285c1ab835b1c4637fc13382611c260ae41568a151c5d442637480cf05c5441e0b3875707820d4a882c6910eae0d4c0098266a2071ac450b82670d1a286618f874a942b381c148869b142a28640158053009e38ac6ef86712202202c438826aa203230c87fc17d088143f637b887f12a624ba578cdcb1baa055c0978af0a1f718242dd8636a1f3091c030826ca1ef259c42d50df80b6437a87ac0cf0be143ce2c58589018e032c2f850f18f0a1e7420d90ef9292252c45c50ed929a234e4a088d28a87187c2e085430c6d43ae30f854d0b761692701c291050a38026eccdd91bc60d6c7014dd986be0d746ec50e98c3e149425484fea1cf1884862448f9fba12dc7ec4485891e12142d250e58f821efc33450e38e2a088c870c1f30051437e34d826e893f127c2c684988dc710cc2b1868f08b11b8637186e10be143762e281dca1b717140ef50d9922a435e4ad88f6a1ab07fc869c8f91296214a868c5fb03fe18ac867c851219b256c48a50cb89461302864c4b10a0915fe2c2857f0fcd148e310845f0952148c27f50c785ae0cba295c61f0a56431622f8502a18712a427050c1837242fe42d8967108542f630e81ed0f5e084485dc7e72173218c48d896ea16f1e4433450b583d60eca859c6e90be107860f0859103ad42c61e380cd05c51486239843d0a4223144aa88eca15f1b4c37a4715834607c41114713872e105a381c7030e2619a2382c7050e2a19a2856c1f5043942ae053849aa153185c2d485f50c59429e10e81f1030542962fb85190981428e2fb86170a3242862d98628818b030406285f0a13f013c133509d8486095a84dc04901ed) (ReplayFast.packedGroup 6 0xebc414865f0c9e015c6ff81bf1c3a0d748968e34869303fc71481bf1c3a0ec4706824f075e384c02b8dff0486381c14283491baa0c7c71986a104d621c44a9892f10ce0f5c6e582cf105238c4366867905ea0efa1ebc0571bfe0a140df8e1d04860bcc01b825706b60d74335867f0cf2377c1eb8e348693384c02b8dff1c0e0a140df8e1d01fe38a41d88e0d075e090c0808061066209a4372887110e6254c4aa8867101a1b8c1a488291b9600dc05b82570c7e0032414c24f01860c1417146e3849e015c6ff82f32282030c6e5441f84860ec417786dc81ff03fc02b8dff1c260a5c1428e2306f2381a188c311105103fe0df8e1d00ae37fc12180ff1c0e0c5419183211c2638347198dd505ce1b5c8ab8883110e250c459886b126e0d6c1ae8ddf1c6a0efc335867f0cf20f5e7158e310ac6448a1dfc1bf1c3a015c6ff835d1c6a0d6c6ef824304ae00ac01f84591c5638c4371833b896a1bda07fc0571bfe090c19d8e0d01fe38c433c86d305de09b44a1888305a2000c0038257229e09a2136c24310d621d412b800104d103fe19d8e0d00ae37fc07f82e71c2503fe1eb83bf077a0ebc19d8e0d037e387402b8dff048609b41ad835d12a6377c71a886701fe116412b43d7837e387402b8dff06ba0d5471a8e230fba107c1ec433b80ae37fc127831d1c2638cc350911b10e2254c497886706760bcc17a8dcb1c620eec167433b9c6606fc70e80571bfe090c1ae83551c6a388c1dd841f067638c433c86cf0dee095c25a803f22090cee18387dd07ad06fe0df9158859f1b7c061830905c5032e19d80cb10d106fe89e83af078a0f0c70980571bfe0b9c0df8e23052e090c68f8d2106c20d8c6ef8e35228603fc12b886712a621fc89486dd059e372c71886cd229a0c443ee86890e3103fe02b8dff1a3e34848af40fb81f6004407f515f8cfe19e47158e3100a2132c371515d82ce060a8acc1bf1c46015c6ff836106c6377c71a825122b1456e3478778a2af1b5c8ab515982ce44428abc0bd05a1455630485689053012407e882907bd454e2f880c5099a03f28a8c9111191453e87f8866a29b133c26f85f0a297071c1d6514982ce451e0248182a28b13342f851378da61bea89ac6a30cd144ce2318028837f015c6ff8e13037e0a1489942cd885e155c21f41bf86e606fa0e6c0bd227d06fe7038e1304a2015c6ff82431a3e348489b895310ce44d48a2825700560004001803f007600dc7158ddf1b9610cc0b38183031607340df81c70ac20b34328875b0eb203142d2802908c601bc22a84cd0be20f0c0fd837104410b360b3825100ae37fc1218353075e0f041348e0d10e62274166514580ae37fc33e8e350eae451289ac25100ae37fc17282f305ce0bd46e58e0d1c62030c89a514580ae37fc33586791c621f743bc514380ae37fc015803f007638ac6ef856302ce062a22cc68900ae37fc015803f007600dc7158ddf1b9610cc2b18458a26f381c709887f10e2015c6ff8243226e09a432086a1000e01847198dd5228a0b448a1514580ae37fc1739143863e3832136c87f10e20b3c1668641000e09b28a0c0571bfe0b9417382e31c1944fe12182e7059944de02b8dff04860dcc703828504d544ce1b98e06a26316f42d2512f80a2158c0c5512b8e0219a2893c7c50da619e437a51238fba1e02882ce2b2207015c6ff835b06ba377c71a80510dc5427e0fc81f700512bc63438266942f04bc19d4a1584e60b1a490c80d001922064a18932909b012c133c24b04cd20a63ef87d30189116626e8458903b10bc33d855708811366125909e8997136426585f09017207442646ef8d9e1a6437a864b125e254c48f46db80de1692355c43308b10c9e065893084bf092c025830b04bd0c3e41480cb92aa223a02bc05701960b941938e35061a0c3a193c05704960c9c132804f1bbe012c6e5802b01960b944098e2b085e2bc433d8301061a383471886db017212f4168911922010c9e0658a1501960b9402b868d1242383471886db0cd6204c7158af1017212f440540cb80ae384c125826104be1a340258e31142e1bba02bcaf101960ebc1258057064e388c3558e1d220638d41b28880a207092c88248819bbe013c0b382670ca20d4a193c05715e2032c1d783a507a9015e57882e50602383402b8e2306160c346e58e3101721b4c881405780ae0c34718405787220c9c70e83011c1a0b9457880cb075e1b4c1858dcb0172220471a83651bbe015c1684881864e387412d912e864f0c0470682e515e20c2c1868dcb1c6202e436991031c460d6471a83571bbe2bc41728301019638341858dcb01720c3471886d3076238a412c9127064e0ac4717866d10171bdc497880b10fe0b42407c46d08ad0c9e70686d30506381c1688881101e21cc13582690d42018471983271ba9440e7068283055a0ae47038e2f0d3609ac89282d09037206c49b50ff92a621c2578c2471c1a0c041248e1d048e44dc706492186021bba065ce130496032c49082e504c2097c346804b1c62285e17b8dca9243032c12589210d1a0c34130492181960c3c71a86ef0602383436d8e310cea204c7158921142b0c2c6e54921817212f487e82d29027092c029869304c91d3e33a842f007212f422087710df51bbe7188e1304964434130825f1c561a1c0258e2f1b96139425e8af1142a)) (q (ReplayFast.packedGroup 6 0x30046038617238a06848db8ba71232246c45e85dd0bae0e4420b83e107ce47c660587370f1e1fca8f7c61710ea47128f6c95b10a208028f5c0a321b546de2ef85d7236d47a686b8946a3cf025c0468028a35b0e9c8d651e5835218942ef85f30c12183410e8c0518120f8420787671816478e3c28dfe9253185c2d885f9125122ae4ad88aaa3c3251c3cd51dfa2062512480c9671202161a8eec7890f1a19a28edc5bf0ad147663af879aa3af25242fb91d59296245c31648bf918222fa473c94111cd474e386853f09cd474603d8deaa39f42948e6c5d10405472e03d81b8a2ab16e44a488470f3606dc3af876722aa153460251c982ea06da8e3c7690f3547162d885fb0c59470e3f391050c594706312840921592b4e1f481ed15a546fe2a885f0a37b01ec00251bb818a00a28dcc58108fd46de205821ca2ab05bc0ba9155180946d62c181b4a36705cc1004fab88763eaa8d8c68704c146be0f287a307d21166100845915a546b60ed81df008646aa1f8c62507e146ae31283f52352019411051a98c4a0fd48ac83bf03e200a21f8c3f12159469e0938222a34b17ec71851a3822a09028b3c8b5117a259c48d885b1232459c10751a18a9a45528cfce31032624741078865918221928cec60b0a7a18da8cdc5fb0b6638c40db9199922e465e4a58846a32b22d445e89671236216c48c820f0b9618b2406c80d041d1abe3578964a32718948c8c4052159463e312841f880a107a8afd15f10b546360248183003e03f28c5c5510f721d728c4c6170a2a18aa8c3c11709fd46162a6860f0ad1460e2a68568a303110c2b2517f81a6080a8bec10122f7080c8bcc0d302a545de2a68564a2eb246c48c517383d608028b8c1b722df08048b6c871108945ae85f81b68167069c23185a4816302c400780b2a2d3216c4b388b50831459e2ba862ca2cb1034605516382ea24de2a58936a2c31ea43e5472f8e521cbc33451438c36450a8afc96712252b4e30d8ad2a2b318941fa9157835208728a1c62d1226259c569c85b12ca2b4a8a0c6071a3d44fe48d8857040144f60f9810b043537562d6854b1ba944a68549123882e446e48c891b11794416489910392ce259287dc17d1c0d38d620086251c69433617086689c6b06a48564d1f87ce347a719c27f071d383670688569c6316cc3164e2f8fce25944b38e2b916a105a714c95b12b1388e30e83e303da083a70ec95d11f21572709c8fd1c1b246c4b087ca919f23dc4ad88ce91f3252c47c4e078c02152c2d4855d21b242a26ffc61b0f461ab43f38ddf92b2256c4b44dd58aba06dc690c8f712b6211268fc61b0f461ab44ac895b10ba25a4569c20f0b0a1f9a49bc55d11f2252c429820092531f2c31688c9a19a256244cc5d30f95225e3af87ca90c7246c431487f87c2083a43ad0cf040121c64ad885090d71e6c407c9191236253a406c4170e9b216c357c96711691ab63d187ca8c930804321c85b08b3259c427441f833a42b21ebc61f21f50efe0f9821c84af00fc12b43b18c1e110c2b34349874216e40dc433b810a09b64388953103d09ae35786ad0b4906fe32f866302d60d4a002c1bf1c3a015c6ff8d1f1a42384c00282e505ce0bd41798e0d1c62372c12786df059e030c85883c9229a03fc1ad8dde81ff012407e400b929e002648d884a800b002470381bf1c3a015c6ff83551c460d7471a835b1bbe0d247098243000a11643ee868901fe38bc14d867304ae219c4368953122221fc44b88c9077e1de43c08e2b0cbe1d342aa842f0696110400584b5227e1c641838e0c81ff03fc690826a800b002470381bf1c3a015c6ff83551c46001415a8def084a0f5a135c7d7084e0ec2002c0571bfe38c433c81bf1c3a0d7471a835b1bbe0d2470982431c5e0a6c135894310d6226c49482570056001401f834b1c56190c219868f0ac6203c35d426b9c62015c6ff80091c0e06fc70e80ff1c52220c20f8e0d06321d2a004c1bf1c3a015c6ff835d1c6a0d247098243050a002471786730d3609b4135894310e221cc499895312aa219c44c8257000a00fc22c834b1c5638c4324833b220500260df8e1d00ae37fc1ae8e350d06384c142835b1bbe0d2412187d7225a0efc3a68e2b0cfe00fc12b886712a621c444b80088c7f0b5c1ef43d7837e387402b8dff06b60eb40e38dde877f1a3c2b1878087630ad434183ad0f021de41be81c70e8243ec3aa87f310110dee0df8e1d00ae0d546ff43499c26015c6ff83d7052e388c21380ff1c5206fc70e83b11c1a0d2418c8e33062e0efc0ab8e1300ae37fc6e582f31baa04bc1eb82971c4618fc71886cf0cf20ebc1bd8341111e255449886f50dc71f141ec437b80ae37fc07f83491c5206fc70e83b11c1a0c5c1df81571c26372c1798dd5025e0f5c14182971c460a6c717863f06320f8c1f28e310d4e372c68f8d2106f60df42428e2b09ca12f456986e31645121634284850d951b8e3f985ef044518fe71481bf1c3a0ec4706824f1a421b7c18390b106f6088c56583e3084e2bba1ebce1301fe38a40df8e1d076238341a483171baa0efc6e5812f00ae37fc01b82f302ae090c1eb82570cf219cc1aa8e311c5e388c18382b515b90f5e70980ff1c5206fc70e83b11c1a0d2418b8dd5077e372c09780571bfe0bcc4348955111e0cfa1dfc0ff1c5206fc70e83b11c1a) (q (ReplayFast.packedGroup 6 0x15924bfc9491296487a47ec91b11f923863b6855c9083230442041bb92ce23820d9c1bb0aea06ca20fc61f0452107a2b2c97f1782075c5dc83930c2e16c48e28919122e246c4a588bd129e211c20e833915961fd45e2878524061e6c3ce8bbf0ebe1ae4153829b0a9a18445dd85650b7a15a459b816f037515962a685bf0aca15a488680a31bfa452c6f252338ba6172410052318a6e1392917c35f040148960db90ada32e22e24bfc1a9080242b4912840103ae25fc1c98e35241a04041128af50672107445b88b91176256c4a5894111ee234441e812718da260462e85c52456319430987d7230231c4916c54b0b5605f43b686010ab946062a69180a457037c2868144a45315341d849818d7216d403e845d0a2211fa4bfc617072606a420091c51232246c45e841d067242b430b8e350352100490681f5044a25fc3fa811b15f21e144c092030aa60d34579817f02d9479630b91e4a44b1fd49125227888a1392912cc5518b210040d490ad1c6a075c1128aef244717ec30b85b107361e14901862d18a6245448c854d0c2216fc4ad891b10a2253c3ce879b0d721d7c62685650ad2110c0b78c4f01be081a910c4490ac9487e45c841ca43b05cc0db521b880206a4856c1f50c4a42b490cd1a3044547262d691c8a42f0c5c1c652159232246c45e841c93032bd44c085b1238a0484901891900522bcc48d81810a9a18442df894f23b215a2909c339083948164b388b5128a210c20d879d054e06e28b8c7a90f0a2d2a717c1931019302e0ba8200901b18744064c098d5a2ffe3cd8387870e25623a6c3e30326105c3a68e22974f38a445b45f38c0e05cc8b841d783ae302c3fd85f296970fa460141d78be6075c5ff822f174e08d45a581930f0a38bc8b28c089807186c6015165873a05cc3b48ad29c5f2ffc40285f295a716e45694c07a3d21e6a600c61b1c5d2ffe60087850be6075c1cb8bff1812181c3b486ad1bfe25641f3895b174e251c114879b0b722d2a5ffc8010be717cc603920518161fe460485f90b62185c316891512b625648b291f517fd459690291651815484618c8384a40b301c9028c09241f1e8c90551558a9605d48aa520d8c4a06a40fa8222a4171da4494520983d646ca903c5a10b3e0e22902c8030be5455e06f81fe980b1e3c4f8c62313e127be25485f08be727bc605878f0c4617cc1ed89f18806455a2f9c5f313df0f7c60386171802471448c891b129e22f43c285b103ae27bc4f8871307c20f9c1f28ba717fe18940d481f504460454090811b072e480c120879b180a1d7c2a686110b7e15a40c0817f005145963c7862322ca455a901c5b121521db443551ff8ed21ab28f2d1c51232246c45e8712a2cb45941f08c070c2e1e141ff8bff0f5e1f9c4b28967122647128e1c6170bf21e8c8e1485b90b6259410785d30fcd2b4e0db800b0f3524de0be86010eda24da1c3c95b128d0e161c285a3070d075e0eb880715a542ee42b891b12c1300e85d820e95a7075c60385b10c2e17ec3168913122a259c4ad895918062ffc8f28ba715a6302c3fc91fea40306842df81da95a71ebc56951ff981247d63d491f18ed21f2a8f2c1eb0b62185c2fd862d122a256c42891f103ae06a41d3820102de47d2601cc070b62185c2fd862d122a256c47b88511c6a2e9c0f28c03181247948f8d1b31695479671a8ba703ca075c0d083a715ba076c2df8c050a961d9c0be855ca323152c8aac7670ab9300e40181d79802075c6018b4b23ca30248c88ba723e207948fe8c050b76064c30e83a10f0a0f9c3d187e722aa252c4b551fd8c0e16e43b39162a32347940eb861f035246441ed51fb8f0a0f9471751f9841e1d3420d4d1f8b7218040ba91709807075c8f28c011812181c6018ba703ca1da468f91f18ff6302a8f2c80103ad300e0eb861f0342464440083da8d5f1abc20c41d79802301c30b91c5122624644b3891b10b6259445e81d716960e846018ba703ca064c711820f17fe0f841f38c0b0c461e3c8abc7bd23ed300e31281a923222ffc8f28417043a0f942f791f083af301c60081a103ae2e9c0f283df180647e40ed85bf180a0e5c3b69156a3f3185c8e28919123622f41c8841707ce17ca8fbc7370fe5300e30b91c5122a256c42885fb15bb05bc10041d78342185c8e2891512b62564428891312ce25942fd862523222ffc0f59173040605bc8f28221022a2b7406f8c0303ae30248b0875f0ece30142df918483af300431281a123222ffc30b91c5122a256c42885fb03d6080c48c891b117a45cc0b7891312ce25948f28221043a045456e80df180617b406981d70722105c1f285f38fea302a0ebc1a10be6075c0ed80650b8a02b402391f38e1a13a28f2c3e1081e302c3c287af0fcd455e3eb8fa68be717cc8ab91e50c1218345d38c05181207942d58767236f05f449b5157980217cc6038617238a245448c891712b6246c4a58851117a211c8ab8add23e62d2c1d091b70692107420b813907c2080c2eb81e5174d45f606f8202a2af301c30b8c01238a245c4a588471232246c45e891512b62144489896710b617cc8f98b4b074246dc1a48075082e0f842eb8ba703ca45f410645d78bbe175c8ab51b7831e064c8db8ba6a3e7301c30b91c5122a256c42885f3034246dc5d381e5040205bc8f991f583b616fc0be8c04a3e7) (ReplayFast.packedGroup 6 0x1fc621c60102ea06cc8b6917290974a2c1cf85a718962d646218c470f0a01fc35c85bb0f3a31144a781751236212c0d94bc58b4e170c2df92810c2e17ec937927b1452289c6308c75073e471435c89151232245c4ad891b1296214445e894f11a245cc5e2841d0f3a1e7c2ab83390b022be423c8507234d238631482a903ae23843fa8801073e4a241cf86170c4e17ec9478c4b16b24a342d891c50f0a245448c895b1236214445e894f0f361d7c0d4840b2432484c31281150446078c2f4820102de05d42b48c44a433102c0d486250bbe48642eb528f873e17ec30b91c523f624545b2895b10a24822909d21315d94a366258b5910b62eda940d28118b949fe93f8c5ca5170e7c93786170b62471493d8919122e2d94630891b129601fc35c894f108e49e693081b8a4df49e462148e18c520aa493787f511c14a0e0ce822501460762470c1d710020e7c941928903ae0e7c30b85b1238a246448d88bd178a312c4708bb6a5070e7c4009282a18b1ce48624bc5a4f6105c1f18bc4a5074a0c944cc47250f47ec63c5283873e185c2d891c51232246c45e841d06724a0c57c927b15d94a0e11280a30a8a04540ad526f8fea075c154862924de4a0c6308c43250b0e7c8fdc61b23f54a0e31482a903ae2004940d27f188d47ee3d791faa4ff31e435c85b5073e1e143d783e524fb1e744a2896592ce186c4b287e6a4df1fd49378c61188616c493d526f8c2e16bc93c927b1452289c1cf91c51232246c45e8417083a0f8c19c8bc515f249bc8d3527b8bf6185c1f2862d1232246c45e92569137250c44d52798b5e185c625839f238a1ae43c29277901e1e7293ac5fb24e71ebc0f583e92287450c2ba8573180549369268aeea4e3037c738526f8a7e08940ce8625022a086c0f881f323ce076407f8152a34f08940ce8625022a056c10d808d012e07c4870511d833a18942ef8115043518a60eb82a90c5249c48c38b5b0bf6189c30b83a30b7231040f58a0f0f5e1e1493791a51772244c48c8917035218944b3891b1296469c4848965129e211c3f387e50f3a1e6c90e83e10e361ac435c875f0af631342ea911d04822bbc1108079024e06cc62881750946314c62785bd2301447631281150a8a088c197874b03e64472314c62924e3200462a46298c522ee41548c4103d617ec8c3926f8b621ebc1f491428c5318a48c3c7f518b114be312845f0a5e461a935c62508220872314c2a91882075c4008c55073618a2862c625218945f607780288c531e142d8926b033a469c2fd861b0f3a1e6c35886b90ebe3134314862d122a256c42886b9189a17143af917d23021db462950c5824e43128becaef0bf607ac8be46298b8a1ebc30d819d044a49a42a280a30fce12740ec849f12ca117c0b7843912ce314447a89130c52142c627918118a649b62a5855aa4d717ec30d91d5a3aa25228bed17d189d49a60ce822524cf18941f081150441469e2fd87af0c3618940f585df0c2618446278c530a9618b44898967121225942ea87e709460f848d38c50a44b05cc912841ca4cb1db46ea52638c0205d46ea51f98c3a47e2930c5850f39497e43888b6a4bb117423f525b837620e2154c8010551487e2e1854d0ad205bc8c09205189e2bbc8abc60522ad4816119854291c317ec0f2861d07ce459c92b456582fa0802154c7f503ae1594154921f073e238463c485b87ce1e141cf861d032616e4902885a91c30f9c3c281e50e26300440688b7117217242ba819312b6252c5b0885111ee252410088e10f3605bc638875f23b5205e0068911102d49662fd81e5233f18748cf52578726105a922c193036d476e2a6861123b5487e2b282a90c3a471448a895b11ee21442d885fb03ca08243fa9245047a495c90f487f8c3a21fa90fd21f0a9a18442df820102de1f5c2b452578c3a471448c891b117a075c1cf83e7082d49163fa85650c3a471448b894b108e075c1cf85b1248a0ffc1d68f9b07ce2d940c9921ca48b1fd42b292450c3a471448c891b129e22f448a895b11ee21440eb839f0b6217ec0f29243243e15342df841d04020ce40b78af90ad248dc3af80a30f3e1ae463052458fea184492252558a8a1d2a929c0a324a315140ad487f8f06161443f8388a48b18748e2891512b623dc2d885fb243e490e1f391e4a44701e40dc521f91c231d2154c56504123154911823d047e15942d885fb0c3a18b448c891b129e24544ad88f710a207940eb87f518b21e1490f92430d621ae462680a30a8a171424e849f0b26443492282a5053e0aa46fc52458b621e6c3af85c50b6217ec4708c53040205bc2b4523fa18a3142911cc55248a075c2b285b10bf6187431689171296211c91f8b5b15de1fd49118c58a49f2bbc3a3870d249b313c07d80df0a3239c2925c9152493256c4288202a48b31542d885fb0aca18740eb862d122a246448b895b1236252c428894f108e48fc5ad9245014617142b281e524861514358849d0b42491e56e81d8a48b075c2b28c550b6217ec30e862d1232246c4a78c4d0d72490e0eb87f518b21e14920c39b0f3948fe0c983a3243948f60d090daa47706842d252398a8a2eea91bc1a103b148d606981fea43f16c42fd85650c3a1844629862d122a256c47b88e18a9605f44704bbb8b8a028c0ae815b017e03f40268049092e16840ec45659002)))) (q (q (ReplayFast.packedGroup 6 0x465c48685b924c2472295cc60722c134862dc817522aa34840da52b784e60cc2496cb5b073a24b295ac27307194ace06180fc90eb07943038874925b315c5ad85b9125a08b45dc92b183ca4abe0c985f2925b315c5ad8c5524ce2454438920b0ba624b2956c6b114294aae3af856c8dcb1b9417152a980a64a9e3498266a54b2d6c951c5b9232e245c31852a1894613c2947c8711259499e2fd929aa44b45dc8e2c05108a946de08a918aa35f09cc1c251ab810a46a64888820a337117c24a519582de46128b8c043008e159a8b3c1ab00d216928b1c75f229705bc2b55101834a00a2871c42f2201437e30c9266a1a316fc94750bd872a4892290c42f0a41429e30091b69c0706a48d44967835246aa4adc607235d255630b919a92a7185c8ca494b8c02458a4a4c61722cd250e31290e29283185c868493f8c4a429a498c1ed22e124b630391b292470fa485e42578cfe095a490c617238902ce31280b2923f10948a5491b851e380a460c29521bd1b7612386dc842318741084269848a09a2318c6170c610d2e124834a85a3091c16842d3848e0b4a16ac24705a910f6217843c887f10bc21f4441885e1102279c61909e515762a5855c8ab3152c2ac462f8c2e18ba3f3c61b0fcd085630e8214841b187410642138c3a084a3f4c61b0fd11f9630d87e489f3186427c44f78c3213da278c61909e113d630c84f4914f230445349079236241a46bc91b11ad20fe48d883e90af246c42b48d592362352408c9431021208e4a188229033255440c491192aa2482462c955118921a64aa8868921f255449848dd92822372445c941111520f64a0883c90fb250443e48d992962362486c94b1291228e4a588a29207256c48148db92b6236a450c95b114122264ad8888920b259c48248a992ce22a2459c8b3127d242e459892c91e722cc47948cb9166232a478c91111e120d64888834904b2444412464b92a6192a253c953094d192e48f864a9213248c32545d5921e1752483c90d0ba9241648485d49207242c2ea4587920e161a46cc9030b0d235e4828586894f235c253481991b2129a006c81900192046408800ca53f1e145a5c7af03da2d2a94ec69b04df0914137512d8d0644b2107c61d041d4a6e2d9862b8c2e18aa8c0c5bd0c1e4602941c19d04391fae30d87ea8ad318442b4519d8c3e4672906c5c52505431629690c4877f18941df481d807a2072888c2512221432631090c884cb092c13244518866114222bc43308ad1d762a8875ca163093c858416d8aa605b2130c24b04c1098e12582628c6f187c31b456d8a9a15b22b3c54d0acd15ae2a6856a896710dc25944538866114a22ac43308a913fe31084fe88d710d423542e3849e0b8a280c6210a0113f631084fc8a07188428145058c4214123f9c6230fe50d4e128835284431894110421b8c4a086a10ec6250439087e312821e8a6b170429a518b880248323c4c78923150b3e12782cea213093c88447158c4a1c5294cc19b03b14a5e20582238c4a088a918c6ed0872034c25e9231189d120e241874a88c311842d25267841a1744279519980360622850c5b30c2e06e48cc90a0a44312a427351dfa3be1e6a8ebc7af0fce06a493345698a9a1dd491043b18f0a153430b83b10ad21d7c62791d70f3549960bc9264a52b1a8c36552938c42117c2d25291a27a2ee2947c1db03be05fc8f3513d8c4a44f2946c439092d4a2e20081a907114a262ab8da692331dc448c45358c3e182c29a8636a50f068486e48c78c0e4692440c881118d4a063039172a3ef1dc48fb527992c2237e48d88de9233152c3038918a47f23f44b051a583ca0802718c7a30c0e1f2a70ec1a103b924663e5817d1c39211e30b8e311232245c48d894b129e211c4ac410f8c2e4692085c10b021e00a28aac5b90c0e45524acc5b9074601fc35c927890a325643fd8850a3ef181c8db51c1833a47024acc95918a918b630b862c92b3075c1548c5710a216c430b86070c5a24544ad895923ee47d462051f78736315c3b487bd18ae16c430386170c5a246448d894f0c461e6c3c1840323ed487e3d48928a42745bc0d95171832645c28eac5b9074601fc35c81b900161e72428c1d710a22d6c2dc83a30552315c93d8c5890a331643c282a918ae186c30381d710a2169c2e185bf0b8a31546298c4d0ece1ae48ea879690a331649098c5503ae0e6c42852058bda1baa428c2a918ae187c3c287a30c0e49fc6298609250215d42da8c4d0a82481431b8aef04522ee40f2923f12b621444ac8897243d48fe30d885d12d208343f2810102061c6c91f52818552315c93dc7850f46181c3b4927aa4ff1e143d186070b561d9c93dc79b128e49be4ad89590f9548664a38796a4270aa462b920f18b146c630e8193041d3186300817522e52f16287925c95db246448d88bd11c30e7c20e48d1849646c23dac16f23051ece3da87b30cd1212e29484e08c53252c468455b8a9605d48b990d30ab512668cc81b2855318a415481d711c21fd42d3858d109617042e285bd073e126494386170bf649ec5b28c75238a05d447bc91d22e62166460885889330e7c6258b59188e31143c285fb0a9605d485489151232245c4ad891b129623dc4a788470ab61e740d984390d6201d403c84990a8a2bb2425cbc52516212c93f85bb073e47ec5b28c6118ea) (ReplayFast.packedGroup 6 0x4cda9a2c34f0eb94cde3f982190be14c7e0c7820ca6171a4c35552f78b8a16840ce849d0a8a08fa976c3a909614b2e2d181dea4db160c279524f8a164a82926c58109e548c621c849aa36b06842584b5b84362ee243ac5d1041912c625892ed261612c2291c4390ebe45da258c4b115de31542918c5310ea146c9a685bd189921d662a8b5b09622bbc9338917232e4b2c43a8c4d00f60e740d94875a5962d6c2588aef18aa499c48b9197121a24542918c5310ea18442d985bd1f5e313c99b8c589f5f16f4308870d0a6e48a4221931e90eb2d6c62a92f718ae4d1493392cb10e9316606f93228a47315497b84b115de4d3c62c85070a36144c9268c4d18a21c3430985230952139c27080bf088e03d262ccb5b02ea152c2fd85b309622bbc9338915122e435c31491970aba49b462c8c4d00f646d40d94c5996b61fd462c84390962499c48b919725ee2144364935103661e547d7924f0a6e3ecc07d92311ce54d4642886c916b612c45779267122a17ec30b92f700ea4d4424f8bb90a5a14dc71a8c51189e310425181eb0f5e240a9a8d267122643dc2d9819303ca08340968940a69f2d6c0ba8c550bf616cc62b934524ce245486b9190a69b12c457788510a0e146c28c8513189a313c62886c90886466a8dac79523694d2e0818922980f301c2ae5349809a11529a3c46921d54d1628384b115de146c28c8513189a313c628845f09524d0e39c84fca1bf465c86f53418c5211ea8dac48108fe155c8da533f83521e3c2078388837316dc3af856d087212040dc847aa67b034c274533b8f1e103c3f953398202088a99bc43922ee1d7c99453358986237442a53338f6e3102998c06501554cbe055932d8036060a430c8e710c14cae3d985f0a6530e740db93278b0a1e6a987c6b109354bde97b8801261d4c96023804109c94c8e302887111b607fc990c5d109814c7e27084e5095a4c7602480f4a63712ac3345319a45a1db460347038e0612ac27053178b9e1f9298ac20f2627174c3f340f9818a03e2988c39d0eda05e4569530f98ae4c2c97b530d8cd21cae257872b09f94c2e3fd8c59260e2d6a984c9691c524ae2983c5b9073a49ea982c6b10e954c0e3d193018f0a1f9297fc1f504454bf602180aaa5f705d41ce91e0a5f3007c0c148cf919e156286fc85f11ca437a946d28d0ab14bde25882408373160c3ca81b8a5eb1ebc94bc7850fcd4a463af87b4a387040494b5165895a138a690c78523851f1e22e84f28f0312ac2f844b1896220043e38c4f0f022144283916516b612c41eb8c5318ae4bc4626850918a2455447a90f725ea056c0ac80750132348407e818f03264a42978c0a50d9205740ad849f009a02fc07e5101835644023e3c4b10f02141c5ad916507ae467462985a710021fec62b8c590bfe1d9c8aa87850f4623d486b88f92206251c4ae87e50f2e1f1c38d86b10dda1d2a8b2c4b1045a2ee48b292ed9002315a8b2c4b116b6064c3fd8c590f0a4592971c1190a0112c63c0850710a231549718c4f0a2a142c6268c51014a12c4972c11902b512c63c08c5525c6313c28a8c4d0a0e214405286c9093e142c628823d0a5e045c2588157009a03f2971cc550f02141c5ad92ed189a143c62884a925e24b9403a92e318ae1c3430984e7028e4bba971c4a902e64b8a97ac101022e2ee4979c19303ca0832972c5fb0b66056c08081171772064c97252f18f0231549768c4d0a1e31442548507047a045c977c7390a014bb64288c550f02141c5ad80a50d92127c21c844318a617d42d990a9122a435c975c17524d94ba686c85588fa71f4c2f852e78bf64b9631681e5122643dc10652e38bf216cc9718101022e2ee40c981e5036a42fc10652e38a021c6c39a8c590f4618b448989172206465c3f2858503694b86882862ca5ab435c48a862ca58317bc3f948fb91ba23ea8ebc10109e924b648a862a8f031e042a3892ca2f3241c4b7492d925a2d6c62a85b324ce244c48b81bb2206465c96591d7036a01d48bc51d7831e160c2c28193177238d462091d718b2103c3c78221043a040408b85ef18a24b543f951d78c2e475a8bcd2cb16b63154933891510e2244c87b85b3125a17ec8bc92c090eb24544389281188238d443a8bb8a5bf068c01452dd8f0a4b6e3d187e6a5b317b428252d7a4661f2a8bcc1e5041a25040809178a5832ee471a92c0a5ab1c6c27b478196b60e743c052a38d1e11523c0c92d0f024a8a969d1e90ab11e061eb88010f014a9625484fc8f03314c62b87671f621dee3c086510ef547862d687670bfe15746ea90d70b0a4782951cc5525a64a945ad92a303654b4e952892d10a204ac1418f9f1bde0af415b80a51f5e3d8c7c48c4d0d6a00ec065c0cb21394b4622e92cf894613ca952c92d18aa4b2c9528bb900ea2d6c2d992671226245c0dd9197036e05740ad858301a6040408b894118a24b362e884f2a54b2d6c2d98193254a06da965c17316b54b26467847aa43b245c8cb921ca58f0f8411152c5902e2422960d173188148760b981b2925b24b44008b5b073a24b49608c530c2215345ad8c5524ce24544388913037617ec11e921d0b064b149048c40a58b18940fa87b7231617c40808117094213cc628521d96b631549338917232e16e490e52c38d0a1152960cb5b18aa4afe93392bd922a4aee86b922ca4c3)) (q (ReplayFast.packedGroup 6 0x384c2ae53d585c60c7c3dd87f2a7a71bc43e653d18d92151424f53bb8ed24eea8ccc00f23314f3e02793cd8d22099a352c5b10d4945ae0c9916b23611aae02886aaa797172431646a58b5616e45cd46a38d4a1a8c2d253c98d221df29d0d3a10c554f1e3b685fd180d4f1691f86aca3bf1da43d191df0fcd4f0e3cd880f901e18aa9e0c5b9121a465c3ce8585036d23ee21d88faa77f0b7433453bd8eda1da45ce53bb97fe47d29dcc89d111d4ede0f5860704054ed671e8dd102723b729d9c45f0a5a12729d8c5b112814ea62fd937d8b6238728d2c5fb234948f62fd937d1241436605383a924792d7e1d890d927522d7a9d7c17312a94eb60f58202a757446416853a98ffa200c63a930718e5377e3d183e92572377c3f350d9a74643629d3c785274b064c5a553a3900e0ec29cbc5ad0eda4e5a9d0c96512254e7e1d1807903650636309870d09c1061e0c68013030d4e762ae88ff114e0db29cdc51901be25029ccc7670f354e5e0f2894aa72718049be90a8a1b30ec440183b10c0243649c98b6116c642a43d189151c524e563b387caa7274364983935318ed4e4629f8156a1b34e443fe8c7b21b231e29c8c7fd16c9436685490d922a94e3e482884ea71b064c9c5c173073a2552006c8cb00194e2602580f4a70f03240145385824e14129c1c7a312314e06940937fa19e043a9bec91510e246929bdc785073a480a911c3a324454de621b85f0a6ef09f401453758f0a1e6a9b9c27305811b1e36086c70cd14db613a82bea14301e41d190a090eb040c43a84f4a6ab1744261533382060832976c8cb10dd0ec61d8880107bd49b60dd84f2a36b14ec1eb50e9a5ae251a62bc1e5041d315623585a498a7040c3e348fb8bfa432c47d855898a31564627d1e90f2d31363058bb98a7618da5adc39126e52bbe42790f703762846936820c941f119c09290e890a3492447144b18cb21de21d8c4b118a616fc62a8a0f14220ec462b861110a216c46288c4d0bf62ee40b7817f03024bb48da81df00ea02840498aef0052146c316891d10824ccc62789410286078c0f2810116b5313e06980df189e1c3425684e8a66731542fd84b118a6315c42885b1076216fc97691b503be0284577862d122e18a448a8c51189a146c5dc816f08723164627844d26d94bb625883a910a12ee66288c4d18aa12c46298c570b6218441d885bf23061d7c5dc935524012ee662a85fb0b622ee262bc3b10962314c2df8c5518ae17e44288c51189a16bc976862d122a21c48da937703b5470e8d28e1da19e18b2628c851076212c405392ed24792ee64a78755a2ea18b2383c7550ef11aa60818ede8763314c62a84b1141e2844354861105520ec40c081c5038e387462687070ee61dd42b1826718a2146c28a8aef189e1c345dc4c51876231542fd8e1d189a16bc316891510e205bc6289375189d31462588c530d520ec40c087070eea099c2b1877318aa17ec70e8c4d0b5e18b448981bb038e07140b782a90c2215345078a110e1a430c628845d177208fc8e1862509d2034c07a8941018a07ac9994bb98a7e0b2427086bf26351c1e62a85fb1c3a31342d7862d122a21c42588c53076206040b786a90c2216fc8bb870726f2141c28d850f0a2a2bbc6288c4f044a12a45dc84e703ca48d29bcc4b118a616fc354861122ee38741d881c7038a0604154937908aa448434282c8a6f31aa42588c530762060470e85bf0c2245dc21c82a918aa17ec62685af0c5a245c31481c7038a1134133937926f61ac423c845d18a21d043a492a4a6f712c462986a9076206042df861122ee113413381c7038a0b24154537998aa31342d7845b08f21ac416447078e1a1c1c22a4e1d89620ec40e381c518a6060435482a90b7e15a4364826705910ec662a85fb0d520aa42588c530c2216fc2b391830d1e16c431689170c524bb41d88e1d26db313421c82a918a6184462a84b100ea028404e8aef08aa146c386847b08b6117462885270952139c27f9187817e03d21d8c6a9055212c4053936d18aa1aa462985b10c2212c42df83b1230d4bde486879a8d53315462b85f925ee31342d7862d122a21c48da86a926ef05bc8e6d233241531063de87f28d53315c42892f7189a31542d785f90c5a245c4869377123a210431489151c52236c43884b118a616fc0ee807501422bbc11f851b0c4a473495c8c4103ea462c080814301be313c30786a9089a159a354cc550b5e12c462985bf0a9a283c508860f0ace10e423d845b08ba16946288527095213f42f886a921c9473625885bf0ebe46142b58c4f0872037c8e684c0a6ef1da49aa52f790a231542fc84b118a616fc36480a70b6218b448a887125ee482c976923302de07729bac4b1234a081c5dc80df044a2bba9b9c07503bd4dc60d081dea6df117c27e5287814e0ea4943536d89620e44943536b922a4b5e4388e2925ad4da62518904a6cf163c2d181d8a6cb013422953638b46076a9b0c5ed09cd4d7e3478456a543117495052d5a5aa15729aec4570d16139a9adc2230243046c0908028a6b31e547d1535782024bbe29384a925dd470e258819d094217b48e184f2a187149c8614c5398a6315243bc64b10ed49be3d1926ea6ab12c41c8879f0d720ea40eb4c5398a64d4e95e90a8a6a3457c315534f814207829a6c0a103bd4cde312859f0b26) (q (ReplayFast.packedGroup 6 0x4322a7ec9e513d200a2a01c405280553ee3c283e71bfd53e639c90e6a9cb16e40bc93c6a8fb06a420582208b1b163431b5455a30653143af84390f3e43b423c540b8a8a502a6eac7711ba94f5606493d4a44716e491144a7853e51f2218c431094d20662188818a28307948a053e7833a5152702c0c31c0949ae2dc93e684af06a493542438486095a883c251220d0fc60ce83f0a98b16eca6245698b7a15a29c9c7af07ca4a5a11ac3a7034208d28fbc5ab123144c60be9392915b1e8c1f3914290c70ecc45688ab10c625a4a7243f1844e0fc2604c54d226113c6287845d09e1121e3c28c0880d301a4243846a923347dc2e98918a9ef07d431287b70c2617c2a7ac4a328dd53ce2c7838aa9e3196c3298e090d9537063b68769153936be6d78d7f06ba3702a77c59b0be153b629f84e2a7af16a49eb54eb8b7618248bb54e981c62632a68c4330cca194c2df877922ed1f0e3e185f09c2b3c647a683551e4138262a294d0923737dc70a891b1f820a6470454e7886610d42e2849aa9cb07b4a71c3e90fce53862c2820ea9bf005c01180f501fa537629f818ca9b7536481882f52039536617382ef209142ae2e28433086a1b2485554d78c46153c21a923b8f1e48eaa6ac7b70be1534e293818d886610dc0c654d1886610d405185c5092d47ce21984370c2647caa67cead1d8a0bac74e4e159bee38547ed8289201953360d4838ca9973c241ae8f02a9932a1c539843b1545531e1d09420a33714b48cd54c58c12159a4a5c27307fe0e323e7c5ad12951f263e485c90f9d530e0f29142a2bf18bc8af8210a33f17242e9919ea6db023c9b654c18e661cb433454bf84e60e2aa5ec6eb0cd1230612288c09a3b019c0544d158d62345468e54bb8d0e012c13154b987ce0f8c5ba54b79a9a358c17a8d54a96b1a0c36554b38e361d2aa58c1ed236137e62da8df8a9131a1ca4454af8e92055aa44c2bb008a098a9d5c3c1065d316e25e8c5a9a2b0a6c68a45e38bc61784a445377838e08f26d1c5990b3a09f408880729a3b35cc68e82a11b450b6616c937684e324941384d898da60b4268ac2a71a2935a636b93aa9a2f345c6c48d1d051235ca68bcd17050a0a3c68a4d179a2e0a646b454ad8d9e1bdaa55c043015952a602c8084a94f09cc15f54a586320e3aa51c5af1961525e3118625292e188c31294a317560fa461154a38c4618941f183e51769528602d9490a93f02f4168426f80b609baa4ec6990d75526e09f833ea9330184a485497981a2ea4a4ac3e71829524e87f8268a9231a84137529d80c24a72a47c1e50bf607faa46c7851245522e2d88630a9131cb43755487a49618baa42c61f0c4a08faa41c6bb121621eaa40c065025151fe152829f1fc151f614d82a11c2151ee018909c80e301c403684fea8131a64339940928f300dc84e5477867e4ee4168430f867e0c3c07254758c72190437b54739196209aa38c5c304664672a37c45d0a1e13caa36ca7b14ee00a211ac5c3046a076aa35c127231550ae020814728551cc6398846509f951a630784a90a4e1c24a33c44d09c14cae309932aa8cb1244342804708ad518e2d7850f0c55031e0b280c70051508e2d79422a8c316bc31846ef8cda1bbaa2fcb7723022de2a2ec1a907ea08ac110545b8b7e025c0c081d8a88717ec891862ca80f011c342849108a93816181804b01f937e628a94069bef37e414d8291054e37da6fccdf905420a2c7024df9a88637e2a2cc023002e03f2a2bc84112395156113821ca8a71a44130545184aa229e3b688a6a6a304bc09e93510419513e062931ca89b21c40fe544b83d6429aa24d24b0c5524b6438892c914f48b40be88ff114e0dbaa23cfd120060bac7f054459d16400c17b8fe0901f203c3ce5443852a3eea93bd2770c594dfe9bf9208a8830db4452d13f114950f6a1e944120820b9c7f6544185d60bbc7e9543f803e062aa1ed02d20360bd47e34f3b818a438407a4f199e7650f47f883651e3150f61b183611e813cee8338f3b06ce3f8aa1dd43b1d020b9c755543b85da0ba47e954399d36406c1798fc6a86f1a3413054358092062a103c60501c608120fec1fd0b96081aa19c495057a125aa18c5b10c5950be0b79228a85b1b249d941238bee18aa08ec123023a00a2a15c0bf01ed473e48a88db10e217ec8e75429809e15b2a13c04f00a6159aa12c655002a199c0c187792305508e2fc862aa84316e40db541f8d121de2a0ad177282a460aa0ec13309e5506e307856ca8331de43478566a82f460c8bb8167282b01440c154138f661c1aa08c00f01ed503e28185010b4217b411152298b7a48a2870c049009a159a10fc08f0222054a085d3ff0216069e9ff8221043e069c870540d821a044401440998132023c014540b814a056aa04c6bb121621ba9f2c22b27c9501e21d85f52196236c49654058f5e4e82a01c1f5043d500629c849ea7a302949e853ff83e2068c10e53fd8bea4b529fdd2ed08794fe62a2815ca7ef1e6c1c387cea7eb064c9d753f3904a24aa978c54525e14fc648a810ea7df07c42f853ed808203da9f5c75f15a54c662d59318a7d316ac49b4dd582f2375296fc1a725bd4f9e2d585b517094f961fc93e3822a08829f0c3f904414f7e486879ca7bb037c3028202a7b712cc2f853d98ed2487a6eac5ff1ba94f5e2ff8e138ece) (ReplayFast.packedGroup 6 0x14ae20983d8820b57bc3bd8105214e14ac0f28603072e1da4afa95f30ff62a640c38b9f02e63c4a54ccce31f4e0ea461c86b92bf21e647db89470e8a21c47dc84bb040514ae85381051a0e338454d8a990b6a036429555f99f621d247db40d98c0a07941cb878507ce4bdcad9871318021d8c3b58197033222d445b88b90f5a440c438890d0fd60804101879d0d3205ec06c92c4820b041485395f9030e1dec1cb87692bea3c4caf981730ff62e7aafccb9d2bef064c0b981e50c0a45be8b794c6abeb1e141f387a31801041608290a72be6104c3bd8769072e4bdc1ef87fb21b230e4afa8b2d014637d47c893f905320c2c7b455f586723e42082d0a71a0e1814082852b8ff6342a082c1e5072e2a6454d878507ce4bdca8d841718021d8c3b58197033222d445b87ad220614aca8b88710fd633f4100871f020a05ec96255f3882657aa853c76d214d57c61ff8fa8a14f16ac0f290a6abdf104c31395eaabdb0f8c389441b873e0ce420d52cf8a164b3aaf5cc05101155a63c784032ad157a61cd8c22abcf0e6c60b55e5894656f2231c19f08c5578e1ff92b6a1e30ce435c90f088c31e4423040f985ca03e2af0d1dd13e1577e3c795dd88063102aedc29b0f3111463458450abb306841d481dca5ef0f9c3c2951b082e15d497b88b8abaf0ea49a753d38c064f4aaeac7690eda341a2acc5b50bfa10ec2ac879508f1574e1cb81ed07c6574c2ba880caba70f8c0f683970e262034ae088b898a316ac62855d18f0a07b41f487af24fa4a5c4b4896b115624343cb83590765573e1cb91faab9b09cc16155cb8d621d7c3cb452b8f0a440ca8b852b0fd5572637484b2ab8f143486555c5a1ca17c2ae1c3e725b957064869326ab7f0e5c3cd44c5a4f21312adec50d09e556aead584c498a7145c2518c52ab770404069807502a52e9e19b8ba6a34316ec8d04ba78de22e9c20e5133886a44ca237c46f11b156e60b794c4ab6f16ec870957aab6b0f0419555a187825682ad9c7852a3556c634586810929148e48686290f3e148c23c55af8f1e10343f9558580f6040c22e90df0691002e3cf800b0691140e1d085b90f0a0f9cac2445f88be140a295c1010e3614aaa89c2732a2556b60b7875f234156ae21c95a98ebe53aaad3c6c90e9556960bc8e12ab47151c1eb55a182020ca219dc8c100b60cea089c1130051567e3ba9182ab3b180c93254938002016ca49881e8227440413b808f0226119c039559bab3632141f38ca8ab370f8c1f48cd2ab331954acbc6670ef156563858691062512c632684b0ab270e843a65591872e563e1ce8b7eab1b194c33287788f87199433084370f853b0e8408ec3097a41da603c5ab180d562e282874309fd56261c683850f160d4a9fcc0a327f14c2e029930aa4fb1e143d783e924f9561e0278264ab0b1e6c4a290f722064c4c8d85583809e553aac0c16706a51c163c8878b0e0955fe9e7957da24253aaabdc5bb23424a8ca624455891a45c422a446388c63022abcd1090be155de36f82e2aaeb440c94b55738b1e16441c5557184e655be195838505960d1c1db52c389164b0aab6c5ab232155ae3468264aad31cf462055678b1e16441c455658c9e197c3bc5563820613caab0c39d07362d4aaafc2732abb0e141c681a506a5556e0c99332aab309cc19455578eae54baaaac5ab0b6a337aaa9c7692a6155462858122aa9f1a34133554d8d2209928efc78523bd552e2338504a5c714cc39c92e2aa93188422f8c08aa8f09cc969c2d70655432635c85fd08764b4a281d0c90a06049401455458d262132aa1c5150a322afaaa0c50b219554fea60874aaa7b16c42fb876d25d123264649160a9f314b4a7c553b8d922852a9cc6b1142913ae2c784eaaa6f0fa497a42d986620b64197553580ea2852a99c6f101c2130aa83c52d2a0d54c62d8862d122e24348cb93288d571a2c35552e98a2a10ec974862aaa5f1a443bc552d8de21f228fcc39d23f154ae28c8122aa531db42ae4a15874a2852a93c6b1058d549617082df050150161f49404aa470e944a555218b1e16444a554e5a2e207621c3c3870f31499620b880d116e174c71491f0974f2e9c3e451f9a9ca161493250f187ce47e42ba90f0aa3f41147c24e2b87ce38aca58d0f7220652c2a8ec3370839546e1f3880d0ba63002715c3a11c5549962fe9264aa331e4423290eaa3f31e141f3841b23f222d42e98964a9630f9c94b85d32361411631a9044a17f0f8c0c994b1217e0d22a8bd0f7220608442e99296aa2b16e41d0879caa271cdc2068330aa231da43b68cccaa1f40c43ca903caa1b0b8c3278266a9e310d42a785a4a88f188c2a686110f620312073c0e701da00a294cc5bf02fe4a62969c5ab25a50446088827d29e1412ea23904b05ea0b9c81e504ba0ba0bbc814501fa03e0bdc1749034a03f4144178901e9ddb411477684ed2095195e32786570d95542e0cd816ca6c7163c9b152e58a664b92a84c5950aa20d4c1c554f3834253cc0ef54f188c601caa73c0a329e2539a946c5410c6d233e2a585fd1205022e2da860308761d9c4678478811316ac3b693c70f3605bc4a381d921ae168494640018112000404547998f3215cc3cf55078e724dbaa82c7850c06540e3b48dfea5a74b4c3cf5501834202841d481dea9ff10343c781a1256b0ea495a50c9823e))))) (q (q (q (ReplayFast.packedGroup 6 0x46745bf85f923222ddc2da9585122a21c471489a713521cd492c921f16ce1ab45c195e107bd49665bf875f2c5e461239ac105233a2dfc8c88b770b6a561448a8e291226440c0dd85f90b1e1da490f8b6724b2482c35685cf0f422e0c3f9871b0e6a13c45bd5191a192183c8ce81052452150c0b78b7f0b62561448a88712349432608296272c72432465d85ab0ff64e0c66050c9ac4e58ec2e187fb2c7204140d095012c7a4644b1f85b52c8243249c195e8a19316d48649622ac83333c60e9235873649ea8c8c603014607640b792350b56464447f885903ca081406993f8a46b180c66781e50d5a25849fc8857246958feaf38cb10b564c7ab1ed639020a5442b1dd6272c7246740828b7d020a46742d587fb27062e0ab1cd5a32c4d58de0b795d6ac6b1a2c3449176ac674804b17c16f2349589eaf583d8ac4749ec611531fa4f632da3cfc5bf2a0206842a681050c461e3c2d2845b13e216fc2d89585122e18a448689151c5221c430391a502de4c440ec931f00ea1e7c35c91f518191e7e3cf962308f94c7e8fa8c7ca6232454438891321ee181c0f280a32c4e0764080931ea33b0414629938d19a21fec629810519aa1e146298105271a3344b17919d0b7633340c99310ac6323a4432820cac5f314c082938d19a232fc2a383d723f233328b6d16d248958b6303962c98a70e74629562d8de255b485d87ccac570b941ed562983ca4a3e2d89585251e2452b13c54522fe0552b12c5dd2a8d588e21c96218ebe15aa92cc3e10806496496e8b82ac3f02840ae458d87361632b0ec6df2161586e28a8cb0ac331bb4a6782f105ee4072860c19321820832b0bc767243d56962ff95a4ac2b14e422184e2ac27019401453998b564e62b08c53f02b9497e20c925f0405583e06f8e6c9f633ec4101560d87ce1abe3579392ac134f2c94b5607821a054a9aed35d09c557c62e38202a6cb134c9b255ef80860612addc53d07ad55b630280e3040553ee1f19442a80317bcaa3486383da218a950c53f09c92a6e54d8416a51b11342b652658f42551a8efc53f02b146d60b793c0a33f0cdc20c400b874201fc35c800aa33303741015169a1c203da883c44b22e24384a138054a1e345a41074fb7840604047d8c0d302b137d628492a09bab1cbcad748c7a48a45b44634cd98b620f9c3c281932962467c48995bb18052ee62d89584953317fcab64105abde104c08288088b1b1ae43cc45358886028ca004105820a182c5dc95ef020a46d43bd85350b1a5824b088e2b1a1633a4599876d02f201ec7898df523324bf2082c58d2c120e5caf78105164233e41f38e2b23f62e4464b8a990ef633c43b695f09533170c08295ef19f20f9c304928d19b243c47db8c2c8b1b5824af78a990c1646d43bd858d1773170c5dc458d8a6a46d493591df0ed20e5c29d8fb1220e064c6ea8b2d19c614442c68cfea20f14d45638b8b0a222e642c6c7390b192a66af781052c0e5824af7810507ae16ec304928d0a621d0c1cb83d70a0e53ec1eb85070ed20e5c93295f507c2336c67681e50c0e117454c86b9185e0ea41398fa724020e14883832aa9f757d45c98b2319b653ec6765609abde568cb04960d28e2583ab08c77b072e57bc5d293bd07ce47ec7d483ff16e5583eb078e2b214e342ab07d0a717395836b0495ef2b460e5c0828cf119f21e1498c560ba576251ab04d5a3072e1da4b04853d28e2582a8efc39723bd582e3bd84131f4e0f7c1ec83ad0e2203c40ae82b72b395826af795a3020a581e1cb95f523ee33ca8efc3e723bd58162c985f0abc314fc307871101e2139c27284ab089a5782952c5ff22c1163630585250b1a4a92b01c813062550960129424ac031134a7555ff83be076c1c694ab84fa52aaafed32704194d069a08916abf705bc91e55f98cd21bfc25582e10dd5082e10584f6ab77172c31647078ef617ac2ee8707089a56eaaf7cc050a5557062f585dd2302110c38395bb8d121382ad6c5cf0b8e47c2ac2c5f90c594f0e2d893c2aa8f1cdcad754fb83265612932c769072e105c45c890d264e49942e5880ca64f15d49934a9b95362032a2ac73d2b5d4f7e2c293de820b0414295515b8ace456c8c14fb5a176080a73bc20d040656ec1a44ba78c4e2022428c27307590416428945507c23014301876929f60e5c082841303ca314c40483970c06104c1eb85bb0c12568c283928d0e861d2473b8fb50ed20e5c30180df174e080c429885510e22164451890d11ba22dc4b18799083a47c434c83390b9e1e9c2608721087224eca62910b02de090c1b74fb587ae1d0c29885bb0c124a3428395a316362c9c22e8a990d722bacaa383de953316d430485bb0a462a6273bc3970c0612d47d28fb51cee037cad64e778c12187c2a682031cee2164adb804912c603dc8f887a1018956b658d8ac70d720ea45754aef8206128c5778202a463116c918559d85ae0c4aa2ac769072e567454d841698a707940c985f38b7217ca54dc8b90aea5702428d5ef020a2a6c3fd8850953351544298adc94db497c20e48518c0a079430485bb07ae568c946853114da16d453783e71666341406f885118a529be0f285bb072e1c4c40688b711721614438890d0f3656b41004a6d872e29bc5368a9919d13ede1ff83a91f352a6e1cb8aa5155230146868a9981b215d4ad94105820a) (ReplayFast.packedGroup 6 0x1ae40f2839f10be24226a9c1010e3624e61ff90c690bf0f9c0448e77100246741cf81110d72002c2da846d034224e47db86131f36217c7c58d551aa659042df86a30d9652d434291769f3707947cd49399cee022408886b910be24e27dbc3e71cee02248ce81110d723edc8c8885f1f1546464008cf710be3e243a285091f1a340c25b92e5280e3e1a7dbc1e5073e044435c85b51f3539de0f2839f02221ae42da8e7707ce242273bc1e5233a0e7c08886b90b6a39dc484853f011220040f2919d073e044435c85b52b363e6e2fd89211226245448b90f710e224343ce85851f6e083273bc1e5022216d448480891002079408885b507c6566c64c85fb124214544898915122e43dc438890d0c521e742c28581041a11fc080807522f524e63a48f8a92131c4c40693df1171217e199885b87a20aa22e6c04f221d11be48491510881002e0448801001646742378b5324862d5a237c00b233a0e7c2378ba307ce47ec5b883ff075a3e6a237c39f02221ae400581e5233a16d42fd89211226245448b90f710e224343ce87990b0a4964107820d07c204041d68fa1245e1d049d58f92801704440f2846f233a491c0058c3c88df0e840c985b50c3a1e14a5883e71806251442191b10b9a1e741a4846f10bd002e044811107421f141d6800a8e430f9cb0384168017064c2da86b910b647540058fa10f0e1d043a28f851f4a3e8c19986cf0cea1c8437a890f127132464908917232e2454438891321ee17ec0f281931ced121e03f90be8223044440080888223121c64891912c7643640884fa9821a03140a9411181123ea4088963d0146171491b963927f159068538d08ac7305bc06983d1055207f41998a6cabc322dc20e4111811215a4308962304ca028c94c94e702212806af08c3c822304441ff9251021a00a4126824f2c722802b1fc5450b8a028c308962325324fe492980bf2266125c22183d1177558f68538c34ac774644ac88486ac0f16c4b03563992361d04195563785ae0ca2b11c5c50302441a8c8c089090e46443fa8ce72c46429c66f562387ce1e140f286110b7e0e5c38992f7180222dc3af85c910e2582656e9182a323467424391910142324404483971242247445f91e507ce309c1e8841d06660aa2b03c8b5117a440c8ba9608a32346748c89606ac2b54041d49520ac0f479485383e719c5464624381a10b7e4642ad9c34d0315511e128824d071d4516308854d0f6e1f5c1e1914522ed32462438c912b66511c8ce83e30b8a028c0d081d91f5205bc8fd8417116e574c85388710ebe34248b991810c0a33daaf4c15302ba040428384f2a88f171405181a1288e07647d4959b195205bcaf0c7130f0a3004ae0c8b710e248caa23c6231472028c04481a10f1e429c650929928b6302489994472c0d56ce2438c912b23171405181a1232357ec0ec4fa9872206848f54c91872e46747d48c910b6253ea7d4ca6f23ca3232648d1fb19cd2e164a4841694df0f8c1f38c908a7b1f5c7d44487890e022430685430a7a0e5c3fb8b8b0f0a0f9c0f290a7101a30045c285750b9229ba29ec487011218342a187f71c560e842dc8173214e07949228ce3108a0f5c438853d0402181466d4f7183ca20326f6c75f2341121e7b88487011246443db95b3137226d4ac890a7173615a41ff8ded07ce2e8c3c795af0e5e56ee3b99344ab673dc424385b907424674715819302e607949228843108a43dc438820d040207f4080860501a633dc29c8158a9270a3ca5051919ee2121c044919116e21fd45d1878523f6248c1cf810128162d4a8c8c19307424674ac995b319513dc68c89247090e46747b883ff072e37b27b8c08907ce07942fd8921214e24545cf923d10e205bc10192291726038c1e88b649bdb3e6c09583ad050602941398ded29263dc2a5cc7850fd61e7438d9304a323491c24380892322565c4905191934a26848f290a7247a0f84a5c8b6f0f1e05bc3d885690c2216f48c887f2ab2f247498fc8bf2bd94c463879254a4b3440c87b8e2316ea0f9c94b85d3041d0246048811183560442923c3a127e946763fa8088a3231cbc3b9918298a3515464d44878112121c5c38e2b0fea339a243c089072e4fd48f287f507ce2e2a044c487020a46448ce8b81248e170ca808c21199a51c465f85fd0a8e1fec66a8785011232d421d86b92a223142044c5fd0342028c8f583910111491e0828487232233349a98cd0a323568c082848719a2121c082919d170217ec2d8862d122e243448a88710b7e0684a808c2107361cd465a86b90f3a1e1466a90c9980a0f6239ac5fb03ca028c9234487a3ee1cd42438105219251c466585b12b0a245443891911962245c48695110b1a4694b1b8c1ca323245443885c52c5e4c423cfc07508f9121e864853f0b7e51c408281a12a02516c303919124b216d43b4879f183e0e6c2c68487128e334c714878f22c227c4642479f820a43242df95010a7e0684a2d919124b216d43b486072b0a245448b8e29121a1e7c98f86b90d5a308a98fc7990f2e1e14af4479fa19214fc0d0945b232249642da9585122a21c43cf83912c6546468c0853523221a0cacb52598b7e54048649471020a32ccaf385b10f3e4c7a8c8c5bf0c1e15349148443014657040bf84970b3244cc06284ad2c291cd6864919d020a2df4add90c9020a)) (q (ReplayFast.packedGroup 6 0x16fc22685a50f1642da3cfc4ff19891cd6316891510e207948bf45358bf63874a474523989e157210ac2150222082ca38800b0342148c86c91eb072214d41d88735183e51446654735822217142d88d5e8a6b03c49fc4523801604441059471196608549a98cb0842b04442df800b0342540410a839123d6579a10ac00b0222082c04486130a7e1c340d0945b0fea08543c285bf28e2148c3588535196616c42fd862d122a245c438890d23b24642291c00b0222082c04486130a7e1c340d0945b0b7e51c429180a32302110c94c875f092e13843cc84ad128e44cc438873514b1148e005811104160224309853f0e1a0684a2d87f5042a1e14a388cb30b62148a10ac5bf14c632dc05184432532125c27084ad2265082e10a820b16b6044400580891002332c3b6922d21ae251c2c68c1f01421e7caeb4bbb8b2e067c8dd4b5b8112002c10a8b5b100232f2232c4650b492d6e8ce8111011218442df81a128b6082c2368e7702de16d4a80800b042a200460f8cd307361ae40f2878524fa1b04642894710e20f4410383b084170224400820a842b08540058b5b26a632ea5adc00b0222189c10582150b62022428a85f72a7a18ac48b890d0fea333c3c294050d82320cb0a8c1c8d831ae49204215822216fc0448627041616c400595010fea08546608c190f0a1ae41cd85238bf649da10ac5f70b62002c08886270416022430881a10b7e54043fa82150f0a1454315891510e2148c1c8962f03b5148e2d8862b122a21c430891b1278508562d885f70a2a18ac48b890d122a21c461181e50d7247542c085b10a2a17dc31589170c5216fc2918b5b08fd082e088800b233a1b0465e8cb319a6028c2e287850416332c2d5817d278e0e449b8420b80161b04659919d177615d4088800b03ca296404492532c7e0404acd820b217208525ddc11100161b0465980a3011215a4308962321b2099460f9299233a334c52c8a5d0a8a4fe49298bbb2c7e039c642806d1bee5742360d19d23861b028c8c6112321470eac881109abf17ec316891510e21cd2360c00b196e357c3c2800b195a16c408880890142579c3608785195a17dc2d886110b7e18b448a891710e224343cd91b18ebe4646b1791829abf002c6568d5f1962002c3b685f70b6204448c8839103c205bc96a51918eda1e142fb93c30a164b946574d5f822206840058cad0bee16c42df81d902de470a480c5fb23851b06658817d278d082e669959b25ea3212089c58f259504460448801001646445bf85b10bf618b448a90d7245a2df448b890d10e2244c88181bb011246c45b387b7134e26a4088861303ca187429f870d0fea2e0c3c286c123aa1ac435c8b4f02262dec3a5850f08ba1c6c6af890104161faa8eac79d0f2e0d9410046c1934e26a425a8b7728be1b043af80bb0f3546c604488012322002c0448b7f24ea1fd45c14e3387fe38ca8d4c1750ab946462dc8193022207941ce8173248a210c42290f710e214fc106810102b2034c0fe4fb181a657a2088c0891002002c7d88b7916fe18142d8862d122a435c8ce8111245a2df2088d19100162dfc2d886050c5a245446d91a900162e0c93a8b670b6218143168913037604445bd87390232578a088d4f51bea040408851a996fe2ddc2de80a527a21514a16843902ba2dec0699540a323002c5bf808923222df42d88605257a18b28c8cb4f16fe2e0c3c285b10c0a18b448b890d23222ddc35c80bb0f3946463088b7f17061e142d886050c5a245c486891510e207942de83ad01761e6c3af922f282e3e4a8bdc325058d3ec68ce85b9032607940058089271a32f46698605253e32141ce8173248a211443881ff01c638be1e883b09923438407e4703818a03f2363c75f26e91b063098539014a46042218773093e1b0438186c68227153429f86210952430c27385f1089e03a40fb81129387460c2b685bd224126fe9e08916936f17d40bc876d2a6102ee1ce839b169d002e00580bb01425404aeb85bf0f3f09cc3cf49b39802570420b479f875253cc15f86b582ce05c6027818a8177022440083970175044638d95e28177467400581110b6a022405d81710d6a26cc4db8ba30e26036445a88b9171e440c486853f0e1a52e235ac1e51c5d05c60f283e71746064c0b992451086211487b8871041a08040fe81010c0a034c8ef8cf68177248448e88bf082e248448b890d122a21c448981bb21ee17ec0f283e7192226fc4e190a7247a2e7c101816f02e205ec308879f0d6a1acc7d88101023208345cc858303324c9c287946f0ec613dc05d86d525893ec613983e106621d0c7d8479f9242245c314890d122a21c448990f70bf607942da879d0f3216142c0875f041a15b408084390f3e45ea89dd1a90101431e17c8f8c9f6f0b1c15f86c504cd3e6e3498456940714fc07e4a01a27609a24ffc8b310f5217e1f194948e4305bc8b9400b872e1c84044880110be002c3fa8c3d07ce27fc500963d02de16fc8c2875f25ed27fe42f8721011220043fa8c3d13fe280c08885b501b230aa390c39701120444005885f0fea16d43908a0b14123edc309853f0e1a429c91e8f9b187205bc35885bf230a159c34787732a7d3ede00581a10112044442f87f508da429c91e8c3902de18442df945b1cef159c95191829aab1174a3089130376493a42fc1110b6a) (q (ReplayFast.packedGroup 6 0x49c120947c8a73028c2e2860f088648a429c9623092e05fc89980e922c944de1779136acaf017404354bf8d061de2a25c1a1046252fa3b8c77128955956302860719e9203e2d8880ea91f17eca47965390e2245431756518b624b9a8afc1e522bd150e1168542ac17579ca2bd4570289225e44b91a0ac0b5814b0554738ce211d400094730879031e867928080cb077c0ed80650086031ab27c0452c9b1a1c132564b8aa615340c547d38fbe1f4ab24c4e30e8e13a2b23c665002e0d4c0c5936307114f860ce822727c153962df818129c94f960ce93e4925b180c06f892d276d591633888c1087a590e4628872ac7f144c2e5563da45a05f447f885903f906be2db8583035e11fa883c5bd220d4eae42c89630d591b9e37382e2a1e3522c88293928767244c48e88a9117e0ecc20b834727551fae3d183e703ca43c420c85850fd513d60dd910309e958ee2dc83a10f3537b630388711c524a046f69160ac73213c4ab9281257237b60b78deca83316fc057c60f28324612033c067055e02bab0acfd51fea0a447df560b9eb63d7c1528f649e373c6c1af8ff8ac0b581414d82971f4158167c5829f1f0931561358c5495cb46fc1998ae4811306ec87b8088abcf17dc28c862eabaf18642fb9368a4b7496c91555c582ca060a3bfc54d0aa21dfa2bbc413001513be2bb84ef12054c5e3c787f289eb13dc27a8581262d538639c9214a97f0e9c8f547358a261cd448994e1297d57060ce822904415646009801107820c04171865f06a5555633b84bd21c5552e016866d097a550623a843caa7f08c4a805529844e06841d390db013e259aa92c5fb0c5953ce1f39516a7f304949fc4735837643dc39a54bf8c5e18c42e394be8b9717e431742138426244c2e5524183ee49029a2c78b2689538e2d895549e77153479d53298b724ca2871c03921c522b62fc88ac8a4300cc29054b189561baa464c5f911925612430c1ed220643dc3d794e28b97040c28994b10c62172c2e3857104222184ab154bf8aea52faa70c5cb0c5d52fe081963109e913360818513296218bc1f089130fe643dc0dd871b099952e628d9460a963144c317821312254f2e3a4874509c9259629b84e68fd7259445a47e9a1ee440c3f487eb0ba653824a9c3e7116a22f44a9910322ea4f2c2bf526fa4de518aa4ac9130c5d49be9378914a8bf1a1c26c545187720e32946d3cd251a099aa26c437086613a2a16c7a30f99501602293cca44f14e491340d185be03429fcc4a92a954b36a068156842706ec87b8103042608442c192cc8beb16c42fa53798d864de29f5c3ff04e6503415f8385058e0ca41a786872a494f7e2c8838ea7ab54b45b253c78bf247d29d5c39107114de635e8668a6830404a3752f7895a0342506c71714194b962a79378a5ab1c44273511ba2365472965c3a904e64a660e282c6a4fb2c1c93bc513195d496628d850f1615494e0d083a9297d1df632986650ef9493e2fc86aca48b0ea44a55241869a542a91bc09521b9485608c8529095214022fac5f52a5147a60c994c6a3bf0e5c90a51d98952581428251c7872e471a8e9c4a90a4e139a8e1c9f1101146fe19b833903ad46ee03a81dca36314dc3a5519d8d9212520dec54d0c4212a42938731037927be31089ee9423144c08181bb21ee174c2e78a10a323113c2b350b985ee1f2283ec6210952149c39890c30e121bfc0aa4d5fa45246040b793ea93ef013c15f479f84fe0cc2266c4cd0f3d21d646289268f3f144c43a4735820621d4266c58309ed08569ea832a841733749148cfe829f144c2fb862b122643dc0dd814e837b51a4ae241558cd243948df414f894602260818a1080df173c278400b8112002c088820b28e2184c10a806f00ea02840aa8a5d14b2307c35c839b029e13340de81cb0e6a43442568c1a899b51c460f839b0d72133439acccb0a6b1db491691e90f311336a388c1f0d72184c2df91850ace1d7c21c8b5b08ba33142548c1a829f0284a388c1f07361ae452c8a5d00ea03c4074814f028e0ec48f38255114e332c2df817f230a159c3af8439099a2d6c22d845d0f3d055610a815502de16d448041558e6a0554088806f042a11b4044820b0342028404b853f0e1a306c0c684e50bda12b4a32881308ae19548f3816d069a0f540ac8a1906250556088806f014208542da80890416002c0d0815502de072c29a846d0a7e1c3460d818d09ca12a425690d1089a19744fb8a4b0d961ae41cd850f20f914d6069853482ab022400581110416085403780a10b7e01d43099201230a159c1c8875f02aa1cd460dc61323a5055621c85b5095205545ad86b9183617ec60cc50f2682518a5adc5b50f3243b423e4155895612a42f084330a9a116c22e8a4b16b501be0058111041651c460c821500de332c3b681550b1a357c60f41558222082ca38800b2c16332a037c20b022251c40058c1914b229742df80890e1a14fc10a8613034254040ec8c1f02de42e40d0945b253215340aa84e709ca178425684ab005201bc5ad50b98b6a034c3fa8cd30f0a1b046fbd44d128d3066088820b1832357e29f961f01de03c41d48c4f84e63eda60cc08904161c3429f82150b6a184c00581e50bf618b4489891721ee06ec486873502aa139c08084a109520834a3785850d82306a39ac5fb042a16d439a4b5b8342) (ReplayFast.packedGroup 6 0x38d206aca87150607ac95c895712c225744b190f722ea243445f8921264e33dc20b8e2307c22fac06a85f3172503561d49312814f1e1c1148beb04662c8c0f280d50f4e30bc7b883e31932181c3e283a904e61e943c590a719e61d4434794bf2a5e336c05382c48f4f0ce420e88b5117e43dc1069333020233b44a887990d7253e466d47a5834249123c3ca81150a33dc36885b1124224a45f58915122e24743d387a5044a38a448688bf16461f243cc879b2a3a19b43c388768d1f16d423681a104662c8c1148beb0c12170c41794c52cee10e434795d90ef230bc3c5807d0d7243ac22d8b5a905f06840f2816f038e0804427885321ee228c486836d0f360d1c43f48158c0e18243e283d7020a15045f5819d29ca55ec0b7918f193247d485d92808ea31da48d0816f0c0e43a43a8880719811d463b48799264e46843a88beb04520f5c2a08cdb0d723e9c1d48c2e8ea3181c0b787c5020a079411981c704022c8c42788710c6a43dc45b907f041a04dc20e46d181aa1f140828209082633dc11f812b0da103562ba858501aa33dc4909691122d03563e283970332065c2c28575255e2e4c0f28607020a08cc591875101aa080cb48885281ab32643038a81150a034c06a80dd01b631a440b889f05ae1da48e393f7128e1bb44508e2906261f2c12987a506960daa3a8c3970b0a0f8c20b88b7117237b4486939919e51b460f28607124224544388203123a22fc48b890d1c5248f42d892e7016e0e5c01a8a81150a10743b491f1238e1f243cc87510da21e1c17b866d102a20ba957c1e519f216e41d092aead8305cca6347e987ce1fa2a43c5fb03d60374a434c038af615e4601457f92d221743d7857f1c450ece0f583b2ad7f0e448fd542980a650a2b5ec0f309d15aee08a947cad73090411f819d25fd3ec622e84a31f62432a27bc45d0a2213daa99c4a32a655ade2fd80dd066e4a92088c23d02215ad61159698ad67064c0f283e7180549e693c87ccab57215442c88dd12c61f343e485cf2b555ac6ab685d327a5554e30381732aa546a630091a8ad5f0e8499394c6ad5b05cc1ca96ad03fa214c4389197116e06cc09f841cad5b04f409d90ad883a42b40d9569b928e253c4a88871001222fc0b9839503fa5a6c0d952ed8742117403d85b702e606cc422884910e2228446981fd06de11ec23f898101b60374339824325da1102b55c71b281d571e0f293dca6ab02ac00241ff8c0205d40ff4c5991b621c42fd935518b2455c33a843f03ce07a400641b98a221f1a0dac60501be571a0d7c1b902de06cc0da8795035d5aa60f593dcad3f18442f848ad83ca22b23f5d0bb1c61192630383e703ca1facafa91412d3e04bc1b2864904215a9e87b8c56ad4b213c4389103122a1f9c2b9862cad4707d40ce822504395a860ce840525fd5a7e0f283e70406213c87b910318ae161496d5457a176081247dc5b50ece23ea576caed12414a96a2b862e920f1ea42a58767120e25849524aef83ca037c2868aeead3b2454438962ead3704e420e5699822a500a989c19d26255a5e128824d070955063389540a4b7128c92d84f2ad2b183c22184e0ad27104409387f30bd617bc28285a10445478e2ff876723c54d5606f93551281085613995130e6e085224cc4990c59301e3b6839d180d448e891810ead2324348e3568f82e617eca98568d82de4682060c0c101ed5a2e1aa9074ad13094412783caad0b15441a94e1382de384aaffc1a12bfd43b68768980ac0f1da43b68bf4a8bb39a40968de88107232c4138082a477188c91d5381a7023d6aa02c2f11f894e067ba82ed1cd148fe3b68af2a29f0934127832c9777066c5dd50b58b8608cca804b2dac0e1062595c11728b92ca63b392b9247e2a622b2c6010ac92c3611291c08387074c0e185a484df00c4137914f21392bfe1e0835295e72bfc595898f161a2bcc4c78b0d24161e8c3fe8b2c95ff263c4018b0c95e7201c5944ae582e64e0256ac7a92169263eb42898f0fea2cb24c8c27326e65014163498fad12247445f8917121a244c88196850dc62ca42098991131e16c49c9878523ca0e5c57f83e107ce1e7420e8ad50d6238d48c583d104822bcc572827307520b1c1c2809d069a0482b44d6890dc650c459456898dc617ec5944d218b6234823aac5730ea95a1659586e32d0a2cb43d1920b16515a1e48990f703da0f8c711818f07655a165959685180a2bfab42c6e327b22ca2b41d40104ad5a0611f81048dc7200459587fb165a1b8c56a95c18f460f9c3c2839718012b060f2956c8f031e0433446e38dc6200459546e39582107c20986e2a62708a42e193132b812b0656087fb165a20049838b2aa627019410e52e18b624b849c94953916a254c4a491030ae64c4ab3fc78507423002b3ec5970aa6179411184e109ce0134090567b874247eab3cc8712ad91c263848668983316bc22e8c18acef45c473b5675835259ca091c50b0246575c4895673843a468c11143ef87de0b8aa5ec54f0aa217942f394bcace31a1422b549f8da6527ab37c4b708e610f2b36d1190db959ae276851cacd30d6c1af8f68accf1b4c16956658e221392417c82f01c91246248965cacc7006400880acacc3075424980b0acbf06a498b85ef0445597634286caa39716dc8e540958b8a44cc0148095092d596e0f8821aacb3)))) (q (q (ReplayFast.packedGroup 6 0x97c88780451b893d6615b8de89e0b062c76dc1831ccf16fc8bb4cdb99b6021c0008de785d63d6a66dc00105d61bb466d8de68db3000417882eb010e1b647ad825f1cd12bc63b1864a95070a5441c46d98002021c36c802b00660bac1728f5b1bd24f3415b8de68db3000417882eb010e0b9436c869b1ccd1b6600082f105d6021c17286d91506399a36cc28315e219dc00090f91db6249c49588c5104a10f425a828300020bac0438f5b1eda1b64157812b295237a276dc2830cee1aea733cf5b1cd23db402582ad279a379e7c287951f212bc633b948295070a0c41c800105e20bac0438de905ca3d6c7348edd008a399a41cc69b08ea19dca4188c08be7012c172910e800320e47bc8f771ef619dc54180871eb21bb41728cdb15e20adc15c8de70be63df400084551db642ea578cf810cee11b48878261009e01143438f051bce3df416688c321fe2bc276dc9271e0a012c76d4839810e3d6437682e50be6115402593cd1f0221343438838859b00f41664f77810e3d647b5c05305ca4a9a76dc8c51f352bc61af8f7706e623047b54a83810e3d6437682e50be61154025910f05ca021c7ac86ed0be6115402593cd1f0219d476d8de715e2136434386931efa3dec7cd9151125642ec5414f9b806611d421f95410aaa12d40c5801f01fd2bc617280871eb21bb42f9845500963b6c6f38f0500023dec8908f9b09b64a32000c02f05060b940438f590dda17cc22a804b279a3e0433a8af122a2232c495882721763de40d8800108ea3df4874c687109942ee14182ad05723dac7be8f8f8d363dd623a86ba95e300bc17280871eb21bb42f9845500964f347c08675059a11d45788f7c9db7021c7ac82e5008a52247be93cd1f02345415b8a829ccf051c8c34d1585ca33b6022910e810f0bd41778f748003021c00080590256461c76d4cdb85ca1a444268c558be61152617d0ff11812fae25e855717192a167d984751f592a0e3ca8f788fbf3ee49ac8fb28f4f0b943d387d50db22c8c3468a8509b2014c0228a8305d23c147bd8de702722fac7c0855715e650a43ef80e30ed22c825f5c68d15012a0e3ea86d916461e9c34682e515062a0473c4a838faa1b645918a85008a37140298e6f05ca1e9c34684d91c9e155c5f58af3027e2a0a5f5d4370ebe1a3426c8053285215ac3ef83df07ba163c2c8952296472c8c73382e71cc52c8e17982e91eb12a16172954f0f4d2a0e3a38e7090731e547be46d98faa1e9c1728f751cd20bb47ad88390db2014caa746d985ca0bb47ad868d0fbe1c64ab286d91f1e1b347c88f8705da3d6c172868d09b23c1c3ef80350172553c0228de90cf61a3426c8f07286e0f7414183af05aa220c492911329420b347b6847505623e2a41cce6905da3d6c34682e510722a063ee87791077197c38c483985ca1a3426c8f072a9e3e44a1480531f0e155c06e8af28fab0b9407d47a785ca17cc07d84548eb70f143ad83528be717cc17b82f11ee917ce7bf82e91f1911567348e7505d6399a044c10303ca037419b8145107220ec04488712be1029e2f98beb014e429c67940a7814e33e440084548da308cc00544558da22e4c2f98beb014e33e40d083970b7e18442a681e5150e2a0c67b85b10bf624848f2923d29f6244c48a8917123a0f840b78c9921ee21c448688bf2306159c101841d0ebe1dcc3ba87d50f324c9c3cd94c10d6208349a887830e96040459187a50a6611542a28331185e204c68a875184fa3152368c5f317d6029c67c817323d2465c48b8921100233da2f9c41315022a143a88b93074216e43688cf70f4e17ec49089150be621c46768955093207f41008cdb0322065401681e9235533b63a881731725336e209875117261b4467b89210be62c8c48b891510e2244c0dd85fb0b720e844aa8499278245cc100858308ee32642e8918b0202045c2798cec94db29b40fe4b5b845a5aea40ac12112851d463a88b230da233dc490891d117e245486b88710bf6029c67c8397245a547420e8cf318d20ce430885bf185e0f4464c917302de460c2b395d9250e011c9514751844a1b4467b8921122a435c0ce80a719f22a1c54191e5245a0f84679810b0c225392368c0a7100233e206ac17523c1029e06a8b93014e1da4aa991f719ee33cc1eb85070a8e15042988b2319b64bb467640d5814e181c3e28413072e1da43a88c9923ea03544b08c2f11fa1b449168cf7102a33ca053cb5b014e2e4a5adc60716b605cc4388e29246647c25adc845128e0e5c3b480a7264e5b045c9475199f2029c0828750814f0e5c3b480a68da333e4660862716b61b445f54deda21a15aa5adcb5b16461ed43d38b9296b73304417c33915d91ed611296ba8f4f06a42fd884719b61e9c660839f1242247445f841d054e245c9308cf30b7a06b46608921123a22fc48b890d0c4e0e7c20b841d07c20a9c9e0879902de1d7cb3985df23051e9e66089210f0f0e8490e45f3922e465c314890d1982189c2dc83a1035a04ac120878719e617cc66d807b0a36472c0c9932717d606bc20585d68f0f245c8cb891510e2330431381ad048231840ba8c9923d21d4671a8bea8be704ac48b890d1982189c1d081ad048217cc3af868fa64e4eba2f9c5bd122e465c2f98beb255e47a430887b48be717ec2de891510e2102c71a85d719321c848c142c5845a) (q (ReplayFast.packedGroup 6 0x8d63db82350ef227642198a1a8ef318940fa92e4846b248448a90d70c221df20bcc235151a05e4306861115164d4c544417982f208d454684330ef226bc1f8880513b22a2c50dc5b10bf64d4c0f29525151224542df887115ba159a3bcc235151a1fe454781ad100a2a2c3c28433002e009c0c181730bf6301ca9892ab151108d63bc891521ae08d43bed22d151108d63bc89151c5208d454585f90a9e10d43b49553135e1ab42df923b151d1de611a8921151508d63e28179002e009c11a89af255e56340c1876918a60e747a689d9084a38d211ac7c50312005c013818b0469062630494d082f328cc332865302f22a240c487790efa2014545477d8cca194c0c487790ff22a3c308875f08661df44d785bf0ace05bc0f585fb23dd1df62d88785073a1e6c4a79175021d06262198017004e062430891770ada16fc0c14189886653ac54593d9151905e62d580270cca0d4c5198179151a17fc3d481891c2615543be876d13fa094c0be88a727ae0e745458235135d27f678c8e1506ae0d6c7fc41899466009c332835302f22a343d485ab074e56944d741798aaa1df43b68017004e194c7a083a5074e27f413289af031205e41e98f2104aa286a7a0c5550efa1db400b80270ca6062c0be8f411e9a0d541e982671e410aee15d964ea67b062c9b1533984565aea984c625035253c2957c43302de05d4a628a889d3b21c4ae34bc58b5e2f12393ce831d3a0bbc76247258406050c0f193388c831c943208726a2db45b40fe52a78c2245da94bd679122944ae385912a859b19bc23a82cca223043c0b9936aa16f1d5c888955d004e42da92bc30107825432756cead1d060b9c74e51b9a5ba1d9c98451678bf644163d79297220a50c22b9d5850ae64b6a8b2c0d3183544ce2da927aa15b07cc372507d8f5e59fa648c96d11ce37d263dc173215931de24e849f088e44ca639c84f10a606ec8cb84f30b06531a633c801045d317e8b391710151316609392ee9893055c16f8c90980f05cc3008c06978705cc5104b63850e411a57bc7af10c528863c28397136508be1ee807718ee288457b83b1045e4abc5e14b5f8326546a57bc41307bd288e2f684e080ef28845b18077271a2f0a50fc173234901de510862718e6312420081f52cea31cc6248e3514422d8c0878917121a24542fd85b31446287c209822b16be2bdc2aa938b02e60e740ca932709321d7c03d807718be4604633851918b131ce2fd8a2126fe2d8a637c40f03525004b394a258f160d3c1c44a21a69a31dc9a983be91ef1bb499e43bfa69a31dc92b8af7077e319caf3891510e24f748b281e517850efe63983bf11ee31221dfd165178631cc1df8c5f269a31dc914817f030205bc3078443144a28846378c7b291d31be92b8af7269a31dc5128a210a0e144c04a8c6f03f241f28b2cc73077e317c5128a212a520f7a4c8d0cd2bcd23de9a68c770bf60efc62f922902de23dc4c84c7b81a614dc8b2809493234d344908c7688ab037caf390cf03f90efe92b8af7269a31dca5c8c7b03ae0ea44c88bc3033a4d3463b925715ee146c2df92a7013a024c1df91b903b50efe5e1819d269a31dc5128a2102fe07140148e3512ce0efc62483b121e21152953c3a9033a16fc0ef91b9844e0f7a63dd34d18ee495c57b89170c52243428d85af2371238619c88e093234d3492b820926a208fc4898991189221843fe8c7a93230e9c9a881e5269a31dc92b8af70bf6245c486891510e2146c2d785bf26b2075ca4191d50d6228544c89373038a0274953856aa9071e0c3d253598c5224348dcc07d0d7246e43605351a6a2480492b8af7269a31dc1d383a90762075c8df8aeca6a34d34b4e8c76a4af4d3463b935918e642a49ac8c7324ae0ec49a883a72906317c48a891721ae2434a54816f269e075c3b6858ca9534d64639934d0bea31da9acd25707624d441d3934d18ee520c62f85af26b22f0c900816f1201520e92b83b126a2171405193ef874e4dc29acd25727ca0ec29a8c23124ae0ec29a6c80707bd4cbe45a8712a5db170c964c22918994b0e02892c2a55f4abc4038c76a55f4e345b15257a55e104c92b8c7704661b44b4c8bc2a55f31249578c7b24ae47ec63b839f216a075a957d2570ff631da930c19d044a464a92bd261044a2f0c92b91e507ce301463d52618826002cb5d8bc2a4af31240f683e30bf649844a4925703ad4a8e31685751c45498697094ff18f549160ce8115043548761f286aea3c30e8406a51ab8c0216dc96492eaa1bf040c288845d0326437c8e5515381be23ea71ec0df1c7943e6a1393cc8f9f07943e74643804e005c0c1957a841f07948d28643041d43ae2a993eea19b433c9ee50b3a1660f2a860d0cd065d42ee021932ea02702fc84d5009806655027cdc23126991ca639486ea9f03028411f4f7da0260a6c80441bd8c1e06f27bdc023004e07ec972493f8cb21b2a225c5bd22ee460c225893e9eef01e47bb422f845e38d27bbc1ed21813d66a299429221d379e11582568db31814577445598f6103c5e14087809a454a000c45500020bc4175808705ca3d6c7c395451cd11156000808708aa379a041c059006619dc239966f026a020a22ac6d900020bac22a8f8a99b7399c0c5445580020bc4376845505ca43a236cc00105e20bac04382e50db211d466d8f5b1eb2) (ReplayFast.packedGroup 6 0x749aa850908ba1adc2da88e511ce18a44b6847b272610ec557877d152d1ade28484a31bea1c6c0f5860501be1d2c9ee86ed2669121e4ca8509094616d422e848708fe23340dd91031bea13ccab193930e3604044f1919d155d121e284845d132a128c25a8017004603dc0f580df27ba213c0dd941d1d61022e35b8a050d7214242da845d0a9e10d404588e511ce2434314919712da11e44ac9393087626e45578761152d022e28484a308ba37d4279871b02020e7c8fd8aaf01162a5c3be89b9090e46744f1477d8a9e10d43b0c5bf2475022e35c808b07451ade28484a308ba18640f586050d6e278c3b084f30202544c55787af04691d8698f88e88d6f5aec11289b92cf6190e6378aae87471fd455541778b7e18442b340a98152125a03ccb5b1312384c4fc8179002e10dc011864314ba144c2d8877d14ca1ebc3c280790c62244c48a8917121a18a44c08a450b8a07aca4385fb076205dc52a81ef149203dc547812301be4f0c3cb82a51a5d07be29b87112d2905de0f5854b2c2e575c5308a490a6e063203cc7850f5e16c44c4851313f225cc219842d002e10d400e89a901520e8c03c948b1226245c881890d0c52465c3f2879b0f3a260491181b30e3e1c7435886b7148a15ec0ca8191000a126c29b85bd14922954091876102ee07bc962477d8c8629742d8817916b62624289877d0c4a384c4fc84350bf618ac48b890d0c5226045228ed313520e8c850818f0b0a1e3c3fa8c0914c24e6452a4ed396b6262470989f902f2190c52e85b10a2617ec31589170c522604522854f086a38362e2923a951f1d7c46d8871086607ac8ab81b502de155c54746438c8626a4706880114c1190e5ad89890efa05e400b86650046194c11485c3189a200452480f714c2062428680df14aa1ddc32187670a823b4a3becb5b1312384c4fc817913a6040c7bb89a9216a29743be948d14c942d60818f771352153c21a85130b62084c31883e9122e2994314923b130217145224f778b720e8c7bb4b5ba16a29743fd90b514ba29945ad878513a61b449d289a8a16b384c4fc8179216a29948f7916324ea274a8b1c5fb22c547be287850b148a2924a6e8a61243e585c3af918114a9458e53287850f5e16c431383af0cc2008c9d0862b07c2244c48b9103121a0454b5d87e5044a1c6c4d483a3108e1e74522832f0d621514171874b0e1e202285ace1302f227e485a8a4529ce15144d483a30fea29142d88433086a29842fc961714aa16f424b8075243e458c24c50b58a1e1fd45308e3d8bf238f2709ce13131247bc4d490b514ba48643da89d2a43349d4a7f8a64a3df384c4c48179243247ba925c547045a0f5a90cc43327a229145ad8a5d0a1e51844899103022a102c13995130662299438d87af260147be0d68e131312274c0c9800b23d24a7c52e87fb14c947a6313823ca33b103cb2f4e0d8f5210cc0f5860723fa2954a6294eb02de1d7c7069280a2ff1f2c71492189c2705e47098a650f0a1ebc30c81eb233a297428985b10bf618ac9d08913122a0f840dd910310e21f94139871b09de0cc408084f30946292452e85fb03d620248bf91f2a33b04ac2198017086e008c78d88010c863c66305853b09c23c642714f1b886610d478d4e139c261fec52e4f1b8b8215048ce46439492037c2868a61148a23ec52a81890c853c6638880f49c2705e428985fb1c2642ac5228e3d0fea298271ed423122a38a48fa4e138bf626a40bc85132536245471487f523ea2982692c0dd2495300e2d492e895bb26f403d8a7093fb27f478c835906ba3c6a547c56b14a92a36489955095174ce44f14a89820638f2526c3f927cd08de5248237131928cea6f91f293b304ac30c84b5094618149ee80df01ee213c6928904935f1ebc3d48ab2918f215446e81b48bff142caeb89130b9508d61f2857f1806240a0bcc5ff151e2a2c0bc87f7151905e611a89af15164abc0bc8a4d118e28cc1d08433250203544298a89121a465ca75875f2d5d231e46389d9046a26bc0bc8a4d074217fc5478a8b0f7a1de43068609151a035454448c7846a26bc2dc8179149a0e845458add151a4abc4634add8bfe2a3c3fb8a8a8bff2a2c11a89af02f2293470988430bfe276495791e88bff17fc5468a8b0c1a3d045198e13109e251411a89af02f2293421983a10f0a16e43cd875f29d62b72709ca8b0bfe2a343068179149a440c70989d91e824e4c5194f418f6e1de2709d0f7046a26bc0bc8a4d03260f9c62b45ff846a26bc0bc8a4d1e822a242ff895d121a384a2ffcf41151217fc3b386ac9e8310cc54594eb0ebe3d0411a89af1c621e142dc8bfe9e8308d44d7817907422932709c3a10f0a4e62545ce13151e08d44d78179149a2a2c0878cd9122627648818f41243628ca7a0c17927262932709c23502f231bc5458e1313b1385611e81049c2708d44d78193046a4e2c4d74add98c22a2250dc53b0c161c44270423582f2293450d8a8f15ba27641f38235151610cc8538a212b722a2256eca1b151e08d45458179149a08a471a95cf1465286e11a8a8b0efb170ca6b423582f229342a784351242244c881823514664e4c547923b0b7e2a24b0b87f5151908d64908917121a245486b8913220616c411a8a8d0efa27640bc8a4d238e48b43c18a890b7e4c223beca8d02f22934ae18c05151d))) (q (ReplayFast.packedGroup 6 0x1ea4a6881230a962bca2eac5d5002e008c25a80f70d6e003433286530d52278c06f91590bbe1d34a68877715562a5c3b38e788e9b200c00646a982f216c4aa8891510e25aa22fec3fd27cd17560bc86b7001a089c0f589e30b624334aa8455b896a1adc0068179004600742a4855b044e04a42ea897b13aa278c28685b5125a200c4f445d5802e008c25a80f70baa143408180df1c9117564ca85fb24e61ff44cd455b896a1adc2a481790866008c00e874d0ab6082409486a9132a262c2858faa8ab71d3435b800d02f216ac2a588030ffa26bc2ad899503d6048a2adc9af0aaa12d430a85fd0b56152c25183af0c32153c286855b0c4a1f0c0f185d50246216455580df276d1d3625a86b70a9200340bc801700461d343b088030ffa53444d785df22b207ac4ec897a8ec305e4011801d041204a435489950bf649cc3be899a8d531434354474d802e008c25a80f7152e2bcc28592708d6f201c006455b92f627548a989e88ab310cc4d689ab137a26c428487670876423a2a1c9b10ece26f2252caa30ece2aca20dc2b92b0d0e8e1fc800c80f31714a8094e6801b003403c817908360e8c25285bd0bf64b842a189c51362585c3fa85588a87248448a88710bf64b8431383a10e9a31844ed8c6f1545129621981eb124217ec4898915122e4b8487b8871121a08040b784a50742156c3a6854326121e0c3c7963b2c422a8a2a1c43313da276cb128566894b2714311878f29e24c240c78e2313390e8e25287fb094a1e3c0f589b90a8616f454b91fd0745150e1d093090e9a278a054c433002e10d400e85c11e36150405444a58866005c21a801d0a86170478d8541094a02a22a1caaf2cf626e2252c545086610d42e08801092e129403a83a12cf6310c85f8aa313da18242a1441b8a9e10d42e2923b2156382435b81eb08364e4c4b4887103d647ec1cf8a0512fa4f7404589fa883742ac70486b70c322abc400808b03122acc053841b15451ade2fd92e1133620bc50546af8b8a028caec94e68c63128c53e455b886610d41d08c6102ea310c42993c100ea4c3a2acc54f086a2acc70689bc846b181c940885912c6458203bc22527c5003603c8179001a08d403b441b8bfa128c4834235802e009c011801d046a1fec400855908361294a38818914fe2a1ca3683e523c512964de86070ab5106e1d78801086606b420d84a48ab308d43fd85470c6216dc2ac967b2b260f5c11689ec8c631fec40085470c0a128c4d781eb0c32156c11985c30da2062431b85df0c622a8c4838ab28c63128c30c939312d2233c92289da8ab710cc4e289bd07ca1e148dc8dff2b5226c22acd67b0ab22a8a252c4a5150d1566302843b0ab508d63fd808b0ab21814251808b03d61864318899b0f5e0f949c9967b046a25a44bb897b120608a42058d588c6318140f5843327ba213c42a910311ba4e4c0da94c9298a05bc2ff89c5100206222ffc3a100f6484a2acd5cf150d1296b3d89ac811710cc00b843700463c6203bc00d00f210cc21b81eb00ee262c3fd8a7307ca4e4c3578969066e21c450993dd1436299a03bc0770ff629ca03bc3e500ee08ccb3d89aa80ef151c40083d714e246e4534400d80f2003453585fb25c229cc3fa93d914e1003603c8179001a16bc03b95511226245448b81bb10e224348cb94f51bea040438d81eb27ba022c2ac84a5133627b48f281a907c208841128331138a09cc4ac8a0a894b16bcaa88913037653d40808df50e36467425285598b5e565caa844a58b5e554428785f7122606eca7a81011bea1c6c48a887103d6080c48b86291c52435c22e8433002e009c011865b0ca60074252944307c21fd498b951329fa1e8436589cb0bfe1f3435c84bd1b7912962ac83a113b61df44ce408baaa2244c88187af07ca1f9c2bc812280ef05e4006850f00f2022c03b898d2972245c314898113f601e487880a700460074206954729fe544c2f79675025101de0bc8079001a022c28785af03d617ec318891510e238a48b9820302de034c8f984a501ba47cc87886b700ee2acc38895470bba513235bc5fb0f52585c3e686ed289a17743079547154512962198997243e585c3af941b15e5022e28783af0866022ca6e841b807a0f6a045c08b1c7a29fa045d0f10fea029a006c079011629f4006853f29ba2aac252895722064e4c55784330c0e10dc20d80d32c4a138a252c6070f5210cc21b92b90f9a1d9c3769117152d106e0f58fb4807b14fc0789664801b29f40bc8079132a003401e8179132a129435b89e307c607b4108841b10ca28144b8939329fe2aba35bc6b7155e1fd455584870c0e2a5c3b3916112c253fc46a898114091ade252851108ba1ebc9c9896912d625b4455862911ce260427984f7140a174438d840b0c8709cc1d4956e894b040408189e3033a102c11185ef2a8e573c557403d916a22e488186292726260455794ff140900364ba842d137201ec85f89e3007a22d445c800d220618a4080939313022abca898a04807b26e41d0841707ca190a006c07b074214442da845d116a22e40dd890d0c52465c279847b239606cc252819503224c9c40e803d0019121e30794d0811705e422e8079086612d4284808b132a152424386b708ea1d84099904e8ec326540bc84a32b7a238c46d81b48d6f05e425a85490a12121c3588995002e) (q (ReplayFast.packedGroup 6 0x30140ffc18d033a01e4312800d1476170ca78878f001a170c1148179148620046268a3f031228c451b81ff0c6e141c2a38541130a28bc46a88fa83ff175c1f091e280f306340068179086610dc2d8834908fe0fc40ce822703fe28bc2e291590bbe078c1d3807903b626140b7851327364ec451880d30a6e138a0ffc47f07e216c4006817927ca4f841fc898502024f9c2ef81e30bf618b44898915037621c4a7a946f1462173c10181ff01a6037451f8a0d289911fe0bc847f001a185451789a50bf6211c4fa83a5134a28bc2879267122e18a400b801d267209cc4c280ab058e01ec3588bc48c2b10a471a447f8c2a11fc3c983cf1b812466289850b1319185623f86150f271de42de87878866005c01381832b1a15aa30ad68f08fe10dc2a7861529ee26f44d8868f8b62246230ac9b10b6205e44ac89ac88ff16c400689a508fe1a3c3c38615146d1e1e51f85bd021e245471493090f1e493c521468f934a1a3c2ea8a368d1f16c430ac17527f911fe006847f001a1db451b447f8ebe10cc2de91810ad645dc518816f0bbe4564115845513090d260c685b1001a05e421984350c2a28b44b689a507421a3c1a480750bf618b448b87870ebe11fc51b85bd093615ac35891b488ff18540068a2d134a16c41d085fb0c5a245c8cb891510e247240c789a50c4e102cb3981e308fd1e1e2d8800d074217ec3168917121a189421a963b264e1e0c0d48c0924c628da1a4c3a10b6210cc2fd89210932245c0b78175121a465c51b83490b7a5884993468f945e28b44d289730742143ca308917121a1a3c2fd850f134a518448a90d70b621e1c23a92eb146e10cc00b80270ebe1e4c4bbc1830ad91e4e3c985fb0a1e518448a90d70b6211d49758a37122e243430891c7147d25ce1d0850f28c2245c0b993c08f0f143c3c3946092db25b40c64077833a01da4b6c615001a28b44948a4312da0e7c4b9496d8c2a003451689291486248448b890d033a16c4312896d0f361e643c194f10b8a28bc35c8973a9fe27d24b6c615001a28b44948a431242245c486819d0b6218944b9879d0f0653c42df8a370ece25b24b9c75f08661e4c3b49203147e28dc3088e6692db1fd451f49299242245471485b10bf6245c4868929257628da494c785086616fc8ff8a3f0c2245dc3af95be920f0ce491546158c4e301430a87791011239e1208e348ef318447a046158c2a1de43d08f412416239a252c4a51251185648381790c4e18544b6935314f6142c1e88a1d231646dc08096b7131d25b62d88a4914aa256695e9550920f301421b854f29ee2e9a473d353153921ae5328aa3156647844e2418d831a239c4f1890713da21ac90789e890d721ac2198921122a435c4ac922d1cce276a4acc611245a276a435c9590fea27b43c2875f0b62200c4e9839710d624824acc75f0cca194c4f487770efa27b4498c7a31251063647389e302f206344f495531339241e0068c05139d06364f189070a0e142c0c689d6920f200c4e9899d0fea27b44f1948b047a241c4ea85d5257e276a483c5fb133a1e1448b890d2a2a0e842d88433002e009c0c181731e1e11d424c48f787563e6a473c8e7100227a2473c433002e009c3e288e7298a06240c148e98f0a2ffc71848e7900e274c1cb880713a6276c8f0899d0b8649fca6b89ec846f239c11b851114cd239e28685091315183630f84370a9e1834a6a48dd83ca084246ac0df1461233e27a9494919b028c86e485590e2287a40ec5af1bea06ec54647f9ad72500a3b0c16f23751ade35893728a9705248c5447f8bf6302a1d1c767152d07fe3038433086e21c4714820311ee1f32006c3a30d6e1d840068179002e008c40e81ff14fa152c07a847f07a62aaa23fc7110a96034c4ca89b90b7207ac2198017086e00748fe93b7152e214c30781ef0c5213840558a6b1302141c22e807b140a54e423f454b83d626e4219843723e62aac8fe8a970c1e138c3a3944c83ff1d8435b881d132a07ac1d189b9001a05e430c8017004612d4251860501be143407b88cd10aa2aac3fc85d5155e2a5c3d7854b271e07fa42ad30710a923364ca89b9002e0074055854914d601ec6e5481d8d6e1d841d189b9001a2074555933913c624c442ac7fd155d1f0e21984370f85207600686b70ec22a2c3b086b7001a0e8c4dc87f9274e2aba3b0c3a3001a05e4401874d137a17ec0f585b10866585c90f8bb913621d7c48a88710ec208044d6816f28351f0e30794ec8ec338a443885fb03d61ea49db81230f9a12f42148d5c8e9b17ec9bf45d58b7a18442198017004e060c2b343a38baa0e8c00681790ffa1d342fd8e0910061d8493a89d513d2518c48a8e29278d1d864d7920b15651d3600693e50745175635b800d07464f944f187fd155e200c3c28aab0ab71da46ef43a38ab61adc1d18a7d001a0ebc01385d5033a089c1fc83a71006121cb2345d58d6e0e8c4ca800d02f2278c08187fd291a2aba1d1c55b001a0e8c3fe85fb0baa1d3493988031566121cb0b8aa28e9b200c4eb89e9090e585c4ed45d5950e49cc4eb43a3801a005c33280270ca6089c1d193e70bbe200ca6887770316370490f8f1302fa2a722adc6b702f2156c2e285d503da1aa42d885f724e6053ca6b899a8d531b644ca45d58d6e00340bc85d512f626540f582270e9a16c48ac89970bbe) (ReplayFast.packedGroup 6 0x1eee01996448c0700cca3942438a3224b201fc03f04850986180826082f3180c0bc47298f761ca24b9c6772cdd25c633c91368bef17dc60148558aa62152357c67f0d5d25b6175949e92b3564492b45ad8b5a46a24a0c2bd2cc1019e022806692531d4ca5f49198bf659523e1c7bf0f8504163e28104860f0c1cb0e48fb819e572246ad4d300190b668a782d885035a5c14045238b56148a44bc60f251921ae31091d88d8316d436048558b2e54223e1c78b2b751e4e3c88e3281770e5c05d477d8c1256da371c04f03051abe01f844085830b040e782c28d531464b05463381be180c4388e2927ba07f42e9816f112d18c60f291988c1b09fc1c645d58f7e4d122c2c2f905da40922acd4531bd9090e33f93fb0485150e33c909c894b0bd417b8e6288ff183c8c8442d9fb20bdc742429388fe10b4b0a828d05263f6a23fc47f1efa0a5c14f900c88ff3efc7dd82a51f8110b6142828b16c510962c793de84c30984887864f00220b8a1dfd06f1eaa0d5c83f43a39c4e378c1ab8e208693550c5618517170d08de72c8e6106b2395a0e1c513290d05e6286953282ef3ac474282f51d9d053e0d495888247045419840d58bf6457a054c73d033a104409396930446167c96c407981e21c4429f803d0e9651940ab401d831600a40cf90d0801b01e40068177029e00740548a61180a490c55940a9815216142bd817900f205dc0f2814f003a248448990f701aa245c48685b1001a471c6028921122a38a42d88a650f46048c524848714aa1d9c92740a9803a01e40bc800d02ee053c054923d02de189c10481e51242244c87b9333038608fc06a86af122a21c42fd820301a622b4b28810103763014539850f046e1c6c6aa84f1014e173c3e184a4846f578c49c8a0b145207261998aec8153189c0f28921122643dc06a891521ae02a440441c3801604144c440d5841247a400581051352556c4c4401d80f205dc0a781e5003a03540e18a61137a064c1d083491a3e2a720e1c079029e00740e18c531351070e03c8177029e007406a81c30ff621acafa91410742150a0e1c07902ee053c00e834901ab082470a8a5c803b01e40bb814f003a297455580d52b822aba00ec17900f205dc0a782090cca008c329801d03121ddc36881290386298452a89890ece040c77086351dfe14340458a4883871b440c481c3214e1b8a0e1c6d10312170c0e1860715de072453d876729ae450405341c98da2022a0e1c08b0206005c01180f7038629fc28680df0c6a39220e1c017004603dc4cb8a8914fd053e03c8177001a05e440381c30ffa07240a741ff874e06842df8f9a839308c4ac681e508660724490891510e207fc9a98a9d079a121c2df856b077e29fc109c16f040d07fe0f2823103925634490891510e210cc9a9920b0f4648cc0ff8aa28393563430c8aab155e181c3d191f70ed22a5c3568d65090e255c3188904829f05dc3fe81c3100e01e4104817900460074094814f1556265408181c8829f24844898213029e483c4cb414f83ca248448985b1029e28449a9920b14fe121c54e42139566266c508920a83ff16fc8a541c98ed256342148ee0838701e40bb88070ffa070c4dc89bd241e27120e1c19318a64e2c555418d87462aaa0bbc177031a00344018e2e82ef20040c6800d00f205e417281771466070c3548a7c8387070c0f285b10bf62464a244177a9ba05dc4018a4882ef07940bb8e090baa1a940e483cf14b905de0bb850b0a1229aa0bbc0e303ca0824219880300162974522823d0b6237e44a08a5502de05da0e4d2972aa10636400818c83870374a74418d80f205e43fa818d0866490c9a9923d154605bc0b986110ace16fc4e2418d955e0f9c4ba842d03ca06341088c57020615d44ca94dd01b229f20c6c3e721ee4cba06ac77d214e2a5a054c77d245a2952006c0a91006003405480d5148628fc403920f147503563fe80a980f208240068a2d0152002c06a861f0da218cc4d28f7b0f4206343fd8a42831b1e14b5940d5801628b41048a3b23d203544908917121a10cc2a784350cb6194c311878f24761df40e185c5039228dc51794ff13ea1b2c1cf86b920ee3d1c2ab8798815300345168079041205e44c280a91476144c109873507ce1c6c52195af0f625a02054c985145a06344d283a121be02a4517418d8a9e10d42e181e5031a48ec521418d82060f9c1088865100225c496e8a3e81ab24a452140ab90aa245203cc00d015601e451d88010156003451f800d015607fc03c8a3b01aa290c98389a481ab26943ff8a2d07421fdc51f80d5069228da055c07903fe08dc4dc818d086e153c05594f70ef229f48fc8a96815708dc03c81ff1372063400b8665004e194c55580ab152e1ddc0c2876702ea455447f90d71016251cb578a5d1c6a0e742128f4c815706348db818d046e01e455581ff1372005c013801d132a56340c1879302e61da453580ab00f6378a11bc18d03ea07fc3068e35045a08dc1a4c5bb0f0d08de0bc808b01520d2400b801d0156009c0c286650ca61ddc31a8559046e2bcc53d8a690a1a46f211bc76723c205d411b8f54869326f44cb8a9d14fe29c456e850d08ba10ec8d541ff831a07fc20f818d03fe463c03c818d03fe10dc2a78225132a0d2455594f70ef229f454b80df2c790d260c681ff07e20d243e288088693)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x364414282991b0a34641b98d8f06be35440178d4282c311b423a84771b264d946ca405980b204cc042415f8fae1dea083c7951b2d020e1b083631a86367405a8d97053e04246968553225e020c6c981071a310426024964a820f02f46cc80b51b2e11d417c897c817b1f743bf40b58aa244b2041c54d0aa6010c0c5402f8a9a154c021802e80c717942a685d926ba114a02bc0571aa1017e020854f0aa602fcb0940578a9a154c017c1c5030900163a487450e820b944bd8005005e3ad482d90551de602dc09884ed00ae414402f80631fba108c2c283bb2212139c3ed83da80c752248868e1705060ac402c815f201d017e05b82e5280e385c02c81071066249402f8fdd221a1b24890405f8b0a0c5480782892931015e3a087450e9225ec002802f1de6415482d84ed1d6a04c405b83e105ca10e401c84b92796015ca448fdd0846161433f83150776403c88480610a02041c65c8833106e249488988f32932110428f82872251015e75a905509723bcc82d84ed0262055c70b8b1d08e6439c58a402f800a1d043a2874912f60b9401790571de23ac417882f920423f641dd831522121a1ca4484d900ae402c280805f02ae3ccc016805b025a4f2c82784bd163a098414182b9293209b4776402f800a1d043a2874912f60b940178e4505e20be47748ee307764424a4481571ba604ec02f8eef2796091c141826080bf1a1c031402f800a1d043a2874912f60f84172802f1d6e0bc417c90271fbe108c1dd91090d0e522426c81571c323cdc02f905300c7443402986c90d9a115a02fc131097610e404186770a424f2c0d89123161100be1728245005e3a3c18a8e9905de39fc3439489056244341318dc91d5e00ac09a842e805f13b436786b107c20b9417882f9097602dc0988063106620c441b802f121e206447988b312d225ac28f851d04e21c8c32086290c2e18e432286470d3e1a7437985f90f4602d446c890300be05844088039005a11f205acd87062a362a031c131016e12ec276810702120164031805f016a02f449e88f10a3e09c4a9296a7122502f630e84bb0d9e1c8c32086390d3a02f413888eb11da10c448786f30c0e079496d87a322f109c628f85af0a3902f630e858711ae21944b79314816b35bca448d1a805f1b3c4188837121e22cc39186410c721a7496d86f2800b1d043a2874912f60b9405e8315000a02d417a802f085a38fc7448e7b048b1b3c27680610d421c8c138893a805f1d243a086872912091472480571da23a4c147805b292604cc26c83bb10f2396c412802f010206c476082b904c10916a4486870e921d143a082451c82370c72684d907760a3c02d9493027e38ec884887310f200bc462882512e60214723846d106909163a4948902ae1a1c3a28741026e091474b8dcf09b20eec1478e5f22120dfc36482b91d8e06c40418ecd106b447c366d1210c1e139a1bfc741221a4f2c76684b715c1091609b86cf048a0dfa217c4b711dd0dfe27687492912055c3a0837f08460eec884850116162b8c15c83971d210dfe350949913fe1c8a05ac2e51d9e3b5c74a8e4b026e13b403086a106fe52246e6949310f221ec41a88b3020e1c8c05a86cd07760b8a1bfc6a100c20b9474383bb050a526443c887b106a22cc0838723016a1b341714005817a0c543a087450e9225ec17282f305ee00147e18ee71ffa400403086a1016e04c4276810704e220ca002c68709b21a1c002826684db06c4136808082bf0dfca4c40058e9252240ab83150e8a1d0402993cb02be001471b8e2d1bae04dc25c83bb09da2c74884850082bf057c122c28311a1057e029802b135a3bf47a9908d212a406405b806129325644217824510e641b40af8910935b04e41239091202e3beca49805b016e13b41bfc879106a041a123c47309722b843648b14817b1d043a2874912f60b94196899b0d0e52241588157221a098c9e5802b009e0de41bf89ab017a0bdc174901f206e383c77584b9026e0a8c57040bd937a0a8c4d681b1017a0bac7218ea101063a7a05ececf1d4a3b2c7258ebd026e091c05e842f00b2057c89d49ad9336275472e497b85ca0c6c19089ad13361a1ca44897b136226f44d789d509b239724eac2e505d6136472949bd9b8e0bac6e649af851e26ba4d8ce8d05d63a524d7c02f13360b944d782eb1d423a9ca498873118a25cc9548e9e935f016c017899b05ca3b3c76b813f292621e4412808508e64aa4765497b85ca26b44cd94890d0e0bdc17490371c1e401c81d813d005a016ca49828f09b221e4795882512f6020423981b1203e26ac15c910c935b0b944d68eb520b6415480785851fba522470b805b2552234480f828308e65284136897a935b0b944d7858505e2409c7e2900520421a1ca4484d91c163c8c01782e5255223444d6901e935f0b9475b8e991d623a3c1778e7f0d0e522426c8dc91caa00bc95488d11d5e26b614189732c8652824d5d619299e0ba4818499dac3241224cdc99b05e60bdc1748fce9337265c74382e71d49265e17582f51cf9263e17982f71af926361b1968a9317029c660477f8d121dfa4bec4bd007d1b5e36b94a1224a0b424bdc02d02760212477c97308e6444c477966a92eb1e2c89a49539d5a254c7ea82e91f91254e17982ed203924b65919380887f11d421f457d87ce254a277c57d09dd) (ReplayFast.packedGroup 6 0x181c8b7466d8f7a0f2a335c99b1fba40941768eb48c8f037c42b88df26424f722b9c419116a22f488191750ae519163a8838a807319dc01c88810df519063208ccb214e2f5a320c921122a21c486b91a5245a2f5231cd0b12af118760b2818a8c2f1c9c17882f91f91180e06280fe8beb17d4301904306aa3f82301c36306b23f4a2feceab06b23ae22fad04d1faa0d7481f45978c22567a0f6c1ed07c62e122c9c1a908164d6a09bc60725ad00e633b8039087904d609a8137027e374209acde9026a3b722c3cf891bde04e47384063808e018a2a7c2950a9d161630984e68a9f00b419d4521800239d47bf82ed1ecd0c36346830d09b1147e175813312da14769dc833e8a0317ecb2981fc89a317442e9927909851276452836e891b50540c3447d8bd61774a33447791520eda229c1eb0c0e3ed495c44518b765052220c00f265910c69ec8b9a82e31ff40b84387870e4ae213cc279071910be0be817316f910ae00892f887f754bcabe437f834209ae3a8838e84c309ac1c7425784961a4c88f84610cd1057e0af82610f7a1e843fe920b0ff632120b0c3a526e5057e2f7815f02c217f40b8416182be1ec412b826106fe05840f287b90f621ef42ee87ed0fde1ffc0d083a70712560414393e91a0d0dfe3d88bd90ffe2fe212bc2610f62095c5ec83fb0f62095c1308bd906fe057a1fec6850d0645da1bfc7b10b621ef45e781eb0f7217743c781a1074e0e24ac082870861095e3fe87b104c2057c3dc85dd22623334afd828682bf095c0af8441073a1ec43de85fb02e6043c4aa8915032621c49048bce84af1ff413087b102c31fec668415f888209843dc87b10f7a17741bf8257190e33440f5815f081e16e449b8ccd051656040b042578bde10a412b437f82e61ee43d887bd0bde17742fd93f110e2435c9048c8707fa0e742fa8ca3021e245c8cb842f0366063c3c782571bce10ac581838900f656041bf8c8e88831ec413087fd170110c649b8bf4885f0e74a10442d802602b21bfc5bd22b50c560bf935a861f0bdc18742b3882631ba14fc76923e225844ae8009121a4ca20b0c5ef02c259d2145c5bb22b50a1e2df915a84e3181c0f59457257109b630387a10bba21c4714820125221f2a130c41302e31ec43de83d882c3103c0d482290f1e0e24428838e82bf17bc12b4147868e0e3a083c1a9022a088a05ec5532d0902d62059312810710149ad405f8f5e0f9420b8c010eaa22f2018c6770d9e12f437b402f805e35ac04182bb005e35ac04180451b1a17942a685d91b2e017c6c980b51a5a02f46ce803104c20adc6a1956b0aae366427484bd18520a440b04031805e35ac05e80311b3902f62a8854d279102d60178d6b0106011418593cd1b3a365c12f82b70f2a364202fc02f1ad61a4c02f854d005e35ac88f8083091a4c2c2f285d909ce0c3495440839b1a00bc6b585e50a9a176468c815f035a020c6cb80bd054e041c1868d2d1b3204e405a81471b2502d625e8602810700bc6b580831b2234646c685e50a9a176434380b50572367412f88d11026561c696830d1b2613a46a18d99097a155c614828f02c30d7c6c283731b1d057e0178d6b010636442f2854d0bb2057c34380b50572367412f88d11026561c696830d1b2613a46a18d9902e62faa0afc02f1ad634646c68d97054e041c69680bd05ca0c346cc866d02be364c23a954b097a454449a892b28ea1aea0afc02f1ad617942a685d9028f4c2c4b2911e817b365c083802f1ad634642c985892552364c24d847502be02f4ac18d9d028e350a0afcd931a5a36342f285d91b3213a417b8c5a828f34640178d6b010636449548d9308ea3634153854d0aae0b3461288c3055a057a083cd8d1a320a9c0178d6b01063644025830b02c2097c0848267279a4aa41568d430cd636746c98d85059a1a6c43a86ba810700bc6b5803b1a86020c696804b06164f341b28d9c8107020c0178d6b0b1215342c981072616447c29b849c820f363468c81390106365c0178d6b0076350c0d882a31b26180c25e8d9906ca02f46ce40839a3200bc6b583910076350c0d885890b2e07746c682a30106041c1588d2d005e35ac2f285d911a2204c1868d9309d2366425e8b50820f0e4408383571b1d041e2a885530b2a165ca288352810700bc6b5868700bf012c185826680af0ae4b26403b8a9a154c0b84031820e3642017c02f00ae350a017cd510106364401881cf00be34f41b38d9d007609c46cb802f04a63634145829b00820534136886721fe4a746c282b31a39017e1b38d9d007609c46cb8031005e020c6c88253028e35440e78d8d053609b4437890b0516010402f9331049a11b41438d84828f051c145c0bd06250a1e339828b0d361aea138c0571a8602d41b38d9c80af00c402180568063363468c8031005e0b9414c826d10d2223c138949b1b2909c668c828704e20a7a143cd19050e0a7e3a48d96850f0a64018826d10da209402c8d3d10de242c43390ff0ce652746cd832511823612138c02f04a60584189854d08da11d46c984d108a109b601782e5213a19f43398d9d016a365a0b0c54d02c109862a68553039657ba122c4750f75061620283ca82bf30bc6c2402f8a9a00bc0af8d9c805f363401782f31a5a0d9c0848d42805f363401781d7010636442a683671a860ea40c3402f8106)) (q (ReplayFast.packedGroup 6 0x2482320d1192aa9111e04b830f016a189c22395ea89e303c416b83ff29c229d4388803d001a0ea48d780a10626014cb4b834d27d5111e3fa844707fe068410486270c8208fc1e884f1075246bca9081db03be0d3404e818a8c830f4427883a904e6548405082bf1f6e013caec44f1855207249218c38888f111c6668c05241e333a223c7f5199e07941048921122a21c42fd844715e6466471744478e1a248448a88710bf61e142d88917121a47543588913220606ec52a8a510c4e538429f8cc30e961c6c32082030fca05bc06985cf2482306c95084f1095a32c48f38447259929d616b871101e2580c01e4097861e02d404b83f10bf6200c5fa9607079a2efc53a8af31772037490589150ba6492253ad44b17ba1ff4a708bf724de2fb204bc09715e6200c0f285fb0ffa0f34490891510e2080c06e8c750bf64664539d20f045d29c638d92d2812f0e9c1f6823103ca5a5c2fd853f29c20034490891510e2080c10080d302de056404b924128191416282800c900b013cad947b184621dec0f285fb0ffa342c4908769079a24547c88c7510e238a485c82028c9314dcad3457d9906248448990f70c4e08f45e58cd903260794082800b194a328c57987b126663142187c649061e320c490891510e215f42fd862702e647949c5923d04020f840c78805179512661f0880504010c3e324857d0c4e0c3c90d80aa861f1924313921b0c4e192411e857d030e16cc2fd80b50e1a29ac0878915122e247443888bf02e60e549e081fd04021264788841d054e00b40f48139061d29ae9c68bd48c93200c324873494d32454a9246498c2a15f440180ab821e17ec0558bf52c0e44422bec62716de29a42be8b9d24362df4313823d020a2d0a2bec62724362df4313823d168614f45cf95df0e361cf4005864915e514f61ff85fb0afa0f9c0c38f0d082e0d9429e4a6990062e74533d20b0f461ff45cf4a4381d245f251fc3d118e920160f196728fef03740fe47359946554c5b7464996861cd45ca40b58fee32ec4028c930c9233cc05a8cef10c717ec97048058fee32ec1cb87f71976192467980b519de16c449091e524f624745218cf1117e2bcc1e8951d18c51fde3248cf3100633c43d180b5241633ba324c6490fea33c2324c0b519de30149ec8c92816b1fec05a8807197502d605a864919e102d63fb8cf3100a32ec05a880119e1192605a8cf28aff07ac56a8607245e4ae205ac4130c92324c1f2907d016a15fc5c68af317ca218c3688cee8c9328fc4318cef083e2f9408282330c922bca431c863115a2f92431c5f9081606a42bf8c93236e51ac97f8af319d60404289963f1226245427a8e290e3a1c7c927942d2d6e29d453c87650d3d15fe20583e520fa02d45c6807715e502d605a8d2119dd02d683e8b8d2d7e1ebc53d8a77016a2f94b06857f10c60ce443883471852494c3c18923025e4eda521c3e507ce324c8db8be4947f4c1c5c64a33abca48c48654a3187920f1c47d85f084d3182c4f74007800e09a2517c025002a071c0c1404182b601040ac496f92de02640ad4a29822e14cc2058739281d2876798904d06be40fa393c5b30931185e127824b07aa0f64387831285db185c818872705da3fda50dc00d0c424b92509c9ab286928362df81cb2ced281650289ed05ea2632502c35506b251124ffc367208527ee69f8d7506be36024fccd771a820d7c6c149ed9d023f4c17b8fec927f194449f49e984620eac9a749ada87650e2434c9530bea0d541ac8868907337247478eaf1d6626b441c49db9db20d7c75e40fd801e006407e496f886e25ba4ecc4750a9d275e4d7832a89fb10d421b84fd001926f621a8437001a14cc9a148f3818623ca4d8c6bf0cd125be21a896f001926be39c800d298126b66e48e8f052a3aca3d9c5eb0e621eca4d5c01f002603f2432c8651e2d26761b28f6892fb1534b4f497b84be443c022815292df14cc27f486782fa48b486982068eab219c3aa496591de030c252495582fa180486a922c927b40fc7f182f520c524ee0be817316dd069e09081a68eab1d547ea49378092012c4fe493584e6053a492c5bf11d924460d091af04e656241c6816726c5240e88785cd012d23be00088f111de3e32479c04101f923c60008f7e91df0b9c7b344a591de12947b382f31ce923be7ad90c71cd119ae4cd866a91db184495490f9254d23ae308856c91b305f40b98b9e91af0bdc80d48b391663c9c819835f205522ce4598f2d06ae40ba459c36506b23c92452c359110340a475482f7207921e643c82e905e23cd243cce5505d6397243bd1af009e4572439c9ab133921be87c91768cd719ac436c86d05f25012436ce7f05de3a62433d4db10cd21a674582e91fa1219e7e482eb1fed219639d82eb1e3d2146255932a909717ec9be81fc8d471a8c3654837803e004c07a4835802250fa419c0c301fd20c61ac8d74903307143ffc04303051fb617b8d9e8f770bdc7fb47b98d2221323c6c27319d91dfe1778f348eab536480e473b9e563c8c17a8f148e470374b1e46fb873a05cc2dc916c8de710acae293da8d9b1cec3c695dc8d772ed45ab8c53187d025e118809703c11a860cf9236853b1a8414e82a31fb51a8682382991fe91a7e33a88768d3b12a442546778bf646648cf96b703c619da33fc16f026d19de08092c68ce7) (q (ReplayFast.packedGroup 6 0x14650805f1006075668395d50c0e0fc45f983a70ffa34243c286ad12c2257442b890d079a31c43188af32896337c3608c352a4254fa0e1cd0702bf2e6c3fe93071a1104be6298d0680db201c25a80050ffa342402f83a7152e2a4c1d784291006108c683806d17e60674941822100ca169c91a89111869035617283dc80ef57546ef406d9a0e018e1f4953710c225a44278957115615fa02fc4b5000a2e6c3fe8d0910064c1c683404796862fdc9838bf4800b13c4023806d000a02d402f871f025e07540ce830f18b2102c03b8af300c60352097c1d50bf61fd462c840b00ee2bcc97080d598ea070c67f405f8e3e017a031c1eb0bf60f94b5283b3040618bc289813d0ae633f202fc00500c602d4278804700be2bcc0ce81eb0bf6316420585b125c224841cb8aa1153e33fc4898915122e247428981bb10e218a445f9173040629dc0b78339027204bc61c83a904e64a1c1c68ce30f06497460c84f728de4f0c359866f21c61b545784063816a0014278806d00c61fd406a4063999e1ebc38881eb0bf6018c1f085b112421e144898915122e22a48818871121a1f948ea871b0d621d2c29b8cb10d82190c60e40638bf6057a02fc53f01e20894031815d0396017a132d3ff024208820f6c0dd066e497a0eac3b114aa29440ea405f8e2214fc01e8225241a017a031c711033a14fc01e80f1044a018a0eac17b18b22bcc0e18cc2808f01b42788005008e02d206ad3d91999011e38f804680f307ac2fd83e31292106403c8203027a04bc06a4079909e21c487b89152545018e8f5805f8eca1c92023c04703d617ec0ea805f25c224841cf8bf718ea244c48a806307c6252487b8871233e23741018af30202034c050939080c72ebc93a8c38808f17ec3138079047e075402f92e1073e2fdc61c810521b2011c685405f83da017c5fb404780c6011a0eacbd500d349d466740478bf6248448a8871034207ac1d79173040605bc06981e126c601a41f08911071a09f40568045008e07549e5960483ab307442f8bae80d317ec8f2815e80c717ec57989211226247445f891510e222a4309871103d60e441d482030402034c0b7861707c2018c034858524421394256911f02520c4c007831f2ce21d2a034c6130a4e01a4b31948080d306849b381d90e861d2403481290fa243ca034c3af001e006c13e838f06560d1c1a982cb076e19443d78265123630e2031c0d30752184c0d092ef0526075432483310e861ccc2c284e500c64c9403485e126be447c2d2966906ee3e0c09e8f948c930df413e80ad008e13a42f285e10ea1185e20b815e8527034c9da812f28b901e6404853f01e21c442c285e10bca0ebc0d080790b8a028c913846102ae0a4c1d486490d9245ea149c4ab0bc2179401e843301e214fc38888130c2e0c4c334831f0f1612143a540798bc2179401e80f10a7e0684388911f06261d943e687e700f2052c18f83170e960e3415f858f0edd01e638880f1062600f49c880790142519418c8293183a573c61c47e786360c7403c47cd8bc217940d083a903a6073c0ab831f0e961dbe34286a28ecb05740ac9465143118b6685927517e901b63fe80b5000a13c43b283af044e45642f683a707ea5a5c2eb819d04424ffc0f585fb2b12591c03680651c06169c316891510e20804101816f01a6078402396488ecb1d94401830f2416342a3b2c7af24ea200c9058bf48e4b447c189471f82e2551a278c0050e9a13c21d9c91322061ebc1f287e70f060eca352cbf72cf62f52278c00509e22df431380970f1e1fd4aa3840d173a1a9463787a12b0a5a1c5a144f18ffa001440184f089e707ac8cc44f18e9a2e7c9078b9c89db38a42bf44478202250a187c7af0f52342a0afd105199d025e2fd8b7d25c22e7a002c00502be551a002c30f012e02d451b8a350c4e32942788413000a2f2c0bd8af3088e1e1440485fb0c5e247445f84ed034217ec317891510e2247445f8677188a102c3128a37146a0e5c53b880f06721ac46078273235e4dcc1c6958910aa096c3c8875903e2214433444ed8752238460744478a36144c2238c8a800b13c42fd81e5115a0f9c65191430e1a248448989150fd253cc438871b02024bbc64d8a1109da2bcc29f80790e963114596820301a60bdc002908a89e3320c401920f1945111e8628c9a82f714fc8d34097861e025c2238c05016a13c48c5810128d60ffc0d0862702f620249308af309e60cdc53a44f3980a0ffc0fa87b72d120f44a35800d24c22bcc2fd82a9147e31ac1d48273235e144c3c28397101e0d343588593013a0b1a0bdd26115e606b405a8cc309e6333c5298a4f02f63332278cbd509e230145fb871f241e2fd238fcaf307a224841cb911b177d1c261399521235e02841a6869fa7d627dcaec40d181d212b40fc810d01a113c66028bf717aa13c45df85b112421e141cb81c9122e2ebc48683a904e60284a93879c8c971bfc38445cb813a0afa279c7f50e1a17ec3138bd5199e463c930840507a216c4b5c8af3076218b4080812701ba244c48a8cc3037621c428984f5254a1c6c19a8c1d0c9229e4658417b8a26172c48984f50e3e1c7448e8841122a38a443881bb0f4617ec92787cd0eca1dbc34f864b2332037440f85d103fa1c9495287c709e605ec19a965694f31f1c2e8919894ef0e5c20e4a75a3be) (ReplayFast.packedGroup 6 0x2bb629b8ae5812a5a52571c53f22291196310879108c91b7639c81bd03ee1b7256ed1e725992b56352800d231607d42df89f7248211fc2c94ab3a1c2509c1894095895a48a4221853702fe025227cc45b09f11f1e25187c689f31c6c27c4aa389564de2372c40b022a4adc37295588edf194c332876e93631b144d84aa1875202849f54505886a10dc2824a9f88260e4405d91af2a42505a54ec5d507fe1e4c54bd0e5216619a2549c1731691283e507909f04d12a3e7c18f9106ba3d6a470c8e118792a265448af2951b1d7c8ca4a8b958e26445c94a8993220012543c507296529fe37594b10bb648948c14a7b935e43023e3c5090f8d131637880e32c5a4f4c2e884c486db05bc1b64a69830211fa107d1a5041e21c42ba8a6894f3153462f4a75a4da210a44cc8711c5222649ee4a7383765792535c339187528d60fa84051469299e06f8cf494a7579c22a8991149e24540b785d3087238a4b1087ca949f037c8e795e6946f1d345d246e1837e1b8204dc789013528d6b44935a8f0343943c049f782fe060409049818bbe078cb04494982fe542a27fc4ff0019246e19983b72bc1239e126824f065123960028d068ec31d840a040978c16025a46ed11d0c6d22b6006940c90d714ec272481f8aea083230cc61926d11fe67c095d88fcf05bc11a47cd87760f041c447b1814257623b7c9af086e4e14006476581c62c7a39ac7b516611cce3478b328c7f18fc1e5472f98f20ccc61e4725899203ea0f6c1e507ce07b236ec7b70c264fe484f8029023e21aa046c19f011a077a36ac41311cd07b60f68c668d531fdc63346a5824e5a82324c1212d41190e0f1862d881659d22aed3c50ab9185e0fa84052ce515f611491c08a4b1494910453d8f1e103ca6644f7856210462088330881310240fa83ca8387132426a85f0825f18649b48b8e81371cf4006872e812f14ec96a4047812e1fec097809b012e011c5a18b9f2b8220045ce4047808e200404b40478b72026c1d0812f0386026c09783a10f0a2d7c0234395872a31ea14fc4b52855085e33482db13ad04be04b88010136025c09782c515e6085c5cf8b9d0f46181ca35918b172a040414f8397277a47c493d895712ba15c493581bb220624342a095e526061e6405a871b0d620c3e388874a853f017c1ef42178b72026c1d08097025e0b1457983af042e342ca35918b19fa040414f8c6705ae061c0b9969b2d5a4dd43b5830f01be128c63981fc861f02d429d87111e523d4c36990fd0db90a7e06e8337083a22dc438817303f9085e1d082c515e61da40b9969b01564c9c2e9867283ab18d43a5412f813604bc5cf81d5173904be04d812f194659ec685412fa60e329418780ab8c0e05cc14f409b80be025c3fd8ccf00be2df440093071999025e04d812f0156017c10b84f7012e486c5b744f7813602ac09782171242245443885fb00be10c6205967503c646ca10bc05f1736486c218409b825e02ac02f8ccf00be332c2fd9431122a21c4489910303761e1400281a9081659cc0f181f519061ebc1f187e507621c6c04d82212d7604040938af3198613bcaf2409b80be102c0d4967303e2332c52a8b7d0482085c95b82d9183a03b44238cb10a8a026c0ab412f8156017c63740ab80be08f4097861709ee15f429e8b4317e6001449080ab122a21c40b981fd07a2038c5df453d820a18b45cd8b9d0a7a2e7a316c193271638ac684461789ee185c3528b428c2f002c30b8af28afb017c5b7857d1941185e03c9593173513de5be8a6b199504be27b862d0e6e577c3fa812f0c2e2d0a097c05f025e2e74ac98ca289ef18b4579805f16fa332c5ea800509ee428a316c05f047a002c5a18c050c2f2fcc3a68bca8aff0ffc05087a5075209cc2c791af057e2014aec457384e60ea405082c689db10243fc4431994259ec68441d596de0f949c9896910e222ac276412f841208e40824077895e1baa02fc803025e01dc1f8805f03aa2fd43fe920f17ed017e401805f016a04bc03b81d503ca10c40f2944b0f620f342b9851528c22454438956d14e515ce9078ce089ef3a7448a41d59006201c09781d500ef13dc0978077100e3284113915903c615ca27bc12f00ee07ac02f80b509ee15ce02f80b5025e01dc30293e50ae62bca27bc19d044e0fd41108101074e5a5c8ac93e5024e2bcc403800d19f6143403295290946163c66f838d0f8e09cc47284f7186915ce28c90cd0c5d01de40180770ae6201c650457399461ff49078ca480ef201c2b987e100be02d42bf807715e6037c9db884f10e2218448a95e717e501de2b987e100ee15fe3168d0680ef04bc02f80b500ee49d4a258bdd0a2a38f203bcbf30f0a01da2b9c8070ffa342c9ec8d0889ef18a44c044f1872249ea20cc0bf282204a20e1cd0b25622fda097c807100604ba0afc0df0d5104be097815f00be02d471a822b15e6070c5cd8b9d2bce245443893dd0ba6482a0e1c05f02be04bc05a8e3504562bcc0e1817308a904be20c8b9d14ce04ba20cc12f08324e345fa44198ffa04bcb148046876f38a443896b0825f2e6c0978bf282bf057c1db880319450ede1db815f10061062218c99115e510663a68b9c87c707acab643b782be200c683415f82be1f1439a8ae508610ece303876922fd0a4e30386310ed24eaa036c0dd0df5017e403806d096a)))) (q (q (ReplayFast.packedGroup 6 0x7f43548cf901a61c44ace426d841a1c7c0048b5b1666182413691a102de07140e383b708a32d4461f426d841a1c7c0048b5b166609b40b781c5038e0edc61f87a504e624a416343b7872e0ce420e88b711722284486836f094e1e62136c009041a1c7c0d08b5b16660ffc1cb8ab10312182420994c5050e10e43df87570ea618fc1c787a504fa30fc84f8339089e588c20e898b19d222f430285170c8d08362958397001218245a8871f082611444c5800916b60edc3b4822915b607944cc826d07fe068430381890c1216ec30f854d15d6246c57c82d70a0621744a393270f321634106829b16360404b118461065209f484f856302de12722b1c1890c1253148d082870892504c3ab863e8a07181c4388e29026e080c3e4816f01a61bb4b0194c488a31c7c0048b5b076e1da44cc826d031218242dd853b14d22d44575833315f21c445728b1b02aa18642c643b784da181c00482290e3e18242098339076e262c31980df128e11440f286d927ba56ac3768b5118661da42988739260a1e62228cb5117690b06494955705810ede136833900120684303822903121c7c30485bb0a7629a45a891bf176a2824388876903ca2b9461385b502aa05bc0e3845082ab0ffc2a694c52342055422684b12826283a136c607001208a45ad871f0c1216ec209841d116e21c4714826d131618cc1db8adb15f207943b482d70402080c3e4816f01a612ec37691a10626411455983a92a9909b645b887107fe181c004822903121c7c30485bb0a9a29a45a8850303ca09b4100816f234248a4acc8a0f02a9140e45c890d116e2ed43b4858d026e50bc5f1446b818a45a2228d441026e0d1c42e894710fe471a145c9af0f3e29ea0fbd0e5298257e2052c791268d0026209800907b100f63c286072a05002601e86090b7650943c3871f0c3e153420980a5072e0a2c11c863508d612543c2850317d22f0c0b983e100121d7ca75941708a217540fb81a504c218fc1fe963508921e842f5874b17c24b8c38d8bf119221f92004c6050f0a16e430485bb284a2b4c9ba818f128e253c438800903fa08040d980d301c6078c03a8157045e043408c86928a0716e40f2850307ce1d7cb46916a892b104c5fe95f7131511ae14580a50e3e2d1c33f8ba48517101459681f5045a00f430485bb284a104c0d4918b023645a434983de814b1da420984950c6a1c7c1cb82390c0e00f4145816f026e217445b8947108a25a420e8799264e5abc235846d014a11647189303167e25844ae8857114607f41b780e305365022052c6090b762d240f28201041a214c08088a3014a0dbc14d8b5688d70e5c3c98137128e2114b57932707c219cc09b8947108a5abc42e86070826262c5a48b8b03ca1634100820d16ae2164080827312c658dc9ea428b81564684304828b0eae1efc38f8495072e1e4c1f08413047216eca12878708d6441c048909f0c7d11ae8d0860905161d4c3ab87bf09621c7c24a83970f260f842098635047200f42dd861f0a9a59dc73b877d001e18fc0ab81e30202046423585a5031e158c339c45911d216d459e456393162e645a48b8b2c621f1a24ac609092a158c2008a9e8ac71da4304849508a2068c2dd941729d600f411681f5284a1e1c38f861f0a9a29b41f08673089217541304495872e2a4c0b7875f026e2a5c1f089470ac616ec20987990d6206a43398541093e20641a684948ce706a4549816f026e251c3cc86b1116e107442296af0b76182401e822d085645a40fa94250e3e42ec339946b0d2655fcae691be953b16d44744a97916e1c4a549c1f5045a00f4304871f08264684145875f0f7e1d5c3a98a9314da0f8431f4a6d94da105a549c391251529b63038413116a22dc88188711c524b743e5898b0ba64f740558ac6807b104c01e83d8892b12541d6943304e62a7224ad207071224a424a46f38b3e1e2c986426b827e04ec536403d88261bcc221826b007a08e2135c4130b761824a12826a8f27105c45a88b7117243dc8818137121a4b749938c5715251bce30485bb284a104c379826b8a7618242dd847d07bd0556304861f298a4684135844d096255940aa46f388261bcc11c4261952e1e44130415583f212b40aa46f38b761824a1287870826538406883ff04d61b1c2b1803d807a0f7a363c60908a207dc0d2879284d718242dd861f0a9a4684145847f0f161d5c880826a8cff0f9c1cb8a210e263dc40b788b90aea468448686c68c3319fc4a345798af21862339cac7157e0e5c89943fb8c1216ec30f854d05ae567455983fb1cee197c3df86f281570e843b480ab02e6174c09b8673128e4c9a5afd2df14692d6e11995a2953b167c1c747938c1216ec2a6861f2c02505c54e447da8d600348c581f5081606a438882d7156604841a68793079611f48724b5187fe1e941d482730f160a1c0c081c51f6e0b1c3a092d286ff153491482870eae0dfa349c00d0c1216ec2a6861f05ae2d44a759417153a58d4349959c96a312c400695952aca2d0e2598154965b049c39c8531281d116630381e507ce45043d1875f234205bc22c4b2382fe4902052c3ff04e655640529637189109a61348467213d2c7606991d2962b09cc8d78b1513ad2bc60c081a108162bc413248c7918e4f72578c19d030205fc0e38af0962b0b6c85b4af1902a09f4ac44aef8e1a) (q (ReplayFast.packedGroup 6 0x13d423c870f23ca1f8c27795e516d603cc274844f0a2111e61878078881b0db403c80092b9e2dc21b6c07907a20c3e004823388261f84404407984660b041b687f50012104c104823d16ea2e8c03c800b158d0b060048413041208f40828ba1174a24846029547081a1e3c5b987a12d0d08ce11982c106da11e41874511a45a011a23cc921122a21c42fd87f516ea45cc0b793ad01a607ac4e089c50e1e06a448e88bf122e18a448685b10012104c38988d907c2184431685ed03e607c4288811518364b8c0538b990a1611e495b80990e86055a23cc611138227140d48b57075a053c13e8815220e2e2c2c686b908ba1d7c23c843911d514464e089c50012104c1208a8b04ca111622784e886db0f44119430f8fea2d22160c23300121fd45d142b381e25842119c20b046509b600482b28467002438f8b75174a4f645d1420b801257ca0f6d5751169044e2d587670ab902262888088807f25fc3cd40099002002401f90a70826011c3688af3072e044c3c295c107ce573c3898c01194622d42e487e92a2e354c0f641138ff600243bd803f214e011c1cb8d0b020a1da408982c10415044e004803f214e1da4ae98ca5008e044c3c187a518720ce42c690ef14ed082e3b48607001200fc853804703ca0e5c671928718720ce453b88b5116e22e487b88711c5224349ee82030f924c9c05380d30dda4ccc30585250415044e004803f214e1da4ae98ca50c0e07941cb846d0b6a1e6c9fb8113128e1bb488f887127ba080c05380d310d5044e3b48607072e1e6c9fb89470dda21c48cc820318ea034cace403f822600fc1cb800908261e1498c8af3008e51c411985471002170c05a86370bba177c136960717ea49eca828e310b6a0f841f2895d03422f745e588a3014618fc0ec834706d909b62e1823311b9044e4008113082609b420f83d884db00242228601245a4fa447c85d312ba47c42b1411390020024023922d11f2257447f88590b5618040be876d072e4e744538187007e104c3bd8f4d075a0f641ef8283075e0b949198f13061e47c425a826d045a1fec089430fa7d258f40f381e9006e0394415910b113651e431e834a807f200401f8009072e0c3c3c29319016a037c20985c10afa0f622e0c3970f0a4c64023960717ea49ec71885b512c2258c5ee8857117e07f453b816f06724a1c5d7457d80120e5c3c29319083e011a187c03f061e200420983d90b82180491693e92c7a23e42e980df12ba029c8f8857d17d11706004841f088b1fec5fb430f807e0024023963d01be1fec053403f872e0024305803f0f0a4c64023853b0b8618dc40082292c0e2fd43d18e3112ae25744b19103121a22fc3f287992a3a1c6c358830f177d00fe004803f088a180491693e911f2174c4ae91f11002170c96485638ff62ff2222c5c3189a1fec1148bf6807f0e5c0048413008e16ac300817d0eda48b445393e92c7a4e7447a88ff21ae23e40f185d10ba6034c06e83470376202c42c894712ba47c4354880104a6061c30584b50256187c3bd89fd1e2635241ec83ad04720a0c2ea81a90802462c0808619001a17ac0dc803f0ac63d442e0844504c24ca44dd46198952025a2f5c7fb1a09158e3fd8ce88a5753940ce840b04c90a263eb918280132004004852a84df0a24137455988be469a284c0e915c5140e436849d85ee265a24ac149230d10fe338843e88c717342ac445f886a1dba204c7bd081111661828832820f102c0834451806625ca20cc5bf14d10fee2848fb0835f16d40d743b78bb259f210ac40d04290df6286925a862316745dd426b82120c42056c6891501002600483970159002600495a2815b002471a80ad04d62b6433f826d8ff62cca135c0091c6a02b41eb81050ed215043fd8ad1153a2b6a106cac5020a2ad2089c495174902b6295820d00120f5c20987430a6215042dd812b0c12187c2a681a107fe539405692d307bd02b60d0827304fa1d44056837d0225083600483d708261d1c3a185310a8216ec626812b1c6a083407d8419127108361fd83de83ab1e44379400983aa0834004822916b609ac33f8ad884d707541068009045209ac33f95cf179d09ae106867f03aa00241148609072e09b43af91a102de07140e3826b06722d445d9426d80120e5c13691a1058305bc0e281c708a109b60ea800904520ffc1cb820d096209b45f085b526ea254445f8a7706722ecc1d487a504e60b048d7426d83aa002411489e50c12104c5a88bb303f205bc0e281c7076d07e6304962307fe062430f82870ac61e2c231909e83ab14ac10684590f46181c3c2800904522d6c0c486090b76187c2a6841304da25e40d08b23072e1da493d86ad180216d44ab895d12c60f8456891031146243445f96230a8211849818799083a2d4438d86b11592117c0ea8333053658d4565836b21ca4b4c16c83470c7e09f40fc812884db0e5c004826d234205bc0e281c70ed21142135d51f04d63842228ce2704d618d483f426d8b7600240c48229041a11643d1878518020f8430484130ebe56642588e3112ae25844ae89632206215c48688bf26061e6420e871b0d620ce40ea9635283e504c3ab87530c7e078c9ee87a5237e1c445d6420d88260f6438f820d001208a45fe81e516b61824136875f29d646840b78451072e2ccc14183391026107445b887122ae) (ReplayFast.packedGroup 6 0xdf41da841d088e49fc579833918690ed600495d5116e22e41da8e29121a12d471893750b5623921bec19d232607d4205837d0cce5a5cb448a2f0bba0a1a1bec5bf2d42046c08086a5001a07d43da840b0c4a00242098ad513ee24641be85dd0c7e0d1c1da841d088e1e8c22a8ae723e21da44ae88a3121a576c1b544558f46002419c8c31185647c493d89570ae229ca223ca6b165d0ed60048919116e22ec4388e29107a0ed422391f1165d111e004891923e230ec680890719e90ed648c85d30f46080c5338b2e86fb00348ad86510cb2197c5a1426d80de0ed41be871f03920b942238921122e243448a90d70b6206741368455075209cc20587b5071a163c3c18397245a1e7457986b111da4dca22acaeb24d24792223c921123a210445f891510e217ec0ce8677066e46648cf85130a3610740f183e10722088c080812706fe171466e437d876a01bc38f800906fa1cd204fc19d0d42437403a809f088e05021bec33701ba002417284132c7a3424136861107aa00245578aad033a07d435296a115aa2c8c6818101014e020c1be962308ba339a1dac06f076a142c3fa850b08aa1ed44908917121a245486b88710bf616c425f8af9160a45cc0b787b5081606743128397245a2bcc2a685bf0c22159c8c185970ebe1dcc3cd87990f061ac42d28483256a2baa241c9990b1a2c6c38789af090512fe28584550816248448a90d7033a18942ae83a904e646bcb4b958910aa0e3401381f102ce163c3c187910ac607ac4c880a70a8e12fc2cb8851216d158e4908917121a245486b85b1072e48b43cd8ca50ebe12fa2aec82f1242247445f891521ae21c42fd8c15245a29dc0f59173275a30e409c899102de16fc3088567014e316421c922918663064613450b8e3e09b222ac921122a435c20986a52d423014006845507a20aa45138511245a27dc51f4455ad42040460286a50f6a248448b890d122606ec2d88455166626645938733238e2bcc2c08ad5259e029a22acc052d420404352800d0816248448b890d122a38a486b8913037620bc28583a92d2e14440b789f708aa151e91680048a23102c1d496970f4a163c352800d03ea067492081dd013a164a285c5b1187e30ccad691c70a26493218ac5c51306248448a90d710e217ec0ce922d15e618444c091832c460c52277c6a5001a5a842df861113ee460a25fd1850ad6029c23cc439149d0ed638f83b487b71c448d843b580de0ed40048c7900121ed4598840b195207ac5578aad27d2342457885bf04da18442cb91830ee60f6c470840d87522c521edc26d001232a40f593e91a1216fc30891830ee61d7c1cb88b7117221c448693dd0f32029c9148ce70b6a1ae43cd8c3d0f060ea4aaf43b5a4c200246028b312d420404352800d001231e45568d0307a2343430391f70ed2342456a89f7014e226425188b711c606e4470928719cd0dfe06e876103f90db606e8764858303ec3078f3a84db00242098808841b071c94c41ed960232749158c9481e7183c8c289ef28321e2c1bf40798c0e47d2037c009082601e407981ed047a08343c28577168a2cdc2d885fb124207249708913122a245c59a8b390376440c86b890d07fe09cc1878397245a4dd43ce80470ebe1ac4037810102322d041369181042a2cf438d850f119d09b659f92f10f8e2cf210ac53f0e1a1d2a037d40b06622cf438d87390fca01bc5a0420d882600240f6823d01e601e4106800b166e2d240e48b350f1e08540798413001207b411e800b180a2d22106c009082607b411e80f300162d120f6c0f300f20024209820d022a09b40f682c10bf607249708b4d0c5a102caac90ad256d0b060f680f3022a08340048b7103d61ebc9c983e512d222ac1da82cb081655649428b5284db083407991b700f200245b0886316b1083610680f300f20024209826d039218b42f781f32a8e46dc3728b5684db104c6378ba2841b01e41368b6483db46dc079c07901e608340f685fb1242245443882c125c22d6455d863116710b0607981ed1242244c106807905822ad455c87e929e6072438d81012bc62ada160c921123a22fc160833714ed0b06490891300f2104c59b95c10fd253cc117871b0202578c15441ed841a002403c8b6115862d1406e833703ca0f9c92f919f0b9207b2106c00900f2104c10685fb12424b8448a887105822d6455d864323310b0600486d4841b0024209824100f22d845618337243a38d45b840f38012104c12080f306da17ec490891510e21034106807907b61fd41608b3909e62cda206c36d1242245443885fb01e600242098241041a301403c8b650c622d22106cac70fea08321b6c0f300122e8c5a287f5058103ce0048413048201e41b685fb1242245443880f32d062b1a079c0090826090471a807901e60f6e5b284f316e90db620982411c6a2e8c079c7f507b501e61b68079081a17ec97080f324862ce2079c36d081a01e42fd92e10012104c31685df03c617b40f880f325c62db418787c51242245c486891511b621c403c85fb25c2267c4d185b10f0a0b941008203072e05bc49d80d326ea1e7460d875f0ec62daca0a856d0a16128c2de843916d212fc377881c81e7104c004836d081a01e42fd92e10c5a17b40f185df081606a4490891521ae244c0dd89a1134a090455d965928fa09945b681010a26))) (q (ReplayFast.packedGroup 6 0x2ea41d492cb122104b6041809d139a273c0448921123a22fc53b91e507c2072419c8bb7159a503416c40d9872e027404485b101062f3c93d920b24ca2f4204ec09d011248f40b790a703ca020c037800908260364082857f151104161d485bf0ff2480206cc20b0fea01bc04e8089247a05bc9208921122a21c42fd81e50406034c48e88bf14ee47941f390a708260f4415491bf039255b461c8aeb1416029c308853f0e1a142420c8a0915b902de1d483ff0e11027610587f5011224848f283e1072e082c48b890d0b62020c0378009082602741d487a52a4209cc8d78783069a1e7435883d126e615cc163804511da08fc99e409d84160224490891d117e29dc8f283e1122a435c9168397122e243443885b1010601bc209809d26ea1d7c2ea83d1237e0aa40e489cb138e2ebc56485bf1646476c953816f030207f4a0680e3051611345d6409d841602240418413176a072442d4089813a0224037839701b20f9c0f287850012300420b951b13662a6c2e487ad0f5622d445b8575032e06640b7875f0fd2545c43889090d32080c3378035016e476c8538a91152a4b1206cc3e72b8207940048aa51552429c7b88a211536341c2ba816f0ebe16fc06c918519e902760448083001204b4082806f0012020c1cb80890f0a4c645f985bf013a278c4ef827307520ffc59187c30f4a46bc2cd814501421a7a0a2c7b70c220f4457f87d9178223b479d82ec826305240a8832d05621d2a082c0090466022204ec00901062ec41cf80890f0a01bc98c8bf3061e0274082812dab9e2f32082cbb1073e2c8c3db86110b7e15345d889e313be0f445e088ed066609546b98fd50fae4a9c8c18051038e072ca068fa902a6280c0ad409d8012020c5d8839f01121e1498c8bf3061e184403781a113c6277c2098ad7047e0ce4a72841d116e22e4438890d0d822f7c5778ad70c2216fc5f380df020a07f2044c50b0fea0274285808900de0024598812d00120794b2080a1075209cc16386c919ce16d415f8aad155e1ac420985bf0c221ec4a13839702fe2a84acd8908825b0024598800902625904004872f187a0e7c0f28413025a0f44acd8f710aea2422096c0090e5e07940968871116e57b40a0c3d1195104c6209800b00120794b208009187a0e7c20e88b9121a22dc4388aaf155a16fc308812d0f321d7c953918300a205bc0bf81c7038a07f4a06904701a652ba096c6110b7e002461e8aad0d72339c29c80a70c0a0804082c16f0511027e1e08754811302240418009082604ac11f806f013a1c7c08280090826566c6868ca9214e34242df8009214e3424308839703ca203420b95d30aea160c45a88b711721d7c87b88710c524a9c8c1821127ba10e40b780a703fa4604098812d08f6339a04ec00901061c7c5fd408981060024209812b047e01bc04f809d180a0024044833707a231e2044c39703ca107445b887127ba029c0d08009214e342430894e5155e2ab41e886dd15de31e4681808919cd02760048083082604ac11f809d013f30145fd81051a1902763fa8bfa810701bc136809d028a020c4908917121a16c418781410f0a067420587b5075209cc8d7838d029e0e5c98c858f02ce4dd4579875f013d05062d885fb25c2020c0a2830f1242245c48687850282102c3da839f130a4dd4360875f062a2bf20a2c82f12420c3c0418917121a17ec97085b1033a050420583a904e60e340a7878b0f22009c1cb969704e616c43c284130f3a1ac49b983d504b6085a0a0c78513ea27cc1cb931926ea303c3af85bf15e2027e3089182810710140fa830f0f6e5a2404192611242245c48685b10f0a0e5c9ba875f263213bc579408381060f440a08921123a22fc8df8a7681071a940068405033a464c0fa809f07525a5c1398511235e07140b382bf009e020a04fc785105e1a9400696a11242245c48685b1241e281c1cb931926ea30dc3af85bf13ee2b542b5847918590276136806f072e027417287e10012104c04f880907aa050620583a9235e09cc0ce86a50a220d343db800d088e28d204fc78523f61ed4205819d0012027c51c8c1114764c640f68af11941027e3c2809d0f6a102c00481f50d4a5a841be81010f6e5a2404f8ae718624c6419b951d186a22ec56a883d245630aa04fc7b70d4a00343da819d00120ccc20e88b9121a027c98c86c115e62c5c59186112c4628d204fc333083a22ec41e88b71142222443881f508161edcb4496a102360404352800d033a464c06e81fd028205140b7807500fa141c920809f03a6098406e833303ea102c3db9689001a002498c825519f6337c17d82ff24560b2c37680b507960edca7b8c77069e2a8a130c1f508161edcb4486a5001a0674312854d0b2e13bc3e186110ebe098412a834706d5027e20e88b710e203740fe816f117620f40ce800906fe027c2df931919bd02761cb87b508161e140ce8625001247ec1da8c47147628e498c8ca10a9a16fc57881ed18220ea413992872bb246bc1c68c8d013a1e2c3c885b524f6329c38286110b2e39dc8c194130cd20b6c37094b083db002498c8ca116020ce420e88b7117222ec438890d107a1b046469229192a4f740f182230202049c0f643b5881606740fa86a5001a0ed41d482730a2246bcb4b834d0106111e02785ca876b104c42d837dad42040435287b50012) (q (ReplayFast.packedGroup 6 0xec40d6807d008e54440ba85ad11fe435c4058947265101f60d683d908162cb492586090b7650940d481f52316046c03e91690d2501f62dd86090a7611f202ec76902e604dc4a38845265100fe01f880300ba00fc400800907622f5c1e88c8503d601f406bd3e9199501f61e886110b7e002452c8a5d15e2159c21c91db0ee61d7c3da8b0f0b2e102c2a68c8503d60674312870f135e103460f807d19664314b118aef198a231c65e407d88da16d4351858d00fa1ae43a5894d0a0e234c24040aba1da1632053c52d0de6552202ec03f100200244018b7e807f002401f83b100ba2d845e0806d87e20f7202ec03f00124e8a01fc06d00ba202401f8b4517f22fec5e681eb007a01e41f08961074e215c47e922d00be029c90080650462183c56b93dd17cd029e5e68bf90ed21f9a032c5bf03420a1c8c1878b0eae0e2201fc3f90352029c1d38a4d27c2089cb4b85df024e244401f800d00be01942d380ab1a1a30ec3c2839b263102ae9c187711951029e1fc8ba316e22e843d181eb00f2255c454910326061c6c05383a52ae1029e03c895722064c0c38d895d121a1da43c2860703d61e8cab08b5324f60e1c360856f0d622e1c86283db025e2e5a044c3f9074a24d2037c40b033a175c295405d80da0f340048cd116fe334c0048bd728d633148c581010f6a2c3c0fa8a5d14ae296452d83af0ed200f48fb8e3107d6332c4ab896111622b5459181bb10ae20fc65e859301be4f7428695e50056050c0f381e900ba2042036c06d100e0f62036c3cd07fe00240368b3b17b22f6c4e887a30f0a1da4718895712c2257488188fd114624343f2922d0e362f5459192d304e609fc5d5839b0d821e645e9854103f20f5c0b781c71032129c1b7406d87fe002420f82c5231651ac5c08b83157a04045bd87a30f0a1da4718895712ba06ec881890d0fca1c6c9698273169e02ec91a86c10f3215c45bb86b12bca0f6c5bc403f8b7e5344032400980de00fc923812d001201bc0d68413007e082411e819303ca02241d0800b101a0f9c63c806d166102763c88278807f00fc04e806f0e9a01bc0d6803f1242247445f8917122a228443885fb01120e849d789b723ca02ac0b980a72a6229dc0c88195008e0f8439393c103fa07a43b182a7005a0414179836904920d2c44f881713ce035c4e44105845e075c06bc27301ad00fe01f841301120f5201fcc05075e0414044806f074206b4004841302e60ffc90d8bc113c6277c5fd8785180e011c3e1803f066e0ccc56b8bb104e6035c429896b246607f43f280e30e362f9c195821505c226c206bc5b91146465c9e081b703661ac40c780750586094c47683690b1e051a01fc785001227844ee8089178201bc0b985b9074210741ca90bd007e22d445b88b9032206543b1876b220621c49e0923303fa1f9406e802d01c6035c38d869915ae2f9c96292150e3a2fba044c089025b1fd42854089825a248448e88bf122a21c448981bb0bf6002403781ad0826022411e850b07424ebc92381730e9a029c53b85830e4e07f42e8807501a604e41e88acd2bd2054c08c8bc8825b142c004806f011204b45fd967b07a22f32096c50b00de002471595930281029e490891510e217ec8d9806e81130274209800900de06b431681f103e6102c90d80892cf628e451d80a7022a04b404480a700de104c00481ad243659ec0b98a3b147218b40f885ed03c6102c28583a118220eb40a7827d01ce306c64a86050402484c4298871278222dc153841c814f01bc0d68413001218b40f1921b2cf64fa402381730bbe102c0d485b907420904b2c8b0128fa3274b56969b02024dd43af844b191a17fc03d845d0b8e29d40d940898826002403781ad0c5a07c40f9840b0a161fd45568aaf01120454053812da56e0264aac87430e82055c18195cc814f01bc1d0850b0fea104c00481ad2436022408a812d083a05cc5578aad0c5a07c42f681e308160eb461e814f04fa039c60d80a70c0a08049098853054e4f02044c06f035a104c004862d03c6142c3fa93e9008e05cc5578aad0bda177c205870f03520e841208b3104ca02241398259028a181467b844f2d79051603783a10012484c2ff807519ce1b24161408988260eb40448c3c825b22e48cb88b710e2002403783a1195205cc90481b303fa181403a80d3272233da082c413001201bc0d68105194e3434715921b17f10416055806e81b3068c0f89672813b248448a88710bf601bc1d081ad0012104c9d791e502e6063c24c408986723e12041c09303c101be04e806f0112248448e88bf122a435c04180090826479491680d92bda48f41f3816f025a53fc0828ca4825b022406c923d02de47941f38921123a22fcaf68a77122a435c9168397013a245c486806f0826142c3fa8a4110be32940e483390b7e476c2cb82a9160a1d7c3b9870f0f3216344d786b124aa29ba06cc0891242247445f8a77122a435c9168397122e243471488711226440c2fd808300de002420980d927264f1c8b9816f025a1fd44f58bf70b7e04148ed8597176a1d7c3b981c9067216343cc89af05522b6c5f186b1262104b638f8bfc81b3022449091e507c2245486b922d072e027448b890d10e2244c88185b1010601bc5e585bf01b21fd45e8878526ea1e743af86b1254e476c028816f02fe48cc3f2871b025a) (ReplayFast.packedGroup 6 0x48040b7812510c2256c4a2812d99ca1b0461d4125994e30440828c8c812f1e140f2812507d2248c57b803d0202025c597891926964bbc68041259602329c30387a30ed21f2c08b89610c1e215c9ee8c9480f332a44018d0d0ed201e44b088571a1a079411a816f240208c459893dd19ee183c08fc3f300c9036e5d18b7107d200f41e98ba081570f34053c063001200fc0f280d7007e018c0048cd30f0a0ec45bf8a590156029c642959b10c22d2c57b89450aea025cae886050d6232f429c8cb30d8215cc60f40a787a2029a055c03f0012334c1d880a700122c3c3c281e50156321443089232696213c0808cc527ba4bbc65e40ab801238ba053c00919a202960048cd30f46079401e87690f0a0f84acd8e3112ae0b5c87b91030fca1c6c49c832b020209cc0978c1e80c720040314097aa6e25ac486896910e2079494f922f22e60d5c993408b8a9a11aa03fd0a700bd018e01f880700c501f60be811280c700241d8807f03ca029c03187850da22c4403e8c8710c2248c9a5884f0202331c9ee92ef197d01f600481e50da22c449f48ccd0c121e1452f8a61164601f465f86d927ba331c4298531121a0f5c5a88739184224e43608125023e32d4b11802880fb00240f293e9199a2c8c304878514be29840d085c30e2214ec626841915ca32d403e875f0baa46840b7808b012e034c0fe8853121a1b045a88c20811712b406d80a5005101f60048a6103ca1b4458893e9199a297c20c853b0e222b9465a85c3189a18243c28b5100fa3084429890d0d8101f60048a6114be106429d8ae5196a170c626860902aa2d440b78c2103fa02ac0698525198d018e004808b00c65444718895712c2215c0f280090aca2184641406380122d6c03e806315f501f630481e5001201f43b4812d1c6231f44b0854110ae0f5c9ee8c7f03ca00243c28769022e04b46ef81c7245231f2045c0090762022c0a095111c62258447e922d0da22bca0a0c1e500122d6c01e876907c238c44ab90f722064c0c38d893925a604041398adf025f207c91a408b83ca0024045812f2a2238c44b0885727ba159405a412f83ca04bc0a0854107ae15342e1861f034211843048117038e0a1c33381f88283002465687690fd64f72097c60903ca04b608b85b509e1022e09586070342170c00483b10c3e0794305808b0e2214ec09695110ef638c42ea896110ae080c06984e509ce0b5c2f284ab04ae0c4a096c53b00120ec4388812b0116106409691812b322b92096c4190b863134095808b0c16079408b81c7050e199c0aa411b877a0f0c1c441178c0e00f43b483e11c6201944b0816f227d04162da9234814f07940048b810c0e1e8c3c2803d0ed21f2c6ef83e112ae25745b390f722062434981871b12724b4c0808273017657f203fc009170600245328a6319aa1da48fb8ccf00fe0e441d48c23014e3304388853b083204145728c89196e1ae41c340a7872200243688b1323ee333c3b485c30c0e1b6444c8cc9128e14c43cc858d07ae1ac465b81cf276501fe0048cd50da22c4c8fb8ccf0c1215343b481a10b86187c03f8c89046a114c0b780d301be0a1c8d094c519821d4c3ab84430e221494322407f801233543688b1323ee333c3b481a10b86181c5328a63020a262c36c88991992251ca8c853100fe32dc05386c30892466a082c54d0342170c5328a630c3e14ec20c81052a3251a437990e504d2169203fc3d70c1233543b4858d00fd0416532871114c614ec20c8ae5196e170c62686090da22c4c66a8769199202ac03fcb51184501f64309638807f01f44018009076201f401f880117ae046c03f83910012334c0828cbd07a21814642812d198a14cc08b87af0f0a4824427910325ea1f941f096aa825b1ebc302861b028101fe1ce800919a6186c0828cbd0c0a0f4464287af00fe32cc09784a1094614bc662407f8c0a07ac0b980092412484c429807500fe4f049568c1e820b03c460d81ad0209046e004803f00fa2004669812d0236332a096c03f00fa20040048cd317ae0ec40a28391028e002466981ad048238d464287af0c3604b465e8605025e128cb2c8cc4825b00246698785196605cc096414780120ec40a28391035a090471a8c8503d606a458781730f8a16dc03d81b32426210c40586052206254465e87170f5e297452b8a5914b61e1497a93750f3a1f941f087630dde099478880431be505160b9839d0c2206b41208f0b0fae10ac0a285bd22ee110c0048b0f197a45a4b074145835a09040048b0f196642ec8e84141894604be0f581732412213c4298905232e15eca1040dbac024c6a03ec03f00fa201c06d8bf9260e2fea06dc0db025e4ce4597412f81b64c1c3038c79166216e41ce812f19ee2cac68196b5195207ac3d48079277615e44ab412f84562abc55682b30e2214fc992896681b705cc02e822f1a1a0e743c2811b00be036c672812d19ea037c0fe8853232e4f049cf81b30d6254d461d412da302110c38885371abe1d7c272932701a637da06dc11b0f0a0e742dc8aa9154a05cc03d81b310862114424880b220621c44698951246607f49ba879d0fca034c06d80df0ec61dac35886b30e3633d4307871123a61d2c680850708ba1c74237847a82371e1460341058bda18b203ec03f0012041403e8cd1260e334a082c00917b24c1c5ed407d8012))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c1728be70ed21bc49e9807912c20e6c42b88fd176248b486c805f17be480428b816f00c501e676480ad1d8900f60ba80d700de04bc02e803f00fa2cbc01e876907c238c44ab896112ba440c47e88a3260648b438d805f00f204941d3920102de025c0bc8ae6812f09541cd836e80f3035c037812f00fa017459787691c62258447e922d00be16fc4ca899300f22b5a03ec17501ae01bc097805d007e0b9403e806d17f207949f4805f074e068404b860f02aa0fb45538aab032230ec04e894b26e61e2c36281f68323095419a8f5a80db0b94036407d807e05d406b805d0526181c01f806f025e01740c8807d00bd06461d380dd0b7e121c900816f03220e9c01e876907c209c4b4b8079179906461d3920102de181c06e8009075e0fc401e87691c62255c4b0895f2206215c4459303040a078c0f483eb115e227438d89df07da0ebc0de8bef0e3a0b540c881791761064612a833505f5063e3b48e3082f346bc13995b482eb10a403741558b7e4aa487c8e66828f1e4430640d7828e04bc06b8b8f00de017401f8ba115861e8c9e9896111be05e45cb88fd12ae440c06e9303245a1c6c02f93d312c2215c3788605098a58b40fe843909a205bc283834926de16f42ed856681af04bc037805d007e035c561829310062e8206bc12f168a04bc56180d71742051e401806e81af017401f80dd025e01bc3b48e3112c223f4916805f0ed238c44b0885712ae06ec30389b51372080c0fe93b703c617440b78b7124522e1c0de918b172e04040dc406f825e017401f800916fe035c65e814700de2f5c0f2800902aa334452e8a590f0a4fa4ab68ccb109e214c3088861114624346428b230f6e0ffc05b8c1f04aa0e6c3608cb32c46024484f802905be0f2c1a3836b06d21d7c0b791da80df002465e80e3044a00240c8806f1995055600487a327a6258442b87b515822f5a0a3c03f025e002406b8cbd01c62dfc17280fb02ea08fc1ea83df0fb61f643eb81472552399cb1e8cca82070b941ea40d7825e00240ba8bd7031e002c097800902ea2f5c0f280d7025e002401f805d16fe05d45eb818f161e16fc172815511da1e140818c852696248c9ab8cc4820710640048b0f01ba184c52e8a590e1a1b7466281030fae1edc2a682e523b6051ca2791871a75063e0ba812f047e00245eb81e502aa29645bf805d007e0b949f48ccb0b7e23b429c8cb30b6a063c64295d10d621ae460f80a107520b220c7c0090c261c34284818f029a10642df800914ba29643eb91db038e05fc0148da304fa0ffc8a28384831f296429f841914ba1f5c8ed81c502fe4b320bac12f00122dfc01f81750f6a0024665818f161e03740c8c17d0c02002491688ff10b238d410281eb1909063e0048ccb044a1c8c587406f8012297452c806e82eb00fc097800916fe0554172800914b20f543eb84ee82ab2024097c807025d053e743835d1d79051e7318e790a420d741e08e6a828b059ca1a412f814e00fa06dc00901ba038c584405d807e017406d812f1745050607490d10336067c521412f8012334c401800919a6079401f82e51a1a181c3b4812f02822cc40a2805f0ef605f4433922d19ee23fc47c885912ba08143e480d30dda0be495092a9288905162df8d0d0ed20024669803f05ca051467b92392a5a339c4ae890d028d05160048cd30b7e34343b48607155a00fc17285390c1e10646738145028e251c438820502de0a1c2b3889713d21964b2e8c3d04aa0e6c35c84271fe9051e2c6953f1879051629f876901a65844b0f8075187a09541cd858d0d72251c4a68e2910fa1f2417b82aa82831da43038aaf155a002466981e501ba46649f4845310a6216402f8ca9121a258c2a685bf2a5a1f243e58cf70dda00043d0860f0832045c673858d187a0eac0d08b2327de0fb404983c1078e00a41c484ad29dd04be68687690c0e2abc556800919a6079401f82e504624fa4598805f01ba4664229885310b232a448689632a5a1f2467b86ed0c1e106408b8ce70b1a30f41d583ed00ca0714627411788322bb206dc807014f200403f40a5878246ba03fc2e507bd017601f805d0012334c5fd8ba307e232a403f805f02fa2ca44018d0c80ff00fc02e8ba30012334c5fd8aaf155a16fc03cc227033a46b2031c4d1040d01764038009170600245ed8009083e32240f5822914ca298c9768cc110ce01bc667403f807e018c02e807900120ec498380aa80f331e46298c6680bb01fc01f806300f2017440383d3079a4e9c653407f807e314c031405d80c601e4403805d07a6343203cc03f00c601e403f8009014a334400493a707a2321203fc1ad00fe4e5c023407f98a620040b98193035a07940048a6114be0e749d3878528422b4c64388450ebe21c436382010c0a32fa03cc0630012334c004805d10023352031c0a700c600fc03c8c7916c21e1403f8c472a6e06844b4896b21ae2434916805f0b7e036c57a944b11ee317436081d681b70794a9b896910e21e149a593dd124631b49ab8c6480ff01fca258c5d0b6a036ca9f85bf00be0f3c9c1822e81b716d40eb92350157200c117407f874e079457a93e900be200c11787691c62045c4b0860f10ae4f746324079814e00fc03f80a700c600fc05580db074e036c4018078824b1e14597855b160101e603c87850b7e025c118944b2a7e) (ReplayFast.packedGroup 6 0x245b393d90fea2e0203dc0890c4e08041208009034e38d45d381a902e617ec087874d122e2bec4869197073a26dc9948727008e1d7c03d861118fa102c22541a7811200245c186270402483c5c08921122a435c9168b7d0c2221c455e89a9134e09042fd81a91c6a2d9c0f59167050e264410183e107622de4069821d034e1c3c2f6844481131ff4401808883671c541a9408984b60b4c0448173021e2454438820103661fdc1e6822e8367043c48b919702e6243448981bb0bf62ccc8c5810104da4dec1ce938b2652017c0d993c10b061d7c03a86b1259e28545908ae92302211c58c425b8112043c48b919704020b4c15581730e9a4e7c609839d04b606ca169d55301110b1636990fd05a50aae3a68b02811318543fe808916ea483c4018b728113200c14482ab01124f645d2408983d626440d483f50bf64f645c887851242183c48a891710e238a4486917302de48a416286c116aa0e940448273235e0d441c6858f22b50aae10093d915890a269a9805e840308040b8873726750806100810f122a21c499c85fb0c4e10c2100c1a92672189c30b800926722e0c2fd862716ce07ac3d782d522ce0f8408a862d01b2177c144878512424fa41d88913122a245c5be910310e224343f282010e3605bc95b82ab169e441c3608b7685ab002499c8b6727b22e02162d1f51711096e03a807b2a76323a0f1c1e3132107e62df825a81af035c0fc4095886e0252154c8d505510a4e17b8292824b0a9c092403185ee00c212bc05f04ad044e26e811285871434519401d803a060a145c8e705150ace4738a7a848f193c53f413b8276091a155c50505b1025620c80948553106457742a18f8242ca149c9d5093905ee22f817a807312f401c4121824e003409042878bf60a1c55e428983d617ec49089150c5a21c42f683e3040645945bc421196e608448b342878b62387427941998e2203c429f819884fb002452e427980122f6a138c4db010d06be3af8b6715f607f412085d7035208744c085bd035e31f2136c1271649031e063958484d3498458942658b52528a128c251049e102451542098a361464656411184120442130c6071a4a2ee20d7c07b0a3606ba06dc0db0761096e0e2967680cf0adc033838a84af00245ea425580122bea124c009159d08d60048bd28467002c59d4229aaae46ba111c1e5178d085eb348f9906ce3d72109cde91f160a847ad41f983f22b3a108cb7307d22d1a0d3d3ff034d082eaef918b0e36475a06bc3e701ad081e203866c83fb1fec0fe42058e7e13f20fec627007907e61f48afa83db00046f941e991260d0a0c9c1930b664b9a0f3c033087d074e38a823c83a3002456f41c9801229620e0c1a32cb506fe21a843709fd01860308a01142d06f637c863b0df906de0a693ec835b012c41b8183112d067e06183032711066e2ef8a22810b016c04241998bbe4d820cbc19d044506560e881c10b49064630783fc831f4b7c1114179871e1e2c4d74175a2020e2a035c0c9025201ac36d4085805a0212035c06b0251049623a8124825f11c421e8875293904b62459120824b00cc338805927e65272089c68b269104160df85f081af0f94566409d85ee3c1a03ec8650e760b9c3bf40798c022a6447f88f910b2257410285d3272901be0008f10807f01240219610807b01f4401807d084e00fc17283dd00fa00f40d6880700f2017c0c383ed085238d40b992fb1e162fe41cc81e50f9e30ec2b28359109e3c2413990f700dd01e601e839d00fa10a401f82e507ba38d401e807d100e3e1404e82e507ba38d49838bf90df6038c17982f719ea3d7c03c8fa2814f0bdc736409d97f6314c686409788564c7203ec03d007e029c17283d5035a002490d8bd7047a1bec00580dd161d01bead092f280db0bcc3dd405d99da443c02781e0807b01bc01f82e5007a200c1ee403d80de200c037803d2d6a0fb4097805d007e0b9403683a700fa079404e8097120654fc4f485bf100a559a04ec919013a017c0be811310ce33d204ed44b03420e9c11885bf240223dc0b78785013a081c4298859121a258c0c7812c813b33d466b81051855025e02e812f00de00f4b5a806d00fa0794118809700be1dec29f8955013a034cb0f409d82fa18043c295d50226148c98c947f1875025e1f683a72d2e0684118848701a2434203ed44b17f22f7c2da9383246a017c0ff8bb080db01bc01e83ed025e017401f82e517421da4718895712c2257c88188fd111648b402f806d00fa0e441d2927b0b4e118a03ec25326061c6c172807d171e038c37882fd05960cac139956104be514c764407da5524c0c38d853f00f24a84874874a80f350dc186954f2a4211fa036c06f025e01745d0803d2d6a2d140f287a3007e01b4b168b8e80db1da4718896111fa48b402f895722064c0c38d895d121a215c3d187850a7e109cb5a8b4503ca181c03680d3040a05bc9148b870b6a1b041d986b716a501b61f6806d07820e1418b842902b101b64a9832b04e65582031c651107500f6037880301ae01bc097805d007e0b940ba803d01f60db4031806d08460f742138e6d0f4e0e6c1e091af187501b63d181e505262c7c9e9886712c2017c42b83a704264802031c12f007e035c037806300da2fe2031c05d0f4604bc01e8919007e0db417280fb02ea035c037806d15ae)) (q (ReplayFast.packedGroup 6 0x245443880df01d708c41d387212401037e3078b3307ee0e9c390806481530a2406e801d01be2b6429f89e50462121c05440df851203742df85b1018d037600e80dd01be03ac9c68bce81d7554c06fc0dd16e61ff406d40dd8e9a00749ec82110ffa2e9206dd20f16e9031e4648a8d018d02a61d381a1028243440868158812b006c216408b80be00740be91312c0e381a044d27319d101d63fe8bd080e300743a68b46808f0d8c781401d808e022435280890bf602a4038801d0a2618bc48981bb04160074044807500e21fd40b881f50a9a01ec31280090b9e128425185f10c1e482c65f401d80f6022431380a9025601c427680750fea00740048251008e16fc2a68625198e080465c95df2476025427d4071815204ac04481f5008e01d42df807100f618940048a630116332449086110f6e25f42898913122a12840dd88db023a32dc04a8cc101be06d421c856702de1402054c089008e01d42df854d00e201ec313800904d21fd458684ed16222c2c0808bb92416244c2e781bb2bbe13e491d4089803a01ec00480710e3e322203ac0750fea01c403d800926a6333a03ac047011602a4044808b1242244c0dd807b001201d49a9800519861464251820a80eb02240238075011701c403d800914c603ca044c01d00f60024643868f190501d658682a880e3011c0ce86250bf601c40fa80db0b8a01d404480eb0f6e1de4308897d2c46128404595e70a32037c48a88db098210e42b3817f1469022e03880db00ea0224075877900f6002402381f50256043c52386250c221edc2e2808b12fa17ec1e896a1218a0ec4476810113ee23ec65c80dd2306144c056899b2549043e1e88fae81d7022403a804701b617143f0807b001203cc52f80eb0402291a075d5992301022603a804701b601c43f0807b0012022407986112c461de459180890c9101d602380710d4a096c10e804701b61714038807b0bf600240758cc3000a144caf380df07a25a844898915123a0ec408081bb11b621040af8143066a01d460e86c9058503ae10e90a9122a03ac038887100f600241e883b102fa1fda075c5a90fc201ec00480f32706297a06dc071008e1a94075812b00e207d403d80470c4a17ec004800d021e18bc48989150376236c0bd87b7034e16fc308897d09420f44b508405076223b416081012d1203744fb8567087242940bb80db037232b20bbc70d098e05da06dc625034e03ac095807100f60024087817b0f6e184402385bf0116189c2a481f512fa12842fd862f122e243448a88db195e32e42d780df01b61304738875f0f0a07e49ba879708ea0dea0d3c0eb001201ec038812b021e17ec31780472d42040448981bb257a089a0bdc5fb0c5e244c03887e100f6011c00480f3049a292cb508405020213d453883de81d701c402386a502f5036e00480eb07a2036a0bdc07104421edc0fa807b008e18942fd8009043a25f493084a1160e2c2ca318913037604769a096a0811349844c34071803a01ec02386250bf600245158a2d04da1e14044812b2862245403893531906025463f851901be03ac3af93c307363034578928680e3007403d80090bf60224a188917121a24540958785145609b45168047033a189463e851b02f615342df86c1181a069c0388c7f01be03ac3ba877308ca504c33484af03c625f2075c5bf23b64a9c0b78439264501c62df86110a9a06743128419095251a438685270e62139c3d9932b058203ac0f88029023a024c233807100e5069e00e807b001217ec02380892862245c486817b04da1e1463e85bf0a36245446d812b0b62189c64081a718fe15240da80df0946207421c84c30e364a9c37695cb0e95069e00e807b001217ec023808902f628ac13686110f0a31f4640851b145a067457885bf230a159c3af8439034e4f0a0bdc01d00f600242fd9431122a435c9168c828113007403d8009145609b402385fb15f608740448a2d033a0894515913d21a20e442df86110f0a31f45148c8128c6143c0bd8913122a4f0c63f8a0d0376236c3af83fb08724a9a10ec21d050e0aa6579923f21f50a1e930804683df1ae440740f3803a01ec0238625001207bc1438c8919aa07d45dc891510e20aa42a685bf241648cc10087a1080205bc079898a855301ec004828719aa47dc667428783de01ec023819d0c4a002412d85bf04da07d4b5086a5020200344fb920f198e24842898913122a24740dd88db10820a1c65a9229197e037c96781b50286116c21c80751812126c494856a850f15343e3946f197e128430794190f7e17c2136c07b003a00249078c8684b701ec004920f26a63332113c009198600149688cb083df007403d8047001207bc110c04700f6002410e9261241e2c4210ec07b003a011c3da8254840317ec52941ef84d232220d7d0cd2a5502562e282a90a6e183c2219181012a138c38381ef0581069e1c891bb183100761d7807b003a1fd41ec401d80f617ec490891510e2011c00e917302de2e9c090c7d723b5007600e8921122a435c0f5922d1511043e92c927c811315142ac401d8f6a011a007c00f0036007203dc047044e0fd42eb819d00f65394144407b844e06741fa822127fe0e9cb4b8120808f01ec31382010012022412085fb081e38d40d38173021e1d3448a891710e224343149197136e4ca40d78046834f) (q (ReplayFast.packedGroup 6 0x8ec14483ed011202341d280a500e10236213801d0c4e08ec14483ed009a022405780eb08c60234a1b858f0b2203ee3e68c5481d758143a2810e815f00745d9938d16a9025e02680890156200c0578429051216fc1d383ed01124dc4075809702bd03ae1d380d2815f0a2421485bf0112118c1d3811701f603aa026c7c5009a022a03dc73f01b60cba026c7c500ca02241f6807b074a02bc02681ff02a902be057807a816307fc1d283ed2a4246bc0b094a70f0e0d3c36286bf02960aca057c3ed074a5a5c13991af02c20d3c1e086c513ad013603d83a50ffa01341f680891242245443891cd02de54848d7834f0f8a02bc086407b809a01ec04481d701624aa42318ced221e1734a1b945311a215b42df804b0c1e0e6c09b84271d8610a47c282a71bd50436907810c816302c4213812b011201340eb8555073610a404481d7082658147af8f850e921d1414c82851f3e3e8c6f58f6f0d4e0d0424888911f3a444c25b86ae8163109c026808903ae189c0a1892104760e6c08f89152c0a3d7c7c288710e920a648e68f9f1bd605bc28c80b1245204da0a1c4290b7e06840ed816f239a21c448a8bb8811b06b407d404d809a1f14032404d80f60fb4044804d074a050c04681558f8a051ea908174828710a402683a501a70fb4069407180e2043ea5b84a511de0f241e09567058102960528089074a043c0008c550f72213436287de821f0224aa78745008a2852069c0710285023621483ed009a0e940d085bf2a7e02240ed9371011a055404bc78d0c1e0e141e087a6811b01c4252810f11dd01c63a29372809b109c21483ed01120134231910f286e097cab3959118a901363fe80d3012e02341f69697011205048c6945900e216440a388ef0782030c4798385009a4402038c7fd01a61f142fc80710b1e169c3e6817b2b0a00043a289152c0a38a4a1686ba80e3034c04b808d01121ff43e283ed0282463407e89ab2d2e1e1c0a388ef0782030c47983850052013618b804d24a201c42b541478f8a05da0a0c3ed094a24b43a383c102b2047618b838481a7025c04481a10b7e516c591805d03b605bc069411b83425a5c4de82df21a1034e08d80d31095046e1f69697094a1d1c06d8158811b0fb43e280890c1e02347ac803f87da153401f858b0b1e1644ab3811b0f9a05ec1e2811c807f183c29f83ed2d2e1e1c01f81ab034a290c0ae815922e2036a01fc7870c1e14fc1f696970a9a28948ad803f030657140b383890b361e443c0864b032223bc0a0874a811b14fcb4b87c5034216fca2d8b23011a0174243802914860564064892c812f1ff40448627012e03ec0a3823b07da1f1404487a70782559c23184a502ef1d14b02920f0d75051e04b8429011216fc23180fb0f8a03ae9b881a103b60fb404487a7094a0f0436f8747240e0e1438c95b12955025e214860f0ffa0fb43e28089022e025c2c8859d0b42168c23180eb14f201c42218537092d01c63e284b10ebe52d403889310d75025e3e283ed022e0224512860f2d2e051c0bb95670f0e118c8ad864b012e12920bbc60f069a0f041e183c5143607dc325844d11de514c0bb411787da5a5c04481a10b7e01742438a25034e045ca0f9180834f0fb40d08a2526e2076cb4b80892bfe598c3c8931d0c9612920bdc4290f9a23ba0bbd42912ed05d6954822910ee15aa0afd2a910dd050e05288ee82830f049084137977a314c5ae411faaa62ae208ed14d1259043e061931c821b31a41008af881e740548268285051e0a447fc8e270576420a075d415282e06941c440df8c1e399a06ec013004e059c0ba40db823222b2063c5fb298502a62df8813284e5534733408990061ff41e68065007901d600e803c80e3084c0388de5054e3d92038c21305360a646f84065851203742df8075011201c400e806517d207ac2fd87fd17fa26443c28ad9289654fc5f08bb30a2a0e6c0f7408980ea07ac03880650bf61ff42d8927319f202240d78b32811301c403287fd00ea17ec9398cf90b6202a414480eb289621c40448915231102a603a80710ffa49d451b407580e200745e781e500ca325c1448921271a245c5b9890d0b7e01d4a2580de80eb26445814071a7b201c400e920f00e901c69ec8289015216fc03283a70ffa2ee448a8871241e469464c807102de08c490040a98ffa554c06d407184022c12032c0c701e601c40f2928f021a05c4063807101520a2430785fb0f1e0fdc26687f3021e0e9cafd8064821f1cf45b6410d821a031c079c0711242245443883f30512183c50f80f316e50436063807101520a24307920f03ca17ec490920b04c2244c48a8a11189621c464f8711163a080a079c3a72c5e0192063c7fd27b201c4144860f051217ec93a874d12422e9448a8871074e45cc0b7811e80e30a24307801d00e22f3c49095530ed2483c48a8b39026e03cc5e84071803a4f64144860f0bf601c42df8921122a245c438890d22e605bc914918517c21d7c2c68bb30756047a054c2890b6203742df80a92a4a245c48680c7160628f429c80df991e1ff4a9f8cab18261e1436040c7818e02a406e80df241e1ff458240f382de0e9c1fb806481bf0a2411885b12a4a245443883a72c65031e054828901ba16fc2d8801d159a2f3c3fe953f17a248d45d440a9851203742df85b10bf602a493a9525018e) (ReplayFast.packedGroup 6 0x8643f780530be209ec2a881b884634b040c741f1822a14fc0ab804504621cdc208874b055e051e34681f903e1014e31290eb049600a40dd805309c504be338812e81a70b940a3406385ca018a052c0a501a5022604480d284e30b9413841998332034a148c2e50e490a2e17284d885130b94492428785ca4c72142c2e50e050a061728a1284ff0b944bd427d85ca180a137c2e5289d09b6172945e84d30b943dc426785ca4e22131c2e50c710986172849484bf0b94abb41ad835a034a12dc2e50b99096617288d0815b0b94056408785ca021a128c2e528a50936172884c84870b941f7423b85ca1b9a11cc2e52799039e07380d284630b94a44422f85ca52ea114c2e5279d03fe17280fe844f0b94886422185ca442210ec25901a5084e172826684230c2c069420b87a2034a102c30501a5080e18080d284030b6c06941ff85ba034a0fcc2e504c507de38080d283e31c4406941ef85ca1c620f1c2e505c5075e18980d283ab1c2c06940ed81da034a078c0f101a5051e98e8109106a183c062410b985e230a057c0ef0215022e0a38fc71fa20d647e44079811601e2006c00d015d029600680a4831f00340c740b7801a02da0e4c00d03a906fe006828a8377003452141b9801a192a0dac00d0b2506be0068974835b00348954099801a02620d5c00d25bd069e0068310834b00349bc4193801a37520c8c00d2599039e00680e6831b0034880410b801a042a0c4c00d23b90606006894282f700343344029801a00a20bbd04b0eaa0d64a1e41758ffa00fc01e40518306061c02892a6808f011c0ba8361133905d67d383671ebd011e0238f1282c307f40048161183e3074a9e8c1682c307f40048c1f001200148988baa82bf05546bc8db906ba36a20aac155106236020aac35506c636c20a7c14f1d920d7475d414f86aa0d8c75f414b9b424a246a24105817a04120a3c14720660d54817414786c60d74815414390e6049c17582f10bf904de1dd8000814f029c7c2411f823e049c1ab82931e45049e46b8e9a823f21e417582f106ae3aaa08ec11d10e50436439811b06ae0432080c101023e418c1af9086823f04041b2835720e9047608d835920ba3b64174903c8237410475e82e92059043e18b8152821b21e479541019eae3cfc1ac8f4881eb0d9482540e386c60d9c7a440ab9ada35fc1758d72815335c44c78d2681170bcc17c905d06ba410203cc079029e0d7417a8eaa80f33b6417a8eb880db17d4502893d00da3b241ae8e8280bf3fa47ff83591fe5009e43489ac804b401417b8e8c8047407c74f4021a01e4144122905880331c3c0694015802a002400c8021134e0e7400e93f513a1008600c801d001200544e8802114be00649a9892114a2245443880250ebe02ac0114025ac5e476a011c009002a00643138a630152248448b890d0b624dd41c883ff2d2d008600a8009003202ac9078a62803307f40e48015801a198c0128427002a008432a866708460a0200bc00d049e4e1a007c00d0032003a006c00d0fae017c00686110866005c0138edb11d50036011800d00122982006c009001a008c045827d0b6226f408f80791492090c516400d801a55a40118809011726f4011805f001a10dc21a81890a620f5cac58127047101e608680790116008c13e805f090e04dc26b81bf0202002400e819313a5022e02f860f001a10cc8614023804600fc04480d3002e1984329871928b207f45558a7d0de2038c21383dd023a3ad4762958d04ce0f0450240238112017c0068433002e008c307807901ea14a4102869c80f3017c0068433086e183c08d405f821a050c006843700be01e4087800914c2295452487670bee541c522407984fa017e04480d30286022c555818d00be19943298777002e009c0c58267245a05f447c8f2100f2257417c87c882870024086880304fa4d4c52a410d801a14c408640b5897a02d20a0c07d287a0d7c825411d8112198432994590e32047209bc0091351047e0048988823b022406980170ca6099c335411b8a4e138a08bcfd31fc20d7c78b410f801a149c086c73909f903f618492b281f7320c63e843b18fd03ae255842109c1034e069803d00121ff41d840d3801200fc1d840b182e256ba057c2df16bd02ae3fa878f0342511c20183d88153298c52c8a2b003a49d44e840a5849e4efa04bc0e9095a1612046c7910cb20e341c583b92b0101ee0048baa80e316fc2a681a10f22197432d864d00ca184403883a7075202a403d84610b4a11a43eb91db1cce05fc8e28029095a197432d86110a9a1f443ec80c50be2427c066831307a901ee3eb861100e20ea405491db123e072c3ec869704fe35346a78d131ace52dc33e826e80e309fc3c881a1071a19641c583b92b020482032c181024101769d4956c808f011c785403f900600fa020c35d1ebd00fe03288030112010401f83a500ba0fb40a3808a809b02747274041807e022c03880b1007e0e94026808901a608ba01fc427009a0224117808b007e443ca1b84630096163c2c8842901f500fe026805d011602bc0388089045e10a41f69697011258140a0803f0e921d14a2c80fd13562594477802907820474020405d80e201740ff808a80bb01c4026808b011208bc1d3823100ba0fb4b4b81a11646516c08d807b11dd01c602680890156200c04b801d0c4e)))) (q (q (ReplayFast.packedGroup 6 0x8e40088959072209448d783bb07e6040a012c02500c5025e460887b12161a6c3388f748043385c828900f20b2008407089d881172a0c69540899a1e34442f8405f918a079a012c42700c610a4134802500bd018e3eb807e80bf029c7d140599a661fb46da402ba10a049477c40258fba0094a97875303fa10a440489f12c5500963ee8251050608e40158f6b04d254bc031807f096a1cfc3a3842727963e7c7ce8fa5025e3e82011c2eb004a008c7518a831b8d00de15b8d14806308c413e402781a61f52007c01d161d001e001839113fa001c0078027006205347ae4027811200dc0078007000607f41c889fd02aa009c4f6805907760e147ae831703a6206202cc30700b258aa01bc3910006003c01b89fc80b308843e94037838a3d72007c3910006003c02f8dfb000e3fc44fe81550bea0a8c09f808b012e24dc02c8fed287a1164044807f02061edc1dd83c704e23f947f38415006e1142044c00308523d7202cc089054612d426e8fe70cf600cc239843d1196209c02c8ee504c23d7204bc39100be37ec2fa813f0546009c4f68157062e032418f8fbd04be3fbc02d9491077643fc7f2888d082a0d0a045c3910006003c02f8dfb0bea04fc15180071fe227f40aa8031029e009c4f68307011603047f386ab0ac21f6404b40c1897204ec1648ae081170c1c016813f096a1c3403f80d508260f242658fe70cf611cc21e8037a2a207a2018c2870faa20d421580c32302037c089943c801f000c1c8815513fa001c007874713d9003e00a803102a2003c01b8459287a02260ba826a806f03a426a84c909ae06eca1e81650be20f2411d4031850e1f5441a842b09a6037a003c3910062053c102808b0bea27f40018ff100323fb433a808903fa001c1c982a31bf603041a0812b006d0306369888d111e4464487896d0dee0a7c77240078722081404585f51fe200647f6867513fa001c7de80191fda0304497881b223222544b6833d1dca10541908fe4800f00647f686d3018224bc87f9119000e0b42060c0191fda022485780c10f8a04ac1ec833f075e59b444640c180323fb4369808903fa1bdc25a90131dca147c06040cb8cea12eca5680619ad224ba018c0031fe200c43ca8fea806f07cc7ae40318722000c00c8fed0062022c05c86d305a23fc433a89fd1106221c889881b0dee1d3c0304031800600647f680891fe207f41c889fd0bea00dc7f787951fd60e5c018881b112a0d04095813901833d740f98dfa80631b3c7f8867513fa1bdc0188061896a12ec7f392c300bd00de1c885f5000600dc14683191f7900de18f8ee5063a0c647f28fbd082a0182001c3910006053c07e8019131a0d541b189fd208600dc33c8089052e032c06081fd02723e640f98e20819719e414b80370256030600480ca800703f400c898d01120d541b181fd072227f410289370bea022c14b800304560f641d780c10256073477b81491f31073628e81cc8183404c84d80c1045a3bdc215819d0a3e086c0e28e2084570d8c1aa80fd003226341c885f5040a022c14b8003224e19e449789332232442c4b6947b1dee50ac710400381fa00644c68391040a022c36985f5052e19e404484b500060f643e2822b12e1000e1c884b500322634102808b0da617d414b8679075e1bdc16289330006442c2a1422d847e3e6207ec35506c60e440aa822d126e17d417a82e720ea40bc07e8307059e0f248a642318c220a02116c35506c60e44116904283f307e41b183551b6507e66c183591aed053e0a781f8845f36ec1ae8d7a845b0bcc0a7422b925e24cc88c910b213a000c168422783fa02243e288090f8a0224864421984020caa10bc5bf1cce47148c141f99d020d6474541f79c020a946fe41f3838a09020f8c1a908020e3a0f7c1cb038e057208bc11703de3cbc1ae8f3883df0d6c4ff41e3842e532c78941d9817a057a020cfa700823e4a0eac7592b0107060fe937683730dcc1b8832a80331cfc00c41b5836a3c747ff83651fe506d60da8f5506c63d120dac36106ce41fa0d5c58b0b3a0762068c0d1065d066e3c7838e83330a9c14e415982b23ffc7f4835f1e3905660ac906f06b63d520bcc32502f1060604483d882b30d741b38f3c8033022400c81f703aa00540fe880907b2051e0c495dc823744c400240ef9bb237ea037c36500dd03461bc832c811f577c3c7808f0cd9025e210868b03dd023e0d094a480e717b40834053910241741788eb8808b406c08d82f11d55006e00d8199020d006e29f801b0e1a0454022824b012e06ac02982251002200c30b810280a714fc08a80450496014c10d8227028e066a00dc073003614fc08a804504960c6404781ab0646063c0c085df0bda09d4113814709c1023e07481f325ed01ce29f824b022a0114039801f03e606d2039c01b0e5a01cc08a81e308160ca2039c53f022a011412581f5080a03440c7401b822a092c29f804500e6014c115801a80a714fc0ac80e900a5006e29f824b022a0114039801b01de03a4047805281df14fc08a801b02b2023e1168808808b012c022815680e7051c0fc86870e95014e0e0896e803714fc08a81f100361cdc3a584f7045d006e07780e909be133c39f824b0d1a1bfc0c481470356045411881b90fde045429f824b00a6006c0478073266e25ba0dcc1150a7e092c31282af02b6) (q (ReplayFast.packedGroup 6 0x2401e803518fe003c07d8a4e80b707f40ba82bb0572015c012880904160ac4aec85bf09d60f8401cc009007a00e40be80351905015e3a080b0800b00940ba81fd000a013cb26805707b220243a487410d7e016c49489f080b7080c00a80190f1202b439485ed040d015e01287d10fae0014027964d0562010420d80190406005402b86e3030e058c3a086c92ae60e2c12381ae80af00943e887d7000a013cb2682b10082106c00c820302ea1d043fa86c902de00540d083852ae60e2c1f081af048e00e6004803d00ea083c0b2400582ea1d040e98175000a0ae41d6805707220094358820b00ca1fd4004803d00ea00b629a80c100d2320a002c005004a006401680d50fae040410188b30da608440c180b90f8a0aec02087490e82020415886a710261b2c1cb846d00b600e4030907a81030e5c05c80190202016c03083a301e6405436b9088800b001499f8075000900d60f5803517aa42a48678564806b44c40344005804a080c01680d50fae22cc00c81010422060c3e281750d6200d43a48741000a06b40df839b027a12ec1a28327037900160fe80b9003204043e2805b00c20efc7d384bb047a476c29a800500790186369867506be1bd40308f4a80b702e483390610196419201ac02d01aa1f5c00a87d100821e240c9402d804a05d40fe83af041600b449491c2805b084400c82030576060c08088b301721b4cb338883110a221c88c9113104620b440d803500b637747a68f31005a04e43a780e51e8612d425d812d1e89016e00c8101040622cc3698211030602e415d81ad00b60d646ed82a3027251da02dc3a3005a04e407284b5097612f41df812d1ea100d610881830032040415d9555006a06040d6836506ae388483582a3027206c440980810562016c80841818422060c01a80190202080c45986d301720aec0c083a3209a41ec09c80e5096a12ec09683be830302e415d835f207e417c70d881302720a0ca3b402582ea01040c0807f04da084c12680250fb200440cd8959036b04040c182f7035a28720cdc02510e6008c0cd40f581ea01f20c1c183046d06ce0fc81cc808305d4020407b847a001a020c07b0342010400481e70d0a1a0c34381fd008e06cc11f88cd0e921d040da81d30fea23ac01e8165023644c4b0d41b38d0e079c341804113fa194403a853d081e05c498b8325036501ee02081e70d061a1c0fb8075081e05c43a093168083079c34186810d0e19440fe807b03e608f40f480078082047c7b4835503f2001a0f4c1e92b0107ce0d48075267e1e3c0f94227801207f45eb8b3b12420e744df407b82de002434286830ca2193c00a86b10e82069436281d30fb61fd4733803d00ea099448080c1073601ea10dc7412bbd06ce8c581b283ef07f411e804683e756048a487cd0219079e35883910a6a109c1c886850d061944327801503fa1ac40f38741034a1b140e983ad0fb61fd473394e30f3a1e140048cce83cf109c4a7917503ce1b141d641e98782452408641e7884e1a1434186510c9e00540fe8741034a074c3ed87f51cce538ca92803c83a707f41ec95df101107361178daa822b05740ab8115047906fe1c883bf06ca0d6479e41bb85d63f3208fc36306b2047a0d6c1ad06ca0d5c82141ad9e720d64797419b80a60d940ccc8791e45049e439811d0bfa0bac45281268307060c75f83571d91060e1b2835f1d75042e82e8f3506be4102011cf6b004a042c011887905d6276c7658ed906ca21cc01b8dcd06e63a5414780971daa060615c8258804700940858f6b1d4a2204729835f06ca3a6c4398037030209641b9802283030ae4156802282170ba417b810a82cb07f45eb935304ad042e81e810b1e56096c13690392a1e3dac81a803702ca383a085cf6b206a0d941af9031205a00dc707816504b240e41b982cd0216401a0b2c28305720ab481c8097200d03263fa807e817f032405f810c82ab06340cd40cd819a43d2071c0d90305037e3db8db71b6a3fdc3eb87db210e038c1ae90630782059c1e182ed010e00c4a1a80df228d035606a8180829f345ca4b4147849e0b840a3413b8b1e167c24b9294826b0f0408141338a3649da090c10504c503864ed8e5c801f003c58940d783fa1f5403f8103047e0a44a7b40c7801e0024589408b88ea249c49588c5104a40240708084807f002455e808b007e2b0a045c009100e2af2007c08b001e031c01f81fd048238d41248009271a2af2063c08b0012031c00e803f04922c448988af31242245443891a502de0482063c08b0f8a00fc03f8226801f04cc12a8133018e07f4ae7800e818f04cc06b80c72b9e2b3a063c7af018e022a099c03f01171f8401e40898bd2179c2f285d91a6a04cc0448d3706e6022a02cc059027604d469183651a7104ee02c8d4706ca36fa09ac6ed05ee01646a283651b4d04ce6918d3906be34c2097cd471b7e0d7c6d6411f9fc635dc0034113833207da047c403011d0036127800c81bb007c06e410d8cd6075a07ec3ff037d03a610081ae81a704d47c48edf026637ba060c53504ad02b60d6817b0d8a1d2a031d0711c3e41a48209073024a3bd2012c063004a0e441348251047208a43eb95570ef6559403f80d5018202b423f83ed2acd030603f83910022043412191ae80c7018c06086910dda00941148269023e200caab40c1804a) (ReplayFast.packedGroup 6 0x1fc3668011081100e60778dd91c420d9c6ed40278032007c00b8013000a05d4020801503fa0eb412082b503c6110421587490e821d1435f81d302f61f440138e350206102c10c4027802a009c094872b00ee168418d81c9071d009e06880fd0206080200cc1750e8200643fa81d280331d143a08749003e005c009800502ea01040fe86b110121f6c3e88027003208f40f1816f03fa04441134019808205d40098017003e1d243a0874503fa20243ed87d1004e0e44358804300ae072c0f781c70092056c00a80190071015e10586b123b6030401e80478236079402e4043808205d40098017003e1d243a0874503fa20243ed87d1004e0e443588043008e476c02ac009005b00b401e4047820607f440487db072207bc0e380f1042e00e2021c175020601040028013003e1d243a0874503fa20243ed87d1004e0e4400a86b1034a068410080d10122075c37580e7029217b40b6817f0073002c06040278c4a005401383ad056a0af435f817b007207d420081f10b2a0a8201cc1fd0072055c8d1815c8073040c10280730dd5009e00a8558803f005c0ba8041002a07f432f878910121f44065401982fe036a00bc17503fa44b43eb875323860f62009c01900261d5c896401382ea07f400983d904362022009c7d10fb200640028175002e0154009820b07820294013810c802700e43648039000a07640ba8103002e01543e887db0fb2006400a81fd00260d4402380570052007c021824080af031406640558c4a016a00fc047002a007c014806500d24bf4a53404784ee0afc04990bb00d1007e00f8043030e01a2021c2730b95007e00a818b0052020c0344013807200140ec81750206005c00c80412b020d4c03491db003e004c0b58457008e1f443ed87d9000a05d40208015290a17c43a486bf02f603ac37480f703ad00e600b87db003200140ba804103fa1fd4021816706a201a401c86cb252a025435381e12aba102c11f403982ea001400c87db0fa21fd4021816700d205a40b581d9008200540d2803903b60184a428383070217c437489d6808707640fe83530cb21d6449f803900ae0154030804321b601d411f40438086124466d4061a1ba076c2449485032901560518068807302c42e28068802f1f6c3ec8019000a05d400a8099013e040c0ec8749007219643ac893f06a201ec040862503521214051801709260184076805480c3040c00a80610321005e31285a50166122407381d702ae015400b40a381621232040c1f70162020201cc0990fea00e400c809f06a605ac002958102ea041c0fb409f81461f6400c8005013d026605187d90032001404c809f813e082a04cc7d10fb61f6400c800502ea00540fe810303b24db405c80ad03ee1894a5380bb01ce0264066c0cd03ad02ee0b5862c8173001405d40a3803200140ba80a30172037405d807503ed037605680bb8142529a05cc0a3003200140ba81fd29fe0e5c05681f7003a563a056c1670ffe529a051c17501761fd401cc7d10fb61f6400c800502ea010400a87490e8200e410583c107861754052810d021205147338071010e05ec2f086ea807301ec49f86cb252a1a9c038955d07c200542ac803880f7040c0d088cd0146075403d81d702ae0c6c90b407b834223340b38103002a018604880e6803300140ba8041002a00643ec87d70fb61f440af81b300c202b4105810d126e03143a087f50172039406e86570dd617b400a8937031a041c03d91eb02920cbc04883e10052252401c40e5821a24dc4fe8015213652c406ec1af031a0e2c3ae86a702f502e600c87410fa200143eb815f03661f6c03087d9021a03144fe8041002a1afc05c909b2962037205cc0190fae018400287d9015a1f443ed80b881bb05ec065c1af0eb902e6086800701e2057c0d980c5036e529a056c0190fae001403087d902ed026e3c486cd0136081c902817a811b026c0a3406182ea023408180190fb600143eb81b30fa20b841dd89fd0fb2010400a81fd00da009c49b800d00f601840d78388801b5a8c06c800c811b001400c87d70fa21f6c0ba8041015a1d744fe8015040205ec353808d01ba55cc0d08025010102b600a80e8803305d4020801503fa0f6403f88090e8205c400c81ff077606243f9401982ea0f640fe880902e201fc00c8041002a02b44f8407b83fa01ea058c5c50b7a061a056c7f103120f2c2f68728814b03d43aa408180a207da02bc16900ae0684028406983fa09040234061802a24dc0d3405b83fa08fc6b38d4d06c6355a02bc1a9034207da012c1a3033a1232008c0a507821e22002c0571026001401282bb02ea01040fe87490e8204ec008820b0772310440440118576015c0208813004a00143a4813b04224f2c02d964d00261d6c00880d5017a0d4c3ed87f50342197c49f85c52526125c25985990be201d40fd405b82ea016c0128211057607f43a4811480b7015cb26804f10260094108820302ea07f41208019075a02ec7858f791cda3e8c7ce80b90c82362202bc05700ea07f40ba8749004a087415c800504220aec00a805b02ce1b8c0c581a10b7e077c0c8823e80b707f40ba80570e92009440487db0fae1b2410880190576016c11e80611386474c007c15d001200f400781330b0d0186012821103fa05d402b87490576016c11e815d1012082c364911f2796))) (q (ReplayFast.packedGroup 6 0x382c14a808b1f1d005e0108eb4801b0034129803b002e008c0148da4802f00ec2c4810303fa17cc0258261231608fc3d8823c801b00bc086904b021201f41b38d7d05d635c2001c8030fb21f5c00b81030782000c084803b00f202a2001c8030002005c08183bb07821f643e887db0fae0014001800d04b600640e391ae801b040c1e383bb078207f400c81c5038e01b40d98937059217d4018805504de021c17a8113093e00347338160803307f411e80d90082185a001c8030002005c08183c10fb21f6c3eb800503fa006400181c1038e009430b401982060eec1e08f6b04b6013c01581c5041a0c5c18c80630066071c1ac80188067417484b90931e0238e409290988033006483c402b83fa038c11e4019a10241240e2820d1c4a0c5c18c802a802f200c08180172272094c3ec87db0fae00140198019005204ba00cc0170fae1f6489c8033036a0f1c1dd88030fa21f6c00a80190c4617c4067808d00860ab412e81548087023c1d64019802e1f5c7b588eb100601d400c4033878e0eec3eb80171ed623ac0008803002a07f406185f30096067c130818f0afe08f200bc8030fb21f443ed87d7000a040c1e083c7022e00cc17a82f713f627e400b80870d2a0f1c1dd800110061f643eb8015000a07f4021823f02a21d2c2ea89ae808707f43168225032e035c50c40418b220142012c59100490066004803d008e0592003c14310e6049c1ac82f700a500064018103000e010400c87d90fb61f5c0028001005317942a680a91ed613a401d8059006e022417b814b016a3682000c007008600643ec87db0fae005402b8001078201342528f6b04b60a2c0278027043e00a40b1805b030e45dc2b4858f00ce043c212405b809a1f640218007094a096c00a80b6809b1f5c3e887d90032001c00083c100821f6c026811705ee005a026c0070032200c3eb8f6b11d6016c0268009085d016e7b587d90032001c00080430fb6016c0a981ab02324a84518405b8142345202bc137003101160118053008a0d7c0cc4055821201240e184d30059002e25b81bb091d001e40181030fb61f4400c804100aa000402188030fb21f5c00a800507760f1c02b8f651a9635340f1800704fa021c0e180af0d2a3d847b1847100160eb40d085d5042a05e407e400b90064f44005823480af006400083bb0fb61f440208055008600142f98e050a7e085418c831f02b60adc1c2404380321f5c02180570002030c143826703c5015e021804100321f443ed8055800244e41e088291a9a088408240438fb2129402a80050fae1f6c3e887d9003201040218f6b04b60a0c02b91391ce639e47358e6f06b2029c01b82ad1b8a025c73240578002006202ac0050fae1f6c3e887d90032010402180550002096c1418f6b05ee44e47c18f911f163e1c1ac80a7006e0ab46f480971ed901563ec84a48087010c25282f7000244e404e8f9106be3e0a021c017000244e473c8e6b06be393a00bce8b1a5202a42818e5106be005c74040419006006417a82ef04a61f643eb8a8f02060f0447840398786040a019c033007241d41ad8f5680730d9c1ae8f3e8067400c78f835f1fd9000e3ec87d71b5e200c08180df0006047c801402dab8a399c30e40198032200c3ec87d10fb61f5c7dc8d631ac23d9c1b3835d1e223e5c0168521018a051400f80ff0206157c8a2402d900604d200fc1451cce452200cc7d90fa21f6c3eb80051ed600641418fb31f72358c6b08fad00723e8c15b82ad1be63dcc00f804b005a04ac07c84b50489007e6f98e75003e00ca01ccfb91ed60d941ac8f111f2e013c0b38f04806711d4042876d00be2082016c03308ea0cea013c42b051220d200cc7d9000a009c00c8fb2804f17cc68a801f9f1a39d409c8df2803300b42f98d1504b61f643eb8005003e0f0401383730031009e439806f1f71007e2f98d1504b63dac40187d90fae038400f802713b23dcc0858023054e0c5c13f81d0805b200c0814027a1263d3c1af9068803f38e46f0835f1c3d0066000852103da3ecc73a8f731ed62a142a74017878208840904013803a2dfa008c1eb0445003e7eb8ffb05d63f2a002c01300220dc400287410e92004400b801302ea1ac400780d50fea0d1c1b981b90246040c10282cb01aa0e440fe8009007a00b400f938d003207bc8ed401f801209e45e387850b621e743d781eb08ee251200cc23d0465003e3a080110032004a002c741001e00140b89316800b01d40024019878206e2007c01106e2004a002c17500321d143a087490022004c002804103a60dd41b983710fb61fd419580c70782040c05e8205066202fc007862123a6007c15e89410d45007e0fe823f0b0e0024104803c801f07f411f9481001d00663a287410022004c0028175008207f436486bd075a06842e281d306e60ddc1b887f500324a4c03a823f06560f0419880bf290201ac0a78d5a803300542a9855115fe52f2008c745002e05d40208015003205c43fa83d900fe1b34008809a8033010c3a287410e92009c00c801f002e004c0028175008207f440487db0fa2031c0fe823f03c6072c1c886b101a602fc02b820b007201c402a4039802a00e40bd4057850e129201cc2010bc600e2021c01702ea010402180748073005410081d7297a52c406880c527da404c01c8117027e0562021c7f507b2) (q (ReplayFast.packedGroup 4 0x1ebc2d88785000e24544b4862b150e1f92003c075007a17ec00891ec8007000410588030fa21f6c3eb81fd02de000c004842f2306163c0b9801316762d9c5bf811124ea17ec01f8b83099a51545bd40038fae05bc8ed80090002082c40181fd02fa320c66587f5003a00d2000c0030002200c3ec87d10fb61f5c0028103001a001c08680170016050402481c104c2462a005c7d70fb61f443ec880300060014000800d000e005c825810d0072006403e83670036476c00a81cf06ce04340fe800f0aae007c11f825702a2002424f8ccb1962046c28a800b1ff9007e06480748037000c3ec800700020434401810303fa08f42a582408033071c8a44017a096043405281770eaa00e400f8363002b02ac04340079006000c00087d90fa21f6c3eb8f6b002a013c01680170032006c0e380068037040c3718167030900660fe81c1047a001e14486b5000e047200bc0150fae1f6c7b588030206013c013802d04b600143ec8001000600343e88287003e05341e5801b03820b1c1918130802b00143eb87db0fb2200c0008003001a1f4400a81fd002e17cc025801b047e08f40a681a70032077440195210205006e0258625018a0a1400d82668033200c0fe8001075208f200bcf6b008a008c0cd8053006e0dcc00b88390cea0bc480f90052046) (ReplayFast.packedGroup 1 0xba800103fa589a000c00900061fd4000820b10061f640028075007a001c91e8278800f01d401e8007247a2f1a003c03d0bf6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39208 : (runProg 6 (evenMask 217) (s39208,get4 s39208 0) p39208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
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
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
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
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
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
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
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
  have Z6633 := (m.poolC false [33, 51] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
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
  have good : Claims4 f s39208 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R u120 Z3304 120) 128),Z7483,(R u1 Z3 1)⟩,⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z4294,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R u91 Z1610 91),Z5317,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6788,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z162,Z3519,Z7759,Z162⟩,⟨(R u91 Z982 91),Z4645,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1863,Z5710,Z1863,Z1863⟩,⟨(R u113 Z2549 113),Z6935,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3716,Z300,Z300⟩,⟨(R u94 Z1126 94),Z4854,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2046,Z5845,Z2046,Z2046⟩,⟨(R u120 Z2764 120),Z7168,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z500,Z3992,Z500,Z500⟩,⟨(R u91 Z1399 91),Z5019,(R u91 Z1399 91),(R u91 Z1399 91)⟩,⟨(R u43 Z2222 43),Z6342,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2998 u90 90) u124 124),(R Z7330 u16 16),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,(R Z7572 u88 88),(R u65 Z29 65)⟩,⟨Z775,Z4362,Z775,Z775⟩,⟨(R u94 Z1654 94),Z5380,(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6837,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z184,Z3564,Z184,Z184⟩,⟨Z1005,Z4691,Z1005,Z1005⟩,⟨Z1890,Z5738,Z1890,Z1890⟩,⟨(R u49 Z2588 49),Z6965,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3767,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1191 87),Z4881,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2075 u56 56),Z6008,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R (R Z2809 u23 23) u56 56),Z7200,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4078,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u60 Z1432 60),Z5049,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2239 107),(R Z6466 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3105,(R Z7357 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3399,(R Z7639 u88 88),(R u65 Z62 65)⟩,⟨(R Z829 u78 78),Z4550,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1756,Z5454,Z1756,Z1756⟩,⟨(R u49 Z2495 49),Z6887,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3620,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1037 u88 88),Z4745,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1965,Z5767,Z1965,Z1965⟩,⟨Z2664,Z6995,Z2664,Z2664⟩⟩,⟨⟨(R Z374 u16 16),Z3830,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1225 u23 23) u56 56),Z4930,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u120 Z2092 120),Z6176,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7246,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z596,Z4118,Z596,Z596⟩,⟨(R u94 Z1497 94),Z5217,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u107 Z2273 107),Z6696,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3151 109),Z7406,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3464,Z7691,(R u1 Z100 1)⟩,⟨(R Z931 u90 90),Z4584,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1818 107),Z5480,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2516 113),Z6915,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z263,Z3680,Z263,Z263⟩,⟨(R u87 Z1083 87),Z4791,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1990,Z5805,Z1990,Z1990⟩,⟨(R u113 Z2718 113),(R Z7066 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z417 1),Z3878,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u26 Z1321 26),Z4961,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2199,(R Z6278 u16 16),Z2199,Z2199⟩,⟨(R u60 Z2949 60),(R Z7300 u16 16),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z617,Z4235,Z617,Z617⟩,⟨Z1572,Z5283,Z1572,Z1572⟩,⟨(R u109 Z2319 109),Z6760,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,(R Z7432 u88 88),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R Z3313 u124 124) 128),(R Z7502 u88 88),(R u1 Z9 1)⟩,⟨Z724,Z4310,Z724,Z724⟩,⟨Z1614,Z5325,Z1614,Z1614⟩,⟨(R u109 Z2356 109),Z6801,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z166,Z3528,Z7766,Z166⟩,⟨Z992,Z4652,Z992,Z992⟩,⟨Z1873,Z5716,Z1873,Z1873⟩,⟨(R u113 Z2553 113),Z6943,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3733,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1131,Z4860,Z1131,Z1131⟩,⟨Z2050,Z5856,Z2050,Z2050⟩,⟨(R u120 Z2772 120),(R Z7177 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z509 u90 90),Z4012,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u91 Z1409 91),Z5027,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u107 Z2226 107),(R Z6356 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3037 107),(R (R Z7337 u16 16) u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3373,(R Z7576 u88 88),(R u65 Z34 65)⟩,⟨Z810,Z4368,Z810,Z810⟩,⟨(R u128 (R u94 Z1667 94) 128),Z5391,(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R Z2456 u64 64),Z6857,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z188,Z3589,Z188,Z188⟩,⟨Z1009,Z4703,Z1009,Z1009⟩,⟨(R u109 Z1918 109),Z5746,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2612 113),Z6969,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z348,Z3795,Z348,Z348⟩,⟨(R (R u87 Z1195 87) u88 88),Z4889,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2079,Z6044,Z2079,Z2079⟩,⟨(R u120 Z2815 120),Z7221,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4084,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u91 Z1447 91),Z5197,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u43 Z2243 43),Z6494,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3115 45),(R Z7375 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3436,(R Z7648 u88 88),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4560,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1771,Z5462,Z1771,Z1771⟩,⟨(R u49 Z2499 49),Z6895,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1041 u88 88),Z4768,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1973,Z5773,Z1973,Z1973⟩,⟨(R u120 Z2673 120),Z6999,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z381,Z3860,Z381,Z381⟩,⟨(R u26 Z1260 26),Z4936,(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2097,Z6226,Z2097,Z2097⟩,⟨(R u128 (R u120 Z2883 120) 128),Z7253,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨Z604,Z4191,Z604,Z604⟩,⟨(R u94 Z1501 94),Z5261,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u45 Z2300 45),(R Z6719 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7413,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,Z7714,(R u65 Z118 65)⟩,⟨(R (R Z957 u23 23) u27 27),Z4600,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u107 Z1830 107),Z5487,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2521 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z277,Z3688,Z277,Z277⟩,⟨Z1098,Z4797,Z1098,Z1098⟩,⟨Z1994,Z5816,Z1994,Z1994⟩,⟨(R u113 Z2726 113),(R Z7095 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u26 Z1328 26) u30 30),Z5003,(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨Z2204,Z6296,Z2204,Z2204⟩,⟨(R u60 (R u26 Z2959 26) 60),(R Z7305 u16 16),(R u60 (R u26 Z2959 26) 60),(R u60 (R u26 Z2959 26) 60)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4248,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1588,Z5290,Z1588,Z1588⟩,⟨(R u109 Z2324 109),(R (R Z6767 u16 16) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3235 u64 64),Z7438,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3321,Z7520,(R u65 Z20 65)⟩,⟨(R Z748 u16 16),Z4332,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1618 87),Z5368,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2361 109),(R Z6819 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z174,Z3547,Z7827,Z174⟩,⟨Z996,Z4673,Z996,Z996⟩,⟨Z1879,Z5724,Z1879,Z1879⟩,⟨(R u113 Z2557 113),Z6949,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3756,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u94 Z1141 94),Z4866,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2056,Z5956,Z2056,Z2056⟩,⟨(R u120 Z2776 120),(R Z7184 u16 16),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u43 Z516 43),Z4028,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1413,Z5034,Z1413,Z1413⟩,⟨(R u107 Z2230 107),Z6410,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R Z7341 u16 16) u88 88),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3384,Z7593,(R u1 Z38 1)⟩,⟨Z820,Z4524,Z820,Z820⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5398,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6870,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z192,Z3609,Z192,Z192⟩,⟨Z1019,Z4730,Z1019,Z1019⟩,⟨(R u109 Z1931 109),Z5755,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2628,(R Z6976 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z357,Z3811,Z357,Z357⟩,⟨(R (R u87 Z1199 87) u88 88),Z4897,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u120 Z2083 120),Z6058,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2819 120),(R Z7228 u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z579,Z4100,Z579,Z579⟩,⟨Z1477,Z5203,Z1477,Z1477⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6526,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u109 Z3134 109),(R Z7386 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3452,(R Z7669 u88 88),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4566,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1778,Z5466,Z1778,Z1778⟩,⟨(R u113 Z2508 113),Z6902,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z3654,Z244,Z244⟩,⟨(R Z1065 u23 23),Z4775,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1981,Z5781,Z1981,Z1981⟩,⟨(R u49 Z2686 49),Z7024,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z394,Z3864,Z394,Z394⟩,⟨(R u91 Z1296 91),Z4944,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6242 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u49 Z2904 49),Z7276,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z609,Z4214,Z609,Z609⟩,⟨(R u94 Z1554 94),Z5267,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u45 Z2310 45),(R Z6732 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 (R u94 Z3188 94) 128),Z7421,(R u128 (R u94 Z3188 94) 128),(R u128 (R u94 Z3188 94) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3498,Z7723,(R u65 Z130 65)⟩,⟨(R (R Z962 u23 23) u27 27),Z4616,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1849,Z5494,Z1849,Z1849⟩,⟨(R u49 Z2525 49),(R Z6926 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z289,Z3694,Z289,Z289⟩,⟨Z1105,Z4805,Z1105,Z1105⟩,⟨Z2017,Z5826,Z2017,Z2017⟩,⟨Z2754,(R Z7112 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u26 (R u14 Z465 14) 26),Z3886,(R u26 (R u14 Z465 14) 26),(R u26 (R u14 Z465 14) 26)⟩,⟨(R u91 Z1387 91),Z5007,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u43 Z2212 43),(R Z6302 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u26 Z2965 26),(R Z7312 u16 16),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u109 Z657 109),Z4256,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1601,Z5296,Z1601,Z1601⟩,⟨(R u109 Z2328 109),(R Z6774 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3244 128),Z7442,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,Z7553,(R u65 Z24 65)⟩,⟨Z753,Z4339,Z753,Z753⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5374,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6826 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z179,Z3555,Z7849,Z179⟩,⟨Z1001,Z4685,Z1001,Z1001⟩,⟨Z1886,Z5731,Z1886,Z1886⟩,⟨(R u49 Z2576 49),(R Z6959 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3762,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1187 87),Z4874,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2064,Z5978,Z2064,Z2064⟩,⟨Z2785,Z7191,Z2785,Z2785⟩⟩,⟨⟨(R u43 Z530 43),Z4046,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u26 Z1427 26),Z5041,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2235 107),Z6434,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7351 u16 16),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3392,Z7623,(R u1 Z42 1)⟩,⟨(R Z824 u78 78),Z4534,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1731,Z5407,Z1731,Z1731⟩,⟨(R u49 Z2490 49),Z6879,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3616,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1030,Z4736,Z1030,Z1030⟩,⟨Z1956,Z5761,Z1956,Z1956⟩,⟨(R u60 Z2648 60),(R Z6980 u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z365,Z3820,Z365,Z365⟩,⟨Z1218,Z4926,Z1218,Z1218⟩,⟨Z2088,Z6094,Z2088,Z2088⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7236 u88 88),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R Z590 u16 16),Z4104,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u94 Z1493 94),Z5212,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6562,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u109 Z3143 109),(R Z7393 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3458,(R Z7678 u88 88),(R u1 Z89 1)⟩,⟨Z921,Z4570,Z921,Z921⟩,⟨Z1782,Z5472,Z1782,Z1782⟩,⟨(R u113 Z2512 113),Z6907,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3663,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u87 Z1071 87),Z4782,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1986,Z5794,Z1986,Z1986⟩,⟨(R u113 Z2708 113),Z7032,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3874,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1311 26),Z4955,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2176,(R Z6261 u16 16),Z2176,Z2176⟩,⟨(R u113 Z2934 113),(R Z7294 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z613,Z4228,Z613,Z613⟩,⟨(R u94 (R (R Z1568 u78 78) u90 90) 94),Z5275,(R u94 (R (R Z1568 u78 78) u90 90) 94),(R u94 (R (R Z1568 u78 78) u90 90) 94)⟩,⟨(R u109 Z2314 109),Z6749,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 (R u94 Z3199 94) 128),(R Z7428 u88 88),(R u128 (R u94 Z3199 94) 128),(R u128 (R u94 Z3199 94) 128)⟩⟩⟩,⟨⟨⟨Z158,Z3505,Z7750,Z158⟩,⟨(R u91 Z971 91),Z4627,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1858,Z5502,Z1858,Z1858⟩,⟨(R u49 Z2529 49),(R Z6930 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z296,Z3710,Z296,Z296⟩,⟨Z1114,Z4812,Z1114,Z1114⟩,⟨Z2022,Z5837,Z2022,Z2022⟩,⟨(R Z2758 u56 56),Z7133,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u26 Z475 26),Z3982,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u91 Z1391 91),Z5013,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u43 Z2217 43),Z6310,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z2994 u90 90) u124 124),(R Z7322 u16 16),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨(R u109 Z664 109),Z4276,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1606 87),Z5305,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2332 45),(R Z6781 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3294 128),Z7451,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R u120 Z3305 120) 128),Z7484,(R u1 Z4 1)⟩,⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z4295,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R u91 Z1611 91),Z5319,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 Z2337 45),Z6791,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z163,Z3521,Z7761,Z163⟩,⟨Z989,Z4646,Z989,Z989⟩,⟨Z1864,Z5711,Z1864,Z1864⟩,⟨(R u113 Z2550 113),Z6936,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z309,Z3719,Z309,Z309⟩,⟨Z1127,Z4857,Z1127,Z1127⟩,⟨Z2047,Z5846,Z2047,Z2047⟩,⟨Z2768,(R Z7173 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4006,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u91 Z1401 91),Z5020,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u43 Z2223 43),Z6344,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2999,(R (R Z7332 u16 16) u88 88),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3353,(R Z7573 u88 88),(R u65 Z30 65)⟩,⟨Z776,Z4363,Z776,Z776⟩,⟨(R u128 (R u94 Z1655 94) 128),Z5381,(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6842,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z185,Z3566,Z185,Z185⟩,⟨Z1006,Z4692,Z1006,Z1006⟩,⟨(R u45 Z1892 45),Z5741,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2603 113),Z6966,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z344,Z3773,Z344,Z344⟩,⟨(R u87 Z1192 87),Z4882,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2076,Z6034,Z2076,Z2076⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z7215 u88 88),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4079,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 Z1433 60),Z5050,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2240 107),(R Z6476 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3108 45),(R Z7358 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,(R Z7641 u88 88),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4552,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1768,Z5455,Z1768,Z1768⟩,⟨(R u49 Z2496 49),Z6888,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3632,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1038 u88 88),Z4746,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1967,Z5768,Z1967,Z1967⟩,⟨(R u120 Z2666 120),Z6996,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z375 u16 16),Z3854,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1226 u23 23) u56 56),Z4931,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2093,Z6182,Z2093,Z2093⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7250,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z597,Z4119,Z597,Z597⟩,⟨(R u94 Z1498 94),Z5220,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u107 Z2275 107),Z6713,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3153,Z7407,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3465,Z7693,(R u1 Z101 1)⟩,⟨Z932,Z4586,Z932,Z932⟩,⟨(R u107 Z1819 107),Z5482,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2517 113),(R Z6917 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3682,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1093,Z4792,Z1093,Z1093⟩,⟨Z1991,Z5806,Z1991,Z1991⟩,⟨(R u113 Z2719 113),(R Z7070 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1322 26),Z4964,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2201,(R Z6280 u16 16),Z2201,Z2201⟩,⟨(R u60 (R u26 Z2950 26) 60),(R Z7301 u16 16),(R u60 (R u26 Z2950 26) 60),(R u60 (R u26 Z2950 26) 60)⟩⟩,⟨⟨Z618,Z4236,Z618,Z618⟩,⟨Z1575,Z5284,Z1575,Z1575⟩,⟨(R u109 Z2320 109),Z6762,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3226,Z7434,Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3318,(R Z7506 u88 88),(R u1 Z12 1)⟩,⟨Z741,Z4312,Z741,Z741⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5326,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2357 109),(R Z6806 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z167,Z3531,Z7804,Z167⟩,⟨Z993,Z4656,Z993,Z993⟩,⟨Z1875,Z5719,Z1875,Z1875⟩,⟨(R u113 Z2554 113),Z6944,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z328,Z3735,Z328,Z328⟩,⟨(R u94 Z1138 94),Z4861,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2051,Z5862,Z2051,Z2051⟩,⟨(R u120 Z2773 120),(R Z7178 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4016,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u91 Z1410 91),Z5028,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u107 Z2227 107),(R Z6401 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R Z7338 u16 16) u88 88),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩⟩,⟨⟨⟨Z35,Z3375,Z7578,Z35⟩,⟨Z811,Z4514,Z811,Z811⟩,⟨(R u128 Z1670 128),Z5392,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R Z2457 u16 16),Z6863,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z189,Z3591,Z189,Z189⟩,⟨Z1015,Z4704,Z1015,Z1015⟩,⟨(R u109 Z1924 109),Z5752,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2613 113),(R Z6971 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z353,Z3799,Z353,Z353⟩,⟨(R (R u87 Z1196 87) u88 88),Z4892,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2080,Z6046,Z2080,Z2080⟩,⟨(R u120 Z2816 120),Z7223,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4088,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1456,Z5198,Z1456,Z1456⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6496,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u45 Z3117 45),(R Z7377 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3437,(R Z7649 u88 88),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4562,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,Z5463,Z1772,Z1772⟩,⟨(R u49 Z2505 49),Z6897,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1042,Z4769,Z1042,Z1042⟩,⟨Z1975,Z5774,Z1975,Z1975⟩,⟨(R Z2678 u124 124),Z7018,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z384,Z3861,Z384,Z384⟩,⟨(R Z1280 u27 27),Z4937,(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6234 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7254,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z605,Z4192,Z605,Z605⟩,⟨Z1518,Z5262,Z1518,Z1518⟩,⟨(R u45 Z2301 45),Z6725,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7416,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3491,Z7716,(R u65 Z125 65)⟩,⟨(R (R Z958 u23 23) u27 27),Z4604,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1833,Z5488,Z1833,Z1833⟩,⟨Z2522,(R Z6921 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z283,Z3689,Z283,Z283⟩,⟨Z1099,Z4798,Z1099,Z1099⟩,⟨Z1995,Z5817,Z1995,Z1995⟩,⟨Z2731,Z7103,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z449 65),Z3883,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u26 Z1329 26) u30 30),Z5004,(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨Z2205,Z6298,Z2205,Z2205⟩,⟨(R u60 (R u26 Z2961 26) 60),(R Z7307 u16 16),(R u60 (R u26 Z2961 26) 60),(R u60 (R u26 Z2961 26) 60)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4250,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R (R Z1593 u23 23) u27 27),Z5291,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2325 109),(R Z6769 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3236 u64 64),Z7439,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,Z7526,(R u65 Z21 65)⟩,⟨(R Z749 u16 16),Z4336,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1625,Z5371,Z1625,Z1625⟩,⟨(R u109 Z2363 109),(R Z6823 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z175,Z3550,Z7828,Z175⟩,⟨Z998,Z4674,Z998,Z998⟩,⟨Z1883,Z5726,Z1883,Z1883⟩,⟨(R u113 Z2558 113),Z6953,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z333,Z3758,Z333,Z333⟩,⟨(R Z1144 u88 88),Z4867,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2058,(R Z5968 u16 16),Z2058,Z2058⟩,⟨Z2777,(R Z7186 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u43 Z519 43),Z4030,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1424 26),Z5035,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2232 107),Z6422,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u60 Z3054 60),(R Z7343 u16 16),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3385,Z7595,(R u1 Z39 1)⟩,⟨Z821,Z4528,Z821,Z821⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5402,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u128 Z2477 128),Z6871,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z193,Z3613,Z193,Z193⟩,⟨Z1023,Z4732,Z1023,Z1023⟩,⟨Z1939,Z5756,Z1939,Z1939⟩,⟨(R u60 Z2636 60),(R Z6977 u88 88),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z359,Z3813,Z359,Z359⟩,⟨Z1212,Z4903,Z1212,Z1212⟩,⟨(R u120 Z2085 120),Z6062,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7232 u88 88),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4101,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1489 u30 30),Z5206,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2249 43),Z6528,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3137 109),(R Z7388 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3454,(R Z7670 u88 88),(R u65 Z71 65)⟩,⟨Z883,Z4567,Z883,Z883⟩,⟨Z1779,Z5467,Z1779,Z1779⟩,⟨(R u113 Z2509 113),Z6904,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,Z3656,Z247,Z247⟩,⟨Z1067,Z4776,Z1067,Z1067⟩,⟨Z1982,Z5782,Z1982,Z1982⟩,⟨(R u49 Z2688 49),Z7025,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3866,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1305 u90 90),Z4947,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6246 u16 16) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2921 113),Z7279,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z610,Z4216,Z610,Z610⟩,⟨(R u94 Z1560 94),Z5268,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u45 Z2311 45),(R Z6736 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u94 Z3193 94),(R Z7423 u88 88),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨Z139,Z3500,Z7727,Z139⟩,⟨(R u91 (R u87 Z967 87) 91),Z4620,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1850,Z5497,Z1850,Z1850⟩,⟨(R u49 Z2526 49),(R Z6927 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z292,Z3696,Z292,Z292⟩,⟨Z1107,Z4807,Z1107,Z1107⟩,⟨Z2018,Z5827,Z2018,Z2018⟩,⟨(R Z2755 u56 56),(R Z7114 u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u26 (R u14 Z471 14) 26),Z3934,(R u26 (R u14 Z471 14) 26),(R u26 (R u14 Z471 14) 26)⟩,⟨(R u91 Z1388 91),Z5010,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u43 Z2213 43),(R Z6304 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2978,(R Z7316 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R u109 Z659 109),Z4270,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5298,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨Z2329,(R Z6775 u16 16),Z2329,Z2329⟩,⟨Z3263,Z7447,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R Z7567 u88 88),(R u65 Z25 65)⟩,⟨Z772,Z4344,Z772,Z772⟩,⟨(R (R Z1650 u16 16) u64 64),Z5375,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6829,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z180,Z3557,Z180,Z180⟩,⟨Z1002,Z4687,Z1002,Z1002⟩,⟨Z1887,Z5732,Z1887,Z1887⟩,⟨(R u49 Z2579 49),Z6960,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3763,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1188 87),Z4875,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2067,(R Z5981 u88 88),Z2067,Z2067⟩,⟨Z2787,Z7192,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z542 107),Z4048,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 (R u26 Z1428 26) 60),Z5042,(R u60 (R u26 Z1428 26) 60),(R u60 (R u26 Z1428 26) 60)⟩,⟨(R u107 Z2236 107),Z6438,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7354 u16 16),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3393,Z7627,(R u1 Z43 1)⟩,⟨(R Z825 u78 78),Z4536,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1742,Z5410,Z1742,Z1742⟩,⟨(R u49 Z2491 49),Z6884,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3617,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1031,Z4740,Z1031,Z1031⟩,⟨Z1959,Z5762,Z1959,Z1959⟩,⟨(R Z2651 u56 56),Z6982,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z366,Z3821,Z366,Z366⟩,⟨(R Z1222 u23 23),Z4927,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u120 Z2089 120),(R Z6108 u16 16),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u87 Z2831 87),Z7238,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z591 u16 16),Z4114,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u94 Z1494 94),Z5213,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u107 Z2269 107),Z6564,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3145 109),(R Z7399 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,(R Z7682 u88 88),(R u1 Z91 1)⟩,⟨Z922,Z4571,Z922,Z922⟩,⟨Z1784,Z5473,Z1784,Z1784⟩,⟨(R u113 Z2513 113),Z6911,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3672,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u87 Z1072 87),Z4783,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1987,Z5795,Z1987,Z1987⟩,⟨(R u113 Z2712 113),(R Z7055 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3875,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1315 26),Z4956,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2177,(R Z6264 u16 16),Z2177,Z2177⟩,⟨(R u113 Z2937 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z614,Z4232,Z614,Z614⟩,⟨(R u94 (R Z1569 u78 78) 94),Z5276,(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u109 Z2315 109),Z6753,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R u94 Z3200 94) 128),(R Z7429 u88 88),(R u128 (R u94 Z3200 94) 128),(R u128 (R u94 Z3200 94) 128)⟩⟩⟩,⟨⟨⟨Z159,Z3506,Z7752,Z159⟩,⟨Z972,Z4628,Z972,Z972⟩,⟨Z1859,Z5508,Z1859,Z1859⟩,⟨(R u49 Z2530 49),Z6932,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3712,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1116 u30 30),Z4849,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2041,Z5838,Z2041,Z2041⟩,⟨Z2759,Z7154,Z2759,Z2759⟩⟩,⟨⟨(R u26 (R u14 Z476 14) 26),Z3984,(R u26 (R u14 Z476 14) 26),(R u26 (R u14 Z476 14) 26)⟩,⟨(R u91 Z1394 91),Z5014,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u43 Z2218 43),Z6312,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z2995 u90 90) u124 124),(R Z7325 u16 16),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨(R Z665 u78 78),Z4284,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u87 Z1607 87),Z5306,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6782,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u128 (R u120 Z3298 120) 128),Z7470,(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3306 128),(R Z7489 u88 88),(R u1 Z5 1)⟩,⟨(R (R u14 Z696 14) u30 30),Z4296,(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R u87 Z1612 87),Z5321,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6794 u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z164,Z3524,Z7763,Z164⟩,⟨Z990,Z4647,Z990,Z990⟩,⟨Z1866,Z5712,Z1866,Z1866⟩,⟨(R u113 Z2551 113),Z6940,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z315,Z3722,Z315,Z315⟩,⟨(R u94 Z1129 94),Z4858,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2048,Z5852,Z2048,Z2048⟩,⟨Z2769,(R Z7175 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R Z507 u78 78),Z4008,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1407 91),Z5023,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u43 Z2224 43),Z6350,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7333 u16 16) u88 88),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3357,(R Z7574 u88 88),(R u65 Z31 65)⟩,⟨Z808,Z4364,Z808,Z808⟩,⟨(R u94 Z1663 94),Z5384,(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6844,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z186,Z3569,Z186,Z186⟩,⟨Z1007,Z4701,Z1007,Z1007⟩,⟨(R u45 Z1905 45),Z5742,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2604 113),Z6967,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3774,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1193 87),Z4887,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2077,(R Z6037 u16 16),Z2077,Z2077⟩,⟨(R (R Z2811 u23 23) u56 56),Z7216,(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4080,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u91 Z1444 91),Z5056,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u107 Z2241 107),(R Z6478 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3111 45),(R Z7359 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3433,(R Z7646 u88 88),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4556,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1769,Z5458,Z1769,Z1769⟩,⟨(R u49 Z2497 49),(R Z6889 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3633,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1039,Z4749,Z1039,Z1039⟩,⟨Z1968,Z5769,Z1968,Z1968⟩,⟨(R u120 Z2667 120),Z6997,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z377 u16 16),Z3858,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1227 u56 56),Z4932,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u120 Z2094 120),(R Z6186 u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u128 (R u120 Z2877 120) 128),Z7251,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z602,Z4120,Z602,Z602⟩,⟨(R u94 Z1499 94),Z5221,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u107 Z2277 107),(R Z6715 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3158,(R Z7411 u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,Z7694,(R u65 Z115 65)⟩,⟨(R Z933 u90 90),Z4588,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1827 107),Z5483,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2518 113),(R Z6918 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z270,Z3683,Z270,Z270⟩,⟨Z1095,Z4793,Z1095,Z1095⟩,⟨Z1992,Z5809,Z1992,Z1992⟩,⟨(R u113 Z2720 113),Z7071,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3880,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1323 26),Z4965,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2202,(R Z6285 u16 16),Z2202,Z2202⟩,⟨(R u26 Z2953 26),(R Z7302 u16 16),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4246,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1576,Z5286,Z1576,Z1576⟩,⟨(R u109 Z2322 109),(R Z6764 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3232 u64 64),Z7436,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,(R Z7507 u88 88),(R u1 Z18 1)⟩,⟨(R Z746 u16 16),Z4328,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5363,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2358 109),Z6812,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z172,Z3545,Z7819,Z172⟩,⟨Z994,Z4668,Z994,Z994⟩,⟨Z1876,Z5720,Z1876,Z1876⟩,⟨(R u113 Z2555 113),Z6946,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3739,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u94 Z1139 94),Z4862,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2053,Z5868,Z2053,Z2053⟩,⟨(R u120 Z2774 120),(R Z7180 u16 16),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4020,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u91 Z1411 91),Z5030,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u107 Z2228 107),(R Z6402 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3042 107),(R (R Z7339 u16 16) u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,Z7584,(R u1 Z36 1)⟩,⟨Z812,Z4516,Z812,Z812⟩,⟨Z1678,Z5395,Z1678,Z1678⟩,⟨(R (R Z2458 u16 16) u64 64),Z6865,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z190,Z3595,Z190,Z190⟩,⟨Z1017,Z4706,Z1017,Z1017⟩,⟨(R u109 Z1925 109),Z5753,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2616 113),(R Z6972 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z354,Z3800,Z354,Z354⟩,⟨(R (R u87 Z1197 87) u88 88),Z4893,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u120 Z2081 120),Z6050,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 (R u87 Z2817 87) 120),Z7225,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z565,Z4092,Z565,Z565⟩,⟨(R (R Z1465 u90 90) u124 124),Z5200,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2246 43),Z6518,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3119 45),(R Z7379 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3439,(R Z7650 u88 88),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4564,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1774,Z5464,Z1774,Z1774⟩,⟨(R u113 Z2506 113),Z6898,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3652,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1063 u23 23),Z4773,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1976,Z5777,Z1976,Z1976⟩,⟨Z2681,Z7019,Z2681,Z2681⟩⟩,⟨⟨Z390,Z3862,Z390,Z390⟩,⟨(R u91 Z1292 91),Z4941,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6236 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2893,Z7255,Z2893,Z2893⟩⟩,⟨⟨Z607,Z4210,Z607,Z607⟩,⟨(R u94 Z1547 94),Z5263,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u45 Z2307 45),Z6727,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7417,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,Z7719,(R u65 Z126 65)⟩,⟨(R Z959 u23 23),Z4613,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1837,Z5489,Z1837,Z1837⟩,⟨(R u49 Z2523 49),(R Z6922 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z285,Z3690,Z285,Z285⟩,⟨Z1101,Z4802,Z1101,Z1101⟩,⟨Z2006,Z5822,Z2006,Z2006⟩,⟨Z2734,(R Z7108 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z455,Z3884,Z455,Z455⟩,⟨(R (R u26 Z1330 26) u30 30),Z5005,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨Z2206,Z6300,Z2206,Z2206⟩,⟨(R u60 (R u26 Z2962 26) 60),(R (R Z7308 u16 16) u88 88),(R u60 (R u26 Z2962 26) 60),(R u60 (R u26 Z2962 26) 60)⟩⟩,⟨⟨(R u45 Z634 45),Z4252,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u91 Z1599 91),Z5292,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 Z2326 109),(R Z6771 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3238 128),Z7440,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3324,Z7529,(R u65 Z22 65)⟩,⟨Z750,Z4337,Z750,Z750⟩,⟨Z1630,Z5372,Z1630,Z1630⟩,⟨(R Z2381 u78 78),(R Z6824 u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z176,Z3551,Z7837,Z176⟩,⟨Z999,Z4675,Z999,Z999⟩,⟨Z1884,Z5727,Z1884,Z1884⟩,⟨Z2574,Z6955,Z2574,Z2574⟩⟩,⟨⟨(R u87 Z334 87),Z3759,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1185 87),Z4868,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2060,Z5972,Z2060,Z2060⟩,⟨Z2778,Z7189,Z2778,Z2778⟩⟩,⟨⟨(R u43 Z521 43),Z4032,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u26 Z1425 26),Z5036,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2233 107),Z6426,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u60 Z3067 60),(R Z7347 u16 16),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3388,Z7614,(R u1 Z40 1)⟩,⟨Z822,Z4530,Z822,Z822⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5403,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u128 Z2481 128),Z6872,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z194,Z3614,Z194,Z194⟩,⟨Z1024,Z4734,Z1024,Z1024⟩,⟨Z1943,Z5759,Z1943,Z1943⟩,⟨(R u60 Z2642 60),(R Z6978 u88 88),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z360,Z3816,Z360,Z360⟩,⟨Z1213,Z4921,Z1213,Z1213⟩,⟨Z2086,Z6074,Z2086,Z2086⟩,⟨(R u120 Z2821 120),(R Z7234 u88 88),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R Z587 u16 16),Z4102,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1490 u30 30),Z5207,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6554,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u109 Z3139 109),(R Z7389 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z87,Z3455,(R Z7674 u88 88),Z87⟩,⟨(R u26 Z894 26),Z4568,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1780,Z5468,Z1780,Z1780⟩,⟨(R u113 Z2510 113),(R Z6905 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3658,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1068 u23 23),Z4778,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1984,Z5788,Z1984,Z1984⟩,⟨(R u49 Z2693 49),Z7027,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z401,Z3868,Z401,Z401⟩,⟨(R u26 Z1309 26),Z4950,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2155,(R (R Z6248 u16 16) u88 88),Z2155,Z2155⟩,⟨(R u113 Z2924 113),Z7281,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z611,Z4220,Z611,Z611⟩,⟨(R u94 (R (R Z1566 u78 78) u90 90) 94),Z5271,(R u94 (R (R Z1566 u78 78) u90 90) 94),(R u94 (R (R Z1566 u78 78) u90 90) 94)⟩,⟨(R u45 Z2312 45),Z6742,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3195 128),(R Z7424 u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨Z141,Z3501,Z7728,Z141⟩,⟨(R u87 Z968 87),Z4625,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1853,Z5498,Z1853,Z1853⟩,⟨(R u49 Z2527 49),(R Z6928 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3707,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1108,Z4808,Z1108,Z1108⟩,⟨Z2020,Z5830,Z2020,Z2020⟩,⟨(R Z2756 u56 56),Z7124,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u14 Z472 14),Z3954,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u91 Z1389 91),Z5011,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u43 Z2214 43),Z6306,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2989,(R (R Z7320 u16 16) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u109 Z660 109),Z4272,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u91 Z1604 91),Z5301,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2330 45),(R Z6777 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 (R u120 Z3292 120) 128),Z7448,(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,(R Z7568 u88 88),(R u65 Z27 65)⟩,⟨Z773,Z4348,Z773,Z773⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5376,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6833,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z181,Z3559,Z181,Z181⟩,⟨Z1003,Z4688,Z1003,Z1003⟩,⟨Z1888,Z5733,Z1888,Z1888⟩,⟨(R u49 Z2586 49),Z6961,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z341,Z3764,Z341,Z341⟩,⟨(R u87 Z1189 87),Z4876,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2072 u56 56),(R Z5984 u88 88),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2801,Z7196,Z2801,Z2801⟩⟩,⟨⟨(R u107 Z545 107),Z4056,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 (R u26 Z1429 26) 60),Z5045,(R u60 (R u26 Z1429 26) 60),(R u60 (R u26 Z1429 26) 60)⟩,⟨(R u107 Z2237 107),Z6442,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7355 u16 16),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3395,Z7628,(R u1 Z44 1)⟩,⟨(R Z826 u78 78),Z4546,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1754,Z5411,Z1754,Z1754⟩,⟨(R u49 Z2492 49),(R Z6885 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3618,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1035,Z4741,Z1035,Z1035⟩,⟨Z1962,Z5763,Z1962,Z1962⟩,⟨(R u120 Z2660 120),Z6988,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z369,Z3824,Z369,Z369⟩,⟨(R (R Z1223 u23 23) u56 56),Z4928,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2090,Z6118,Z2090,Z2090⟩,⟨(R u87 Z2833 87),Z7242,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z593,Z4116,Z593,Z593⟩,⟨(R u94 Z1495 94),Z5214,(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u107 Z2270 107),Z6633,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3147 109),Z7400,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3462,(R Z7683 u88 88),(R u1 Z92 1)⟩,⟨Z925,Z4572,Z925,Z925⟩,⟨(R u43 Z1789 43),Z5476,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2514 113),Z6913,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3675,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1077,Z4784,Z1077,Z1077⟩,⟨Z1988,Z5801,Z1988,Z1988⟩,⟨(R u113 Z2713 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3876,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1316 26),Z4958,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2178,(R Z6265 u16 16),Z2178,Z2178⟩,⟨Z2942,(R Z7296 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z615,Z4233,Z615,Z615⟩,⟨(R u94 (R (R Z1570 u78 78) u90 90) 94),Z5279,(R u94 (R (R Z1570 u78 78) u90 90) 94),(R u94 (R (R Z1570 u78 78) u90 90) 94)⟩,⟨(R u109 Z2316 109),Z6754,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u94 Z3202 94),(R Z7430 u88 88),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨Z160,Z3512,Z7754,Z160⟩,⟨(R u91 (R u87 Z979 87) 91),Z4632,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1861,Z5708,Z1861,Z1861⟩,⟨(R u49 Z2531 49),Z6933,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3713,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1120 u30 30),Z4850,(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z2043,Z5841,Z2043,Z2043⟩,⟨(R Z2760 u56 56),Z7159,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u26 (R u14 Z478 14) 26),Z3988,(R u26 (R u14 Z478 14) 26),(R u26 (R u14 Z478 14) 26)⟩,⟨(R u91 Z1395 91),Z5015,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u43 Z2219 43),Z6334,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7327 u16 16),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z4288,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1608,Z5312,Z1608,Z1608⟩,⟨(R u45 Z2334 45),Z6783,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u120 Z3299 120) 128),Z7475,(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 (R u120 Z3310 120) 128),Z7497,(R u1 Z8 1)⟩,⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4306,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R u87 Z1613 87),Z5322,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6800,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z165,Z3525,Z7764,Z165⟩,⟨Z991,Z4648,Z991,Z991⟩,⟨Z1867,Z5715,Z1867,Z1867⟩,⟨(R u113 Z2552 113),Z6942,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3724,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u94 Z1130 94),Z4859,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2049,Z5855,Z2049,Z2049⟩,⟨(R u120 Z2771 120),(R (R Z7176 u16 16) u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4010,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u91 Z1408 91),Z5024,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u43 Z2225 43),(R Z6353 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R Z7336 u16 16) u88 88),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,(R Z7575 u88 88),(R u65 Z32 65)⟩,⟨Z809,Z4366,Z809,Z809⟩,⟨(R u128 (R u94 Z1664 94) 128),Z5389,(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨Z2435,Z6846,Z2435,Z2435⟩⟩,⟨⟨Z187,Z3570,Z187,Z187⟩,⟨Z1008,Z4702,Z1008,Z1008⟩,⟨Z1913,Z5745,Z1913,Z1913⟩,⟨(R u113 Z2605 113),Z6968,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3794,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1194 87),Z4888,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u120 Z2078 120),Z6042,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R (R Z2812 u23 23) u56 56),Z7217,(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4082,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u91 Z1445 91),Z5193,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2242,(R Z6486 u88 88),Z2242,Z2242⟩,⟨(R u45 Z3113 45),(R Z7360 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3434,(R Z7647 u88 88),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4558,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,Z5459,Z1770,Z1770⟩,⟨(R u49 Z2498 49),Z6894,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3635,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1040 u88 88),Z4750,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1970,Z5772,Z1970,Z1970⟩,⟨Z2670,Z6998,Z2670,Z2670⟩⟩,⟨⟨Z380,Z3859,Z380,Z380⟩,⟨Z1254,Z4935,Z1254,Z1254⟩,⟨(R u120 Z2095 120),Z6218,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u128 (R u120 Z2880 120) 128),Z7252,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z603,Z4190,Z603,Z603⟩,⟨(R u94 Z1500 94),Z5258,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u45 Z2299 45),Z6718,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3179 u64 64),Z7412,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,Z7695,(R u65 Z117 65)⟩,⟨(R Z934 u90 90),Z4592,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1828 107),Z5486,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2519 113),(R Z6919 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z276,Z3684,Z276,Z276⟩,⟨Z1096,Z4794,Z1096,Z1096⟩,⟨Z1993,Z5810,Z1993,Z1993⟩,⟨(R u113 Z2725 113),Z7078,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1327 26),Z5002,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2203,(R Z6288 u16 16),Z2203,Z2203⟩,⟨(R u60 Z2958 60),(R Z7303 u16 16),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4247,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1582,Z5287,Z1582,Z1582⟩,⟨(R u109 Z2323 109),(R Z6766 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3234 u64 64),Z7437,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,(R Z7508 u88 88),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),Z4330,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1617 91),Z5367,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2360 109),Z6814,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z173,Z3546,Z7821,Z173⟩,⟨Z995,Z4672,Z995,Z995⟩,⟨Z1877,Z5723,Z1877,Z1877⟩,⟨(R u113 Z2556 113),(R Z6947 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z331,Z3741,Z331,Z331⟩,⟨Z1140,Z4863,Z1140,Z1140⟩,⟨Z2054,Z5954,Z2054,Z2054⟩,⟨(R u120 Z2775 120),(R Z7181 u16 16),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z512,Z4026,Z512,Z512⟩,⟨(R u91 Z1412 91),Z5031,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u107 Z2229 107),Z6406,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R Z7340 u16 16) u88 88),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,Z7586,(R u1 Z37 1)⟩,⟨Z813,Z4520,Z813,Z813⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5396,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6869,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z191,Z3608,Z191,Z191⟩,⟨Z1018,Z4708,Z1018,Z1018⟩,⟨(R u109 Z1930 109),Z5754,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2617 113),(R Z6975 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z356,Z3810,Z356,Z356⟩,⟨(R (R u87 Z1198 87) u88 88),Z4896,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2082,(R Z6053 u88 88),Z2082,Z2082⟩,⟨(R u120 Z2818 120),(R Z7227 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z573,Z4096,Z573,Z573⟩,⟨Z1466,Z5202,Z1466,Z1466⟩,⟨(R u43 Z2247 43),Z6520,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3121 45),(R Z7383 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3451,(R Z7667 u88 88),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4565,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1775,Z5465,Z1775,Z1775⟩,⟨(R u113 Z2507 113),(R Z6901 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3653,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1064 u23 23),Z4774,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1979,Z5778,Z1979,Z1979⟩,⟨(R u49 Z2682 49),Z7023,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z392,Z3863,Z392,Z392⟩,⟨(R u91 Z1293 91),Z4942,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6240 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2902 49),Z7274,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z608,Z4212,Z608,Z608⟩,⟨(R u94 Z1549 94),Z5266,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u45 Z2309 45),Z6728,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7419,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,Z7721,(R u65 Z127 65)⟩,⟨(R Z960 u27 27),Z4615,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1847,Z5492,Z1847,Z1847⟩,⟨(R u49 Z2524 49),(R Z6925 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z286,Z3691,Z286,Z286⟩,⟨Z1102,Z4803,Z1102,Z1102⟩,⟨Z2008,Z5823,Z2008,Z2008⟩,⟨Z2744,(R Z7111 u88 88),Z2744,Z2744⟩⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨(R (R u26 Z1333 26) u30 30),Z5006,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u43 Z2210 43),(R Z6301 u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u26 Z2964 26),(R Z7310 u16 16),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u45 Z638 45),Z4254,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u87 Z1600 87),Z5293,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2327 109),(R Z6773 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 Z3241 128),Z7441,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,Z7548,(R u65 Z23 65)⟩,⟨Z752,Z4338,Z752,Z752⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5373,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6825 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z178,Z3553,Z7844,Z178⟩,⟨Z1000,Z4676,Z1000,Z1000⟩,⟨Z1885,Z5730,Z1885,Z1885⟩,⟨Z2575,Z6956,Z2575,Z2575⟩⟩,⟨⟨Z335,Z3760,Z335,Z335⟩,⟨(R u87 Z1186 87),Z4871,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2062,Z5976,Z2062,Z2062⟩,⟨Z2780,(R Z7190 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u43 Z525 43),Z4044,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u60 (R u26 Z1426 26) 60),Z5037,(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,⟨(R u107 Z2234 107),Z6430,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7349 u16 16),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3390,Z7619,(R u1 Z41 1)⟩,⟨Z823,Z4532,Z823,Z823⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5406,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2483,Z6878,Z2483,Z2483⟩⟩,⟨⟨(R u1 Z195 1),Z3615,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1029,Z4735,Z1029,Z1029⟩,⟨Z1955,Z5760,Z1955,Z1955⟩,⟨(R u60 Z2643 60),(R Z6979 u88 88),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z363,Z3817,Z363,Z363⟩,⟨Z1215,Z4922,Z1215,Z1215⟩,⟨(R u120 Z2087 120),Z6082,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7235 u88 88),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R Z588 u16 16),Z4103,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1491 u30 30),Z5211,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2251 43),Z6556,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3141 109),(R Z7390 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z88,Z3456,(R Z7675 u88 88),Z88⟩,⟨Z906,Z4569,Z906,Z906⟩,⟨Z1781,Z5471,Z1781,Z1781⟩,⟨(R u113 Z2511 113),Z6906,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3661,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u87 Z1070 87),Z4779,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1985,Z5791,Z1985,Z1985⟩,⟨(R u49 Z2694 49),Z7031,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3873,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1310 26),Z4951,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2175,(R Z6256 u16 16),Z2175,Z2175⟩,⟨(R u113 Z2928 113),Z7288,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z612,Z4224,Z612,Z612⟩,⟨(R u94 (R Z1567 u90 90) 94),Z5272,(R u94 (R Z1567 u90 90) 94),(R u94 (R Z1567 u90 90) 94)⟩,⟨(R u109 Z2313 109),Z6744,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 (R u94 Z3197 94) 128),(R Z7427 u88 88),(R u128 (R u94 Z3197 94) 128),(R u128 (R u94 Z3197 94) 128)⟩⟩⟩,⟨⟨⟨Z152,Z3503,Z7749,Z152⟩,⟨(R u91 Z970 91),Z4626,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1856,Z5501,Z1856,Z1856⟩,⟨(R u49 Z2528 49),(R Z6929 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3708,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1111,Z4811,Z1111,Z1111⟩,⟨Z2021,Z5831,Z2021,Z2021⟩,⟨(R Z2757 u56 56),Z7126,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z474,Z3976,Z474,Z474⟩,⟨(R u91 Z1390 91),Z5012,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2216 43),Z6308,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2993 u124 124),(R Z7321 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 Z663 109),Z4274,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u91 Z1605 91),Z5302,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 Z2331 45),Z6779,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3293 128),Z7449,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3351,(R Z7571 u88 88),(R u65 Z28 65)⟩,⟨Z774,Z4361,Z774,Z774⟩,⟨(R u94 Z1652 94),Z5377,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6835,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z182,Z3560,Z182,Z182⟩,⟨Z1004,Z4689,Z1004,Z1004⟩,⟨Z1889,Z5737,Z1889,Z1889⟩,⟨(R u49 Z2587 49),Z6964,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3765,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1190 87),Z4878,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2073 u56 56),Z6006,(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨Z2804,Z7198,Z2804,Z2804⟩⟩,⟨⟨(R u107 Z547 107),Z4077,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 Z1431 60),Z5046,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2238 107),(R Z6454 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7356 u16 16),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3397,(R Z7633 u88 88),(R u1 Z45 1)⟩,⟨(R Z827 u78 78),Z4548,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1755,Z5417,Z1755,Z1755⟩,⟨(R u49 Z2493 49),Z6886,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3619,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1036 u88 88),Z4742,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1964,Z5766,Z1964,Z1964⟩,⟨(R u120 Z2661 120),Z6990,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z372,Z3825,Z372,Z372⟩,⟨(R (R Z1224 u23 23) u56 56),Z4929,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u120 Z2091 120),Z6174,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7244,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z594,Z4117,Z594,Z594⟩,⟨(R u94 Z1496 94),Z5216,(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u107 Z2272 107),Z6694,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3150 109),Z7401,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3463,Z7690,(R u1 Z99 1)⟩,⟨(R Z930 u90 90),Z4582,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1815 107),Z5479,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2515 113),Z6914,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3677,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u87 Z1082 87),Z4789,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1989,Z5802,Z1989,Z1989⟩,⟨(R u113 Z2714 113),(R Z7062 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3877,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1317 26),Z4960,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2196,(R Z6269 u16 16),Z2196,Z2196⟩,⟨Z2946,(R Z7297 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z616,Z4234,Z616,Z616⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),Z5280,(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,⟨(R u109 Z2317 109),Z6758,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u94 Z3204 94),(R Z7431 u88 88),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨Z161,Z3517,Z7757,Z161⟩,⟨(R u91 (R u87 Z980 87) 91),Z4644,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1862,Z5709,Z1862,Z1862⟩,⟨(R u49 Z2532 49),(R Z6934 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3715,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1121 u30 30),Z4853,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2044,Z5842,Z2044,Z2044⟩,⟨(R u120 Z2763 120),Z7161,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z489,Z3990,Z489,Z489⟩,⟨(R u91 Z1397 91),Z5016,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u43 Z2221 43),Z6336,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2997 u90 90),(R Z7328 u16 16),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4293,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5316,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2335 45),Z6787,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3300 128),Z7477,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39208 ok39208)
